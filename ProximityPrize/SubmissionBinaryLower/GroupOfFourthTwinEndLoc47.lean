import ProximityPrize.SubmissionBinaryLower.FourthClosure73
import ProximityPrize.SubmissionBinaryLower.FourthResidual64
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthDrop47
set_option Elab.async false
set_option linter.all false
section UnitGroupOfFourthPanel47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 8500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
section
noncomputable def low (D:ubN):Finset I:=Finset.univ.filter (fun i=> D.k i<2)
noncomputable def off (S:ubh D):Finset I:=
 Finset.univ.filter (fun i=> 2<=D.k i/\i ∉ planeIndices S)
noncomputable def loc (A:Finset I):K[X]:=∏ i∈A,(X-C (BinaryIRSProfile.domain i))
lemma udS (A:Finset I):loc A≠0:=
 Finset.prod_ne_zero_iff.mpr fun _ _=> X_sub_C_ne_zero _
lemma loc_deg (A:Finset I):(loc A).natDegree=A.card:=by unfold loc;rw[natDegree_prod _ _ (fun i _=> X_sub_C_ne_zero (BinaryIRSProfile.domain i))];simp
private lemma pair_count {J:Type*} [Fintype J] [DecidableEq J](k:J->ℕ):
  (Finset.univ.filter fun i=> k i<2).card =
   (Finset.univ.filter fun i=> k i=0).card+(Finset.univ.filter fun i=> k i=1).card:=by
 let s:=Finset.univ.filter fun i=> k i=0
 let t:=Finset.univ.filter fun i=> k i=1
 have b:(Finset.univ.filter fun i=> k i<2)=s ∪ t:=by ext i;simp[s,t];omega
 have a:Disjoint s t:=by
  refine Finset.disjoint_left.mpr ?_;intro i hi hj;have:=(Finset.mem_filter.mp hi).2;have:=(Finset.mem_filter.mp hj).2;omega
 rw[b];exact Finset.card_union_of_disjoint a
lemma low_card (D:ubN):(low D).card=D.n0+D.n1:=by unfold low ubN.n0 ubN.n1;exact pair_count D.k
lemma loc_split (S:ubh D):
  Ndom=loc (low D)*loc (off S)*loc (ueL S):=by
 have b:Disjoint (low D) (off S):=by
  refine Finset.disjoint_left.mpr ?_;intro i hi hj;exact not_lt.mpr (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hi).2
 have d:Disjoint (low D ∪ off S) (ueL S):=by
  refine Finset.disjoint_left.mpr ?_;intro i hi hj;obtain ⟨hm,hk⟩:=Finset.mem_filter.mp hj;rcases Finset.mem_union.mp hi with a|a
  .exact not_lt.mpr hk (Finset.mem_filter.mp a).2
  .exact (Finset.mem_filter.mp a).2.2 hm
 have c:(Finset.univ:Finset I)=(low D ∪ off S) ∪ ueL S:=by
  ext i
  by_cases h:i∈planeIndices S<;>by_cases q:2<=D.k i <;>
   simp[ueL,low,off,h,q]<;>omega
 unfold Ndom loc;rw[c,Finset.prod_union d,Finset.prod_union b]
lemma loc_sum (S:ubh D):
  (low D).card+(off S).card+(ueL S).card=2097152:=by
 have h:=udu
 rw[loc_split S,natDegree_mul (mul_ne_zero (udS _) (udS _)) (udS _),
  natDegree_mul (udS _) (udS _),loc_deg,loc_deg,loc_deg] at h
 exact h
lemma umV {P:K[X]}(A:Finset I)(k:ℕ)(a: ∀ i∈A,(X-C (BinaryIRSProfile.domain i))^k∣P):(loc A)^k∣P:=by
 unfold loc
 rw[<- Finset.prod_pow]
 apply Finset.prod_dvd_of_coprime
 .intro i _ j _ hij
  apply IsCoprime.pow
  let x:=BinaryIRSProfile.domain i
  let y:=BinaryIRSProfile.domain j
  have b:y-x≠0:=sub_ne_zero.mpr (fun h=> hij (BinaryIRSProfile.domain.injective h.symm))
  refine ⟨C (y-x)⁻¹,-C (y-x)⁻¹,?_⟩
  change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
  calc
   _=C (y-x)⁻¹*C (y-x):=by rw[map_sub];ring
   _=1:=by rw[<- map_mul,inv_mul_cancel₀ b,map_one]
 .exact a
lemma loc_factor (i:I)(A:Finset I)(a:i∈A):
  X-C (BinaryIRSProfile.domain i)∣loc A:=
 Finset.dvd_prod_of_mem _ a
lemma middle_m (D:ubN):
  ∃ m:K[X],D.gj 1*(loc (low D))^2=Ndom*m:=by
 have a:Ndom=loc Finset.univ:=rfl;rw[a];change loc Finset.univ∣D.gj 1*(loc (low D))^2;rw[<- pow_one (loc Finset.univ)];apply umV;intro i _;rw[pow_one]
 by_cases b:D.k i<2
 .exact dvd_mul_of_dvd_right (dvd_pow (loc_factor i _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩)) (by decide)) _
 .apply dvd_mul_of_dvd_left
  simpa only[pow_one] using (pow_dvd_pow (X-C (BinaryIRSProfile.domain i)) (by omega:1<=2*D.k i-3)).trans
   (ujA.ul2 (D:=D) i)
end
section
lemma recv47 (D:ubN)(i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣
   D.gj 2*(C (D.y i))^4+D.gj 1*(C (D.y i))^2+D.gj 0:=by
 set x:=BinaryIRSProfile.domain i
 set y:=D.y i
 have a:D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0:=by
  rw[D.umE,Fin.sum_univ_three];simp[eval_add,eval_mul,eval_C,eval_pow,eval_X];ring
 have b:(D.f1.eval (C y)).comp (C x+X)=(shiftBi x y D.f1).coeff 0:=by
  rw[coeff_zero_eq_eval_zero];unfold shiftBi;rw[eval_comp,eval_add,eval_C,eval_X,add_zero];have e:=(Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=D.f1) (C y)).symm;simpa only[coe_compRingHom,C_comp] using e
 rw[<-a];apply uum _ x _;intro j hj;rw[b];exact (D.unm i).2 j 0 (by omega)
private lemma uABT (a b c δ R M κ:K[X])(x y:K)(l:hasseDeriv 2 M=κ*M.derivative)(j:δ.derivative=0)(k:M.eval x=0)(f:(X-C x)∣a)(e:(X-C x)^2∣b)(h:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^3∣op a κ (M*(b*R^2+c*δ^2)) /\
  (R.eval x=δ.eval x*y->(X-C x)^7∣op a κ (M*(b*R^2+c*δ^2))):=by
 let ℓ:=X-C x;have i:ℓ≠0:=X_sub_C_ne_zero _;have g:ℓ∣b:=(dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans e
 have m:ℓ∣c:=by
  have d:=dvd_sub ((dvd_pow_self ℓ (by decide:(4:ℕ)≠0)).trans h)
   (dvd_add (dvd_mul_of_dvd_left f ((C y)^4)) (dvd_mul_of_dvd_left g ((C y)^2)))
  rwa[add_sub_cancel_left] at d
 obtain ⟨A,ha⟩: ∃ A,a=ℓ*A:=f;obtain ⟨B,hb⟩: ∃ B,b=ℓ*B:=g;obtain ⟨G,hc⟩: ∃ G,c=ℓ*G:=m
 have n:ℓ∣B:=by
  rw[hb,pow_two] at e;exact (mul_dvd_mul_iff_left i).mp e
 have o:ℓ^3∣A*(C y)^4+B*(C y)^2+G:=by
  apply (mul_dvd_mul_iff_left i).mp;rw[mul_add,mul_add,<- mul_assoc,<- mul_assoc ℓ B,<- ha,<- hb,<- hc,<- pow_succ'];exact h
 rw[ha,hb,hc,show M*(ℓ*B*R^2+ℓ*G*δ^2)=ℓ*(M*(B*R^2+G*δ^2)) by ring,
  ujV.u0w]
 refine ⟨dvd_mul_right _ _,fun on=> ?_⟩
 rw[show (7:ℕ)=3+4 by decide,pow_add]
 exact mul_dvd_mul dvd_rfl (u42 A B G δ R M κ l j x y k on
  (dvd_iff_isRoot.mp n) o)
private lemma uAnV {J:Type*} [Fintype J] [DecidableEq J](G:Finset J)(k:J->ℕ):
  (∑ i,((if i∈G then 4 else 0)+(if 3<= k i then 3 else 0))) =
   4*G.card+3*(Finset.univ.filter fun i=> 3<=k i).card:=by
 have a:Finset.univ.filter (fun i=> i∈G)=G:=by ext;simp
 rw[Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,a,
  Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul]
 ring
noncomputable def OpSite (S:ubh D)(κ:K[X]):K[X]:=
 op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))
lemma uAvw (S:ubh D)(κ:K[X])(f:hasseDeriv 2 Ndom=κ*Ndom.derivative)(i:I)(l:3<= D.k i):
  (X-C (BinaryIRSProfile.domain i))^((if i∈ueL S then 4 else 0)+3)∣OpSite S κ:=by
 let a:=D.gj 2;let b:=D.gj 1;let c:=D.gj 0;let δ:=S.p.comp (X^2);let G:=ueL S;have j:=recv47 D i;have h:=ujA.ul2 (D:=D) i
 have g:(X-C (BinaryIRSProfile.domain i))∣a:=by
  simpa only[pow_one] using (pow_dvd_pow _ (by omega:1<=2*D.k i-5)).trans (D.utB i)
 have e:=uABT a b c δ S.R Ndom κ (BinaryIRSProfile.domain i) (D.y i) f
  (uif _) (ujw i) g
  ((pow_dvd_pow _ (by omega:2<=2*D.k i-3)).trans h)
  ((pow_dvd_pow _ (by omega:4<=2*D.k i-1)).trans j)
 by_cases d:i∈G
 .simp only[if_pos (show i∈ueL S from d)]
  exact e.2 (uvu S (Finset.mem_filter.mp d).1)
 .simp only[if_neg (show i∉ueL S from d)]
  exact e.1
lemma uAwP (S:ubh D)(κ:K[X])(j:hasseDeriv 2 Ndom=κ*Ndom.derivative)(o:OpSite S κ≠0): ∃ E:K[X],E≠0 /\
   OpSite S κ=loc (ueL S)^4*E/\3*D.n3<=E.natDegree:=by
 let a:=D.gj 2;let b:=D.gj 1;let c:=D.gj 0;let δ:=S.p.comp (X^2);let G:=ueL S;let H:=Ndom*(b*S.R^2+c*δ^2);let P:=op a κ H;let w (i:I):=(if i∈G then 4 else 0)+(if 3<= D.k i then 3 else 0)
 have m (i:I) (_:i∈(Finset.univ:Finset I)):
   (X-C (BinaryIRSProfile.domain i))^(w i)∣P:=by
  have q:=recv47 D i;have n:=ujA.ul2 (D:=D) i
  by_cases f:3<= D.k i
  .have s:(X-C (BinaryIRSProfile.domain i))∣a:=by
    simpa only[pow_one] using (pow_dvd_pow _ (by omega:1<=2*D.k i-5)).trans (D.utB i)
   have l:=uABT a b c δ S.R Ndom κ (BinaryIRSProfile.domain i) (D.y i) j
    (uif _) (ujw i) s
    ((pow_dvd_pow _ (by omega:2<=2*D.k i-3)).trans n)
    ((pow_dvd_pow _ (by omega:4<=2*D.k i-1)).trans q)
   by_cases e:i∈G
   .simp only[w,if_pos e,if_pos f]
    exact l.2 (uvu S (Finset.mem_filter.mp e).1)
   .simp only[w,if_neg e,if_pos f]
    exact l.1
  by_cases e:i∈G
  .obtain ⟨on,high⟩:=Finset.mem_filter.mp e
   have t:(X-C (BinaryIRSProfile.domain i))∣b:=by
    simpa only[pow_one] using (pow_dvd_pow _ (by omega:1<=2*D.k i-3)).trans n
   simp only[w,if_pos e,if_neg f]
   exact u42 a b c δ S.R Ndom κ j (uif _)
    (BinaryIRSProfile.domain i) (D.y i) (ujw i) (uvu S on)
    (dvd_iff_isRoot.mp t) ((pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans q)
  .simp[w,e,f]
 have g:=utE Finset.univ BinaryIRSProfile.domain
  BinaryIRSProfile.domain.injective P o w m
 have v: ∑ i,w i=4*G.card+3*D.n3:=by
  unfold ubN.n3;exact uAnV G D.k
 rw[v] at g
 have r:(loc G)^4∣P:=by
  apply umV;intro i hi;have d:=m i (Finset.mem_univ _);have h:4<=w i:=by simp[w,hi]
  exact (pow_dvd_pow _ h).trans d
 obtain ⟨E,he⟩:=r
 have en:E≠0:=by
  intro x;apply o;change P=0;rw[he,x,mul_zero]
 refine ⟨E,en,he,?_⟩;rw[he,natDegree_mul (pow_ne_zero _ (udS _)) en,natDegree_pow,loc_deg] at g;exact Nat.le_of_add_le_add_left g
end
section
private lemma uBXZ {D:ubN}(S:ubh D):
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
noncomputable def cost (D:ubN):ℕ:=D.W_F+1-5*wY
noncomputable def delta (S:ubh D):=S.p.comp (X^2)
noncomputable def over47 (S:ubh D):ℕ:=
 S.R.natDegree-(delta S).natDegree-wY
lemma uiH (S:ubh D):delta S≠0:=
 fun h=> S.hp ((uhb _).mp h)
lemma degABC (D:ubN):
  (D.gj 2).natDegree<=cost D/\(D.gj 1).natDegree<=cost D+2*wY /\
  (D.gj 0).natDegree<=cost D+4*wY:=by have a:=D.uh3 2;have b:=D.uh3 1;have c:=D.uh3 0;norm_num at a b c;unfold cost;omega
lemma syz_degree (S:ubh D):
  (delta S).natDegree+over47 S+S.Q2.natDegree+1<=4*wY+2*cost D:=by
 have a:=D.hWF_lo;have b:=S.uAnA;have c:=uAoi S;unfold cost over47 delta;rw[ujX]
 lia
lemma uBSX (S:ubh D):
  4*(D.n2+2*D.n3)<=S.Q2.natDegree+2*(ueL S).card:=by rw[uBXZ];have a:=S.uARA;omega
lemma uBEo (S:ubh D)(κ E:K[X])(f:κ.natDegree<=0)(c:E≠0)(d:OpSite S κ=loc (ueL S)^4*E)(o:3*D.n3<=E.natDegree)(sh:1000*cost D+1278*(D.n0+D.n1)<=317877000+1210*D.n3):
  Caps (cost D) (loc (low D)).natDegree D.n3 (delta S).natDegree
   (loc (off S)).natDegree (over47 S) E.natDegree /\
  (E.natDegree:ℤ)<=2*((D.gj 2).natDegree:ℤ)+cost D-2097156+
   2*((delta S).natDegree+2*(((loc (low D)).natDegree:ℤ)+(loc (off S)).natDegree)+over47 S):=by
 have h:=D.n_sum_eq_N;have g:=loc_sum S;rw[low_card] at g;have p:=uBSX S;have i:=syz_degree S;have l:=degABC D;let e:=(delta S).natDegree+over47 S;have n:S.R.natDegree<=wY+e:=by unfold e over47;omega
 have m:(delta S).natDegree<= e:=Nat.le_add_right _ _
 have j:(D.gj 1*S.R^2).natDegree<=4*wY+cost D+2*e:=by
  refine natDegree_mul_le.trans ?_;rw[natDegree_pow];omega
 have k:(D.gj 0*(delta S)^2).natDegree<=4*wY+cost D+2*e:=by
  refine natDegree_mul_le.trans ?_;rw[natDegree_pow];omega
 let J:=Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)
 have a:J.natDegree<=2097152+(4*wY+cost D+2*e):=by
  apply natDegree_mul_le.trans;rw[udu];exact Nat.add_le_add_left ((natDegree_add_le _ _).trans (max_le j k)) _
 have b:=op_degree (D.gj 2) κ J (D.gj 2).natDegree J.natDegree le_rfl f le_rfl;change (OpSite S κ).natDegree<=_ at b;rw[d,natDegree_mul (pow_ne_zero _ (udS _)) c,natDegree_pow,loc_deg] at b;rw[loc_deg,loc_deg,low_card];norm_num[ubl.N] at h;norm_num[wY] at i a;unfold e at a;exact ⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩,by omega⟩
end
section
lemma syz_num (S:ubh D)(p q r:K[X])(j:S.P0=0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(l:q^2=(D.gj 2*D.gj 1).derivative)(m:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ P:K[X],P≠0/\P^2=p^2+q*r/\P^4=(delta S)^2*(S.Q2.comp (X^2)) /\
   r*(delta S)^2=q*S.R^2/\q*S.R=delta S*(P+p):=by
 obtain ⟨ab,ac,bc⟩:=uuj S
 have k:=p2.trans ac
 have e:=l.trans ab
 have f:=m.trans bc
 have z:r*(delta S)^2=q*S.R^2:=by
  have d:=uAVc S
  rw[j,zero_comp] at d
  have v:=congrArg (fun x=> delta S*x) d
  change delta S*0=delta S*((delta S)^4*S.M10.comp (X^2)+S.R^4*S.M21.comp (X^2)) at v
  have o:(r*(delta S)^2+q*S.R^2)^2=0:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow,f,e]
   unfold delta at *
   linear_combination -v
  exact (eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp o)).trans (CharTwo.neg_eq _)
 have b:=uiH S
 have g:delta S∣q*S.R:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  use q*r
  calc
   _=q*(q*S.R^2):=by ring
   _=_:=by rw[<- z];ring
 obtain ⟨U,hu⟩:=g
 have uu:U^2=q*r:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 b)
  rw[<- mul_pow,<- hu]
  calc
   _=q*(q*S.R^2):=by ring
   _=_:=by rw[<- z];ring
 let P:=U+p
 have c:P^2=p^2+q*r:=by rw[show P=U+p from rfl,add_pow_char _ _ 2,uu,add_comm]
 have a:P^4=(delta S)^2*S.Q2.comp (X^2):=by
  rw[show (4:ℕ)=2*2 from rfl,pow_mul,c,add_pow_char _ _ 2,mul_pow,k,e,f,uA9Y]
  unfold delta;ring
 have n:P≠0:=by
  intro i
  have v:(delta S)^2*S.Q2.comp (X^2)≠0:=
   mul_ne_zero (pow_ne_zero 2 b) (fun h=> S.ut9 ((uhb _).mp h))
  exact v (by rw[<- a,i,zero_pow (by decide)])
 refine ⟨P,n,c,a,z,?_⟩
 rw[hu,show P+p=U from by unfold P;rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]]
noncomputable def polyF (a b c δ R:K[X]):K[X]:=a*R^4+b*δ^2*R^2+c*δ^4
lemma polyF_id (a b c δ R p q r P:K[X])(p2:p^2=(a*c).derivative)(f:q^2=(a*b).derivative)(g:r^2=(b*c).derivative)(z:r*δ^2=q*R^2)(e:P^2=p^2+q*r):
  q^2*polyF a b c δ R=b*δ^4*P^2:=by
 have d:a*r^2+c*q^2=b*p^2:=by
  rw[p2,f,g,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (b.derivative*a*c)*CharTwo.two_eq_zero (R:=K[X])
 unfold polyF
 rw[e]
 calc
  _=a*(q*R^2)^2+b*δ^2*q*(q*R^2)+c*q^2*δ^4:=by ring
  _=(a*r^2+c*q^2)*δ^4+b*δ^4*q*r:=by rw[<-z];ring
  _=_:=by rw[d];ring
end
section
lemma loc_nonlow (S:ubh D):
  (loc (off S)*loc (ueL S))^4*(loc (off S))^4∣S.Q2.comp (X^2):=by
 let G:=ueL S
 let O:=off S
 let w (i:I):=(if i∈O then 8 else 0)+(if i∈G then 4 else 0)
 have he:(∏ i:I,(X-C (BinaryIRSProfile.domain i))^w i) =
   (loc O*loc G)^4*(loc O)^4:=by
  have ofil:Finset.univ.filter (fun i=> i∈O)=O:=by ext;simp
  have e:Finset.univ.filter (fun i=> i∈G)=G:=by ext;simp
  simp only[w,pow_add,Finset.prod_mul_distrib]
  have f (x:K[X]) (h:Prop) [Decidable h] (k:ℕ):
    x^(if h then k else 0)=(if h then x^k else 1):=by split<;>simp
  simp only[f]
  rw[<- Finset.prod_filter,<- Finset.prod_filter,ofil,e,Finset.prod_pow,Finset.prod_pow]
  unfold loc;ring
 rw[<-he]
 apply Finset.prod_dvd_of_coprime
 .intro i _ j _ hij
  apply IsCoprime.pow
  let x:=BinaryIRSProfile.domain i
  let y:=BinaryIRSProfile.domain j
  have b:y-x≠0:=sub_ne_zero.mpr (fun h=> hij (BinaryIRSProfile.domain.injective h.symm))
  refine ⟨C (y-x)⁻¹,-C (y-x)⁻¹,?_⟩
  change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
  calc
   _=C (y-x)⁻¹*C (y-x):=by rw[map_sub];ring
   _=1:=by rw[<- map_mul,inv_mul_cancel₀ b,map_one]
 intro i _
 by_cases a:i∈O
 .obtain ⟨hi,b⟩:=(Finset.mem_filter.mp a).2
  have ng:i∉G:=fun h=> b (Finset.mem_filter.mp h).1
  have no: ¬S.isU0 i:=fun h=> b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have d:=(u03 _ _ _).mpr (S.uAWN i no)
  apply (pow_dvd_pow _ _).trans d
  simp[w,a,ng]
  split_ifs<;>omega
 by_cases c:i∈G
 .have hi:=(Finset.mem_filter.mp c).2
  have d:=(u03 _ _ _).mpr (S.uAkR i)
  apply (pow_dvd_pow _ _).trans d
  simp[w,a,c]
  split_ifs<;>omega
 simp[w,a,c]
lemma split_num (S:ubh D)(P:K[X])(e:P≠0)(a:P^4=(delta S)^2*(S.Q2.comp (X^2))):
  ∃ B:K[X],B≠0/\P=loc (off S)*loc (ueL S)*B /\
   delta S*(loc (off S))^2∣B^2 /\
   2*B.natDegree+5+over47 S<=2*cost D+2*(loc (low D)).natDegree:=by
 let G:=loc (ueL S)
 let O:=loc (off S)
 have c:O*G≠0:=mul_ne_zero (udS _) (udS _)
 obtain ⟨Zq,hz⟩:=loc_nonlow S
 rw[hz] at a
 have f:O*G∣P:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  rw[a];exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
 obtain ⟨B,hb⟩:=f
 have d:B≠0:=right_ne_zero_of_mul (hb ▸ e:O*G*B≠0)
 refine ⟨B,d,hb,?_,?_⟩
 .apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  use Zq
  apply mul_left_cancel₀ (pow_ne_zero 4 c)
  change (O*G)^4*(B^2)^2=(O*G)^4*((delta S*O^2)^2*Zq)
  calc
   _=P^4:=by rw[hb];ring
   _=_:=by rw[a];unfold O G;ring
 .rw[<-hz] at a
  have n:(delta S)^2*(S.Q2.comp (X^2))≠0:=a ▸ pow_ne_zero 4 e
  have b:=congrArg natDegree a
  rw[natDegree_pow,natDegree_mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n),
   natDegree_pow,ujX,hb,natDegree_mul c d] at b
  unfold O G at b
  rw[natDegree_mul (udS _) (udS _),loc_deg,loc_deg] at b
  have g:=syz_degree S
  norm_num[wY] at g
  have h:=loc_sum S
  rw[loc_deg];omega
end
section
lemma uCTU (S:ubh D):
  (loc (ueL S))^4*(loc (off S))^2∣S.P0.comp (X^2):=by
 let G:=ueL S
 let O:=off S
 let w (i:I):=(if i∈O then 2 else 0)+(if i∈G then 4 else 0)
 have he:(∏ i:I,(X-C (BinaryIRSProfile.domain i))^w i) =
   (loc G)^4*(loc O)^2:=by
  have ofil:Finset.univ.filter (fun i=> i∈O)=O:=by ext;simp
  have e:Finset.univ.filter (fun i=> i∈G)=G:=by ext;simp
  simp only[w,pow_add,Finset.prod_mul_distrib]
  have f (x:K[X]) (h:Prop) [Decidable h] (k:ℕ):
    x^(if h then k else 0)=(if h then x^k else 1):=by split<;>simp
  simp only[f]
  rw[<- Finset.prod_filter,<- Finset.prod_filter,ofil,e,Finset.prod_pow,Finset.prod_pow]
  unfold loc;ring
 rw[<-he]
 apply Finset.prod_dvd_of_coprime
 .intro i _ j _ hij
  apply IsCoprime.pow
  let x:=BinaryIRSProfile.domain i
  let y:=BinaryIRSProfile.domain j
  have c:y-x≠0:=sub_ne_zero.mpr (fun h=> hij (BinaryIRSProfile.domain.injective h.symm))
  refine ⟨C (y-x)⁻¹,-C (y-x)⁻¹,?_⟩
  change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
  calc
   _=C (y-x)⁻¹*C (y-x):=by rw[map_sub];ring
   _=1:=by rw[<- map_mul,inv_mul_cancel₀ c,map_one]
 intro i _
 by_cases b:i∈O
 .obtain ⟨hi,c⟩:=(Finset.mem_filter.mp b).2
  have ng:i∉G:=fun h=> c (Finset.mem_filter.mp h).1
  have no: ¬S.isU0 i:=fun h=> c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have d:=(u03 _ _ _).mpr (S.uC8e i no)
  apply (pow_dvd_pow _ _).trans d
  simp[w,b,ng]
  split_ifs<;>omega
 by_cases a:i∈G
 .have hi:=(Finset.mem_filter.mp a).2
  have d:=(u03 _ _ _).mpr (S.uC8d i (Finset.mem_filter.mp (Finset.mem_filter.mp a).1).2)
  apply (pow_dvd_pow _ _).trans d
  simp[w,b,a]
  split_ifs<;>omega
 simp[w,b,a]
lemma uBOI (S:ubh D)(p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(i:q^2=(D.gj 2*D.gj 1).derivative)(j:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ C0:K[X],C0≠0/\p^2+q*r=delta S*loc (ueL S)^2*loc (off S)^4*C0 /\
   C0.natDegree+(delta S).natDegree+2*(loc (off S)).natDegree+over47 S+5 <=
     2*cost D+2*(loc (low D)).natDegree:=by
 obtain ⟨ab,ac,bc⟩:=uuj S
 have b:(p^2+q*r)^2=(delta S)^2*S.Q2.comp (X^2):=by
  rw[add_pow_char _ _ 2,mul_pow,p2,i,j,ab,ac,bc];unfold delta ubh.Q2;rw[add_comp,mul_comp,pow_comp];ring
 have a:=uiH S;have c:S.Q2.comp (X^2)≠0:=mt (uhb _).mp S.ut9
 have f:p^2+q*r≠0:=by
  intro h;rw[h,zero_pow (by decide:2≠0)] at b
  exact mul_ne_zero (pow_ne_zero _ a) c b.symm
 obtain ⟨B,hb⟩:=loc_nonlow S
 have e:delta S*loc (ueL S)^2*loc (off S)^4∣p^2+q*r:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  use B
  rw[b,hb];ring
 obtain ⟨C0,hc⟩:=e;have d:=right_ne_zero_of_mul (hc ▸ f:delta S*loc (ueL S)^2*loc (off S)^4*C0≠0);refine ⟨C0,d,hc,?_⟩;have h:=congrArg natDegree b;have g:=udS (ueL S);have o:=udS (off S)
 rw[hc,natDegree_pow,natDegree_mul (mul_ne_zero (mul_ne_zero a (pow_ne_zero _ g)) (pow_ne_zero _ o)) d,
  natDegree_mul (mul_ne_zero a (pow_ne_zero _ g)) (pow_ne_zero _ o),
  natDegree_mul a (pow_ne_zero _ g),natDegree_pow,natDegree_pow,
  natDegree_mul (pow_ne_zero _ a) c,natDegree_pow,ujX,loc_deg,loc_deg] at h
 have l:=loc_sum S;have k:=syz_degree S;norm_num[wY] at k;rw[loc_deg,loc_deg];omega
lemma uD0X (S:ubh D)(q:K[X])(d:q^2=(D.gj 2*D.gj 1).derivative):
  (q^2*S.R).natDegree<=(delta S).natDegree+3*wY+2*cost D:=by
 have h1:=uk2 S 1;have h2:=uk2 S 2;rw[derivative_mul] at h1 h2
 have c:q^2*S.R=delta S*(D.gj 2*(D.Pj 1).comp (X^2)+D.gj 1*(D.Pj 2).comp (X^2)):=by
  rw[d,derivative_mul];unfold delta
  linear_combination D.gj 2*h1+D.gj 1*h2-CharTwo.two_eq_zero (R:=K[X])*D.gj 2*D.gj 1*S.R.derivative
 rw[c];have e:=degABC D;have f:=D.hWF_lo;have a:=D.ulA 1;have b:=D.ulA 2;norm_num at a b;apply natDegree_mul_le.trans;rw[add_assoc];refine Nat.add_le_add le_rfl ?_;apply (natDegree_add_le _ _).trans;apply max_le<;>apply natDegree_mul_le.trans<;>rw[ujX]<;>unfold cost at *<;>omega
lemma uDdV (S:ubh D)(q r Δ:K[X])(p0:S.P0≠0)(a:Δ^2=delta S)(i:q^2=(D.gj 2*D.gj 1).derivative)(j:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ Z0:K[X],Z0≠0/\r*(delta S)^2+q*S.R^2=Δ*loc (ueL S)^2*loc (off S)*Z0 /\
   2*Z0.natDegree+2097158<=2*cost D+3*((delta S).natDegree+over47 S) +
    4*(loc (low D)).natDegree+2*(loc (off S)).natDegree:=by
 obtain ⟨ab,ac,bc⟩:=uuj S
 have b:(r*(delta S)^2+q*S.R^2)^2=delta S*S.P0.comp (X^2):=by
  rw[add_pow_char _ _ 2,mul_pow,mul_pow,i,j,ab,bc,uAVc];unfold delta;ring
 have f:=uiH S
 have Δn:Δ≠0:=by
  intro h;apply f
  rw[<-a,h,zero_pow (by decide:2≠0)]
 have w:S.P0.comp (X^2)≠0:=mt (uhb _).mp p0
 have s:r*(delta S)^2+q*S.R^2≠0:=by
  intro h;rw[h,zero_pow (by decide:2≠0)] at b
  exact mul_ne_zero f w b.symm
 obtain ⟨B,hb⟩:=uCTU S
 have l:Δ*loc (ueL S)^2*loc (off S)∣r*(delta S)^2+q*S.R^2:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  use B
  rw[b,hb,<-a];ring
 obtain ⟨Z0,hz⟩:=l;have k:=right_ne_zero_of_mul (hz ▸ s:Δ*loc (ueL S)^2*loc (off S)*Z0≠0);refine ⟨Z0,k,hz,?_⟩
 have m:2*(r*(delta S)^2).natDegree<=6*wY+2*cost D+4*(delta S).natDegree:=by
  have d:=natDegree_mul_le (p:=r) (q:=(delta S)^2);rw[natDegree_pow] at d
  have e:(r^2).natDegree<=(D.gj 1).natDegree+(D.gj 0).natDegree:=by
   rw[j];exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
  rw[natDegree_pow] at e;have x:=degABC D;omega
 have n:2*(q*S.R^2).natDegree<=6*wY+2*cost D+4*(delta S).natDegree+3*over47 S:=by
  have v:(q*S.R^2)^2=(q^2*S.R)*S.R^3:=by ring
  have d:=natDegree_mul_le (p:=q^2*S.R) (q:=S.R^3);rw[<-v,natDegree_pow,natDegree_pow] at d;have c:=uD0X S q i;unfold over47;omega
 have h:=natDegree_add_le (r*(delta S)^2) (q*S.R^2);have g:=udS (ueL S);have o:=udS (off S)
 rw[hz,natDegree_mul (mul_ne_zero (mul_ne_zero Δn (pow_ne_zero _ g)) o) k,
  natDegree_mul (mul_ne_zero Δn (pow_ne_zero _ g)) o,
  natDegree_mul Δn (pow_ne_zero _ g),natDegree_pow,loc_deg,loc_deg] at h
 have t:=congrArg natDegree a;rw[natDegree_pow] at t;have y:=loc_sum S;norm_num[wY] at m n;rw[loc_deg,loc_deg];omega
end
section
private lemma uBSK (a κ J:K[X]):
  L κ (a^3*J)=a*op a κ J:=by unfold L op;rw[show a^3=a^2*a by ring];simp only[unR,ulk,derivative_mul,uc9,zero_mul,zero_add];ring
lemma L_sq47 (κ M f g:K[X])(a:hasseDeriv 2 M=κ*M.derivative):
  L κ (f^2+M*g^2)=f.derivative^2+M*g.derivative^2:=by
 unfold L
 simp only[map_add,unR,ulk,derivative_mul,uc9,a,
  zero_mul,mul_zero,zero_add,add_zero]
 linear_combination κ*M.derivative*g^2*CharTwo.two_eq_zero (R:=K[X])
lemma uAn9 (κ M a b c δ R Q:K[X])(μ:K)(e:hasseDeriv 2 M=κ*M.derivative)(d:δ.derivative=0):
  L κ (C μ*a^3*M*polyF a b c δ R*Q^4) =
   C μ*Q^4*δ^2*a*op a κ (M*(b*R^2+c*δ^2)):=by
 rw[show C μ*a^3*M*polyF a b c δ R*Q^4=a^3*((C μ*Q^4)*(M*polyF a b c δ R)) by ring,
  uBSK,ukk _ _ _ _ (by simp[derivative_mul,ufG]) (by
   simp[unR,hasseDeriv_C,uku]),
  show M*polyF a b c δ R=δ^2*(M*(b*R^2+c*δ^2))+R^4*(a*M) by unfold polyF;ring,
  op_add,ukk _ _ _ _ (uc9 _) (by rw[ulk,d];simp),
  ukk _ _ _ _ (ufG _) (uku _),op_aM _ _ _ e]
 ring
lemma uA81 (M a b q m c:K[X])(μ:K)(e:M.derivative=C μ)(f:b*c^2=M*m)(h:q^2=(a*b).derivative):
  ∃ g:K[X],g^2=(a*m).derivative/\(q*c)^2=C μ*a*m+M*g^2:=by obtain ⟨g,hg⟩:=(uiP _).mp (ukK (a*m));refine ⟨g,hg.symm,?_⟩;have d:=congrArg derivative (show a*b*c^2=M*(a*m) by rw[mul_assoc,f];ring);rw[derivative_mul,uc9,mul_zero,add_zero,<-h,derivative_mul,e,hg] at d;rw[mul_pow,d,mul_assoc (C μ)]
lemma uCbl (a M m Q g G O lo δ B b c R:K[X])(μ:K)(h:M=lo*O*G)(e:Q^2=C μ*a*m+M*g^2)(d:Q^2*polyF a b c δ R=M*m*δ^4*(O*G*B)^2):
  C μ*a^3*M*polyF a b c δ R*Q^4 =
  ((δ*O*G*Q)^2*(a*lo*B))^2+M*((δ*O*G)^2*(a*lo*B*g*Q))^2:=by
 have f:C μ*a*m=Q^2+M*g^2:=by rw[e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 calc
  _=C μ*a^3*M*Q^2*(Q^2*polyF a b c δ R):=by ring
  _=(C μ*a*m)*a^2*M^2*δ^4*(O*G*B)^2*Q^2:=by rw[d];ring
  _=_:=by rw[f,h];ring
noncomputable def flatH (δ O a lo B:K[X]):K[X]:=δ*O^2*(a*lo*B).derivative
noncomputable def flatJ (δ O a lo B g Q:K[X]):K[X]:=δ*O^2*(a*lo*B*g*Q).derivative
lemma uCNM (κ M a b c δ R Q E G O lo B g m:K[X])(μ:K)(d:hasseDeriv 2 M=κ*M.derivative)(e:δ.derivative=0)(f:δ≠0)(j:G≠0)(n:M=lo*O*G)(l:Q^2=C μ*a*m+M*g^2)(h:Q^2*polyF a b c δ R=M*m*δ^4*(O*G*B)^2)(k:op a κ (M*(b*R^2+c*δ^2))=G^4*E):
  C μ*a*E*Q^4=Q^4*(flatH δ O a lo B)^2+M*(flatJ δ O a lo B g Q)^2:=by
 have v:=congrArg (L κ) (uCbl a M m Q g G O lo δ B b c R μ n l h)
 rw[uAn9 _ _ _ _ _ _ _ _ _ d e,k,L_sq47 _ _ _ _ d,
  derivative_mul,uc9,zero_mul,zero_add] at v
 have i (x y:K[X]):(x^2*y).derivative=x^2*y.derivative:=by
  rw[derivative_mul,uc9,zero_mul,zero_add]
 rw[i] at v;apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 f) (pow_ne_zero 4 j));unfold flatH flatJ;linear_combination v
lemma flatH_flat (δ O a lo B:K[X])(b:δ.derivative=0):
  (flatH δ O a lo B).derivative=0:=by unfold flatH;rw[derivative_mul,ukK,derivative_mul,b,uc9];simp
lemma get_flatJ (M a Q H b E:K[X])(μ:K)(j:μ≠0)(i:M.derivative=C μ)(f:Q≠0)(c:C μ*a*E*Q^4=Q^4*H^2+M*b^2)(yd:b.derivative=0):
  ∃ J:K[X],b=Q^2*J/\J^2=(a*E).derivative /\
   J.derivative=0/\C μ*a*E=H^2+M*J^2:=by
 have h:C μ≠0:=C_ne_zero.mpr j
 have e:(Q^2)^2*(a*E).derivative=b^2:=by
  rw[mul_assoc (C μ) a E] at c;have d:=congrArg derivative c
  simp only[map_add,derivative_mul,derivative_C,uc9,ufG,
   i,zero_mul,mul_zero,add_zero,zero_add] at d
  apply mul_left_cancel₀ h;rw[derivative_mul];linear_combination d
 have g:=(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  (show (Q^2)^2∣b^2 from ⟨_,e.symm⟩)
 obtain ⟨J,hj⟩:=g;rw[hj,mul_pow] at e;rw[hj,derivative_mul,uc9,zero_mul,zero_add] at yd
 refine ⟨J,hj,(mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 f)) e).symm,
  (mul_eq_zero.mp yd).resolve_left (pow_ne_zero 2 f),?_⟩
 apply mul_right_cancel₀ (pow_ne_zero 4 f);rw[c,hj];ring
end
section
attribute [local irreducible] Ndom
lemma polyFt (a b c δ R p q r:K[X])(p2:p^2=(a*c).derivative)(e:q^2=(a*b).derivative)(f:r^2=(b*c).derivative):
  q^2*polyF a b c δ R=a*(r*δ^2+q*R^2)^2+b*δ^2*(p*δ+q*R)^2:=by
 have d:a*r^2+c*q^2=b*p^2:=by
  rw[p2,e,f,derivative_mul,derivative_mul,derivative_mul];linear_combination (b.derivative*a*c)*CharTwo.two_eq_zero (R:=K[X])
 unfold polyF;rw[add_pow_char _ _ 2,add_pow_char _ _ 2];linear_combination δ^4*d-a*r^2*δ^4*CharTwo.two_eq_zero (R:=K[X])
lemma delta_qq (S:ubh D)(q Δ:K[X])(a:Δ^2=delta S)(b:q^2=(D.gj 2*D.gj 1).derivative):Δ∣q:=by apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp;rw[a,b,(uuj S).1];exact dvd_mul_right _ _
lemma loc_sq (A:Finset I)(P:K[X])(h:loc A∣P^2):loc A∣P:=by rw[<-pow_one (loc A)];apply umV;intro i hi;rw[pow_one];have v:=dvd_iff_isRoot.mp ((loc_factor i A hi).trans h);rw[IsRoot,eval_pow] at v;exact dvd_iff_isRoot.mpr (sq_eq_zero_iff.mp v)
lemma uBOH (Δ δ G p q q1 r R C0 Z0:K[X])(A:Finset I)(e:Δ≠0)(g:G≠0)(d:Δ^2=δ)(f:q=Δ*q1)(h:p^2+q*r=δ*G^2*loc A^4*C0)(c:r*δ^2+q*R^2=Δ*G^2*loc A*Z0):
  ∃ B:K[X],p*δ+q*R=Δ*G*loc A*B/\loc A*B^2=q1*Z0+δ^2*loc A^3*C0:=by
 have t:(p*δ+q*R)^2=(Δ*G)^2*(loc A*(q1*Z0+δ^2*loc A^3*C0)):=by
  calc
   _=q*(r*δ^2+q*R^2)+δ^2*(p^2+q*r):=by
    rw[add_pow_char _ _ 2]
    linear_combination -q*r*δ^2*CharTwo.two_eq_zero (R:=K[X])
   _=_:=by rw[c,h,f,<-d];ring
 have b:Δ*G∣p*δ+q*R:=
  (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp ⟨_,t⟩
 obtain ⟨V,hv⟩:=b
 rw[hv,mul_pow] at t
 have a:=mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero e g)) t
 obtain ⟨B,hb⟩:=loc_sq A V ⟨_,a⟩
 refine ⟨B,by rw[hv,hb];ring,?_⟩
 apply mul_left_cancel₀ (udS A)
 rw[<-a,hb];ring
lemma uDdW (Δ δ G p q q1 r R C0 Z0:K[X])(A:Finset I)(d:Δ≠0)(e:G≠0)(a:Δ^2=δ)(b:q=Δ*q1)(h:p^2+q*r=δ*G^2*loc A^4*C0)(c:r*δ^2+q*R^2=Δ*G^2*loc A*Z0)(O L:K[X])(f:O=loc A):
  (q*L*Δ*L*O*Z0).derivative=δ^3*L^2*O^4*C0.derivative:=by
 obtain ⟨B,_,eq⟩:=uBOH Δ δ G p q q1 r R C0 Z0 A d e a b h c
 have g:q*L*Δ*L*O*Z0=(Δ*L*O*B)^2+(Δ^3*L*O^2)^2*C0:=by
  rw[b,f];rw[<-a] at eq;linear_combination -Δ^2*L^2*loc A*eq-Δ^6*L^2*loc A^4*C0*CharTwo.two_eq_zero (R:=K[X])
 rw[g,map_add,uc9,derivative_mul,uc9,<-a];ring
end
section
lemma uDy7 (M a b c δ R q Q q1 G O lo B g m Δ C0 Z0:K[X])(μ γ:K)(l:γ^2=μ)(i:Δ^2=δ)(s:M=lo*O*G)(n:b*lo^2=M*m)(e:Q=q*lo)(o:q=Δ*q1)(p:Q^2=C μ*a*m+M*g^2)(zz:O*B^2=q1*Z0+δ^2*O^3*C0)(j:q^2*polyF a b c δ R=a*(Δ*G^2*O*Z0)^2+b*δ^2*(Δ*G*O*B)^2):
  C μ*a^3*M*polyF a b c δ R*Q^4 =
  (G^2*δ*(Q*O)^2*(a*Δ*lo*B))^2 +
  M*(G^2*δ*(C γ*a^2*lo^2*(O^2*B^2+δ^2*O^4*C0)+(a*g*O^2*Δ*lo*B*Q)))^2:=by
 have r:C μ*a*m=Q^2+M*g^2:=by rw[p,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have z:O^2*B^2+δ^2*O^4*C0=O*q1*Z0:=by
  have d:q1*Z0=O*B^2+δ^2*O^3*C0:=by rw[zz,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  linear_combination -O*d
 have eq:Q^2*polyF a b c δ R =
   lo^2*a*(Δ*G^2*O*Z0)^2+M*m*δ^2*(Δ*G*O*B)^2:=by
  rw[e,mul_pow,<-n]
  linear_combination lo^2*j
 have h:(C γ)^2=C μ:=by rw[<-map_pow,l]
 have k:Q=Δ*q1*lo:=by rw[e,o]
 have f:C μ*a^4*lo^2*(Δ*G^2*O*Z0)^2*Q^2 =
    (G^2*δ)^2*(C γ*a^2*lo^2*(O*q1*Z0))^2:=by
  rw[k,<-i]
  linear_combination -((G^2*Δ^2)^2*(a^2*lo^2*(O*q1*Z0))^2)*h
 rw[z,mul_pow (G^2*δ),add_pow_char _ _ 2]
 calc
  _=C μ*a^3*M*Q^2*(Q^2*polyF a b c δ R):=by ring
  _=M*(C μ*a^4*lo^2*(Δ*G^2*O*Z0)^2*Q^2) +
   (C μ*a*m)*a^2*M^2*Q^2*δ^2*(Δ*G*O*B)^2:=by rw[eq];ring
  _=_:=by rw[f,r,s];ring
lemma uDy6 (κ M a b c δ R q Q q1 E G O lo B g m Δ C0 Z0:K[X])(μ γ:K)(t:μ≠0)(p:M.derivative=C μ)(i:hasseDeriv 2 M=κ*M.derivative)(r:γ^2=μ)(e:Δ^2=δ)(k:δ≠0)(n:G≠0)(qn:Q≠0)(sm:M=lo*O*G)(s:b*lo^2=M*m)(z:Q=q*lo)(y:q=Δ*q1)(qq:Q^2=C μ*a*m+M*g^2)(zz:O*B^2=q1*Z0+δ^2*O^3*C0)(l:q^2*polyF a b c δ R=a*(Δ*G^2*O*Z0)^2+b*δ^2*(Δ*G*O*B)^2)(w:op a κ (M*(b*R^2+c*δ^2))=G^4*E):
  ∃ J:K[X],C γ*a^2*δ^2*lo^2*O^4*C0.derivative+(a*g*O^2*Δ*lo*B*Q).derivative=Q^2*J /\
   J^2=(a*E).derivative/\J.derivative=0 /\
   C μ*a*E=(O^2*(a*Δ*lo*B).derivative)^2+M*J^2:=by
 let V:=C γ*a^2*lo^2*(O^2*B^2+δ^2*O^4*C0)+(a*g*O^2*Δ*lo*B*Q)
 have vd:V.derivative=C γ*a^2*δ^2*lo^2*O^4*C0.derivative+(a*g*O^2*Δ*lo*B*Q).derivative:=by
  unfold V;rw[map_add,derivative_mul,map_add];have h:(C γ*a^2*lo^2).derivative=0:=by simp[derivative_mul,uc9]
  have o:(O^2*B^2).derivative=0:=by simp[derivative_mul,uc9]
  rw[h,o,derivative_mul,
   show (δ^2*O^4).derivative=0 by simp[derivative_mul,uc9,ufG]]
  ring
 rw[<-vd];refine get_flatJ _ _ _ _ _ _ _ t p qn ?_ (ukK V)
 have v:=congrArg (L κ) (uDy7 M a b c δ R q Q q1 G O lo B g m Δ C0 Z0 μ γ
  r e sm s z y qq zz l)
 have d:δ.derivative=0:=by rw[<-e,uc9]
 have f (x:K[X]):(G^2*δ*x).derivative=G^2*δ*x.derivative:=by
  rw[derivative_mul,derivative_mul,uc9,d,zero_mul,mul_zero,add_zero,zero_mul,zero_add]
 have j (x:K[X]):(G^2*δ*(Q*O)^2*x).derivative=G^2*δ*(Q*O)^2*x.derivative:=by
  rw[derivative_mul,f,uc9,mul_zero,zero_mul,zero_add]
 rw[uAn9 _ _ _ _ _ _ _ _ _ i d,w,L_sq47 _ _ _ _ i,j,f] at v;apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 k) (pow_ne_zero 4 n));unfold V;linear_combination v
end
section
attribute [local irreducible] Ndom
section
structure Twin {D:ubN} (S:ubh D) where
 uAEY:upf D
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
 md:Ndom.derivative=C μ
 mh:hasseDeriv 2 Ndom=κ*Ndom.derivative
 kd:κ.natDegree<=0
 en:E≠0
 oe:OpSite S κ=loc (ueL S)^4*E
 q2:q^2=(D.gj 2*D.gj 1).derivative
 p2:p^2=(D.gj 2*D.gj 0).derivative
 r2:r^2=(D.gj 1*D.gj 0).derivative
 p0:S.P0≠0
 qn:q≠0
 m0:m≠0
 mm:D.gj 1*loc (low D)^2=Ndom*m
 gg:g^2=(D.gj 2*m).derivative
 qq:(q*loc (low D))^2=C μ*D.gj 2*m+Ndom*g^2
 dd:Δ^2=delta S
 dn:Δ≠0
 qd:q=Δ*q1
 cn:C0≠0
 ck:p^2+q*r=delta S*loc (ueL S)^2*loc (off S)^4*C0
 cd:C0.natDegree+(delta S).natDegree+2*(loc (off S)).natDegree+over47 S+5 <=
     2*cost D+2*(loc (low D)).natDegree
 zn:Z0≠0
 za:r*(delta S)^2+q*S.R^2=Δ*loc (ueL S)^2*loc (off S)*Z0
 zd:2*Z0.natDegree+2097158<=2*cost D+3*((delta S).natDegree+over47 S) +
    4*(loc (low D)).natDegree+2*(loc (off S)).natDegree
 by0:p*delta S+q*S.R=Δ*loc (ueL S)*loc (off S)*B
 bz:loc (off S)*B^2=q1*Z0+(delta S)^2*loc (off S)^3*C0
 jq:C γ*(D.gj 2)^2*(delta S)^2*loc (low D)^2*loc (off S)^4*C0.derivative+
   (D.gj 2*g*loc (off S)^2*Δ*loc (low D)*B*(q*loc (low D))).derivative=(q*loc (low D))^2*J
 js:J^2=(D.gj 2*E).derivative
 jd:J.derivative=0
 hj:C μ*D.gj 2*E=(loc (off S)^2*(D.gj 2*Δ*loc (low D)*B).derivative)^2+Ndom*J^2
 cap:Caps (cost D) (loc (low D)).natDegree D.n3 (delta S).natDegree
   (loc (off S)).natDegree (over47 S) E.natDegree
 slack:(E.natDegree:ℤ)<=2*((D.gj 2).natDegree:ℤ)+cost D-2097156+
   2*((delta S).natDegree+2*(((loc (low D)).natDegree:ℤ)+(loc (off S)).natDegree)+over47 S)
 width63:1000*(cost D:ℤ)+1266*((loc (low D)).natDegree:ℤ)<=318269000+1186*D.n3
 wr72:1000*(cost D:ℤ)+1275*((loc (low D)).natDegree:ℤ)<=317987000+1200*D.n3
namespace Twin
variable {S:ubh D} (f:Twin S)
noncomputable def H:=loc (off S)^2*(D.gj 2*f.Δ*loc (low D)*f.B).derivative
noncomputable def Q:=f.q*loc (low D)
noncomputable def K0:=(f.g*f.Q).derivative
noncomputable def P:=f.g*f.H+f.Q*f.J
noncomputable def «Y» :=f.Δ*loc (low D)*loc (off S)*f.Z0
noncomputable def L0:=(f.g*f.Y).derivative
end Twin
end
namespace Twin
variable {S:ubh D} (f:Twin S)
lemma nQ:f.Q≠0:=mul_ne_zero f.qn (udS _)
lemma Qsq:f.Q^2=C f.μ*D.gj 2*f.m+Ndom*f.g^2:=f.qq
lemma Hsq:C f.μ*D.gj 2*f.E=f.H^2+Ndom*f.J^2:=f.hj
lemma Hflat:f.H.derivative=0:=by rw[H,derivative_mul,uc9,ukK];ring
lemma PQ:f.Q*f.P=D.gj 2*loc (off S)^2*f.Δ*loc (low D)*f.B*f.K0+
   C f.γ*(D.gj 2)^2*(delta S)^2*loc (low D)^2*loc (off S)^4*f.C0.derivative:=by
 let W:=D.gj 2*f.Δ*loc (low D)*f.B;have v:=f.jq
 rw[show D.gj 2*f.g*loc (off S)^2*f.Δ*loc (low D)*f.B*(f.q*loc (low D))=
   loc (off S)^2*(W*(f.g*f.Q)) by unfold W Q;ring,
  derivative_mul,uc9,zero_mul,zero_add,derivative_mul] at v
 change _+loc (off S)^2*(W.derivative*(f.g*f.Q)+W*f.K0)=f.Q^2*f.J at v;have u:f.H=loc (off S)^2*W.derivative:=rfl;rw[P,u];unfold W at v ⊢
 linear_combination -v+loc (off S)^2*(D.gj 2*f.Δ*loc (low D)*f.B).derivative*
  (f.g*f.Q)*CharTwo.two_eq_zero (R:=K[X])
theorem YQ:(f.Q*f.Y).derivative=(delta S)^3*loc (low D)^2*loc (off S)^4*f.C0.derivative:=by
 rw[show f.Q*f.Y=f.q*loc (low D)*f.Δ*loc (low D)*loc (off S)*f.Z0 by unfold Q «Y»;ring]
 exact uDdW _ _ _ _ _ _ _ _ _ _ _ f.dn (udS _) f.dd f.qd f.ck f.za _ _ rfl
lemma YK:f.K0*f.Y+f.Q*f.L0=f.g*(f.Q*f.Y).derivative:=by rw[K0,L0,derivative_mul,derivative_mul,derivative_mul];linear_combination f.g.derivative*f.Q*f.Y*CharTwo.two_eq_zero (R:=K[X])
lemma Psq:f.P^2=C f.μ*(D.gj 2)^2*(f.m*f.E).derivative:=by
 rw[P,add_pow_char _ _ 2,mul_pow,mul_pow,f.Qsq]
 have z:f.g^2*f.E+f.m*f.J^2=D.gj 2*(f.m*f.E).derivative:=by
  rw[f.gg,f.js,derivative_mul,derivative_mul,derivative_mul];linear_combination (D.gj 2).derivative*f.m*f.E*CharTwo.two_eq_zero (R:=K[X])
 linear_combination -f.g^2*f.Hsq+C f.μ*D.gj 2*z
end Twin
end
section
structure Frame {D:ubN} (S:ubh D) where
 μ:K
 κ:K[X]
 E:K[X]
 P:K[X]
 B:K[X]
 p:K[X]
 q:K[X]
 r:K[X]
 mn:μ≠0
 md:Ndom.derivative=C μ
 mh:hasseDeriv 2 Ndom=κ*Ndom.derivative
 kd:κ.natDegree<=0
 en:E≠0
 oe:OpSite S κ=loc (ueL S)^4*E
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
 bh:2*B.natDegree+5+over47 S<=2*cost D+2*(loc (low D)).natDegree
 cap:Caps (cost D) (loc (low D)).natDegree D.n3 (delta S).natDegree
   (loc (off S)).natDegree (over47 S) E.natDegree
 slack:(E.natDegree:ℤ)<=2*((D.gj 2).natDegree:ℤ)+cost D-2097156+
   2*((delta S).natDegree+2*(((loc (low D)).natDegree:ℤ)+(loc (off S)).natDegree)+over47 S)
 width63:1000*(cost D:ℤ)+1266*((loc (low D)).natDegree:ℤ)<=318269000+1186*D.n3
lemma uCGd (S:ubh D)(p q r κ:K[X])(p0:S.P0=0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(c:q^2=(D.gj 2*D.gj 1).derivative)(d:r^2=(D.gj 1*D.gj 0).derivative)(sh:1000*cost D+1278*(D.n0+D.n1)<=317877000+1210*D.n3)(e:1000*cost D+1266*(D.n0+D.n1)<=318269000+1186*D.n3)(b:hasseDeriv 2 Ndom=κ*Ndom.derivative)(a:κ.natDegree<=0)(f:OpSite S κ≠0):Nonempty (Frame S):=by obtain ⟨md,mn,_⟩:=ue4;obtain ⟨E,en,oe,eh⟩:=uAwP S κ b f;obtain ⟨cap,slack⟩:=uBEo S κ E a en oe eh sh;obtain ⟨P,pn,pz,dp,rz,qz⟩:=syz_num S p q r p0 p2 c d;obtain ⟨B,bn,pe,bd,bh⟩:=split_num S P pn dp;exact ⟨⟨_,κ,E,P,B,p,q,r,mn,md,b,a,en,oe,c,p2,d,pn,pz,rz,qz,bn,pe,bd,bh,cap,slack,by rw[loc_deg,low_card];exact_mod_cast e⟩⟩
namespace Frame
variable {S:ubh D} (f:Frame S)
noncomputable def H:=flatH (delta S) (loc (off S)) (D.gj 2) (loc (low D)) f.B
noncomputable def Q:=f.q*loc (low D)
noncomputable def Yj (g:K[X]):=
 flatJ (delta S) (loc (off S)) (D.gj 2) (loc (low D)) f.B g f.Q
lemma hdiv:delta S*(loc (off S))^2∣f.H:=dvd_mul_right _ _
lemma hflat:f.H.derivative=0:=
 flatH_flat _ _ _ _ _ (uif _)
lemma yflat (g:K[X]):(f.Yj g).derivative=0:=by unfold Yj flatJ;rw[derivative_mul,ukK,derivative_mul,uc9];unfold delta;simp[uif]
lemma Pbd:2*f.P.natDegree+5+over47 S<=2*cost D+2*2097152:=by
 have b:=f.bh;rw[loc_deg] at b
 rw[f.pe,natDegree_mul (mul_ne_zero (udS _) (udS _)) f.bn,
  natDegree_mul (udS _) (udS _),loc_deg,loc_deg]
 have h:=loc_sum S;omega
end Frame
end
section
lemma polyF_deg (a b c δ R:K[X])(t T:ℕ)(h:a≠0)(db:b.natDegree<= t+2*wY)(l:c.natDegree<= t+4*wY)(g:R.natDegree=δ.natDegree+wY+T)(j:t< a.natDegree+2*T):
  (polyF a b c δ R).natDegree=a.natDegree+4*R.natDegree:=by
 have e:R≠0:=by
  intro e;rw[e,natDegree_zero] at g;norm_num[wY] at g;omega
 have i:(a*R^4).natDegree=a.natDegree+4*R.natDegree:=by
  rw[natDegree_mul h (pow_ne_zero _ e),natDegree_pow]
 have f:(b*δ^2*R^2).natDegree<(a*R^4).natDegree:=by
  refine natDegree_mul_le.trans_lt ?_;have d:=natDegree_mul_le (p:=b) (q:=δ^2);rw[natDegree_pow] at d;rw[natDegree_pow];omega
 have k:(c*δ^4).natDegree<(a*R^4).natDegree:=by
  refine natDegree_mul_le.trans_lt ?_;rw[natDegree_pow];omega
 unfold polyF
 rw[natDegree_add_eq_left_of_natDegree_lt (by rwa[natDegree_add_eq_left_of_natDegree_lt f]),
  natDegree_add_eq_left_of_natDegree_lt f,i]
namespace Frame
variable {S:ubh D} (f:Frame S)
lemma uDyv (j:I)(t:3<=D.k j):
  X-C (BinaryIRSProfile.domain j)∣f.B:=by
 let L:=X-C (BinaryIRSProfile.domain j);let y:=C (D.y j);let a:=D.gj 2;let b:=D.gj 1;let c:=D.gj 0
 have l:L∣a:=by
  rw[<-pow_one L];exact (pow_dvd_pow _ (by omega:1<=2*D.k j-5)).trans (D.utB j)
 have bd:L^3∣b:=(pow_dvd_pow _ (by omega:3<=2*D.k j-3)).trans
  (ujA.ul2 (D:=D) j)
 have g:L^4∣a*b:=by
  rw[show L^4=L*L^3 by ring]
  exact mul_dvd_mul l bd
 have i:L^4∣a*(a*y^4+b*y^2+c):=
  dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega:4<=2*D.k j-1)).trans (recv47 D j)) _
 have e (u:K[X]) (hu:L^4∣u):L^4∣u.derivative:=by
  obtain ⟨r,hr⟩:=hu;rw[hr,derivative_mul,ufG,zero_mul,zero_add];exact dvd_mul_right _ _
 have s:L^2∣f.q:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,f.q2];exact e _ g
 have o:L^2∣f.p:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,f.p2];change L^4∣(a*c).derivative;have h:=e _ i
  rw[show a*(a*y^4+b*y^2+c)=(a*y^2)^2+a*b*y^2+a*c by ring,
    derivative_add,derivative_add,uc9,zero_add,derivative_mul (f:=a*b),
    uc9,mul_zero,add_zero] at h
  exact (dvd_add_right (dvd_mul_of_dvd_left (e _ g) (y^2))).mp h
 have pp:L^2∣delta S*f.P:=by
  rw[show delta S*f.P=f.q*S.R-delta S*f.p by rw[f.qz];ring]
  exact dvd_sub (dvd_mul_of_dvd_left s _) (dvd_mul_of_dvd_right o _)
 have m:L^2∣Ndom*(delta S*f.B):=by
  convert dvd_mul_of_dvd_right pp (loc (low D)) using 1
  rw[loc_split S,f.pe];ring
 have db:L∣(Ndom*(delta S*f.B)).derivative:=by
  obtain ⟨r,hr⟩:=m;rw[hr,derivative_mul,uc9,zero_mul,zero_add];exact (dvd_pow_self _ (by decide:2≠0)).trans (dvd_mul_right _ _)
 have n:L∣Ndom:=loc_factor j Finset.univ (Finset.mem_univ j);rw[derivative_mul,f.md] at db
 have d:L∣delta S*f.B:=(show IsUnit (C f.μ) from isUnit_C.mpr (isUnit_iff_ne_zero.mpr f.mn)).dvd_mul_left.mp
  ((dvd_add_left (dvd_mul_of_dvd_left n _)).mp db)
 have pr:Prime L:=(irreducible_X_sub_C _).prime;rcases pr.dvd_or_dvd d with h|h
 .exact pr.dvd_of_dvd_pow (h.trans ((dvd_mul_right _ _).trans f.bd))
 exact h
lemma hdiv53:
  delta S*(loc (off S))^2*(loc (Finset.univ.filter (fun j:I=>3<=D.k j)))^2∣f.H:=by
 let U:=Finset.univ.filter (fun j:I=>3<=D.k j)
 have a:loc U∣D.gj 2:=by
  rw[<-pow_one (loc U)];apply umV;intro j hj;have:=(Finset.mem_filter.mp hj).2;exact (pow_dvd_pow _ (by omega:1<=2*D.k j-5)).trans (D.utB j)
 have b:loc U∣f.B:=by
  rw[<-pow_one (loc U)];apply umV;intro j hj;rw[pow_one];exact f.uDyv j (Finset.mem_filter.mp hj).2
 have d:(loc U)^2∣D.gj 2*loc (low D)*f.B:=by
  rw[sq];exact mul_dvd_mul (dvd_mul_of_dvd_left a _) b
 unfold H flatH;apply mul_dvd_mul_left;obtain ⟨q,e⟩:=d;rw[e,derivative_mul,uc9,zero_mul,zero_add];exact dvd_mul_right _ _
lemma high_lost (c:upf D)(b:C f.μ*D.gj 2*f.E=f.H^2):
  0<over47 S/\cost D<(D.gj 2).natDegree+2*over47 S /\
  3*2097152+2*cost D<2*(D.gj 2).natDegree+4*wY+5*over47 S+5:=by
 have n:C f.μ*D.gj 2*f.E≠0:=
  mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en
 have m:f.H≠0:=by intro h;rw[h,zero_pow (by decide)] at b;exact n b
 have h3:(loc (Finset.univ.filter (fun j:I=>3<=D.k j))).natDegree=D.n3:=by
  unfold ubN.n3;exact loc_deg (Finset.univ.filter (fun j:I=>3<=D.k j))
 have l:=natDegree_le_of_dvd f.hdiv53 m
 rw[natDegree_mul (mul_ne_zero (uiH _) (pow_ne_zero _ (udS _))) (pow_ne_zero _ (udS _)),
  natDegree_mul (uiH _) (pow_ne_zero 2 (udS _)),natDegree_pow,natDegree_pow,
  h3] at l
 have e:=congrArg natDegree b
 rw[natDegree_mul (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en,natDegree_mul
  (C_ne_zero.mpr f.mn) D.ucc,natDegree_C,natDegree_pow] at e
 have g:=natDegree_le_of_dvd
   (uBGF _ _ _ _ D.ucc f.mn b) f.en
 have i:1000*(cost D:ℤ)+1177*((loc (low D)).natDegree:ℤ)<=
   292500000+1094*(D.n3:ℤ)+83*f.E.natDegree:=by
  unfold upf at c
  have d:cost D=D.W_F-5242874:=by
   unfold cost;rw[show 5*wY=5242875 by decide]
   omega
  rw[loc_deg,low_card,d];clear*-c g;omega
 have r:=f.cap.uD2C f.width63 (a:=((D.gj 2).natDegree:ℤ)) (h:=(f.H.natDegree:ℤ)) i
  (by exact_mod_cast (degABC D).1) f.slack (by omega) (by omega)
 norm_num[wY];omega
lemma gzero_drop (e:upf D)(j:C f.μ*D.gj 2*f.E=f.H^2)(g:C f.μ*D.gj 2*polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R =
   Ndom*(delta S)^4*f.P^2):False:=by
 obtain ⟨tover,large,contra⟩:=f.high_lost e j;have dr:S.R.natDegree=(delta S).natDegree+wY+over47 S:=by unfold over47 at *;omega
 have b:=polyF_deg _ _ _ _ _ (cost D) (over47 S) D.ucc (degABC D).2.1 (degABC D).2.2 dr large;let a:=polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R
 have i:a≠0:=by
  intro h;change a.natDegree=_ at b
  rw[h,natDegree_zero] at b;omega
 have d:Ndom≠0:=by
  intro h;have:=udu;rw[h,natDegree_zero] at this;omega
 have c:=congrArg natDegree g
 rw[natDegree_mul (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) i,
   natDegree_mul (C_ne_zero.mpr f.mn) D.ucc,natDegree_C,
   natDegree_mul (mul_ne_zero d (pow_ne_zero 4 (uiH S))) (pow_ne_zero 2 f.pn),
   natDegree_mul d (pow_ne_zero 4 (uiH S)),udu,natDegree_pow,natDegree_pow] at c
 have ub:=f.Pbd;unfold a at c;omega
end Frame
end
section
structure Panel {S:ubh D} (f:Frame S) where
 m:K[X]
 g:K[X]
 J:K[X]
 qn:f.q≠0
 mn:m≠0
 gn:g≠0
 mm:D.gj 1*loc (low D)^2=Ndom*m
 gg:g^2=(D.gj 2*m).derivative
 qq:f.Q^2=C f.μ*D.gj 2*m+Ndom*g^2
 ff:f.Q^2*polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R=Ndom*m*(delta S)^4*f.P^2
 jy:f.Yj g=f.Q^2*J
 js:J^2=(D.gj 2*f.E).derivative
 jd:J.derivative=0
 hj:C f.μ*D.gj 2*f.E=f.H^2+Ndom*J^2
namespace Frame
variable {S:ubh D} (f:Frame S)
lemma uCer (e:upf D)(h:D.gj 1≠0)(b:f.q≠0):Nonempty (Panel f):=by
 obtain ⟨m,mm⟩:=middle_m D
 have mn:m≠0:=by
  intro l;rw[l,mul_zero] at mm;exact mul_ne_zero h (pow_ne_zero 2 (udS _)) mm
 obtain ⟨g,gg,qq⟩:=uA81 Ndom _ _ f.q m _ _ f.md mm f.q2
 have a:f.Q^2*polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R=Ndom*m*(delta S)^4*f.P^2:=by
  rw[<-mm,Q,mul_pow];have i:=polyF_id _ _ _ _ _ f.p _ _ _ f.p2 f.q2 f.r2 f.rz f.pz;linear_combination loc (low D)^2*i
 have id:C f.μ*D.gj 2*f.E*f.Q^4=f.Q^4*f.H^2+Ndom*(f.Yj g)^2:=
  uCNM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f.mh (uif _)
   (uiH S) (udS _) (loc_split S) qq (by rw[<-f.pe];exact a) f.oe
 obtain ⟨J,jy,js,jd,hj⟩:=get_flatJ _ _ _ _ _ _ _ f.mn f.md
  (mul_ne_zero b (udS _)) id (f.yflat g)
 have j:g≠0:=by
  intro c
  have k:J=0:=by
   have d:f.Yj g=0:=by simp[c,Yj,flatJ]
   rw[jy] at d;exact (mul_eq_zero.mp d).resolve_left (pow_ne_zero 2 (mul_ne_zero b (udS _)))
  rw[k,zero_pow (by decide),mul_zero,add_zero] at hj
  apply f.gzero_drop e hj;apply mul_right_cancel₀ mn;change f.Q^2=_ at qq;rw[c,zero_pow (by decide),mul_zero,add_zero] at qq
  rw[qq] at a;linear_combination a
 exact ⟨⟨m,g,J,b,mn,j,mm,gg,qq,a,jy,js,jd,hj⟩⟩
end Frame
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthPanel47
section UnitGroupOfFourthWr47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
section
lemma ndomN:Ndom≠0:=by intro h;have n:=udu;rw[h,natDegree_zero] at n;omega
lemma u2j (p q:K[X]):
  (p*q).derivative.natDegree<=p.natDegree+q.natDegree:=
 (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
namespace Panel
variable {S:ubh D} {f:Frame S} (p:Panel f)
include p
lemma nQ:f.Q≠0:=mul_ne_zero p.qn (udS _)
lemma deg_m:p.m.natDegree+2<=cost D+2*(loc (low D)).natDegree:=by have d:=congrArg natDegree p.mm;have h:=(degABC D).2.1;norm_num[wY] at h;have v:=natDegree_mul_le (p:=D.gj 1) (q:=(loc (low D))^2);rw[natDegree_pow] at v;rw[natDegree_mul ndomN p.mn,udu] at d;omega
lemma deg_Q:f.Q.natDegree=1048576+p.g.natDegree:=by
 have b:=(degABC D).1;have c:=p.deg_m
 have a:cost D+(loc (low D)).natDegree<1000000:=by
  have e:=f.cap;rcases e with ⟨_,_,_,_,_,_,_,_,_,_⟩;omega
 have e:=congrArg natDegree p.qq
 have q:(C f.μ*D.gj 2*p.m).natDegree<(Ndom*p.g^2).natDegree:=by
  rw[natDegree_mul ndomN (pow_ne_zero _ p.gn),udu,natDegree_pow];refine natDegree_mul_le.trans_lt ?_;have d:=natDegree_mul_le (p:=C f.μ) (q:=D.gj 2);rw[natDegree_C] at d;omega
 rw[natDegree_pow,natDegree_add_eq_right_of_natDegree_lt q,
   natDegree_mul ndomN (pow_ne_zero _ p.gn),udu,natDegree_pow] at e
 omega
lemma deg_g:p.g.natDegree+2*over47 S<= cost D+(loc (low D)).natDegree:=by
 by_cases z:over47 S=0
 .have v:=u2j (D.gj 2) p.m
  rw[<-p.gg,natDegree_pow] at v;have a:=(degABC D).1;have b:=p.deg_m;omega
 have c:S.R≠0:=by intro c;apply z;unfold over47;rw[c,natDegree_zero];omega
 have rz:=congrArg natDegree f.rz;rw[natDegree_mul p.qn (pow_ne_zero _ c),natDegree_pow] at rz;have d:=natDegree_mul_le (p:=f.r) (q:=(delta S)^2);rw[natDegree_pow] at d;have r:=u2j (D.gj 1) (D.gj 0);rw[<- f.r2,natDegree_pow] at r;have a:=degABC D;have e:=p.deg_Q;rw[Frame.Q,natDegree_mul p.qn (udS _)] at e;unfold over47 at *;norm_num[wY] at *;omega
lemma boundT:2*(over47 S:ℤ)<=cost D+((loc (low D)).natDegree:ℤ):=by have h:=p.deg_g;omega
lemma deg_J (c:p.J≠0):p.J.natDegree+1048576<=(delta S).natDegree+2*((loc (low D)).natDegree+(loc (off S)).natDegree)+2*cost D:=by
 have e:=congrArg natDegree p.jy;rw[natDegree_mul (pow_ne_zero 2 p.nQ) c,natDegree_pow] at e;have h:=u2j (D.gj 2*loc (low D)*f.B*p.g) f.Q;have l:=natDegree_mul_le (p:=D.gj 2) (q:=loc (low D));have d:=natDegree_mul_le (p:=D.gj 2*loc (low D)) (q:=f.B);have i:=natDegree_mul_le (p:=D.gj 2*loc (low D)*f.B) (q:=p.g);have a:=(degABC D).1;have b:=f.bh;have w:=p.deg_Q
 have v:(f.Yj p.g).natDegree<=(delta S).natDegree+2*(loc (off S)).natDegree+
   (D.gj 2*loc (low D)*f.B*p.g*f.Q).derivative.natDegree:=by
  unfold Frame.Yj flatJ;refine natDegree_mul_le.trans ?_;rw[natDegree_mul (uiH _) (pow_ne_zero 2 (udS _)),natDegree_pow]
 omega
end Panel
end
section
attribute [local irreducible] Ndom
namespace Twin
variable {S:ubh D} (f:Twin S)
section
include f
lemma deg_m:f.m.natDegree+2<=cost D+2*(loc (low D)).natDegree:=by have d:=congrArg natDegree f.mm;have h:=(degABC D).2.1;norm_num[wY] at h;have v:=natDegree_mul_le (p:=D.gj 1) (q:=(loc (low D))^2);rw[natDegree_pow] at v;rw[natDegree_mul ndomN f.m0,udu] at d;omega
lemma deg_Q (a:f.g≠0):f.Q.natDegree=1048576+f.g.natDegree:=by
 have c:=(degABC D).1;have h:=f.deg_m
 have b:cost D+(loc (low D)).natDegree<1000000:=by
  have e:=f.cap;rcases e with ⟨_,_,_,_,_,_,_,_,_,_⟩;omega
 have e:=congrArg natDegree f.Qsq
 have q:(C f.μ*D.gj 2*f.m).natDegree<(Ndom*f.g^2).natDegree:=by
  rw[natDegree_mul ndomN (pow_ne_zero _ a),udu,natDegree_pow];refine natDegree_mul_le.trans_lt ?_;have d:=natDegree_mul_le (p:=C f.μ) (q:=D.gj 2);rw[natDegree_C] at d;omega
 rw[natDegree_pow,natDegree_add_eq_right_of_natDegree_lt q,
   natDegree_mul ndomN (pow_ne_zero _ a),udu,natDegree_pow] at e
 omega
lemma deg_g:f.g.natDegree<= cost D+(loc (low D)).natDegree:=by have v:=u2j (D.gj 2) f.m;rw[<-f.gg,natDegree_pow] at v;have a:=(degABC D).1;have b:=f.deg_m;omega
lemma degK0:f.K0.natDegree<= f.g.natDegree+cost D+(loc (low D)).natDegree:=by
 have a:f.K0^2=hasseDeriv 2 (C f.μ*D.gj 2*f.m*f.g^2)+f.κ*C f.μ*f.g^4:=by
  rw[K0,<-ulk,mul_pow,f.Qsq,
   show f.g^2*(C f.μ*D.gj 2*f.m+Ndom*f.g^2) =
    C f.μ*D.gj 2*f.m*f.g^2+Ndom*f.g^4 by ring,
   map_add,unR Ndom,ufG,uku,f.mh,f.md]
  ring
 have b:=congrArg natDegree a;rw[natDegree_pow] at b;have v:=natDegree_add_le (hasseDeriv 2 (C f.μ*D.gj 2*f.m*f.g^2)) (f.κ*C f.μ*f.g^4);have s:=Polynomial.natDegree_hasseDeriv_le (C f.μ*D.gj 2*f.m*f.g^2) 2;have c:=natDegree_mul_le (p:=C f.μ*D.gj 2*f.m) (q:=f.g^2);have l:=natDegree_mul_le (p:=C f.μ*D.gj 2) (q:=f.m);have d:=natDegree_mul_le (p:=C f.μ) (q:=D.gj 2);have e:=natDegree_mul_le (p:=f.κ*C f.μ) (q:=f.g^4);have h:=natDegree_mul_le (p:=f.κ) (q:=C f.μ);have kd:=f.kd;have j:=f.deg_g;have k:=f.deg_m;have i:=(degABC D).1;rw[natDegree_pow] at c e;rw[natDegree_C] at d h;omega
lemma nY:f.Y≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero f.dn (udS _)) (udS _)) f.zn
theorem degY:f.Y.natDegree+cost D+(loc (low D)).natDegree<1048576:=by
 rw[«Y»,natDegree_mul (mul_ne_zero (mul_ne_zero f.dn (udS _)) (udS _)) f.zn,
  natDegree_mul (mul_ne_zero f.dn (udS _)) (udS _),natDegree_mul f.dn (udS _)]
 have d:=congrArg natDegree f.dd
 rw[natDegree_pow] at d
 have z:=f.zd
 have c:=f.cap
 rcases c with ⟨_,_,_,_,_,_,_,_,_,_⟩
 omega
lemma flatK (h:f.C0.derivative=0):f.K0=0:=by
 by_cases a:f.g=0
 .rw[K0,a,zero_mul,map_zero]
 have r:=f.YK;rw[f.YQ,h,mul_zero,mul_zero] at r
 have x:f.K0*f.Y=f.Q*f.L0:=by
  linear_combination r-f.Q*f.L0*CharTwo.two_eq_zero (R:=K[X])
 by_contra kn
 have b:f.L0≠0:=by
  intro w;rw[w,mul_zero] at x;exact mul_ne_zero kn f.nY x
 have d:=congrArg natDegree x;rw[natDegree_mul kn f.nY,natDegree_mul f.nQ b] at d;have q:=f.deg_Q a;have k:=f.degK0;have y:=f.degY;omega
lemma flatP (h:f.C0.derivative=0):f.P=0:=by apply (mul_eq_zero.mp _).resolve_left f.nQ;rw[f.PQ,h,f.flatK h,mul_zero,mul_zero,zero_add]
end
section
include f
lemma Hn:f.H≠0:=by
 have a:=f.Hsq;have e:=mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en;intro h;rw[h,zero_pow (by decide:(2:ℕ)≠0),zero_add] at a
 have b:f.J≠0:=by
  intro w;rw[w,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at a
  exact e a
 have d:=congrArg natDegree a
 rw[natDegree_mul (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en,
  natDegree_mul (C_ne_zero.mpr f.mn) D.ucc,natDegree_C,
  natDegree_mul ndomN (pow_ne_zero _ b),udu] at d
 have ad:=(degABC D).1;have c:=f.cap;rcases c with ⟨_,_,_,_,_,_,_,_,_,_⟩;omega
lemma Jn:f.J≠0:=by
 intro g;have b:=f.Hsq;rw[g,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero] at b
 have dd:=natDegree_le_of_dvd (uBGF _ _ _ _ D.ucc f.mn b) f.en;have a:=f.uAEY
 have e:1000*(cost D:ℤ)+1177*((loc (low D)).natDegree:ℤ)<=
   292500000+1094*(D.n3:ℤ)+83*f.E.natDegree:=by
  unfold upf at a
  have d:cost D=D.W_F-5242874:=by
   unfold cost;rw[show 5*wY=5242875 by decide]
   omega
  rw[loc_deg,low_card,d];clear*-a dd;omega
 have c:=f.cap;linarith only[c.syz,c.raw,c.high,c.v0,c.l0,e]
lemma flatGn (h:f.C0.derivative=0):f.g≠0:=by intro a;have v:=f.flatP h;rw[P,a,zero_mul,zero_add] at v;exact mul_ne_zero f.nQ f.Jn v
lemma gH (h:f.C0.derivative=0):f.g*f.H=f.Q*f.J:=by have v:=f.flatP h;rw[P] at v;exact (eq_neg_of_add_eq_zero_left v).trans (CharTwo.neg_eq _)
lemma mJ (h:f.C0.derivative=0):f.m*f.J^2=f.g^2*f.E:=by have q:=congrArg (·^2) (f.gH h);simp only[mul_pow] at q;apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc);linear_combination -q-f.g^2*f.Hsq-f.J^2*f.Qsq-f.J^2*f.g^2*Ndom*CharTwo.two_eq_zero (R:=K[X])
lemma mH (h:f.C0.derivative=0):f.m*f.H^2=f.Q^2*f.E:=by linear_combination -f.m*f.Hsq-f.E*f.Qsq-Ndom*f.mJ h-Ndom*f.E*f.g^2*CharTwo.two_eq_zero (R:=K[X])
lemma mflat (h:f.C0.derivative=0):(f.m*f.E).derivative=0:=by apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero (C_ne_zero.mpr f.mn) (pow_ne_zero 2 D.ucc));rw[<-f.Psq,f.flatP h,zero_pow (by decide:(2:ℕ)≠0)]
end
section
include f
lemma qsmall (b:f.g=0):f.Q.natDegree<= cost D+(loc (low D)).natDegree:=by have v:=congrArg natDegree f.Qsq;rw[b,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,natDegree_pow] at v;have u:=natDegree_mul_le (p:=C f.μ*D.gj 2) (q:=f.m);have w:=natDegree_mul_le (p:=C f.μ) (q:=D.gj 2);rw[natDegree_C] at w;have d:=f.deg_m;have a:=(degABC D).1;omega
lemma Cdagger (a:f.C0.derivative≠0):
  3*(delta S).natDegree+2*(loc (low D)).natDegree+4*(loc (off S)).natDegree <=
  f.Q.natDegree+f.Y.natDegree:=by
 have v:=u2j f.Q f.Y;have d:=pow_ne_zero 3 (uiH S);have l:=pow_ne_zero 2 (udS (low D));have o:=pow_ne_zero 4 (udS (off S))
 rw[f.YQ,natDegree_mul (mul_ne_zero (mul_ne_zero d l) o) a,natDegree_mul (mul_ne_zero d l) o,
  natDegree_mul d l,natDegree_pow,natDegree_pow,natDegree_pow] at v
 omega
lemma za_deg:
   f.Δ.natDegree+2*(loc (ueL S)).natDegree+(loc (off S)).natDegree+f.Z0.natDegree <=
    max (f.r.natDegree+2*(delta S).natDegree) (f.q.natDegree+2*S.R.natDegree):=by
 have a:=natDegree_add_le (f.r*(delta S)^2) (f.q*S.R^2);have g:=pow_ne_zero 2 (udS (ueL S));have o:=udS (off S)
 rw[f.za,natDegree_mul (mul_ne_zero (mul_ne_zero f.dn g) o) f.zn,
   natDegree_mul (mul_ne_zero f.dn g) o,natDegree_mul f.dn g,natDegree_pow] at a
 refine a.trans (max_le_max ?_ ?_)
 .have b:=(natDegree_mul_le (p:=f.r) (q:=(delta S)^2))
  rw[natDegree_pow] at b;exact b
 .have b:=(natDegree_mul_le (p:=f.q) (q:=S.R^2))
  rw[natDegree_pow] at b;exact b
lemma gn:f.g≠0:=by
 intro b;have c:f.C0.derivative≠0:=fun h=> f.flatGn h b
 have q:=f.qsmall b;have w:=f.Cdagger c;have y:=f.degY;have d:=congrArg natDegree f.dd;rw[natDegree_pow] at d;have r:=u2j (D.gj 1) (D.gj 0);rw[<-f.r2,natDegree_pow] at r;have a:=(degABC D).2;have ll:=f.za_deg;have L:=loc_sum S;rw[loc_deg,loc_deg] at ll;have s:=f.cap;rcases s with ⟨_,_,_,_,_,_,_,_,_,_⟩
 have e:f.Q.natDegree=f.q.natDegree+(loc (low D)).natDegree:=by
  rw[Q,natDegree_mul f.qn (udS _)]
 simp only[loc_deg,over47,wY] at *;omega
end
section
lemma Bn:f.B≠0:=by intro b;apply f.Hn;rw[H,b,mul_zero,derivative_zero,mul_zero]
lemma q1n:f.q1≠0:=by intro z;apply f.qn;rw[f.qd,z,mul_zero]
lemma γn:C f.γ≠0:=by apply C_ne_zero.mpr;intro z;apply f.mn;rw[<-f.mg,z,zero_pow (by decide:2≠0)]
lemma Pd:D.gj 2∣f.P:=by apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp;rw[f.Psq];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
noncomputable def W:=Classical.choose f.Pd
lemma PW:f.P=D.gj 2*f.W:=Classical.choose_spec f.Pd
lemma Wq:
  f.q1*f.W=loc (off S)^2*f.B*f.K0+C f.γ*D.gj 2*f.Δ^3*loc (low D)*loc (off S)^4*f.C0.derivative:=by have v:=f.PQ;rw[Q,f.qd,f.PW,<-f.dd] at v;apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero D.ucc f.dn) (udS (low D)));linear_combination v
noncomputable def V:=
  f.Δ*f.C0*f.K0+C f.γ*D.gj 2*loc (low D)*f.B*f.C0.derivative
lemma price:
  f.Δ^3*loc (off S)^4*f.V=f.q1*(f.B*f.W+loc (off S)*f.Z0*f.K0):=by
 have u:=f.bz;rw[<-f.dd] at u;unfold V
 linear_combination -f.B*f.Wq-loc (off S)*f.K0*u -
  loc (off S)*f.q1*f.Z0*f.K0*CharTwo.two_eq_zero (R:=K[X])
end
end Twin
end
namespace Panel
variable {S:ubh D} {f:Frame S} (p:Panel f)
private lemma upper_wr {g e m j l t w d c:ℕ} {u:ℤ}(h:2*w<=t+d)(i:c<=2*g+e)(b:d<=max c (m+2*j))(f:m+2<=t+2*l)(a:(j:ℤ)<=u):
  2*(w:ℤ)<=max ((t:ℤ)+2*(g:ℤ)+e) (2*(t:ℤ)+2*(l:ℤ)+2*u):=by
 omega
noncomputable def wr:=p.g*f.H+f.Q*p.J
lemma wr_eq:p.wr^2=C f.μ*D.gj 2*(p.g^2*f.E+p.m*p.J^2):=by unfold wr;rw[add_pow_char _ _ 2,mul_pow,mul_pow,p.qq];linear_combination -p.g^2*p.hj
lemma wr_small (c:1000*(cost D:ℤ)+1275*((loc (low D)).natDegree:ℤ)<=317987000+1200*(D.n3:ℤ))(o:p.wr≠0):
  p.wr.natDegree<(delta S).natDegree+2*(loc (off S)).natDegree+2*D.n3:=by
 have v:=congrArg natDegree p.wr_eq;rw[natDegree_pow] at v
 have b:2*p.wr.natDegree<=cost D+(p.g^2*f.E+p.m*p.J^2).natDegree:=by
  rw[v];apply natDegree_mul_le.trans;have:=(degABC D).1;rw[natDegree_mul (C_ne_zero.mpr f.mn) D.ucc,natDegree_C];omega
 have n:=p.deg_g
 have l:(p.g^2*f.E).natDegree<=2*p.g.natDegree+f.E.natDegree:=by
  rw[natDegree_mul (pow_ne_zero _ p.gn) f.en,natDegree_pow]
 let a:ℤ:=(delta S).natDegree+2*(((loc (low D)).natDegree:ℤ)+(loc (off S)).natDegree)+
  2*(cost D:ℤ)-1048576
 have h:=f.cap.smallWr c p.boundT (g:=(p.g.natDegree:ℤ)) (j:=a) (p:=(p.wr.natDegree:ℤ))
  (by omega) le_rfl
 suffices k:2*(p.wr.natDegree:ℤ)<=max ((cost D:ℤ)+2*(p.g.natDegree:ℤ)+f.E.natDegree)
   (2*(cost D:ℤ)+2*((loc (low D)).natDegree:ℤ)+2*a) by
  have:=h k;omega
 by_cases z:p.J=0
 .rw[z,zero_pow (by decide),mul_zero,add_zero] at b;omega
 have d:=p.deg_J z;have i:=p.deg_m;have dd:=natDegree_add_le (p.g^2*f.E) (p.m*p.J^2);rw[natDegree_mul p.mn (pow_ne_zero 2 z),natDegree_pow] at dd;have e:(p.J.natDegree:ℤ)<=a:=by unfold a;clear*-d;omega
 exact upper_wr b l dd i e
lemma uD1w (z:p.wr=0):
  f.H≠0/\p.J≠0/\f.Q^2*f.E=p.m*f.H^2:=by
 have a:p.g*f.H=f.Q*p.J:=
  (eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)
 have c:f.H≠0:=by
  intro d;rw[d,mul_zero] at a;have j:=(mul_eq_zero.mp a.symm).resolve_left p.nQ;have b:=p.hj;rw[d,j,zero_pow (by decide),mul_zero,add_zero] at b
  exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en b
 have i:p.J≠0:=by intro h;rw[h,mul_zero] at a;exact mul_ne_zero p.gn c a
 refine ⟨c,i,?_⟩;have e:=congrArg (fun x:K[X]=> x^2) a
 rw[mul_pow,mul_pow] at e;apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc);linear_combination f.Q^2*p.hj+f.H^2*p.qq+Ndom*e+(Ndom*f.Q^2*p.J^2)*CharTwo.two_eq_zero (R:=K[X])
end Panel
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthWr47
section UnitGroupOfFourthTwinEndLoc47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 8500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
section
lemma uAXz:Ndom=loc Finset.univ:=rfl
attribute [local irreducible] Ndom
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
noncomputable def v4 (P:K[X]):ℤ:=mult x (P.map i)
lemma mapN {p:K[X]}(a:p≠0):p.map i≠0:=
 (Polynomial.map_ne_zero_iff i.injective).mpr a
lemma vnn (p:K[X]):0<=v4 i x p:=uABH _ _
lemma vmul {p q:K[X]}(a:p≠0)(b:q≠0):
  v4 i x (p*q)=v4 i x p+v4 i x q:=by
 unfold v4;rw[Polynomial.map_mul,mult_mul x (mapN i a) (mapN i b)]
lemma vpow {p:K[X]}(a:p≠0)(n:ℕ):
  v4 i x (p^n)=n*v4 i x p:=by
 unfold v4;rw[Polynomial.map_pow,mult_pow x (mapN i a)]
lemma vconst (a:K):v4 i x (C a)=0:=by unfold v4;rw[Polynomial.map_C,mult_C]
lemma vroot {p:K[X]}(a:p≠0):
  0<v4 i x p↔(p.map i).eval x=0:=by unfold v4 mult;rw[Int.natCast_pos,rootMultiplicity_pos (mapN i a)];rfl
lemma veval (p:K[X])(a:K):(p.map i).eval (i a)=i (p.eval a):=by rw[eval_map,eval₂_at_apply]
lemma vunit {p:K[X]}(u:(p.map i).eval x≠0):v4 i x p=0:=by
 have a:p≠0:=by intro z;rw[z,Polynomial.map_zero,eval_zero] at u;contradiction
 exact le_antisymm (not_lt.mp (mt (vroot i x a).mp u)) (vnn i x p)
lemma vtwo {p:K[X]}(a:p≠0):
  1<v4 i x p↔(p.map i).eval x=0/\(p.derivative.map i).eval x=0:=by unfold v4 mult;rw[<- derivative_map];change _↔(p.map i).IsRoot x/\((p.map i).derivative).IsRoot x;rw[<- one_lt_rootMultiplicity_iff_isRoot (mapN i a)];omega
lemma vdvd {p q:K[X]}(c:q≠0)(b:p∣q):
  v4 i x p<=v4 i x q:=by obtain ⟨r,h⟩:=b;have a:p*r≠0:=h ▸ c;rw[h,vmul i x (left_ne_zero_of_mul a) (right_ne_zero_of_mul a)];exact le_add_of_nonneg_right (vnn i x r)
lemma vtri {p q r:K[X]}(a:p≠0)(b:q≠0)(c:r≠0)(e:p=q+r):
  min (v4 i x q) (v4 i x r)<=v4 i x p /\
  (v4 i x q≠v4 i x r->v4 i x p=min (v4 i x q) (v4 i x r)):=
 uA9H x (mapN i a) (mapN i b) (mapN i c) (by rw[e,Polynomial.map_add])
def At4 (p:K[X])(n:ℤ):=p≠0→n<= v4 i x p
lemma a4 (p:K[X]):At4 i x p (v4 i x p):=fun _=> le_rfl
lemma a40 (p:K[X]):At4 i x p 0:=fun _=> vnn i x p
namespace At4
variable {i:K →+* F} {x:F} {p q:K[X]} {n m:ℤ}
lemma weaken (h:At4 i x p n)(a:m<= n):At4 i x p m:=
 fun nz=> a.trans (h nz)
lemma mul (h:At4 i x p n)(g:At4 i x q m):At4 i x (p*q) (n+m):=by intro a;have b:=left_ne_zero_of_mul a;have c:=right_ne_zero_of_mul a;rw[vmul i x b c];exact add_le_add (h b) (g c)
lemma pow (h:At4 i x p n)(k:ℕ):At4 i x (p^k) (k*n):=by
 cases k with
 | zero=> simpa [At4] using a40 i x (1:K[X])
 | succ k=>
  intro b;have a:p≠0:=by intro z;simp[z] at b
  rw[vpow i x a];exact mul_le_mul_of_nonneg_left (h a) (by positivity)
lemma add (h:At4 i x p n)(g:At4 i x q n):At4 i x (p+q) n:=by intro a;by_cases b:p=0;{rw[b,zero_add] at a ⊢;exact g a};by_cases c:q=0;{rw[c,add_zero] at a ⊢;exact h a};exact (le_min (h b) (g c)).trans (vtri i x a b c rfl).1
lemma deriv (h:At4 i x p n):At4 i x p.derivative (n-1):=by
 intro a;have b:p≠0:=by intro z;simp[z] at a
 have v:=h b
 have e:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero
  (p.map i) x (by rw[derivative_map];exact mapN i a)
 rw[derivative_map] at e;unfold v4 mult at v ⊢;omega
lemma hasse [CharP F 2](h:At4 i x p n)(k:ℕ):
  At4 i x (hasseDeriv k p) (n-k):=by
 intro c;have e:p≠0:=by intro z;simp[z] at c
 have v:=h e;let a:=(p.map i).rootMultiplicity x
 have d:(X-C x)^(a-k)∣(hasseDeriv k p).map i:=by
  obtain ⟨P,eq⟩:=pow_rootMultiplicity_dvd (p.map i) x;rw[<-hasseDeriv_map,eq];exact u0x x P a k
 have b:=(le_rootMultiplicity_iff (mapN i c)).mpr d;unfold a at b;unfold v4 mult at v ⊢;omega
end At4
end
section
attribute [local irreducible] Ndom
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
section
lemma vnode:v4 i x Ndom<=1:=by
 by_contra! h
 have v:=((vtwo i x ndomN).mp h).2;rw[ue4.1,Polynomial.map_C,eval_C] at v;exact (_root_.map_ne_zero i).mpr ue4.2.1 v
lemma vloc {A:Finset I}(h:0<v4 i x (loc A)):
  ∃ j∈A,x=i (BinaryIRSProfile.domain j):=by have z:=(vroot i x (udS A)).mp h;rw[loc,Polynomial.map_prod,eval_prod,Finset.prod_eq_zero_iff] at z;obtain ⟨j,hj,e⟩:=z;rw[Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C,sub_eq_zero] at e;exact ⟨j,hj,e⟩
lemma vsplit (S:ubh D):
  v4 i x Ndom=v4 i x (loc (low D))+v4 i x (loc (off S))+v4 i x (loc (ueL S)):=by
 rw[loc_split S,vmul i x (mul_ne_zero (udS _) (udS _)) (udS _),
   vmul i x (udS _) (udS _)]
lemma voff (S:ubh D)(u:0< v4 i x (loc (off S))):
  v4 i x (loc (off S))=1/\v4 i x (loc (low D))=0/\v4 i x (loc (ueL S))=0 /\
  v4 i x Ndom=1:=by have a:=vnode i x;have b:=vsplit i x S;have c:=vnn i x (loc (low D));have d:=vnn i x (loc (ueL S));omega
lemma veven (S:ubh D):v4 i x (delta S)%2=0:=by
 obtain ⟨a,h⟩:=(uiP _).mp (show (delta S).derivative=0 from uif _);have b:a≠0:=by intro z;have v:=uiH S;simp[h,z] at v
 rw[h,vpow i x b];norm_num
lemma dR (S:ubh D)(h:0< v4 i x (delta S)):
  (S.R.map i).eval x=0->(S.R.derivative.map i).eval x≠0:=by
 intro r dr;let e:K[X] →+* F:=(evalRingHom x).comp ((mapRingHom i).comp (compRingHom (X^2)));have d:e S.p=0:=(vroot i x (uiH S)).mp h
 have f:e S.q=0:=by
  change ((S.q.comp (X^2)).map i).eval x=0;rw[S.uABh,Polynomial.map_pow,eval_pow,r,zero_pow (by decide)]
 have a:e S.c=0:=by
  rw[ubh.R,uAXb] at dr;exact dr
 have b:e S.D2=0:=by
  rw[ubh.D2,EuclideanDomain.gcd_eq_gcd_ab];simp[d,f]
 obtain ⟨u,v,eq⟩:=S.uAYg;have:=congrArg e eq;simp[b,a] at this
lemma dR_mul (S:ubh D)(h:0< v4 i x (delta S)):
  S.R≠0/\v4 i x S.R<=1:=by
 have z:=dR i x S h;have n:S.R≠0:=by intro a;simp[a] at z
 refine ⟨n,not_lt.mp ?_⟩;intro b;exact (vtwo i x n).mp b |>.elim z
lemma voffroot (S:ubh D)(u:0< v4 i x (loc (off S))):
  ∃ j:I,x=i (BinaryIRSProfile.domain j)/\2<= D.k j/\S.U_eval j≠0:=by obtain ⟨j,hj,eq⟩:=vloc i x u;obtain ⟨hk,no⟩:=(Finset.mem_filter.mp hj).2;exact ⟨j,eq,hk,fun hz=> no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)⟩
lemma dR_off (S:ubh D)(u:0< v4 i x (loc (off S)))(h:0< v4 i x (delta S)):
  v4 i x S.R=0:=by obtain ⟨j,eq,_,no⟩:=voffroot i x S u;have d:=(vroot i x (uiH S)).mp h;apply vunit;intro z;rw[eq,veval] at z d;have a:=i.injective (d.trans (map_zero i).symm);have b:=i.injective (z.trans (map_zero i).symm);rw[delta,eval_comp,eval_pow,eval_X] at a;exact no (by rw[U_eval,a,b,zero_mul,zero_add])
end
section
variable [CharP F 2]
lemma vop (a κ J:K[X]):
  At4 i x (op a κ J) (2*v4 i x a-2+v4 i x J):=by
 let A:=a4 i x a;let B:=a4 i x J;let C₀:=a40 i x κ
 have t:At4 i x (a*a.derivative+κ*a^2) (2*v4 i x a-1):=
  ((A.mul A.deriv).weaken (by omega)).add ((C₀.mul (A.pow 2)).weaken (by omega))
 have s:At4 i x (a*hasseDeriv 2 a+a.derivative^2+κ*a*a.derivative) (2*v4 i x a-2):=
  (((A.mul (A.hasse 2)).weaken (by omega)).add ((A.deriv.pow 2).weaken (by omega))).add
   (((C₀.mul A).mul A.deriv).weaken (by omega))
 exact ((((A.pow 2).mul (B.hasse 2)).weaken (by omega)).add
  ((t.mul B.deriv).weaken (by omega))).add (s.mul B)
namespace Frame
variable {S:ubh D} (f:Frame S)
lemma ve_bound:
  2*v4 i x (D.gj 2)-2+v4 i x Ndom-4*(v4 i x Ndom-v4 i x (loc (off S))-v4 i x (loc (low D))) <=
   v4 i x f.E:=by
 have a:=f.oe;have d:=mul_ne_zero (pow_ne_zero 4 (udS (ueL S))) f.en;let J:=Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)
 have g:At4 i x J (v4 i x Ndom):=by
  intro n;exact vdvd i x n (dvd_mul_right _ _)
 have e:At4 i x (OpSite S f.κ) (2*v4 i x (D.gj 2)-2+v4 i x Ndom):=by
  intro n
  have c:J≠0:=by
   change op (D.gj 2) f.κ J ≠0 at n;intro z;simp[z,op] at n
  exact (add_le_add_right (g c) _).trans (vop i x (D.gj 2) f.κ J n)
 rw[a] at e;have b:=e d;rw[vmul i x (pow_ne_zero _ (udS _)) f.en,vpow i x (udS _)] at b;have h:=vsplit i x S;omega
noncomputable def ueZ (D:ubN):=Finset.univ.filter fun j=> 3<= D.k j
lemma urk:(loc (ueZ D)).natDegree=D.n3:=by unfold ueZ ubN.n3;exact loc_deg (Finset.univ.filter fun j:I=> 3<= D.k j)
lemma ukH (h:0< v4 i x (loc (ueZ D))):
  v4 i x Ndom=1/\v4 i x (loc (ueZ D))=1:=by
 have a:loc (ueZ D)∣Ndom:=by
  rw[uAXz];exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
 have:=vdvd i x ndomN a;have:=vnode i x;omega
lemma uhC (n:0<v4 i x (loc (ueZ D)))(d:f.q≠0):
  3<=v4 i x f.E/\1<=v4 i x f.q:=by
 obtain ⟨j,hj,hx⟩:=vloc i x n;have r:3<=D.k j:=(Finset.mem_filter.mp hj).2;let L:=X-C (BinaryIRSProfile.domain j);have b:L≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x L:=by
  apply (vroot i x b).mpr;rw[hx,veval];simp[L]
 have h:=uAvw S f.κ f.mh j r;rw[f.oe] at h;have a:=vdvd i x (mul_ne_zero (pow_ne_zero 4 (udS _)) f.en) h;rw[vpow i x b,vmul i x (pow_ne_zero 4 (udS _)) f.en,vpow i x (udS _)] at a;constructor
 .have t:=vnode i x
  have v:=vsplit i x S;have w:=vnn i x (loc (low D));have y:=vnn i x (loc (off S))
  by_cases g:j∈ueL S
  .rw[if_pos g] at a;norm_num at a;omega
  .have z:v4 i x (loc (ueL S))<=0:=by
    by_contra! hh
    obtain ⟨k,hk,e⟩:=vloc i x hh;have s:k=j:=BinaryIRSProfile.domain.injective (i.injective (e.symm.trans hx));exact g (s ▸ hk)
   rw[if_neg g] at a;norm_num at a;omega
 have p:L^3∣D.gj 1:=(pow_dvd_pow _ (by omega:3<=2*D.k j-3)).trans
  (ujA.ul2 (D:=D) j)
 have dv:=dvd_mul_of_dvd_right p (D.gj 2)
 have o:At4 i x (D.gj 2*D.gj 1) 3:=by
  intro an;have m:=vdvd i x an dv;rw[vpow i x b] at m;norm_num at m;omega
 have c:=o.deriv;rw[<- f.q2] at c;have l:=c (pow_ne_zero 2 d);rw[vpow i x d] at l;norm_num at l;omega
end Frame
namespace Panel
variable {S:ubh D} {f:Frame S} (p:Panel f)
include p
omit p in
private lemma uBPi (c:0<v4 i x (loc (Frame.ueZ D)))(e:D.gj 1≠0):1<=v4 i x (D.gj 2)/\3<=v4 i x (D.gj 1):=by
 obtain ⟨j,hj,hx⟩:=vloc i x c;have h:3<=D.k j:=(Finset.mem_filter.mp hj).2;let L:=X-C (BinaryIRSProfile.domain j);have b:L≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x L:=by
  apply (vroot i x b).mpr;rw[hx,veval];simp[L]
 have a (n:ℕ) (g:K[X]) (d:L^n∣g):At4 i x g (n:ℤ):=by
  intro f;have:=vdvd i x f d;rw[vpow i x b] at this;exact (le_mul_of_one_le_right (Int.natCast_nonneg n) lt).trans this
 exact ⟨a 1 _ ((pow_dvd_pow _ (by omega:1<=2*D.k j-5)).trans
   (D.utB j)) D.ucc,
  a 3 _ ((pow_dvd_pow _ (by omega:3<=2*D.k j-3)).trans
   (ujA.ul2 (D:=D) j)) e⟩
lemma uBPh (c:0<v4 i x (loc (Frame.ueZ D))):
    1<=v4 i x p.g /\ (p.J≠0 -> 2<=v4 i x p.J):=by
 have d:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
   rw[p.mm];exact mul_ne_zero ndomN p.mn)
 obtain ⟨a,b⟩:=uBPi i x c d;have j:=congrArg (v4 i x) p.mm
 rw[vmul i x d (pow_ne_zero _ (udS _)),vpow i x (udS _),
   vmul i x ndomN p.mn] at j
 have n:=(Frame.ukH i x c).1;have l:=vnn i x (loc (low D));have m:2<=v4 i x p.m:=by norm_num at j;omega
 have e:=(Frame.uhC i x f c p.qn).1;constructor
 .have h:=((a4 i x (D.gj 2)).mul (a4 i x p.m)).deriv
  rw[<-p.gg] at h;have k:=h (pow_ne_zero 2 p.gn);rw[vpow i x p.gn] at k;norm_num at k;omega
 .intro o
  have h:=((a4 i x (D.gj 2)).mul (a4 i x f.E)).deriv;rw[<-p.js] at h;have k:=h (pow_ne_zero 2 o);rw[vpow i x o] at k;norm_num at k;omega
lemma wr_cover (q:p.wr ≠0):
  v4 i x (delta S)+2*v4 i x (loc (off S))+2*v4 i x (loc (Frame.ueZ D))<=
    v4 i x p.wr:=by
 have d:=vnn i x (delta S);have o:=vnn i x (loc (off S));have b:=vnn i x f.B;have a:=vnn i x (D.gj 2);have l:=vnn i x (loc (low D));have g:=vnn i x p.g;have v:=vnn i x (loc (Frame.ueZ D));have bd:=vdvd i x (pow_ne_zero 2 f.bn) f.bd;rw[vmul i x (uiH S) (pow_ne_zero _ (udS _)),vpow i x (udS _),vpow i x f.bn] at bd;norm_num at bd
 have t:0<v4 i x (loc (Frame.ueZ D)) ->
    v4 i x (loc (Frame.ueZ D))=1 /\ 1<=v4 i x (D.gj 2) /\ 1<=v4 i x p.g:=by
  intro c
  have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
   rw[p.mm];exact mul_ne_zero ndomN p.mn)
  exact ⟨(Frame.ukH i x c).2,(uBPi i x c bn).1,(p.uBPh i x c).1⟩
 by_cases aa:0<v4 i x (delta S)+2*v4 i x (loc (off S))
 .let base:=v4 i x (delta S)+2*v4 i x (loc (off S))+2*v4 i x (loc (Frame.ueZ D))
  have num:=((a4 i x (D.gj 2)).mul (a4 i x (loc (low D)))).mul (a4 i x f.B);have r:=(a4 i x (delta S)).mul ((a4 i x (loc (off S))).pow 2)
  have hg:At4 i x (p.g*f.H) base:=by
   exact ((a4 i x p.g).mul (r.mul num.deriv)).weaken (by unfold base;omega)
  have qj:At4 i x (f.Q*p.J) base:=by
   intro nz;have n:=right_ne_zero_of_mul nz;have h:=r.mul ((num.mul (a4 i x p.g)).mul (a4 i x f.Q)).deriv;change At4 i x (f.Yj p.g) _ at h;rw[p.jy] at h;have z:=h (mul_ne_zero (pow_ne_zero 2 p.nQ) n);rw[vmul i x (pow_ne_zero _ p.nQ) n,vpow i x p.nQ] at z;rw[vmul i x p.nQ n];unfold base;omega
  exact (hg.add qj) q
 by_cases c:0<v4 i x (loc (Frame.ueZ D))
 .obtain ⟨vt,va,vg⟩:=t c
  have e:=(Frame.uhC i x f c p.qn).1;have j:At4 i x p.J 2:=(p.uBPh i x c).2
  have w:At4 i x (p.g^2*f.E) 4:=
   (((a4 i x p.g).pow 2).mul (a4 i x f.E)).weaken (by omega)
  have y:At4 i x (p.m*p.J^2) 4:=
   ((a40 i x p.m).mul (j.pow 2)).weaken (by omega)
  have s:=((a40 i x (C f.μ)).mul (a4 i x (D.gj 2))).mul (w.add y);rw[<-p.wr_eq] at s;have k:=s (pow_ne_zero 2 q);rw[vpow i x q] at k;omega
 have:=vnn i x p.wr;omega
end Panel
end
section
variable [IsAlgClosed F]
omit [IsAlgClosed F] in
lemma mapD47 (P:K[X]):(P.map i).natDegree=P.natDegree:=
 natDegree_map_eq_of_injective i.injective _
omit [IsAlgClosed F] in
lemma vSum (P:K[X])(s:Finset F):
  (∑ x∈s,v4 i x P)<=(P.natDegree:ℤ):=by have b:=Int.ofNat_le.mpr (uj9 (P.map i) s);rw[mapD47] at b;simpa only[v4,mult,Nat.cast_sum] using b
lemma vFull (P:K[X])(s:Finset F)(a:(P.map i).roots.toFinset ⊆ s):
  (∑ x∈s,v4 i x P)=(P.natDegree:ℤ):=by have b:=congrArg (fun n:ℕ=> (n:ℤ)) (ujo (P.map i) s a);rw[mapD47] at b;simpa only[v4,mult,Nat.cast_sum] using b
namespace Panel
variable {S:ubh D} {f:Frame S} (p:Panel f)
lemma wr_zero [CharP F 2](i:K →+* F)(a:1000*(cost D:ℤ)+1275*((loc (low D)).natDegree:ℤ)<=317987000+1200*(D.n3:ℤ)):p.wr=0:=by
 by_contra wn
 let A:=loc (Frame.ueZ D);let s:=(((delta S).map i).roots.toFinset ∪ ((loc (off S)).map i).roots.toFinset) ∪ (A.map i).roots.toFinset;have h:=Finset.sum_le_sum (s:=s) (fun x _=> p.wr_cover i x wn)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at h
 rw[vFull i (delta S) s (Finset.subset_union_left.trans Finset.subset_union_left),
   vFull i (loc (off S)) s (Finset.subset_union_right.trans Finset.subset_union_left),
   vFull i A s Finset.subset_union_right] at h
 have ta:A.natDegree=D.n3:=Frame.urk;have k:=p.wr_small a wn;have w:=vSum i p.wr s;omega
end Panel
end
end
section
attribute [local irreducible] Ndom
namespace Twin
variable {S:ubh D} (f:Twin S) {F:Type*} [Field F] (i:K →+* F) (x:F)
lemma vΔ:v4 i x (delta S)=2*v4 i x f.Δ:=by rw[<-f.dd,vpow i x f.dn];norm_num
lemma vR (d:0< v4 i x f.Δ):At4 i x S.R (v4 i x (loc (ueL S))):=by
 intro c
 have g:v4 i x (loc (ueL S))<=1:=by
  have:=vsplit i x S;have:=vnode i x;have:=vnn i x (loc (low D));have:=vnn i x (loc (off S));omega
 by_cases z:0< v4 i x (loc (ueL S))
 .obtain ⟨j,hj,hx⟩:=vloc i x z
  have b:=(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2;have u:=(vroot i x (uiH S)).mp (by rw[f.vΔ];omega)
  rw[hx,veval] at u;have a:=i.injective (u.trans (map_zero i).symm);rw[delta,eval_comp,eval_pow,eval_X] at a;rw[ubh.isU0,U_eval,a,zero_mul,zero_add] at b;have r:=(vroot i x c).mpr (by rw[hx,veval,b,map_zero])
  omega
 have:=vnn i x S.R;omega
lemma vk:At4 i x f.K0 (v4 i x f.Δ+v4 i x f.q1-1):=by rw[K0,Q,f.qd];exact ((a40 i x _).mul (((a4 i x _).mul (a4 i x _)).mul (a40 i x _))).deriv.weaken (by omega)
lemma vz:
  min (4*v4 i x f.Δ-2*v4 i x (loc (ueL S))) (v4 i x f.q1) <=
   v4 i x f.Z0+v4 i x (loc (off S)):=by
 have h:=vnn i x f.Z0;have o:=vnn i x (loc (off S));have g:=vnn i x (loc (ueL S))
 by_cases d:0< v4 i x f.Δ
 case neg=> omega
 have e:f.Δ∣f.r:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[f.dd,f.r2,(uuj S).2.2];exact dvd_mul_right _ _
 have j:At4 i x f.r (v4 i x f.Δ):=fun rn=> vdvd i x rn e
 let k:=min (4*v4 i x f.Δ-2*v4 i x (loc (ueL S))) (v4 i x f.q1)
 have b:At4 i x (f.r*(delta S)^2+f.q*S.R^2)
   (v4 i x f.Δ+2*v4 i x (loc (ueL S))+k):=by
  rw[f.qd];unfold k;have:=f.vΔ i x
  exact ((j.mul ((a4 i x _).pow 2)).weaken (by omega)).add
   ((((a4 i x _).mul (a4 i x _)).mul ((f.vR i x d).pow 2)).weaken (by omega))
 rw[f.za] at b;have a:=pow_ne_zero 2 (udS (ueL S));have c:=b (mul_ne_zero (mul_ne_zero (mul_ne_zero f.dn a) (udS _)) f.zn)
 rw[vmul i x (mul_ne_zero (mul_ne_zero f.dn a) (udS _)) f.zn,
  vmul i x (mul_ne_zero f.dn a) (udS _),vmul i x f.dn a,vpow i x (udS _)] at c
 unfold k at c;omega
lemma vb:
  min (v4 i x f.q1+v4 i x f.Z0) (4*v4 i x f.Δ+3*v4 i x (loc (off S))) <=
   v4 i x (loc (off S))+2*v4 i x f.B:=by
 have g:=(vtri i x (mul_ne_zero (udS _) (pow_ne_zero 2 f.Bn))
  (mul_ne_zero f.q1n f.zn)
  (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (uiH S)) (pow_ne_zero 3 (udS _))) f.cn)
  f.bz).1
 rw[vmul i x (udS _) (pow_ne_zero _ f.Bn),vpow i x f.Bn,
  vmul i x f.q1n f.zn,vmul i x (mul_ne_zero (pow_ne_zero _ (uiH S)) (pow_ne_zero _ (udS _))) f.cn,
  vmul i x (pow_ne_zero _ (uiH S)) (pow_ne_zero _ (udS _)),
  vpow i x (uiH S),f.vΔ,vpow i x (udS _)] at g
 have:=vnn i x f.C0;omega
end Twin
namespace Frame
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
lemma u5U {S:ubh D}(e:D.gj 1≠0)(j:I)(b:x=i (BinaryIRSProfile.domain j))(m:3<= D.k j):
  At4 i x (S.R+delta S*C (D.y j)) (v4 i x (loc (ueL S))) /\
  At4 i x (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0) 5 /\
  3<= v4 i x (D.gj 1)/\1<= v4 i x (D.gj 2):=by
 let ℓ:=X-C (BinaryIRSProfile.domain j);have c:ℓ≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x ℓ:=by
  apply (vroot i x c).mpr;rw[b,veval];simp[ℓ]
 have a (n:ℕ) (g:K[X]) (d:ℓ^n∣g):At4 i x g (n:ℤ):=by
  intro f;have:=vdvd i x f d;rw[vpow i x c] at this;exact (le_mul_of_one_le_right (Int.natCast_nonneg n) lt).trans this
 refine ⟨?_,a 5 _ ((pow_dvd_pow _ (by omega:5<=2*D.k j-1)).trans (recv47 D j)),
   a 3 _ ((pow_dvd_pow _ (by omega:3<=2*D.k j-3)).trans
    (ujA.ul2 (D:=D) j)) e,
   a 1 _ ((pow_dvd_pow _ (by omega:1<=2*D.k j-5)).trans (D.utB j)) D.ucc⟩
 intro l
 by_cases h:0< v4 i x (loc (ueL S))
 case neg=> have:=vnn i x (S.R+delta S*C (D.y j));omega
 obtain ⟨k,hk,hx⟩:=vloc i x h;have o:k=j:=BinaryIRSProfile.domain.injective (i.injective (hx.symm.trans b));subst k;have val:=uvu S (Finset.mem_filter.mp hk).1
 have y:0< v4 i x (S.R+delta S*C (D.y j)):=by
  apply (vroot i x l).mpr;rw[b,veval,eval_add,eval_mul,eval_C,val];simp[delta,CharTwo.add_self_eq_zero]
 have:=vnode i x;have:=vsplit i x S;have:=vnn i x (loc (low D));have:=vnn i x (loc (off S));omega
end Frame
private lemma uD0d {h o d r z b p a e c v:ℤ}(hg:0<=h)(oo:0<=o)(y:0<=d)(rr:0<=r)(ze:0<=z)(n:0<=b)(pp:0<=p)(s:h+o<=1)(za:min (4*d-2*h) r<=z+o)(m:min (r+z) (4*d+3*o)<=o+2*b)(pn:min (d+(d+r-1)) (a+b+c)<=p)(pv:r+min b (o+z+(d+r-1))<=3*d+4*o+p)(x:r+z<=4*d+3*o+c+1)(w:0<=c)(l:0<=a)(en:0<=e)(k:min (2*(2*o+d+b-1)) (h+o)<=a+e)(j:0<v->v=1/\3<=e/\1<=a/\(e = 3 -> o = 0/\1<=d+b/\d+b<=2/\2<=d+r)): r+4*v<=p+2*o+e:=by
 have ub:r<=p+2*o+1:=by
  by_cases f:d=0
  .lia
  by_cases q:r<=2*d
  .lia
  lia
 by_cases t:0<v
 .obtain ⟨ht,he,ha,slot⟩:=j t
  by_cases i:e=3
  .obtain ⟨oo1,lo,hi,dq⟩:=slot i
   by_cases f:d=0
   .lia
   lia
  by_cases f:d=0
  .lia
  by_cases q:r<=2*d<;>lia
 by_cases g:0<e
 .lia
 by_cases f:d=0
 .lia
 by_cases q:r<=2*d
 .lia
 lia
namespace Twin
variable {S:ubh D}
private lemma uDjd (f:Twin S)(y:K):
  op (D.gj 2) f.κ (Ndom*(D.gj 1*(S.R+delta S*C y)^2+
   (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)) =
    loc (ueL S)^4*f.E:=by
 obtain ⟨Δ,hd⟩:=(uiP _).mp
  (show (delta S).derivative=0 from uif _)
 have a:Δ^2=delta S:=hd.symm;rw[<-f.oe];unfold OpSite;change _=op _ _ (Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
 rw[show Ndom*(D.gj 1*(S.R+delta S*C y)^2+
     (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2) =
    Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(Δ*C y)^4*(D.gj 2*Ndom) by
      rw[add_pow_char _ _ 2,<-a];linear_combination Ndom*D.gj 1*(C y)^2*Δ^4*CharTwo.two_eq_zero (R:=K[X]),
   op_add,ukk _ _ _ _ (ufG _) (uku _),
   op_aM _ _ _ f.mh,mul_zero,add_zero]
variable {S:ubh D} (f:Twin S) {F:Type*} [Field F] (i:K →+* F) (x:F)
lemma uBPg (a:0<v4 i x (loc (Frame.ueZ D))):
    1<=v4 i x (D.gj 2):=by
 obtain ⟨j,hj,hx⟩:=vloc i x a;have d:3<=D.k j:=(Finset.mem_filter.mp hj).2;let L:=X-C (BinaryIRSProfile.domain j)
 have b:L∣D.gj 2:=by
  rw[<-pow_one L];exact (pow_dvd_pow _ (by omega:1<=2*D.k j-5)).trans (D.utB j)
 have c:L≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x L:=by
  apply (vroot i x c).mpr;rw[hx,veval];simp[L]
 have h:=vdvd i x D.ucc b;omega
lemma tE60 (c:0<v4 i x (loc (Frame.ueZ D))):
 3<=v4 i x f.E:=by
 obtain ⟨j,hj,hx⟩:=vloc i x c;have d:3<=D.k j:=(Finset.mem_filter.mp hj).2;let L:=X-C (BinaryIRSProfile.domain j);have b:L≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x L:=by
  apply (vroot i x b).mpr;rw[hx,veval];simp[L]
 have h:=uAvw S f.κ f.mh j d;rw[f.oe] at h;have a:=vdvd i x (mul_ne_zero (pow_ne_zero 4 (udS _)) f.en) h;rw[vpow i x b,vmul i x (pow_ne_zero 4 (udS _)) f.en,vpow i x (udS _)] at a;have m:=vnode i x;have n:=vsplit i x S;have o:=vnn i x (loc (low D));have p:=vnn i x (loc (off S))
 by_cases g:j∈ueL S
 .rw[if_pos g] at a;norm_num at a;omega
 .have q:v4 i x (loc (ueL S))<=0:=by
   by_contra! hh
   obtain ⟨k,hk,e⟩:=vloc i x hh;have l:k=j:=BinaryIRSProfile.domain.injective (i.injective (e.symm.trans hx));exact g (l ▸ hk)
  rw[if_neg g] at a;norm_num at a;omega
theorem dc60 (nz:f.C0.derivative≠0):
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
 rw[vmul i x (mul_ne_zero (mul_ne_zero dn ln) onz) nz,vmul i x (mul_ne_zero dn ln) onz,
    vmul i x dn ln,vpow i x (uiH _),vpow i x (udS _),vpow i x (udS _),f.vΔ] at q
 norm_num at q
 omega
lemma pell60:
 min (2*(2*v4 i x (loc (off S))+v4 i x f.Δ+v4 i x f.B-1))
    (v4 i x (loc (ueL S))+v4 i x (loc (off S)))<=v4 i x (D.gj 2)+v4 i x f.E:=by
 have a:At4 i x f.H (2*v4 i x (loc (off S))+v4 i x f.Δ+v4 i x f.B-1):=by
  rw[H];exact (((a4 i x _).pow 2).mul ((((a40 i x _).mul (a4 i x _)).mul (a40 i x _)).mul (a4 i x _)).deriv).weaken (by omega)
 have h:=a f.Hn
 have t:=(vtri i x (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en)
  (pow_ne_zero 2 f.Hn) (mul_ne_zero ndomN (pow_ne_zero 2 f.Jn)) f.Hsq).1
 rw[vmul i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en,
  vmul i x (C_ne_zero.mpr f.mn) D.ucc,vconst,vpow i x f.Hn,
  vmul i x ndomN (pow_ne_zero _ f.Jn),vpow i x f.Jn] at t
 have:=vnn i x f.J;have:=vsplit i x S;have:=vnn i x (loc (low D));norm_num at t;omega
private lemma uAm7 [CharP F 2](e:0<v4 i x (loc (Frame.ueZ D)))(te:v4 i x f.E=3):
    v4 i x (loc (off S))=0 /\
    1<=v4 i x f.Δ+v4 i x f.B /\ v4 i x f.Δ+v4 i x f.B<=2 /\
    2<=v4 i x f.Δ+v4 i x f.q1:=by
 obtain ⟨nv,tv⟩:=Frame.ukH i x e
 have p:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero ndomN f.m0)
 obtain ⟨j,hj,hx⟩:=vloc i x e;obtain ⟨r,c,b,a⟩:=Frame.u5U (S:=S) i x p j hx (Finset.mem_filter.mp hj).2
 let P:=Ndom*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have k:op (D.gj 2) f.κ P=loc (ueL S)^4*f.E:=f.uDjd (D.y j)
 have l:op (D.gj 2) f.κ P≠0:=by
  rw[k];exact mul_ne_zero (pow_ne_zero _ (udS _)) f.en
 have w:P≠0:=by intro z;simp[z,op] at l
 have va:=vnn i x (loc (low D));have vb:=vnn i x (loc (off S));have vc:=vnn i x (loc (ueL S));have vs:=vsplit i x S
 have vj:4+2*v4 i x (loc (ueL S))<=v4 i x P:=by
  have o:=(a4 i x (D.gj 1)).mul (r.pow 2);have q:=c.mul ((a40 i x (delta S)).pow 2);have s:=((a4 i x Ndom).mul ((o.weaken (min_le_left _ _)).add (q.weaken (min_le_right _ _)))) w;unfold P;norm_num at s;omega
 have vo:=vop i x (D.gj 2) f.κ P l;have g:=congrArg (v4 i x) k;rw[vmul i x (pow_ne_zero _ (udS _)) f.en,vpow i x (udS _)] at g;norm_num at g;have n:v4 i x (D.gj 2)=1:=by omega
 have ol:v4 i x (loc (off S))=0:=by omega
 have ll:v4 i x (loc (low D))=0:=by omega
 have qq:2<=v4 i x f.Δ+v4 i x f.q1:=by
  have t:=((a4 i x (D.gj 2)).mul (a4 i x (D.gj 1))).deriv;rw[<-f.q2] at t;have v:=t (pow_ne_zero 2 f.qn);rw[vpow i x f.qn,f.qd,vmul i x f.dn f.q1n] at v;norm_num at v;omega
 have h:v4 i x f.H=2:=by
  have t:=(vtri i x (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en)
   (pow_ne_zero 2 f.Hn) (mul_ne_zero ndomN (pow_ne_zero 2 f.Jn)) f.Hsq).2
  rw[vmul i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en,
   vmul i x (C_ne_zero.mpr f.mn) D.ucc,vconst,vpow i x f.Hn,
   vmul i x ndomN (pow_ne_zero _ f.Jn),vpow i x f.Jn] at t
  norm_num at t;omega
 let W:=D.gj 2*f.Δ*loc (low D)*f.B;have m:W≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero D.ucc f.dn) (udS _)) f.Bn;have d:W.derivative≠0:=right_ne_zero_of_mul (show loc (off S)^2*W.derivative≠0 from f.Hn)
 have hW:v4 i x W.derivative=2:=by
  change v4 i x (loc (off S)^2*W.derivative)=2 at h;rw[vmul i x (pow_ne_zero _ (udS _)) d,vpow i x (udS _)] at h;omega
 have wv:v4 i x W=1+v4 i x f.Δ+v4 i x f.B:=by
  unfold W
  rw[vmul i x (mul_ne_zero (mul_ne_zero D.ucc f.dn) (udS _)) f.Bn,
   vmul i x (mul_ne_zero D.ucc f.dn) (udS _),vmul i x D.ucc f.dn,n,ll]
  omega
 have ab:=vnn i x f.Δ;have aa:=vnn i x f.B
 have ac:1<v4 i x W:=(vtwo i x m).mpr
   ⟨(vroot i x m).mp (by omega),(vroot i x d).mp (by omega)⟩
 have deg:=(a4 i x W).deriv d;omega
lemma vlocal [CharP F 2](k:f.C0.derivative≠0)(e:f.V≠0):
  v4 i x f.q1+4*v4 i x (loc (Frame.ueZ D))<=v4 i x f.V+2*v4 i x (loc (off S))+v4 i x f.E:=by
 have g:=vnn i x (loc (ueL S));have o:=vnn i x (loc (off S));have r:=vnn i x f.q1;have b:=vnn i x f.B;have z:=vnn i x f.Z0;have p:=vnn i x f.V;have d:=vnn i x f.Δ
 have s:v4 i x (loc (ueL S))+v4 i x (loc (off S))<=1:=by
  have:=vsplit i x S;have:=vnode i x;have:=vnn i x (loc (low D));omega
 have l:min (v4 i x f.Δ+(v4 i x f.Δ+v4 i x f.q1-1))
   (v4 i x (D.gj 2)+v4 i x f.B+v4 i x f.C0.derivative)<=v4 i x f.V:=by
  have c:=((a4 i x f.Δ).mul (a40 i x f.C0)).mul (f.vk i x);have j:=((a40 i x (C f.γ)).mul (a4 i x (D.gj 2))).mul (a40 i x (loc (low D)));have h:=(j.mul (a4 i x f.B)).mul (a4 i x f.C0.derivative);exact ((c.weaken (by omega)).add (h.weaken (by omega))) e
 have m:v4 i x f.q1+min (v4 i x f.B) (v4 i x (loc (off S))+v4 i x f.Z0+(v4 i x f.Δ+v4 i x f.q1-1)) <=
   3*v4 i x f.Δ+4*v4 i x (loc (off S))+v4 i x f.V:=by
  have a:=(a4 i x f.B).mul (a40 i x f.W);have u:=((a4 i x (loc (off S))).mul (a4 i x f.Z0)).mul (f.vk i x);have v:=mul_ne_zero (mul_ne_zero (pow_ne_zero 3 f.dn) (pow_ne_zero 4 (udS (off S)))) e
  have h:At4 i x (f.Δ^3*loc (off S)^4*f.V)
    (v4 i x f.q1+min (v4 i x f.B) (v4 i x (loc (off S))+v4 i x f.Z0+(v4 i x f.Δ+v4 i x f.q1-1))):=by
   rw[f.price];exact (a4 i x f.q1).mul ((a.weaken (by omega)).add (u.weaken (by omega)))
  have n:=h v
  rw[vmul i x (mul_ne_zero (pow_ne_zero _ f.dn) (pow_ne_zero _ (udS _))) e,
    vmul i x (pow_ne_zero _ f.dn) (pow_ne_zero _ (udS _)),
    vpow i x f.dn,vpow i x (udS _)] at n
  omega
 exact uD0d g o d r z b p s (f.vz i x) (f.vb i x) l m (f.dc60 i x k)
   (vnn i x _) (vnn i x _) (vnn i x _) (f.pell60 i x)
   (fun hit=>⟨(Frame.ukH i x hit).2,f.tE60 i x hit,uBPg i x hit,f.uAm7 i x hit⟩)
end Twin
section
namespace Twin
variable {S:ubh D} (f:Twin S)
lemma uBQ8 (a:f.C0.derivative≠0):
  3*(delta S).natDegree+2*(loc (low D)).natDegree+4*(loc (off S)).natDegree+f.C0.derivative.natDegree <=
  f.Q.natDegree+f.Y.natDegree:=by
 have v:=u2j f.Q f.Y;have d:=pow_ne_zero 3 (uiH S);have l:=pow_ne_zero 2 (udS (low D));have o:=pow_ne_zero 4 (udS (off S))
 rw[f.YQ,natDegree_mul (mul_ne_zero (mul_ne_zero d l) o) a,natDegree_mul (mul_ne_zero d l) o,
  natDegree_mul d l,natDegree_pow,natDegree_pow,natDegree_pow] at v
 omega
lemma degV:
  f.V.natDegree<= max (f.Δ.natDegree+f.C0.natDegree+f.K0.natDegree)
   (cost D+(loc (low D)).natDegree+f.B.natDegree+f.C0.derivative.natDegree):=by unfold V;apply (natDegree_add_le _ _).trans;apply max_le_max;{exact natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)};{have d:=(degABC D).1;have a:=(natDegree_mul_le (p:=C f.γ) (q:=D.gj 2));rw[natDegree_C] at a;refine natDegree_mul_le.trans (Nat.add_le_add ?_ le_rfl);apply natDegree_mul_le.trans;exact Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (a.trans (by omega)) le_rfl)) le_rfl}
lemma degB:
  (loc (off S)).natDegree+2*f.B.natDegree<=
   max (f.q1.natDegree+f.Z0.natDegree) (2*(delta S).natDegree+3*(loc (off S)).natDegree+f.C0.natDegree):=by
 have v:=natDegree_add_le (f.q1*f.Z0) ((delta S)^2*loc (off S)^3*f.C0);rw[<-f.bz,natDegree_mul (udS _) (pow_ne_zero _ f.Bn),natDegree_pow] at v;have d:=pow_ne_zero 2 (uiH S);have o:=pow_ne_zero 3 (udS (off S))
 rw[natDegree_mul f.q1n f.zn,natDegree_mul (mul_ne_zero d o) f.cn,natDegree_mul d o,
  natDegree_pow,natDegree_pow] at v
 exact v
end Twin
end
namespace Twin
variable {S:ubh D} (f:Twin S)
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
private lemma uBdf {h o d r z b p a c w v:ℤ}(hn:0<=h)(on:0<=o)(y:0<=d)(rn:0<=r)(zn:0<=z)(n:0<=b)(pn:0<=p)(wn:0<=w)(l:0<=a)(t:0<=c)(vn:0<=v)(vx:v<=1)(s:h+o<=1)(za:min (4*d-2*h) r<=z+o)(m:min (r+z) (4*d+3*o)<=o+2*b)(x:r+z<=4*d+3*o+c+1)(k:a=0 -> 0<h+o -> 0<r -> 1<=w)(f:0<v -> 1<=a /\ 2<=w /\ 2<=d+r)(g:min (d+(d+r+v-1)) (a+b+c)<=p)(i:r+min (b+w) (o+z+(d+r+v-1))<=3*d+4*o+p):
 r+v<=p+2*o:=by
 by_cases j:v=1
 .obtain ⟨va,ww,dr⟩:=f (by lia)
  by_cases e:d=0
  .lia
  by_cases q:r<=2*d
  .lia
  lia
 by_cases e:d=0
 .lia
 by_cases q:r<=2*d
 .lia
 lia
lemma uBFy:f.W^2=C f.μ*(f.m*f.E).derivative:=by apply mul_left_cancel₀ (pow_ne_zero 2 D.ucc);rw[<-mul_pow,<-f.PW,f.Psq];ring
private lemma uD1E (n m:ℤ)(c:n<=v4 i x f.m)(b:2*m<=n+v4 i x f.E-1):At4 i x f.W m:=by intro a;have d:=((a40 i x (C f.μ)).mul (((a4 i x f.m).mul (a4 i x f.E)).deriv));rw[<-f.uBFy] at d;have u:=d (pow_ne_zero 2 a);rw[vpow i x a] at u;omega
private lemma uAXs [CharP F 2](c:0<v4 i x (loc (Frame.ueZ D))):
 1<=v4 i x (D.gj 2) /\ 1<=v4 i x f.g /\ 2<=v4 i x f.Δ+v4 i x f.q1 /\ At4 i x f.W 2:=by
 have d:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
   rw[f.mm];exact mul_ne_zero ndomN f.m0)
 obtain ⟨j,hj,hx⟩:=vloc i x c;obtain ⟨_,_,b,a⟩:=Frame.u5U (S:=S) i x d j hx (Finset.mem_filter.mp hj).2;have e:=congrArg (v4 i x) f.mm
 rw[vmul i x d (pow_ne_zero _ (udS _)),vpow i x (udS _),
  vmul i x ndomN f.m0] at e
 have n:=(Frame.ukH i x c).1;have l:=vnn i x (loc (low D));have m:2<=v4 i x f.m:=by omega
 refine ⟨a,?_,?_,f.uD1E i x 2 2 m (by have:=f.tE60 i x c;omega)⟩
 .have h:=((a4 i x (D.gj 2)).mul (a4 i x f.m)).deriv
  rw[<-f.gg] at h;have k:=h (pow_ne_zero 2 f.gn);rw[vpow i x f.gn] at k;omega
 .have t:=((a4 i x (D.gj 2)).mul (a4 i x (D.gj 1))).deriv
  rw[<-f.q2] at t;have u:=t (pow_ne_zero 2 f.qn);rw[vpow i x f.qn,f.qd,vmul i x f.dn f.q1n] at u;omega
private lemma uCdJ (l:0<v4 i x f.E)(k:v4 i x (D.gj 2)=0)(n:0<v4 i x (loc (ueL S))+v4 i x (loc (off S)))(p:0<v4 i x f.q1):
 At4 i x f.W 1:=by
 have u:1<=v4 i x Ndom:=by
  have:=vsplit i x S;have:=vnn i x (loc (low D));omega
 have o:v4 i x f.Q>=1:=by
  rw[Q,f.qd,vmul i x (mul_ne_zero f.dn f.q1n) (udS _),vmul i x f.dn f.q1n];have:=vnn i x f.Δ;have:=vnn i x (loc (low D));omega
 have m:1<=v4 i x f.m:=by
  have j:C f.μ*D.gj 2*f.m=f.Q^2+Ndom*f.g^2:=by
   rw[f.Qsq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have c:=((a4 i x f.Q).pow 2).weaken (show (1:ℤ)<=_ by omega)
  have e:=((a4 i x Ndom).mul (a40 i x (f.g^2))).weaken (show (1:ℤ)<=_ by omega)
  have a:=c.add e;rw[<-j] at a;have h:=a (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.m0)
  rw[vmul i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.m0,
    vmul i x (C_ne_zero.mpr f.mn) D.ucc,vconst] at h
  omega
 intro b;have d:=((a40 i x (C f.μ)).mul (((a4 i x f.m).mul (a4 i x f.E)).deriv));rw[<-f.uBFy] at d;have s:=d (pow_ne_zero 2 b);rw[vpow i x b] at s;omega
lemma uBP5 [CharP F 2](nz:f.C0.derivative≠0)(l:f.V≠0):
  v4 i x f.q1+v4 i x (loc (Frame.ueZ D))<=v4 i x f.V+2*v4 i x (loc (off S)):=by
 have g:=vnn i x (loc (ueL S));have o:=vnn i x (loc (off S));have r:=vnn i x f.q1;have b:=vnn i x f.B;have z:=vnn i x f.Z0;have p:=vnn i x f.V;have d:=vnn i x f.Δ
 have s:v4 i x (loc (ueL S))+v4 i x (loc (off S))<=1:=by
  have:=vsplit i x S;have:=vnode i x;have:=vnn i x (loc (low D));omega
 let j:=v4 i x (loc (Frame.ueZ D));have t:0<=j:=vnn i x (loc (Frame.ueZ D))
 have tx:j<=1:=by
  by_cases e:0<j
  .exact le_of_eq (Frame.ukH (D:=D) i x e).2
  omega
 by_cases ep:0<v4 i x f.E
 case neg=>
  have ab:=f.vlocal i x nz l;change 0<=v4 i x (loc (Frame.ueZ D)) at t;clear*-ep t ab;omega
 have ex:∃w:ℤ,0<=w /\ At4 i x f.W w /\
   (v4 i x (D.gj 2)=0 -> 0<v4 i x (loc (ueL S))+v4 i x (loc (off S)) -> 0<v4 i x f.q1 -> 1<=w) /\
   (0<j -> 1<=v4 i x (D.gj 2) /\ 2<=w /\ 2<=v4 i x f.Δ+v4 i x f.q1):=by
  by_cases k:0<j
  .have m:=f.uAXs i x k
   exact ⟨2,by decide,m.2.2.2,fun _ _ _=>by decide,fun _=>⟨m.1,le_rfl,m.2.2.1⟩⟩
  by_cases y:1<=v4 i x f.W \/ f.W=0
  .exact ⟨1,by decide,fun n=>y.resolve_right n,fun _ _ _=>le_rfl,fun q=>False.elim (k q)⟩
  refine ⟨0,le_rfl,a40 i x _,?_,fun q=>False.elim (k q)⟩
  intro aa ho rr;exact False.elim (y (.inl (f.uCdJ i x ep aa ho rr (fun a=>y (.inr a)))))
 obtain ⟨w,wn,wpay,ordinary,triple⟩:=ex
 have vk:At4 i x f.K0 (v4 i x f.Δ+v4 i x f.q1+j-1):=by
  have gn:j<=v4 i x f.g:=by
   by_cases k:0<j
   .exact tx.trans (f.uAXs i x k).2.1
   have:=vnn i x f.g;omega
  rw[K0,Q,f.qd];exact ((a4 i x f.g).mul (((a4 i x f.Δ).mul (a4 i x f.q1)).mul (a40 i x (loc (low D))))).deriv.weaken (by clear*-gn;omega)
 have pn:min (v4 i x f.Δ+(v4 i x f.Δ+v4 i x f.q1+j-1))
   (v4 i x (D.gj 2)+v4 i x f.B+v4 i x f.C0.derivative)<=v4 i x f.V:=by
  have c:=((a4 i x f.Δ).mul (a40 i x f.C0)).mul vk;have f0:=((a40 i x (C f.γ)).mul (a4 i x (D.gj 2))).mul (a40 i x (loc (low D)));have h:=(f0.mul (a4 i x f.B)).mul (a4 i x f.C0.derivative);simp only[zero_add,add_zero] at c h;exact ((c.weaken (min_le_left _ _)).add (h.weaken (min_le_right _ _))) l
 have pv:v4 i x f.q1+min (v4 i x f.B+w) (v4 i x (loc (off S))+v4 i x f.Z0+(v4 i x f.Δ+v4 i x f.q1+j-1)) <=
   3*v4 i x f.Δ+4*v4 i x (loc (off S))+v4 i x f.V:=by
  have a:=(a4 i x f.B).mul wpay;have u:=((a4 i x (loc (off S))).mul (a4 i x f.Z0)).mul vk;have v:=mul_ne_zero (mul_ne_zero (pow_ne_zero 3 f.dn) (pow_ne_zero 4 (udS (off S)))) l
  have h:At4 i x (f.Δ^3*loc (off S)^4*f.V)
    (v4 i x f.q1+min (v4 i x f.B+w) (v4 i x (loc (off S))+v4 i x f.Z0+(v4 i x f.Δ+v4 i x f.q1+j-1))):=by
   rw[f.price];exact (a4 i x f.q1).mul ((a.weaken (min_le_left _ _)).add (u.weaken (min_le_right _ _)))
  have n:=h v
  rw[vmul i x (mul_ne_zero (pow_ne_zero _ f.dn) (pow_ne_zero _ (udS _))) l,
    vmul i x (pow_ne_zero _ f.dn) (pow_ne_zero _ (udS _)),
    vpow i x f.dn,vpow i x (udS _)] at n
  clear*-n;omega
 exact uBdf g o d r z b p wn (vnn i x (D.gj 2)) (vnn i x f.C0.derivative) t tx s (f.vz i x) (f.vb i x)
   (f.dc60 i x nz) ordinary triple pn pv
lemma Vlo73 [CharP F 2] [IsAlgClosed F](i:K →+* F)(a:f.C0.derivative≠0)(b:f.V≠0):
  f.q1.natDegree+D.n3<=f.V.natDegree+2*(loc (off S)).natDegree:=by
 let s:=(f.q1.map i).roots.toFinset ∪ ((loc (Frame.ueZ D)).map i).roots.toFinset;have h:=Finset.sum_le_sum (s:=s) (fun x _=> f.uBP5 i x a b)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at h
 rw[vFull i f.q1 s Finset.subset_union_left,
   vFull i (loc (Frame.ueZ D)) s Finset.subset_union_right,Frame.urk] at h
 have p:=vSum i f.V s;have z:=vSum i f.E s;have o:=vSum i (loc (off S)) s;omega
private lemma uBSm {t l v d u T e c z b g q r R k p y h j:ℕ}(cap:Caps t l v (2*d:ℕ) u T e)(f:c+2*d+2*u+T+5<=2*t+2*l)(zd:2*z+2097158<=2*t+3*(2*d+T)+4*l+2*u)(qq:q+l=1048576+g)(i:q=d+r)(x:R<=2*d+1048575+T)(w:k<= g+t+l)(rr:y<=3145725+t)(o:h+l+u=2097152)(za:d+2*h+u+z<= max (y+4*d) (q+2*R))(n:j<=c)(m:6*d+2*l+4*u+j<= q+l+(d+l+u+z))(bb:u+2*b<= max (r+z) (4*d+3*u+c))(vp:p<= max (d+c+k) (t+l+b+j)):p+2*u+1048581<=r+3*t+4*l:=by
 rcases cap with ⟨t0,l0,v0,D0,u0,T0,hg,sh,sr,rw⟩;rcases le_max_iff.mp vp with a|a
 .have s:=qq
  zify at f zd s i w a ⊢
  push_cast at D0 sr rw
  linarith only[l0,T0,hg,f,zd,i,w,s,a]
 rcases le_max_iff.mp za with az|az<;>rcases le_max_iff.mp bb with ab|ab
 all_goals
  zify at f zd i rr x o n m a az ab ⊢
  push_cast at D0 sr rw
  linarith only[l0,T0,hg,f,zd,i,rr,x,n,m,o,a,az,ab]
theorem uAov (nz:f.C0.derivative≠0):
  f.V.natDegree+2*(loc (off S)).natDegree+1048581<=f.q1.natDegree+3*cost D+4*(loc (low D)).natDegree:=by
 have qq:f.Q.natDegree=f.q.natDegree+(loc (low D)).natDegree:=by
  rw[Q,natDegree_mul f.qn (udS _)]
 have qr:f.q.natDegree=f.Δ.natDegree+f.q1.natDegree:=by rw[f.qd,natDegree_mul f.dn f.q1n]
 have dd:(delta S).natDegree=2*f.Δ.natDegree:=by rw[<-f.dd,natDegree_pow]
 have h:(loc (ueL S)).natDegree+(loc (low D)).natDegree+
   (loc (off S)).natDegree=2097152:=by rw[loc_deg,loc_deg,loc_deg];have:=loc_sum S;omega
 have rd:f.r.natDegree<=3145725+cost D:=by
  have r:=u2j (D.gj 1) (D.gj 0)
  rw[<-f.r2,natDegree_pow] at r
  have a:=(degABC D).2
  norm_num[wY] at a
  omega
 have z:=f.za_deg
 have b:=f.degB
 have ca:=f.cap
 have dc:=f.cd
 have dz:=f.zd
 have v:=f.uBQ8 nz
 have y:f.Y.natDegree=f.Δ.natDegree+(loc (low D)).natDegree+(loc (off S)).natDegree+f.Z0.natDegree:=by
  rw[«Y»,natDegree_mul (mul_ne_zero (mul_ne_zero f.dn (udS _)) (udS _)) f.zn,
   natDegree_mul (mul_ne_zero f.dn (udS _)) (udS _),natDegree_mul f.dn (udS _)]
 rw[dd] at z b ca dc dz v
 rw[qq] at v
 have r:S.R.natDegree<=2*f.Δ.natDegree+1048575+over47 S:=by
  unfold over47;rw[dd];norm_num[wY];clear * - f;omega
 rw[y,show 3*(2*f.Δ.natDegree)=6*f.Δ.natDegree by ring] at v
 rw[show 2*(2*f.Δ.natDegree)=4*f.Δ.natDegree by ring] at z b
 exact uBSm ca dc dz (qq.symm.trans (f.deg_Q f.gn)) qr r f.degK0 rd h z ((natDegree_derivative_le _).trans (Nat.sub_le _ _)) v b f.degV
lemma uBSo (a:f.C0.derivative≠0)(b:f.V≠0):
 1048581+D.n3<=3*cost D+4*(loc (low D)).natDegree:=by have h:=f.Vlo73 (algebraMap K (AlgebraicClosure K)) a b;have g:=f.uAov a;omega
open ujA
private lemma uDc1 {F:Type*} [Field F](f:BiPoly F)(x y:F)(j:ℕ):
  ((taylor (C y) f).coeff j).comp (C x+X)=(shiftBi x y f).coeff j:=by
 let a:=compRingHom (C x+X)
 have b:(X+C (C y):BiPoly F).map a=C (C y)+X:=by
  rw[Polynomial.map_add,Polynomial.map_X,Polynomial.map_C];change X+C ((C y).comp (C x+X))=C (C y)+X;rw[C_comp,add_comm]
 have e:(taylor (C y) f).map a=shiftBi x y f:=by
  rw[taylor_apply,Polynomial.map_comp,b]
  rfl
 have h:=congrArg (fun p:BiPoly F=> p.coeff j) e
 rw[coeff_map] at h;exact h
private lemma u5W (D:ubN)(y:K):
  (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y /\
  (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y:=by
 have a (j:ℕ):(taylor (C y) D.f0).coeff j=(shiftBi 0 y D.f0).coeff j:=by
  have e:=uDc1 D.f0 0 y j;simpa only[map_zero,zero_add,comp_X] using e
 rw[a 2,a 4,D.uwD,Fin.sum_univ_three]
 constructor <;>
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] <;>
  norm_num[ulj,ubN.A0sh,ubN.Bsh,add_comp,mul_comp,C_comp]<;>ring
private lemma uDgm [CharP F 2](m:0<v4 i x (loc (Frame.ueZ D)))(te:v4 i x f.E=3): v4 i x f.Δ=0:=by
 obtain ⟨oo,_,db,qq⟩:=f.uAm7 i x m te;have z0:=vnn i x f.Δ
 by_contra nd
 obtain ⟨nr,lr⟩:=dR_mul i x S (by rw[f.vΔ];omega)
 obtain ⟨j,hj,hx⟩:=vloc i x m;have jk:3<=D.k j:=(Finset.mem_filter.mp hj).2;let y:=C (D.y j);let A:=(taylor y D.f0).coeff 2;let B:=(taylor y D.f0).coeff 4
 have r:f.q1^2*S.R=D.gj 2*A+D.gj 1*B+f.q^2*y:=by
  have p (n:Fin 3): (D.gj n).derivative*S.R+D.gj n*S.R.derivative=
      delta S*(D.Pj n).comp (X^2):=by rw[<-derivative_mul];exact uk2 S n
  have e:f.q1^2*S.R=D.gj 2*(D.Pj 1).comp (X^2)+D.gj 1*(D.Pj 2).comp (X^2):=by
   apply mul_left_cancel₀ (uiH S);rw[<-mul_assoc,<-f.dd,<-mul_pow,<-f.qd,f.q2,derivative_mul,f.dd]
   linear_combination (D.gj 1)*(p 2)+(D.gj 2)*(p 1)-
     D.gj 2*D.gj 1*S.R.derivative*CharTwo.two_eq_zero (R:=K[X])
  unfold A B y
  rw[e,(u5W D (D.y j)).1,(u5W D (D.y j)).2,
   f.q2,derivative_mul]
  linear_combination -(D.gj 2*(D.gj 1).derivative+D.gj 1*(D.gj 2).derivative)*C (D.y j)*CharTwo.two_eq_zero (R:=K[X])
 have z:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
   rw[f.mm];exact mul_ne_zero ndomN f.m0)
 obtain ⟨_,_,b,a⟩:=Frame.u5U (S:=S) i x z j hx jk;let l:=X-C (BinaryIRSProfile.domain j);have o:l≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x l:=by
  apply (vroot i x o).mpr;rw[hx,veval];simp[l]
 have h (n:ℕ) (g:K[X]) (d:l^n∣g):At4 i x g (n:ℤ):=by
  intro gn;have:=vdvd i x gn d;rw[vpow i x o] at this;exact (le_mul_of_one_le_right (Int.natCast_nonneg n) lt).trans this
 have v:=h 4 A ((pow_dvd_pow _ (by omega:4<=2*D.k j-2)).trans
  (u7s (D:=D) j 2 (.inr (.inl rfl))))
 have w:=h 2 B ((pow_dvd_pow _ (by omega:2<=2*D.k j-4)).trans
  (u7s (D:=D) j 4 (.inr (.inr rfl))))
 have val:At4 i x (f.q1^2*S.R) 4:=by
  rw[r];have l1:At4 i x (D.gj 2*A) 4:=((a4 i x _).mul v).weaken (by omega)
  have l2:At4 i x (D.gj 1*B) 4:=((a4 i x _).mul w).weaken (by omega)
  have l3:At4 i x (f.q^2*y) 4:=by
   rw[f.qd];exact ((((a4 i x _).mul (a4 i x _)).pow 2).mul (a40 i x _)).weaken (by omega)
  exact (l1.add l2).add l3
 have c:=val (mul_ne_zero (pow_ne_zero 2 f.q1n) nr);rw[vmul i x (pow_ne_zero _ f.q1n) nr,vpow i x f.q1n] at c
 have bound:v4 i x (loc (ueL S))<=1:=by
  have:=vnode i x;have:=vsplit i x S;have:=vnn i x (loc (low D));omega
 have t:=f.vz i x;have s:=f.vb i x;clear*-t s c lr oo db nd z0 bound;omega
lemma uD1B [CharP F 2](y:f.C0.derivative≠0)(j:f.V≠0):
  v4 i x f.q1+5*v4 i x (loc (Frame.ueZ D))<=v4 i x f.V+2*v4 i x (loc (off S))+v4 i x f.E:=by
 have g:=vnn i x (loc (ueL S));have o:=vnn i x (loc (off S));have r:=vnn i x f.q1;have b:=vnn i x f.B;have z:=vnn i x f.Z0;have p:=vnn i x f.V;have d:=vnn i x f.Δ
 have s:v4 i x (loc (ueL S))+v4 i x (loc (off S))<=1:=by
  have:=vsplit i x S;have:=vnode i x;have:=vnn i x (loc (low D));omega
 let e:=v4 i x (loc (Frame.ueZ D));have base:=f.uBP5 i x y j
 by_cases c:0<e
 case neg=>
  have t:=vnn i x f.E;change v4 i x f.q1+e<=v4 i x f.V+2*v4 i x (loc (off S)) at base;change v4 i x f.q1+5*e<=v4 i x f.V+2*v4 i x (loc (off S))+v4 i x f.E;clear*-c base t;omega
 have q:=f.tE60 i x c;have k:e=1:=(Frame.ukH i x c).2
 by_cases te:v4 i x f.E=3
 case neg=>
  change v4 i x f.q1+e<=v4 i x f.V+2*v4 i x (loc (off S)) at base;change v4 i x f.q1+5*e<=v4 i x f.V+2*v4 i x (loc (off S))+v4 i x f.E;clear*-k base q te;omega
 have l:=f.uDgm i x c te;obtain ⟨oo,_,_,dr⟩:=f.uAm7 i x c te;have m:At4 i x f.W 2:=(f.uAXs i x c).2.2.2
 have vk:At4 i x f.K0 (v4 i x f.q1):=by
  have w:1<=v4 i x f.g:=(f.uAXs i x c).2.1;rw[K0,Q,f.qd];exact ((a4 i x f.g).mul (((a4 i x f.Δ).mul (a4 i x f.q1)).mul (a40 i x (loc (low D))))).deriv.weaken (by clear*-w l;omega)
 have pv:v4 i x f.q1+min (v4 i x f.B+2) (v4 i x (loc (off S))+v4 i x f.Z0+v4 i x f.q1) <=
   3*v4 i x f.Δ+4*v4 i x (loc (off S))+v4 i x f.V:=by
  have a:=(a4 i x f.B).mul m;have u:=((a4 i x (loc (off S))).mul (a4 i x f.Z0)).mul vk;have v:=mul_ne_zero (mul_ne_zero (pow_ne_zero 3 f.dn) (pow_ne_zero 4 (udS (off S)))) j
  have h:At4 i x (f.Δ^3*loc (off S)^4*f.V)
    (v4 i x f.q1+min (v4 i x f.B+2) (v4 i x (loc (off S))+v4 i x f.Z0+v4 i x f.q1)):=by
   rw[f.price];exact (a4 i x f.q1).mul ((a.weaken (min_le_left _ _)).add (u.weaken (min_le_right _ _)))
  have n:=h v
  rw[vmul i x (mul_ne_zero (pow_ne_zero _ f.dn) (pow_ne_zero _ (udS _))) j,
    vmul i x (pow_ne_zero _ f.dn) (pow_ne_zero _ (udS _)),
    vpow i x f.dn,vpow i x (udS _)] at n
  clear*-n;omega
 change v4 i x f.q1+5*e<=v4 i x f.V+2*v4 i x (loc (off S))+v4 i x f.E;clear*-k te pv oo dr l b z;omega
lemma uBSn [CharP F 2] [IsAlgClosed F](i:K →+* F)(a:f.C0.derivative≠0)(b:f.V≠0):
  f.q1.natDegree+5*D.n3<=f.V.natDegree+2*(loc (off S)).natDegree+f.E.natDegree:=by
 let s:=(f.q1.map i).roots.toFinset ∪ ((loc (Frame.ueZ D)).map i).roots.toFinset;have h:=Finset.sum_le_sum (s:=s) (fun x _=> f.uD1B i x a b)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at h
 rw[vFull i f.q1 s Finset.subset_union_left,
   vFull i (loc (Frame.ueZ D)) s Finset.subset_union_right,Frame.urk] at h
 have p:=vSum i f.V s;have z:=vSum i f.E s;have o:=vSum i (loc (off S)) s;omega
lemma uBSp (a:f.C0.derivative≠0)(c:1000*(cost D:ℤ)+1266*((loc (low D)).natDegree:ℤ)<=318269000+1186*D.n3):f.V=0:=by
 by_contra vn
 have g:=f.uBSo a vn;have e:=f.cap.syz;have d:=f.cap.high;have raw:=f.cap.raw;have b:=f.uBSn (algebraMap K (AlgebraicClosure K)) a vn;have upper:=f.uAov a
 lia
end
lemma Vzero (a:f.C0.derivative≠0):f.V=0:=f.uBSp a f.width63
lemma KC (a:f.C0.derivative≠0):
  f.Δ*f.C0*f.K0=C f.γ*D.gj 2*loc (low D)*f.B*f.C0.derivative:=
 (eq_neg_of_add_eq_zero_left (show _+_=0 from f.Vzero a)).trans (CharTwo.neg_eq _)
lemma Kn (a:f.C0.derivative≠0):f.K0≠0:=by intro z;have v:=f.KC a;rw[z,mul_zero] at v;exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero f.γn D.ucc) (udS _)) f.Bn) a v.symm
lemma HK (b:f.C0.derivative≠0):
  C f.γ*f.H=loc (off S)^2*delta S*f.K0:=by
 have c:delta S*f.C0*f.K0=C f.γ*(D.gj 2*f.Δ*loc (low D)*f.B)*f.C0.derivative:=by
  rw[<-f.dd];linear_combination f.Δ*f.KC b
 have a:=congrArg derivative c;have d:f.K0.derivative=0:=ukK _;have dd:(delta S).derivative=0:=uif _
 rw[derivative_mul,d,derivative_mul,dd,derivative_mul,ukK,
  derivative_mul,derivative_C] at a
 apply mul_right_cancel₀ b;unfold H;linear_combination -loc (off S)^2*a
lemma BW (a:f.C0.derivative≠0):f.B*f.W=loc (off S)*f.Z0*f.K0:=by have v:=f.price;rw[f.Vzero a,mul_zero] at v;exact (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp v.symm).resolve_left f.q1n)).trans (CharTwo.neg_eq _)
end Twin
section
lemma twin47 (uAEY:upf D)(S:ubh D)(p q r κ:K[X])(p0:S.P0≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(b:q^2=(D.gj 2*D.gj 1).derivative)(c:r^2=(D.gj 1*D.gj 0).derivative)(l:D.gj 1≠0)(i:q≠0)(sh:1000*cost D+1278*(D.n0+D.n1)<=317877000+1210*D.n3)(j:1000*cost D+1275*(D.n0+D.n1)<=317987000+1200*D.n3)(k:1000*cost D+1266*(D.n0+D.n1)<=318269000+1186*D.n3)(d:hasseDeriv 2 Ndom=κ*Ndom.derivative)(f:κ.natDegree<=0)(n:OpSite S κ≠0):Nonempty (Twin S):=by
 obtain ⟨md,mn,_⟩:=ue4;obtain ⟨E,en,oe,eh⟩:=uAwP S κ d n;obtain ⟨cap,slack⟩:=uBEo S κ E f en oe eh sh;obtain ⟨Δ,de⟩:=(uiP _).mp (uif S.p);have a:Δ^2=delta S:=de.symm;have e:Δ≠0:=by intro z;apply uiH S;rw[<-a,z,zero_pow (by decide:2≠0)]
 obtain ⟨q1,qd⟩:=delta_qq S q Δ a b;obtain ⟨C0,cn,ck,cd⟩:=uBOI S p q r p2 b c;obtain ⟨Z0,zn,za,zd⟩:=uDdV S q r Δ p0 a b c;obtain ⟨B,by0,bz⟩:=uBOH _ _ _ _ _ _ _ _ _ _ _ e (udS _) a qd ck za;obtain ⟨m,mm⟩:=middle_m D;have m0:m≠0:=by intro z;rw[z,mul_zero] at mm;exact mul_ne_zero l (pow_ne_zero _ (udS _)) mm
 obtain ⟨g,gg,qq⟩:=uA81 Ndom _ _ q m _ _ md mm b;let μ:=Ndom.coeff 1;obtain ⟨γ0,γe⟩:=(uiP (C μ)).mp derivative_C;let γ:=γ0.eval 0;have h:γ^2=μ:=by rw[show γ=γ0.eval 0 from rfl,<-eval_pow,<-γe,eval_C]
 have ff:=polyFt _ _ _ (delta S) S.R p q r p2 b c;rw[by0,za] at ff
 obtain ⟨J,jq,js,jd,hj⟩:=uDy6 κ Ndom (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R q (q*loc (low D)) q1 E (loc (ueL S)) (loc (off S)) (loc (low D)) B g m Δ C0 Z0 μ γ
  mn md d h a (uiH S) (udS _) (mul_ne_zero i (udS _))
  (loc_split S) mm rfl qd qq bz ff oe
 exact ⟨⟨uAEY,μ,γ,κ,E,B,p,q,r,m,g,J,Δ,q1,C0,Z0,mn,h,md,d,f,en,oe,b,p2,c,
  p0,i,m0,mm,gg,qq,a,e,qd,cn,ck,cd,zn,za,zd,by0,bz,jq,js,jd,hj,cap,slack,by rw[loc_deg,low_card];exact_mod_cast k,by rw[loc_deg,low_card];exact_mod_cast j⟩⟩
end
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
section
noncomputable def ph (S:ubh D):=
  polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R
lemma ph_at (S:ubh D)(j:I)(h:2<= D.k j):
  (ph S).eval (BinaryIRSProfile.domain j) =
    (D.gj 2).eval (BinaryIRSProfile.domain j)*(S.U_eval j)^4:=by
 let z:=BinaryIRSProfile.domain j
 have b:(D.gj 1).eval z=0:=by
  apply dvd_iff_isRoot.mp;rw[<-pow_one (X-C z)]
  exact (pow_dvd_pow _ (by omega:1<=2*D.k j-3)).trans
   (ujA.ul2 (D:=D) j)
 have f:(D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0).eval z=0:=by
  apply dvd_iff_isRoot.mp;rw[<-pow_one (X-C z)];exact (pow_dvd_pow _ (by omega:1<=2*D.k j-1)).trans (recv47 D j)
 simp only[eval_add,eval_mul,eval_pow,eval_C,b,zero_mul,add_zero] at f;have c:=(eq_neg_of_add_eq_zero_right f).trans (CharTwo.neg_eq _)
 have ue:S.U_eval j=(delta S).eval z*D.y j+S.R.eval z:=by
  rw[U_eval,delta,eval_comp,eval_pow,eval_X]
 apply Eq.trans _ (congrArg (fun y:K=> (D.gj 2).eval z*y^4) ue.symm)
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow];unfold ph polyF;change _=(D.gj 2).eval z*_
 simp only[eval_add,eval_mul,eval_pow,<-show z=BinaryIRSProfile.domain j from rfl,
  c,b,zero_mul,add_zero,show (2:ℕ)^2=4 from rfl]
 ring
lemma vout (S:ubh D)(u:0< v4 i x (loc (off S)))(a:v4 i x (D.gj 2)=0):
  v4 i x (ph S)=0:=by
 obtain ⟨j,eq,k,no⟩:=voffroot i x S u
 have b:((D.gj 2).map i).eval x≠0:=by
  intro z;have:=(vroot i x D.ucc).mpr z;omega
 apply vunit;rw[eq,veval] at b ⊢;rw[ph_at S j k,map_mul,map_pow];exact mul_ne_zero b (pow_ne_zero _ ((_root_.map_ne_zero i).mpr no))
lemma vpole (S:ubh D)(f:ph S≠0)(d:0< v4 i x (delta S))(j:v4 i x (D.gj 2)<2*(v4 i x (delta S)-v4 i x S.R)):
  v4 i x (ph S)=v4 i x (D.gj 2)+4*v4 i x S.R:=by
 let w:=v4 i x (D.gj 2)+4*v4 i x S.R;have r:=(dR_mul i x S d).1;let B:=D.gj 1*delta S^2*S.R^2+D.gj 0*delta S^4
 have av:v4 i x (D.gj 2*S.R^4)=w:=by
  rw[vmul i x D.ucc (pow_ne_zero _ r),vpow i x r];unfold w;omega
 have e:At4 i x B (w+1):=by
  have a:=a4 i x (delta S);have g:=a4 i x S.R;have h:=vnn i x (D.gj 2);unfold w
  exact ((((a40 i x _).mul (a.pow 2)).mul (g.pow 2)).weaken (by omega)).add
    (((a40 i x _).mul (a.pow 4)).weaken (by omega))
 have c:ph S=D.gj 2*S.R^4+B:=add_assoc _ _ _
 by_cases z:B=0
 .rw[c,z,add_zero];exact av
 have b:=e z;have t:=(vtri i x f (mul_ne_zero D.ucc (pow_ne_zero 4 r)) z c).2 (by omega)
 exact t.trans ((min_eq_left (by omega)).trans av)
lemma vparity (S:ubh D)(d:0< v4 i x (delta S)):
  v4 i x (D.gj 2)+v4 i x S.R≠1:=by
 have a:=(dR_mul i x S d).1;have n:=mul_ne_zero D.ucc a;intro b;rw[<-vmul i x D.ucc a] at b;have g:=(vroot i x n).mp (by omega)
 have c:((D.gj 2*S.R).derivative.map i).eval x=0:=by
  have z:=(vroot i x (uiH S)).mp d;unfold delta at z;rw[uk2 S 2,Polynomial.map_mul,eval_mul,z,zero_mul]
 have:=(vtwo i x n).mpr ⟨g,c⟩;omega
end
section
noncomputable def tags47 (D:ubN):=Finset.univ.filter
  (fun j=> 2<= D.k j/\(D.gj 2).eval (BinaryIRSProfile.domain j)=0)
noncomputable def uy2 (D:ubN):=
  (tags47 D).image (fun j=> i (BinaryIRSProfile.domain j))
lemma u7m (n:v4 i x Ndom=1)(l:v4 i x (loc (low D))=0)(a:1<= v4 i x (D.gj 2)):x∈uy2 i D:=by
 obtain ⟨j,_,eq⟩:=vloc i x (A:=Finset.univ) (by rw[<-uAXz];omega)
 apply Finset.mem_image.mpr;refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,eq.symm⟩
 .by_contra! h
  have d:=loc_factor j (low D) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩);have z:(loc (low D)).eval (BinaryIRSProfile.domain j)=0:=dvd_iff_isRoot.mp d;have v:=(vroot i x (udS (low D))).mpr (by rw[eq,veval,z,map_zero])
  omega
 .have z:=(vroot i x D.ucc).mp (by omega)
  rw[eq,veval] at z;exact i.injective (z.trans (map_zero i).symm)
namespace Frame
variable {S:ubh D} {f:Frame S} (p:Panel f)
variable [CharP F 2]
set_option maxHeartbeats 1950000
lemma uCcj {κ E:K[X]}(b:hasseDeriv 2 Ndom=κ*Ndom.derivative)(c:OpSite S κ=loc (ueL S)^4*E)(y:K):
  op (D.gj 2) κ (Ndom*(D.gj 1*(S.R+delta S*C y)^2+
   (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)) =
    loc (ueL S)^4*E:=by
 obtain ⟨Δ,hd⟩:=(uiP _).mp
  (show (delta S).derivative=0 from uif _)
 have a:Δ^2=delta S:=hd.symm;rw[<-c];unfold OpSite;change _=op _ _ (Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
 rw[show Ndom*(D.gj 1*(S.R+delta S*C y)^2+
     (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2) =
    Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(Δ*C y)^4*(D.gj 2*Ndom) by
      rw[add_pow_char _ _ 2,<-a];linear_combination Ndom*D.gj 1*(C y)^2*Δ^4*CharTwo.two_eq_zero (R:=K[X]),
   op_add,ukk _ _ _ _ (ufG _) (uku _),
   op_aM _ _ _ b,mul_zero,add_zero]
lemma uD0c {κ E:K[X]}(p:hasseDeriv 2 Ndom=κ*Ndom.derivative)(q:OpSite S κ=loc (ueL S)^4*E)(e:E≠0)(l:D.gj 1≠0)(h:0< v4 i x (loc (ueZ D))):
  1<= v4 i x (D.gj 2)/\3<= v4 i x (D.gj 1) /\
  2*v4 i x (D.gj 2)-1+min (v4 i x (D.gj 1)+2*v4 i x (loc (ueL S)))
   (5+2*v4 i x (delta S))<=4*v4 i x (loc (ueL S))+v4 i x E:=by
 obtain ⟨j,hj,hx⟩:=vloc i x h;obtain ⟨r,c,b,a⟩:=u5U (S:=S) i x l j hx (Finset.mem_filter.mp hj).2;refine ⟨a,b,?_⟩
 let J:=Ndom*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have f:op (D.gj 2) κ J=loc (ueL S)^4*E:=uCcj p q (D.y j)
 have g:op (D.gj 2) κ J ≠0:=by
  rw[f];exact mul_ne_zero (pow_ne_zero _ (udS _)) e
 have n:J≠0:=by intro z;simp[z,op] at g
 have k:=(a4 i x (D.gj 1)).mul (r.pow 2);have m:=c.mul ((a4 i x (delta S)).pow 2);have o:=((a4 i x Ndom).mul ((k.weaken (min_le_left _ _)).add (m.weaken (min_le_right _ _)))) n;have d:=vop i x (D.gj 2) κ J g;rw[f,vmul i x (pow_ne_zero _ (udS _)) e,vpow i x (udS _)] at d;have:=ukH i x h;unfold J at d;norm_num at o d;omega
include p in
lemma ukR (A B:K[X])(b:A≠0)(a:B≠0)(e:C f.μ*D.gj 2*f.E=A^4+Ndom*B^4)(c:0<v4 i x (loc (ueZ D))):
  v4 i x (loc (ueZ D))=1/\1<=v4 i x B/\3+v4 i x (loc (off S))<=v4 i x f.E /\
   v4 i x Ndom=1/\1<=v4 i x (D.gj 2) /\ 2*v4 i x (D.gj 2)+2*v4 i x (loc (off S))<=v4 i x f.E:=by
 obtain ⟨av,bv,ov⟩:=uD0c i x f.mh f.oe f.en
  (left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by rw[p.mm];exact mul_ne_zero ndomN p.mn)) c
 obtain ⟨vn,vt⟩:=ukH i x c;have l:=vnn i x (loc (low D));have o:=vnn i x (loc (off S));have g:=vnn i x (loc (ueL S));have h:=vsplit i x S;have d:=vnn i x (delta S)
 have ta:=vtri i x (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en)
  (pow_ne_zero 4 b) (mul_ne_zero ndomN (pow_ne_zero 4 a)) e
 rw[vpow i x b,vmul i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en,
   vmul i x (C_ne_zero.mpr f.mn) D.ucc,vconst,vmul i x ndomN (pow_ne_zero _ a),vpow i x a] at ta
 norm_num at ta;omega
end Frame
namespace Panel
variable {S:ubh D} {f:Frame S} (p:Panel f)
include p
lemma ph_nz:ph S≠0:=by have t:=mul_ne_zero (mul_ne_zero (mul_ne_zero ndomN p.mn) (pow_ne_zero 4 (uiH S))) (pow_ne_zero 2 f.pn);rw[<-p.ff] at t;exact right_ne_zero_of_mul t
lemma vPhi (g:f.Q^2*f.E=p.m*f.H^2)(e:f.H≠0):
  2*v4 i x f.H=v4 i x f.E+3*v4 i x Ndom+2*(v4 i x f.B-v4 i x (loc (low D)))-
   (v4 i x (ph S)-4*v4 i x (delta S)):=by
 have a:=congrArg (v4 i x) g
 rw[vmul i x (pow_ne_zero _ p.nQ) f.en,vmul i x p.mn (pow_ne_zero _ e),
   vpow i x p.nQ,vpow i x e] at a
 have b:=congrArg (v4 i x) (show f.Q^2*ph S=_ from p.ff)
 rw[vmul i x (pow_ne_zero _ p.nQ) p.ph_nz,vpow i x p.nQ,
   vmul i x (mul_ne_zero (mul_ne_zero ndomN p.mn) (pow_ne_zero _ (uiH _))) (pow_ne_zero _ f.pn),
   vmul i x (mul_ne_zero ndomN p.mn) (pow_ne_zero _ (uiH _)),
   vmul i x ndomN p.mn,vpow i x (uiH _),vpow i x f.pn] at b
 have c:=congrArg (v4 i x) f.pe;rw[vmul i x (mul_ne_zero (udS _) (udS _)) f.bn,vmul i x (udS _) (udS _)] at c;have d:=vsplit i x S;omega
end Panel
namespace Frame
variable {S:ubh D} (f:Frame S)
lemma vdiff (c:f.H≠0):
  v4 i x (delta S)+2*(v4 i x (loc (off S))+v4 i x (loc (low D)))+
  v4 i x (D.gj 2)+(v4 i x f.B-v4 i x (loc (low D)))-1<=v4 i x f.H:=by have a:=(a4 i x (delta S)).mul ((a4 i x (loc (off S))).pow 2);have b:=((a4 i x (D.gj 2)).mul (a4 i x (loc (low D)))).mul (a4 i x f.B);have h:=(a.mul b.deriv) c;change _<=v4 i x f.H at h;omega
lemma vh:
  v4 i x (delta S)+2*v4 i x (loc (off S))-2*v4 i x (loc (low D)) <=
   2*(v4 i x f.B-v4 i x (loc (low D))):=by
 have h:=vdvd i x (pow_ne_zero _ f.bn) f.bd
 rw[vmul i x (uiH _) (pow_ne_zero _ (udS _)),
  vpow i x (udS _),vpow i x f.bn] at h
 omega
end Frame
end
namespace Panel
variable {S:ubh D} {f:Frame S} (p:Panel f)
include p
lemma onSites [CharP F 2](A B:K[X])(h:f.H=A^2)(c:f.H≠0)(e:f.Q^2*f.E=p.m*f.H^2):
  ∃ b r y:ℤ,b+v4 i x (loc (low D))=v4 i x f.B /\ Site (v4 i x (delta S)) b (v4 i x f.E) (v4 i x Ndom)
   (v4 i x (loc (low D))) (v4 i x (loc (off S))) (v4 i x (D.gj 2)) r
   (v4 i x A) (v4 i x B) y (if x∈uy2 i D then 1 else 0):=by
 have a:A≠0:=by intro z;simp[h,z] at c
 have g:=congrArg (v4 i x) h;rw[vpow i x a] at g
 refine ⟨v4 i x f.B-v4 i x (loc (low D)),v4 i x S.R,v4 i x (ph S)-4*v4 i x (delta S),by omega,
  vnn i x _,veven i x S,f.vh i x,vnn i x _,⟨vnn i x _,vnode i x⟩,
  vnn i x _,vnn i x _,?_,vnn i x _,vnn i x _,vnn i x _,vnn i x _,?_,?_,
  fun d=> (dR_mul i x S d).2,dR_off i x S,?_,?_,?_,?_,f.ve_bound i x,?_,?_⟩
 .rw[vsplit i x S]
  exact le_add_of_nonneg_right (vnn i x _)
 .have:=f.vdiff i x c;omega
 .have:=p.vPhi i x e c;omega
 .intro d l
  have:=vpole i x S p.ph_nz d l;omega
 .intro u d a
  have:=vout i x S (by omega) a
  omega
 .intro d r
  have:=vparity i x S d;have h:=vnn i x (D.gj 2);omega
 .intro d r
  have:=vparity i x S d;omega
 .split<;>omega
 .intro n l a
  rw[if_pos (u7m i x n l a)]
lemma uCef (n:f.H≠0)(i:f.Q^2*f.E=p.m*f.H^2) :
    2*f.H.natDegree+3*over47 S<=2*(delta S).natDegree+
    4*((loc (low D)).natDegree+(loc (off S)).natDegree)+4*cost D:=by
 by_cases g:cost D<(D.gj 2).natDegree+2*over47 S
 .have t:=(degABC D).1
  have d:S.R.natDegree=(delta S).natDegree+wY+over47 S:=by unfold over47 at *;omega
  have c:=polyF_deg _ _ _ _ _ (cost D) (over47 S) D.ucc (degABC D).2.1 (degABC D).2.2 d g;let a:=polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R
  have j:a≠0:=by
   intro h;change a.natDegree=_ at c
   rw[h,natDegree_zero] at c;norm_num[wY] at d;omega
  have ff:f.H^2*a=Ndom*f.E*(delta S)^4*f.P^2:=by
   apply mul_left_cancel₀ p.mn;unfold a;linear_combination f.E*p.ff-polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R*i
  have e:=congrArg natDegree ff
  rw[natDegree_mul (pow_ne_zero _ n) j,natDegree_pow,
    natDegree_mul (mul_ne_zero (mul_ne_zero ndomN f.en) (pow_ne_zero _ (uiH S))) (pow_ne_zero _ f.pn),
    natDegree_mul (mul_ne_zero ndomN f.en) (pow_ne_zero _ (uiH S)),
    natDegree_mul ndomN f.en,udu,natDegree_pow,natDegree_pow] at e
  have ub:=f.Pbd;have ee:=f.slack;change a.natDegree=_ at c;norm_num[wY] at d;clear*-t d c e ub ee;omega
 .have h:=u2j (D.gj 2*loc (low D)) f.B
  have l:=natDegree_mul_le (p:=D.gj 2) (q:=loc (low D));have b:=f.bh;have k:=natDegree_mul_le (p:=delta S*loc (off S)^2) (q:=(D.gj 2*loc (low D)*f.B).derivative);rw[natDegree_mul (uiH _) (pow_ne_zero 2 (udS _)),natDegree_pow] at k;unfold Frame.H flatH;omega
lemma noPanel [CharP F 2] [IsAlgClosed F](i:K →+* F)(g:1000*(cost D:ℤ)+1275*((loc (low D)).natDegree:ℤ)<=317987000+1200*(D.n3:ℤ))(k:(Jet73.Band (cost D) (D.n0+D.n1:ℕ) (tags47 D).card D.n3)):
  False:=by
 obtain ⟨hn,jn,rel⟩:=p.uD1w (p.wr_zero i g);obtain ⟨A,h⟩:=(uiP _).mp f.hflat;obtain ⟨B,j⟩:=(uiP _).mp p.jd;have an:A≠0:=by intro z;simp[h,z] at hn
 have e:B≠0:=by intro z;simp[j,z] at jn
 have id:=p.hj;rw[h,j,<-pow_mul,<-pow_mul] at id;have c:=congrArg (Polynomial.map i) id;simp only[Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_add] at c;have a:=congrArg (Polynomial.map i) h;unfold Frame.H flatH at a;simp only[Polynomial.map_mul,Polynomial.map_pow,←derivative_map] at a
 refine uAHq i ((delta S).map i) ((loc (low D)).map i) ((loc (off S)).map i) (f.E.map i)
  ((D.gj 2).map i) (A.map i) (B.map i) (i f.μ) (uy2 i D)
  (mapN i an) (mapN i e) (mapN i D.ucc) (mapN i f.en) ((_root_.map_ne_zero i).mpr f.mn)
  c (t:=cost D) (v:=D.n3) (T:=over47 S) ?_ ?_ ?_ ?_ ?_
  (f.B.map i) (by simp only[mapD47];have b:=f.bh;omega) a.symm
  ((loc (Frame.ueZ D)).map i) (by rw[mapD47,Frame.urk])
  (fun x ht=> Frame.ukR i x p A B an e id ht)
  (fun z=> p.onSites i z A B h hn rel)
 .simp only[mapD47];exact f.cap
 .rw[mapD47];exact p.boundT
 .rw[mapD47];exact Int.ofNat_le.mpr (degABC D).1
 .simp only[mapD47]
  have d:=p.uCef hn rel;rw[h,natDegree_pow] at d;omega
 .have l:(uy2 i D).card<=(tags47 D).card:=Finset.card_image_le
  rw[mapD47,loc_deg,low_card];obtain ⟨m,hm,save⟩:=k;exact ⟨m,by omega,save⟩
end Panel
end
namespace Twin
section
section
variable {S:ubh D} (f:Twin S) {F:Type*} [Field F] (i:K →+* F) (x:F)
include f
lemma ve_bound [CharP F 2]:
  2*v4 i x (D.gj 2)-2+v4 i x Ndom-4*(v4 i x Ndom-v4 i x (loc (off S))-v4 i x (loc (low D))) <=
   v4 i x f.E:=by
 have a:=f.oe;have d:=mul_ne_zero (pow_ne_zero 4 (udS (ueL S))) f.en;let J:=Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)
 have g:At4 i x J (v4 i x Ndom):=by
  intro n;exact vdvd i x n (dvd_mul_right _ _)
 have e:At4 i x (OpSite S f.κ) (2*v4 i x (D.gj 2)-2+v4 i x Ndom):=by
  intro n
  have c:J≠0:=by
   change op (D.gj 2) f.κ J ≠0 at n;intro z;simp[z,op] at n
  exact (add_le_add_right (g c) _).trans (vop i x (D.gj 2) f.κ J n)
 rw[a] at e;have b:=e d;rw[vmul i x (pow_ne_zero _ (udS _)) f.en,vpow i x (udS _)] at b;have h:=vsplit i x S;omega
end
end
end Twin
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
