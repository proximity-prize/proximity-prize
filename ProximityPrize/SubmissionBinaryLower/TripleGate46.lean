import ProximityPrize.SubmissionBinaryLower.HasseEliminantRoot6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ujV
open Polynomial udk
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
lemma uCcp {I:Type*}(x:I↪K)(y:I-> K)(b:Finset I)(a c M κ:K[X])(g:hasseDeriv 2 M=κ*M.derivative)(h:κ.natDegree<=0)(e: ∀ i∈b,(X-C (x i))^3∣a*(C (y i))^4+c)(f: ∀ i∈b,M.eval (x i)=0)(d:2*a.natDegree+M.natDegree+c.natDegree<4*b.card):
  op a κ (M*c)=0:=by
 let j: ↥b ↪ K:=⟨fun i=> x i.val,x.injective.comp Subtype.val_injective⟩
 apply uCco j (fun i=> y i.val) a c M κ g h
  (fun i=> e i.val i.property) (fun i=> f i.val i.property)
 simpa only [Fintype.card_coe] using d
lemma u0w (g a κ J:K[X]):
  op (g*a) κ (g*J)=g^3*op a κ J:=by
 unfold op;simp only[unR,derivative_mul];have b:(2:K[X])=0:=CharP.cast_eq_zero _ 2
 linear_combination b*(g^2*a^2*g.derivative*J.derivative+
  (g^2*a^2*hasseDeriv 2 g+g*a^2*g.derivative^2+
   2*g^2*a*a.derivative*g.derivative+κ*g^2*a^2*g.derivative)*J)
end ProximityPrize.SubmissionBinaryLower.ujV
namespace ProximityPrize.SubmissionBinaryLower.uea
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
section
private lemma uBiF {F:Type*} [Field F](j:K→+*F)(q:Function.Injective j)(R:F[X])(s:R≠0)(g:I->ℕ)(d:Finset F)(r:F->ℕ)(l: ∀ x∈d,∀ i:I,j (BinaryIRSProfile.domain i)≠x)(o: ∀ i,(X-C (j (BinaryIRSProfile.domain i)))^(g i)∣R)(n: ∀ x∈d,(X-C x)^(r x)∣R):
  (∑ i,g i)+(∑ x∈d,r x)<= R.natDegree:=by
 classical
 let c:=I ⊕ (↥d);let h:c-> F:=Sum.elim (fun i=> j (BinaryIRSProfile.domain i)) Subtype.val
 let f:c->ℕ:=Sum.elim g (fun x=> r x.val)
 have m:Function.Injective h:=by
  intro a b e;rcases a with i|x<;>rcases b with k|y
  .exact congrArg Sum.inl (BinaryIRSProfile.domain.injective (q e))
  .exact (l y.val y.property i e).elim
  .exact (l x.val x.property k e.symm).elim
  .exact congrArg Sum.inr (Subtype.ext e)
 have p (i:c) (_:i∈(Finset.univ:Finset c)):(X-C (h i))^(f i)∣R:=by
  rcases i with i|x
  .exact o i
  .exact n x.val x.property
 have b:=ubY.utE Finset.univ h m R s f p;change (∑ i:c,f i)<= R.natDegree at b;rw[Fintype.sum_sum_type] at b;simp only[c,f,Sum.elim_inl,Sum.elim_inr,Finset.sum_coe_sort] at b;exact b
private lemma uBiG {F:Type*} [Field F](j:K→+*F)(g:Function.Injective j)(R:F[X])(h:R≠0)(c:I->ℕ)(a:Finset F)(r:ℕ)(f: ∀ x∈a,∀ i:I,j (BinaryIRSProfile.domain i)≠x)(e: ∀ i,(X-C (j (BinaryIRSProfile.domain i)))^(c i)∣R)(d: ∀ x∈a,(X-C x)^r∣R):
  (∑ i,c i)+r*a.card<= R.natDegree:=by
 have b:=uBiF j g R h c a (fun _=> r) f e d
 simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm r] using b
noncomputable def fitLoad (D:ubN):ℕ:=
 ∑ i∈D.Az,(2*D.k i-1)
lemma uCCK {D:ubN}(T:Finset L)(l: ∀ x∈T,∀ i:I,ι (BinaryIRSProfile.domain i)≠x)(g: ∀ x∈T,((spatialContent D).map ι).eval x=0):
  T.card<= D.W_F-wY+1-fitLoad D:=by
 let f:=D.f1.eval D.P;let F:=f.map ι;have o:F≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr D.u0K
 have n:spatialContent D∣f:=by
  have b:spatialContent D∣EuclideanDomain.gcd (D.gj 1) (D.gj 0):=EuclideanDomain.gcd_dvd_right _ _
  have m: ∀ j:Fin 3,spatialContent D∣D.gj j:=by
   intro j
   fin_cases j
   .exact b.trans (EuclideanDomain.gcd_dvd_right _ _)
   .exact b.trans (EuclideanDomain.gcd_dvd_left _ _)
   .exact uBhm D
  unfold f;rw[D.umE,<-coe_evalRingHom,map_sum];apply Finset.dvd_sum;intro j _;simp only[coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_X];exact dvd_mul_of_dvd_left (m j) _
 let a (i:I):=if i∈D.Az then 2*D.k i-1 else 0
 have c (i:I):(X-C (ι (BinaryIRSProfile.domain i)))^(a i)∣F:=by
  unfold a;split_ifs with h
  .have d:=_root_.map_dvd (Polynomial.mapRingHom ι) (D.uABc i h)
   simpa only [F,f,Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C] using d
  .rw[pow_zero]
   exact one_dvd _
 have extra (x:L) (hx:x∈T):(X-C x)^1∣F:=by
  rw[pow_one];exact (dvd_iff_isRoot.mpr (g x hx)).trans (_root_.map_dvd (mapRingHom ι) n)
 have q:=uBiG ι ι.injective F o a T 1 l c extra
 have e:(∑ i,a i)=fitLoad D:=by
  unfold a fitLoad;rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
 rw[e,one_mul,natDegree_map_eq_of_injective ι.injective] at q;have d:=q.trans D.uAGb;omega
noncomputable def ueL {D:ubN}(S:ubh D):Finset I:=
 (planeIndices S).filter (fun i=> 2<= D.k i)
end
section
private lemma uDGg (D:ubN)(i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣
   D.gj 2*(C (D.y i))^4+D.gj 1*(C (D.y i))^2+D.gj 0:=by
 set x:=BinaryIRSProfile.domain i
 set y:=D.y i
 have a:D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0:=by
  rw[D.umE,Fin.sum_univ_three];simp[eval_add,eval_mul,eval_C,eval_pow,eval_X];ring
 have b:(D.f1.eval (C y)).comp (C x+X)=(shiftBi x y D.f1).coeff 0:=by
  rw[coeff_zero_eq_eval_zero];unfold shiftBi;rw[eval_comp,eval_add,eval_C,eval_X,add_zero];have e:=(Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=D.f1) (C y)).symm;simpa only [coe_compRingHom,C_comp] using e
 rw[<-a];apply uum _ x _;intro j hj;rw[b];exact (D.unm i).2 j 0 (by omega)
private lemma uABT (a b c δ R M κ:K[X])(x y:K)(l:hasseDeriv 2 M=κ*M.derivative)(j:δ.derivative=0)(k:M.eval x=0)(f:(X-C x)∣a)(e:(X-C x)^2∣b)(h:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^3∣op a κ (M*(b*R^2+c*δ^2)) /\
  (R.eval x=δ.eval x*y->(X-C x)^7∣op a κ (M*(b*R^2+c*δ^2))):=by
 let ℓ:=X-C x;have i:ℓ≠0:=X_sub_C_ne_zero _;have g:ℓ∣b:=(dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans e
 have m:ℓ∣c:=by
  have d:=dvd_sub ((dvd_pow_self ℓ (by decide:(4:ℕ)≠0)).trans h)
   (dvd_add (dvd_mul_of_dvd_left f ((C y)^4)) (dvd_mul_of_dvd_left g ((C y)^2)))
  rwa [add_sub_cancel_left] at d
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
lemma uCcx {D:ubN}(S:ubh D)(l:2*(D.gj 2).natDegree+
   (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)).natDegree <
    4*(ueL S).card+3*D.n3):
  ∃ κ:K[X],κ.natDegree<=0/\hasseDeriv 2 Ndom=κ*Ndom.derivative /\
   op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0:=by
 obtain ⟨κ,kd,hκ⟩:=u7l;let a:=D.gj 2;let b:=D.gj 1;let c:=D.gj 0;let δ:=S.p.comp (X^2);let G:=ueL S;let H:=Ndom*(b*S.R^2+c*δ^2);let P:=op a κ H;refine ⟨κ,kd,hκ,?_⟩;change P=0
 by_contra pn
 let w (i:I):=(if i∈G then 4 else 0)+(if 3<= D.k i then 3 else 0)
 have o (i:I) (_:i∈(Finset.univ:Finset I)):
   (X-C (BinaryIRSProfile.domain i))^(w i)∣P:=by
  have j:=uDGg D i;have h:=ujA.ul2 (D:=D) i
  by_cases e:3<= D.k i
  .have m:(X-C (BinaryIRSProfile.domain i))∣a:=by
    simpa only [pow_one] using (pow_dvd_pow _ (by omega:1<=2*D.k i-5)).trans (D.utB i)
   have g:=uABT a b c δ S.R Ndom κ (BinaryIRSProfile.domain i) (D.y i) hκ
    (uif _) (ujw i) m
    ((pow_dvd_pow _ (by omega:2<=2*D.k i-3)).trans h)
    ((pow_dvd_pow _ (by omega:4<=2*D.k i-1)).trans j)
   by_cases d:i∈G
   .simp only[w,if_pos d,if_pos e]
    exact g.2 (uvu S (Finset.mem_filter.mp d).1)
   .simp only[w,if_neg d,if_pos e]
    exact g.1
  by_cases d:i∈G
  .obtain ⟨on,high⟩:=Finset.mem_filter.mp d
   have n:(X-C (BinaryIRSProfile.domain i))∣b:=by
    simpa only [pow_one] using (pow_dvd_pow _ (by omega:1<=2*D.k i-3)).trans h
   simp only[w,if_pos d,if_neg e]
   exact u42 a b c δ S.R Ndom κ hκ (uif _)
    (BinaryIRSProfile.domain i) (D.y i) (ujw i) (uvu S on)
    (dvd_iff_isRoot.mp n) ((pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans j)
  .simp[w,d,e]
 have f:=utE Finset.univ BinaryIRSProfile.domain
  BinaryIRSProfile.domain.injective P pn w o
 have q: ∑ i,w i=4*G.card+3*D.n3:=by
  unfold ubN.n3;exact uAnV G D.k
 rw[q] at f;exact (not_le_of_gt ((op_degree a κ H a.natDegree H.natDegree le_rfl kd le_rfl).trans_lt l)) f
