import ProximityPrize.SubmissionBinaryLower.PrefixLatticeBudget6407
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Taylor
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
variable {R:Type*} [CommRing R] [IsDomain R]
def aLf (π y:R) (s m:ℕ) (p:R[X]):Prop:=
 C (π^m)∣p.comp (C y+C (π^s)*X)
lemma lpa (π y:R) (s m:ℕ) {p q:R[X]}
  (a:aLf π y s m p) (b:aLf π y s m q):
  aLf π y s m (p+q):=by
 unfold aLf at *
 rw[add_comp]
 exact dvd_add a b
lemma lpb (π y:R) (s m n:ℕ) {p q:R[X]}
  (a:aLf π y s m p) (b:aLf π y s n q):
  aLf π y s (m+n) (p*q):=by
 unfold aLf at *
 rw[mul_comp,pow_add,C_mul]
 exact mul_dvd_mul a b
lemma l7F (π y:R) (c:π≠0) (m:ℕ) (p:R[X]):
  aLf π y 1 m p↔∀ j,π^(m-j)∣(taylor y p).coeff j:=by
 unfold aLf
 simp only[pow_one]
 have a:p.comp (C y+C π*X)=(taylor y p).comp (C π*X):=by
  rw[taylor_apply,comp_assoc,add_comp,X_comp,C_comp,add_comm]
 rw[a,C_dvd_iff_dvd_coeff]
 simp only[comp_C_mul_X_coeff]
 constructor
 ·intro h j
  by_cases b:j<=m
  ·have d:=h j
   rw[show m=j+(m-j) by omega,pow_add,mul_comm ((taylor y p).coeff j)] at d
   exact(mul_dvd_mul_iff_left (pow_ne_zero _ c)).mp d
  ·rw[Nat.sub_eq_zero_of_le (by omega),pow_zero]
   exact one_dvd _
 ·intro h j
  by_cases b:j<=m
  ·rw[show m=j+(m-j) by omega,pow_add,mul_comm ((taylor y p).coeff j)]
   exact mul_dvd_mul dvd_rfl (h j)
  ·exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega:m<=j)) _
noncomputable def us9 (π y:R) (m D:ℕ):Matrix (Fin D) (Fin D) R:=
 Matrix.of fun i j=>π^(m-j.val)*(((X-C y)^j.val).coeff i.val)
private lemma fo4 (m D:ℕ) (b:m<=D):
  (∑ j:Fin D,(m-j.val))=triangle m:=by
 rw[Fin.sum_univ_eq_sum_range (fun j:ℕ=>m-j)]
 have a:(∑ j∈Finset.range D,(m-j))=∑ j∈Finset.range m,(m-j):=by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr b)
  intro j _ not
  exact Nat.sub_eq_zero_of_le (by have:¬j< m:=fun h=>not (Finset.mem_range.mpr h);omega)
 rw[a]
 clear a b
 induction m with
 | zero=>simp[triangle]
 | succ m ih=>
  rw[Finset.sum_range_succ']
  simp only[tsub_zero,Nat.succ_eq_add_one,Nat.add_sub_add_right]
  rw[ih]
  have u:=eip m
  have v:=eip (m+1)
  nlinarith
lemma l7A (π y:R) (m D:ℕ) (l:m<=D):
  (us9 π y m D).det=π^(triangle m):=by
 have c:(us9 π y m D).IsUpperTriangular:=by
  intro i j g
  change j.val < i.val at g
  unfold us9
  rw[Matrix.of_apply]
  have b:((X-C y)^j.val:R[X]).natDegree<=j.val:=by
   rw[natDegree_pow,natDegree_X_sub_C,mul_one]
  rw[coeff_eq_zero_of_natDegree_lt (b.trans_lt g),mul_zero]
 rw[Matrix.det_of_isUpperTriangular c]
 have d (i:Fin D):us9 π y m D i i=π^(m-i.val):=by
  unfold us9
  rw[Matrix.of_apply]
  have e:=(monic_X_sub_C y).pow i.val
  have b:((X-C y)^i.val:R[X]).natDegree=i.val:=by
   rw[natDegree_pow,natDegree_X_sub_C,mul_one]
  have k:=e.leadingCoeff
  rw[<-coeff_natDegree,b] at k
  rw[k,mul_one]
 simp only[d]
 have a:(∏ i∈Finset.univ,π^(m-(i:Fin D).val))=
   π^(∑ i∈Finset.univ,(m-(i:Fin D).val)):=by
  have f (s:Finset (Fin D)):(∏ i∈s,π^(m-i.val))=π^(∑ i∈s,(m-i.val)):=by
   induction s using Finset.induction_on with
   | empty=>simp
   | @insert x s h ih=>rw[Finset.prod_insert h,Finset.sum_insert h,ih,pow_add]
  exact f _
 rw[a,fo4 m D l]
lemma l7B (π y:R) (d:π≠0) (m D:ℕ)
  (p:R[X]) (a:p.natDegree< D) (cap:aLf π y 1 m p):
  ∃ v:Fin D->R,∀ i:Fin D,p.coeff i.val=
   ∑ j:Fin D,us9 π y m D i j*v j:=by
 have b:=(l7F π y d m p).mp cap
 choose v hv using fun j:Fin D=>b j.val
 have f:(taylor y p).natDegree< D:=(natDegree_taylor _ _).trans_lt a
 have e:=(taylor y p).as_sum_range_C_mul_X_pow' f
 rw[<-Fin.sum_univ_eq_sum_range (fun j:ℕ=>C ((taylor y p).coeff j)*X^j)] at e
 have c:=congrArg (taylorAlgHom (-y)) e
 change taylor (-y) (taylor y p)=taylorAlgHom (-y)
  (∑ j:Fin D,C ((taylor y p).coeff j)*X^j.val) at c
 rw[taylor_taylor,neg_add_cancel,taylor_zero,map_sum] at c
 refine⟨v,?_⟩
 intro i
 rw[c,finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro j _
 have g:X+C (-y)=X-C y:=by simp[sub_eq_add_neg]
 change (taylor (-y) (C ((taylor y p).coeff j.val)*X^j.val)).coeff i.val=
  us9 π y m D i j*v j
 rw[taylor_mul,taylor_C,taylor_X_pow,g,coeff_C_mul,hv]
 simp only[us9,Matrix.of_apply]
 ring
end ProximityPrize.SubmissionBinaryLower.Ew
end
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
variable {R:Type*} [CommRing R] [IsDomain R]
def TJ (R:Type*):ℕ->Type _
 | 0=>R×ℕ
 | h+1=>R×ℕ×List (TJ R h)
def TJ.center:{h:ℕ}->TJ R h->R
 | 0,node=>node.1
 | _+1,node=>node.1
def TJ.mass:{h:ℕ}->TJ R h->ℕ
 | 0,node=>node.2
 | _+1,node=>node.2.1
def TJ.eo6:{h:ℕ}->TJ R h->Prop
 | 0,_=>True
 | _+1,node=>
  (node.2.2.map TJ.mass).sum<=node.2.1 /\
   ∀ child∈node.2.2,TJ.eo6 child
noncomputable def TJ.satisfies (π:R):{h:ℕ}->TJ R h->R[X]->Prop
 | 0,node,p=>aLf π node.1 1 node.2 p
 | _+1,node,p=>
  ∃ q:R[X],p.comp (C node.1+C π*X)=C (π^node.2.1)*q /\
   ∀ child∈node.2.2,TJ.satisfies π child q
lemma TJ.mul_right (π:R) {h:ℕ} (a:TJ R h) (p q:R[X])
  (d:a.satisfies π p):a.satisfies π (p*q):=by
 induction h generalizing p q with
 | zero=>
  change R×ℕ at a
  rcases a with ⟨y,m⟩
  change aLf π y 1 m (p*q)
  change aLf π y 1 m p at d
  unfold aLf at d ⊢
  rw[mul_comp]
  exact dvd_mul_of_dvd_left d _
 | succ h ih=>
  change R×ℕ×List (TJ R h) at a
  rcases a with ⟨y,m,b⟩
  obtain⟨r,e,child⟩:=d
  refine⟨r*q.comp (C y+C π*X),?_,?_⟩
  ·rw[mul_comp,e,mul_assoc]
  ·intro c f
   exact ih c _ _ (child c f)
lemma TJ.add (π:R) {h:ℕ} (a:TJ R h) (p q:R[X])
  (e:a.satisfies π p) (f:a.satisfies π q):a.satisfies π (p+q):=by
 induction h generalizing p q with
 | zero=>
  change R×ℕ at a
  rcases a with ⟨y,m⟩
  exact lpa π y 1 m e f
 | succ h ih=>
  change R×ℕ×List (TJ R h) at a
  rcases a with ⟨y,m,b⟩
  obtain⟨v,ev,cv⟩:=e
  obtain⟨w,ew,cw⟩:=f
  refine⟨v+w,?_,?_⟩
  ·rw[add_comp,ev,ew,mul_add]
  ·intro c d
   exact ih c _ _ (cv c d) (cw c d)
lemma TJ.imC (π:R) {h:ℕ} (a:TJ R h) (T p:R[X])
  (b:a.satisfies π T):
  a.satisfies π (p %ₘ T)↔a.satisfies π p:=by
 have d:=TJ.mul_right π a T (p/ₘ T) b
 constructor
 ·intro e
  rw[<-modByMonic_add_div p T]
  exact TJ.add π a _ _ e d
 ·intro c
  rw[modByMonic_eq_sub_mul_div,sub_eq_add_neg]
  apply TJ.add π a _ _ c
  rw[<-mul_neg]
  exact TJ.mul_right π a T _ b
noncomputable def aCA (a:List R):R[X]:=
 (a.map fun x=>X-C x).prod
lemma hzH (a b:List R):
  aCA (a++b)=aCA a*aCA b:=by
 simp[aCA,List.map_append,List.prod_append]
lemma hzJ (a:List R):(aCA a).Monic:=by
 induction a with
 | nil=>simp[aCA]
 | cons x xs ih=>
  exact(monic_X_sub_C x).mul ih
lemma lZU (a:List R):(aCA a).natDegree=a.length:=by
 induction a with
 | nil=>simp[aCA]
 | cons x xs ih=>
  change ((X-C x)*aCA xs).natDegree=xs.length+1
  rw[natDegree_mul (X_sub_C_ne_zero _) (hzJ xs).ne_zero,natDegree_X_sub_C,ih,Nat.add_comm]
lemma hzI (π y:R) (a:List R):
  (aCA (a.map fun x=>y+π*x)).comp (C y+C π*X)=
   C (π^a.length)*aCA a:=by
 induction a with
 | nil=>simp[aCA]
 | cons x xs ih=>
  change ((X-C (y+π*x))*aCA (xs.map fun z=>y+π*z)).comp (C y+C π*X)=
   C (π^(xs.length+1))*((X-C x)*aCA xs)
  have b:(X-C (y+π*x)).comp (C y+C π*X)=C π*(X-C x):=by
   rw[sub_comp,X_comp,C_comp,map_add,map_mul]
   ring
  rw[mul_comp,b,ih,pow_succ,map_mul]
  ring
private lemma lZS {T:Type*} (d:T->List R) (a:List T) (c:T)
  (e:c∈a):aCA (d c)∣aCA (a.flatMap d):=by
 induction a with
 | nil=>simp at e
 | cons b bs ih=>
  rw[List.flatMap_cons,hzH]
  rcases List.mem_cons.mp e with rfl | f
  ·exact dvd_mul_right _ _
  ·exact dvd_mul_of_dvd_right (ih f) _
lemma TJ.ia3 (π:R) {h:ℕ} (T:TJ R h)
  (r:T.eo6):
  ∃ f:List R,f.length=T.mass/\T.satisfies π (aCA f) /\
   ∀ x∈f,π∣x-T.center:=by
 classical
 induction h with
 | zero=>
  change R×ℕ at T
  rcases T with ⟨y,m⟩
  let f:=(List.replicate m (0:R)).map (fun z=>y+π*z)
  have g (x:R) (hx:x∈f):π∣x-y:=by
   obtain⟨z,_,rfl⟩:=List.mem_map.mp hx
   exact⟨z,by ring⟩
  refine⟨f,by simp[f,TJ.mass],?_,g⟩
  change aLf π y 1 m (aCA f)
  unfold aLf
  rw[pow_one,show (aCA f).comp (C y+C π*X)=_ from
   hzI π y (List.replicate m (0:R))]
  simp
 | succ h ih=>
  change R×ℕ×List (TJ R h) at T
  rcases T with ⟨y,m,a⟩
  have u:(a.map TJ.mass).sum<=m:=r.1
  have t (c:TJ R h) (k:c∈a):=ih c (r.2 c k)
  let j (c:TJ R h):List R:=
   if k:c∈a then Classical.choose (t c k) else []
  have o (c:TJ R h) (k:c∈a):
    (j c).length=c.mass/\c.satisfies π (aCA (j c)):=by
   unfold j
   rw[dif_pos k]
   exact⟨(Classical.choose_spec (t c k)).1,(Classical.choose_spec (t c k)).2.1⟩
  let l:=List.replicate (m-(a.map TJ.mass).sum) (0:R)
  let b:=a.flatMap j++l
  have n:(a.flatMap j).length=(a.map TJ.mass).sum:=by
   rw[List.length_flatMap]
   congr 1
   exact List.map_congr_left fun c k=>(o c k).1
  have s:b.length=m:=by
   simp only[b,l,List.length_append,List.length_replicate,n]
   omega
  let f:=b.map (fun z=>y+π*z)
  have g (x:R) (hx:x∈f):π∣x-y:=by
   obtain⟨z,_,rfl⟩:=List.mem_map.mp hx
   exact⟨z,by ring⟩
  refine⟨f,by simpa [f,TJ.mass] using s,?_,g⟩
  change ∃ q,(aCA f).comp (C y+C π*X)=C (π^m)*q /\
   ∀ c∈a,c.satisfies π q
  refine⟨aCA b,?_,?_⟩
  ·have e:=hzI π y b
   rwa [s] at e
  ·intro c k
   have d:aCA (j c)∣aCA b:=by
    unfold b
    rw[hzH]
    exact dvd_mul_of_dvd_left (lZS j a c k) _
   obtain⟨p,e⟩:=d
   rw[e]
   exact TJ.mul_right π c _ p (o c k).2
end ProximityPrize.SubmissionBinaryLower.Ew
end
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial
open scoped Classical BigOperators
variable {R I:Type*} [CommRing R] [IsDomain R] [Fintype I]
lemma fQL (T r:I->R[X]) (b:∀ i,(T i).Monic)
  (k:Pairwise (fun i j=>IsCoprime (T i) (T j)))
  (g:∀ i,(r i).natDegree<(T i).natDegree)
  (q:0<(∏ i,T i).natDegree):
  ∃! p:R[X],p.natDegree<(∏ i,T i).natDegree/\∀ i,p %ₘ T i=r i:=by
 classical
 let E (i:I):R[X]:= ∏ j∈Finset.univ.erase i,T j
 have l (i:I):IsCoprime (T i) (E i):=IsCoprime.prod_right fun j w=>
  k (Ne.symm (Finset.mem_erase.mp w).1)
 choose u v bez using l
 let a:R[X]:= ∑ i,v i*E i*r i
 have D (i:I):T i∣a-r i:=by
  have m:T i∣v i*E i*r i-r i:=by
   refine⟨-(u i*r i),?_⟩
   calc
    _=(v i*E i-1)*r i:=by ring
    _=(v i*E i-(u i*T i+v i*E i))*r i:=by rw[bez]
    _=_:=by ring
  have y:T i∣∑ j∈Finset.univ.erase i,v j*E j*r j:=by
   apply Finset.dvd_sum
   intro j w
   have h:i∈Finset.univ.erase j:=Finset.mem_erase.mpr
    ⟨Ne.symm (Finset.mem_erase.mp w).1,Finset.mem_univ _⟩
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem T h) _) _
  have t:=Finset.sum_erase_add Finset.univ (fun i=>v i*E i*r i) (Finset.mem_univ i)
  unfold a
  rw[<-t,add_sub_assoc]
  exact dvd_add y m
 let P:R[X]:= ∏ i,T i
 change 0< P.natDegree at q
 have f:P.Monic:=monic_prod_of_monic _ _ fun i _=>b i
 let p:=a %ₘ P
 have B:p.natDegree< P.natDegree:=natDegree_modByMonic_lt a f (fun t=>by rw[t,natDegree_one] at q;omega)
 have o (i:I):p %ₘ T i=r i:=by
  have d:T i∣p-a:=
   (Finset.dvd_prod_of_mem T (Finset.mem_univ i)).trans (dvd_modByMonic_sub a P)
  have c:=dvd_add d (D i)
  rw[sub_add_sub_cancel] at c
  rw[modByMonic_eq_of_dvd_sub (b i) c]
  exact(modByMonic_eq_self_iff (b i)).2 (degree_lt_degree (g i))
 refine⟨p,⟨B,o⟩,?_⟩
 intro z A
 have d:P∣z-p:=Fintype.prod_dvd_of_coprime k fun i=>by
  have n:=dvd_modByMonic_sub z (T i)
  have s:=dvd_modByMonic_sub p (T i)
  rw[A.2 i] at n
  rw[o i] at s
  have e:=dvd_sub s n
  rwa [show r i-p-(r i-z)=z-p by ring] at e
 by_contra G
 have H:z-p≠0:=sub_ne_zero.mpr G
 have C:=natDegree_le_of_dvd d H
 have x:=(natDegree_sub_le z p).trans_lt (max_lt A.1 B)
 exact(not_lt_of_ge C) x
lemma lZT (a b:List R)
  (c:∀ x∈a,∀ y∈b,IsUnit (x-y)):
  IsCoprime (aCA a) (aCA b):=by
 have e (x:R) (xs:List R) (h:∀ y∈xs,IsUnit (x-y)):
   IsCoprime (X-C x) (aCA xs):=by
  induction xs with
  | nil=>exact⟨0,1,by simp[aCA]⟩
  | cons y ys ih=>
   change IsCoprime (X-C x) ((X-C y)*aCA ys)
   exact(isCoprime_X_sub_C_of_isUnit_sub (h y (by simp))).mul_right
    (ih (fun z d=>h z (by simp[d])))
 induction a with
 | nil=>exact⟨1,0,by simp[aCA]⟩
 | cons x xs ih=>
  change IsCoprime ((X-C x)*aCA xs) (aCA b)
  exact(e x b (c x (by simp))).mul_left
   (ih (fun z d=>c z (by simp[d])))
end ProximityPrize.SubmissionBinaryLower.Ew
end
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial
open scoped Classical BigOperators
section
set_option maxHeartbeats 2700000
set_option maxRecDepth 5500
variable {R I:Type*} [CommRing R] [IsDomain R]
noncomputable def ajB {d:ℕ} (v:Fin d->R):R[X]:=
 ∑ j:Fin d,monomial j.val (v j)
lemma ehI (d:ℕ):ajB (0:Fin d->R)=0:=by
 unfold ajB
 simp
lemma bOv {d:ℕ} (v:Fin d->R) (a:0< d):
  (ajB v).natDegree< d:=by
 apply(show (ajB v).natDegree<=d-1 from ?_).trans_lt (by omega)
 apply natDegree_sum_le_of_forall_le
 intro i _
 exact(natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt i.isLt)
private lemma hGr (p:R[X]) {d:ℕ} (v:Fin d->R) (i:ℕ):
  (ajB v*p).coeff i=
   ∑ j:Fin d,if j.val<=i then p.coeff (i-j.val)*v j else 0:=by
 unfold ajB
 rw[Finset.sum_mul,finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro j _
 by_cases h:j.val<=i
 ·rw[if_pos h]
  conv_lhs=>rw[<-Nat.sub_add_cancel h]
  rw[coeff_monomial_mul,mul_comm]
 ·rw[if_neg h,<-C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_neg h,mul_zero]
lemma mKF (f g:R[X]) (d e:ℕ)
  (k:f.natDegree<=d) (l:g.natDegree<=e)
  (u:Fin d->R) (v:Fin e->R) (i:Fin (d+e)):
  (ajB u*g+ajB v*f).coeff i.val=
   ∑ j:Fin (d+e),sylvester f g d e i j*(j.addCases u v):=by
 have c:
   (∑ j:Fin (d+e),sylvester f g d e i j*(j.addCases u v))=
    ∑ j:Fin d⊕Fin e,
     sylvester f g d e i (finSumFinEquiv j)*((finSumFinEquiv j).addCases u v):=
  (Fintype.sum_equiv (finSumFinEquiv:(Fin d⊕Fin e)≃Fin (d+e)) _ _ (fun _=>rfl)).symm
 rw[c,Fintype.sum_sum_type,coeff_add,hGr,hGr]
 simp only[sylvester,Matrix.of_apply,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
  Fin.addCases_left,Fin.addCases_right,Set.mem_Icc]
 congr 1
 ·apply Finset.sum_congr rfl
  intro j _
  by_cases a:j.val<=i.val
  ·rw[if_pos a]
   by_cases b:i.val<=j.val+e
   ·rw[if_pos ⟨a,b⟩]
   ·rw[if_neg (fun h=>b h.2),zero_mul]
    rw[coeff_eq_zero_of_natDegree_lt (by omega:g.natDegree < i.val-j.val),zero_mul]
  ·rw[if_neg a,if_neg (fun h=>a h.1),zero_mul]
 ·apply Finset.sum_congr rfl
  intro j _
  by_cases a:j.val<=i.val
  ·rw[if_pos a]
   by_cases b:i.val<=j.val+d
   ·rw[if_pos ⟨a,b⟩]
   ·rw[if_neg (fun h=>b h.2),zero_mul]
    rw[coeff_eq_zero_of_natDegree_lt (by omega:f.natDegree < i.val-j.val),zero_mul]
  ·rw[if_neg a,if_neg (fun h=>a h.1),zero_mul]
structure dtS (π:R) (P:R[X]->Prop) (d idx:ℕ) where
 matrix:Matrix (Fin d) (Fin d) R
 a2m:∀ j,P (ajB (fun i=>matrix i j))
 spans:∀ p:R[X],p.natDegree< d->P p ->
  ∃ v:Fin d->R,∀ i:Fin d,p.coeff i.val=∑ j,matrix i j*v j
 unit:R
 unit_isUnit:IsUnit unit
 det_eq:matrix.det=π^idx*unit
lemma ljB (π:R) (I:π≠0)
  (P Q:R[X]->Prop) (m:P 0)
  (y:∀ a b:R[X],P a->P b->Q (a*b))
  (x:∀ a b:R[X],Q a->Q b->Q (a+b))
  (f g:R[X]) (d e:ℕ) (t:0< d) (w:0< e)
  (C:f.natDegree<=d) (E:g.natDegree<=e)
  (o:P f) (s:P g) (h l:ℕ)
  (left:dtS π P d h)
  (right:dtS π P e h)
  (n:dtS π Q (d+e) (2*h+l)):
  π^l∣resultant f g d e:=by
 let c:(Fin d⊕Fin e) ≃ Fin (d+e):=finSumFinEquiv
 let B:=(Matrix.fromBlocks left.matrix (0:Matrix (Fin d) (Fin e) R)
  (0:Matrix (Fin e) (Fin d) R) right.matrix).reindex c c
 let u (j:Fin (d+e)) (k:Fin d):=B (c (.inl k)) j
 let v (j:Fin (d+e)) (k:Fin e):=B (c (.inr k)) j
 have J (j:Fin (d+e)):P (ajB (u j)):=by
  induction j using Fin.addCases with
  | left j=>
   have e:u (Fin.castAdd e j)=(fun i=>left.matrix i j):=by
    funext i
    simp[u,B,c,Matrix.reindex_apply,Matrix.fromBlocks_apply₁₁]
   rw[e]
   exact left.a2m j
  | right j=>
   have r:u (Fin.natAdd d j)=0:=by
    funext i
    simp[u,B,c,Matrix.reindex_apply,Matrix.fromBlocks_apply₁₂]
   rw[r,ehI]
   exact m
 have K (j:Fin (d+e)):P (ajB (v j)):=by
  induction j using Fin.addCases with
  | left j=>
   have r:v (Fin.castAdd e j)=0:=by
    funext i
    simp[v,B,c,Matrix.reindex_apply,Matrix.fromBlocks_apply₂₁]
   rw[r,ehI]
   exact m
  | right j=>
   have r:v (Fin.natAdd d j)=(fun i=>right.matrix i j):=by
    funext i
    simp[v,B,c,Matrix.reindex_apply,Matrix.fromBlocks_apply₂₂]
   rw[r]
   exact right.a2m j
 let M (j:Fin (d+e)):=ajB (u j)*g+ajB (v j)*f
 have z (j:Fin (d+e)):(M j).natDegree< d+e:=by
  have p:=bOv (u j) t
  have q:=bOv (v j) w
  exact(natDegree_add_le _ _).trans_lt (max_lt
   (natDegree_mul_le.trans_lt (by omega)) (natDegree_mul_le.trans_lt (by omega)))
 have H (j:Fin (d+e)):Q (M j):=
  x _ _ (y _ _ (J j) s) (y _ _ (K j) o)
 choose col hcol using fun j:Fin (d+e)=>n.spans (M j) (z j) (H j)
 let D:Matrix (Fin (d+e)) (Fin (d+e)) R:=Matrix.of fun i j=>col j i
 have A:sylvester f g d e*B=n.matrix*D:=by
  ext i j
  rw[Matrix.mul_apply,Matrix.mul_apply]
  dsimp only[D,Matrix.of_apply]
  rw[<-hcol j i]
  have G:=mKF f g d e C E (u j) (v j) i
  change _=(M j).coeff i.val
  rw[G]
  apply Finset.sum_congr rfl
  intro k _
  induction k using Fin.addCases<;>simp[u,v,c]
 have det:B.det=π^(2*(h))*(left.unit*right.unit):=by
  dsimp only[B]
  rw[Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,left.det_eq,right.det_eq]
  rw[two_mul,pow_add]
  ring
 exact lY7 π I (2*h) l (sylvester f g d e) B n.matrix D _ _
  (left.unit_isUnit.mul right.unit_isUnit) det n.det_eq A
end
section
local notation (priority:=high) "X" => Polynomial.X
variable {R:Type*} [CommRing R] [IsDomain R]
lemma u3N {d:ℕ} (v:Fin d->R) (i:Fin d):
  (ajB v).coeff i.val=v i:=by
 classical
 unfold ajB
 rw[finsetSum_coeff,Finset.sum_eq_single i]
 ·simp
 ·intro j _ not
  simp only[coeff_monomial,Finsupp.single_apply,if_neg]
  have a:i.val≠j.val:=fun b=>not (Fin.ext b.symm)
  simp[a,Ne.symm a]
 ·simp
lemma u3O {d:ℕ} (p:R[X]) (c:p.natDegree< d):
  ajB (fun j:Fin d=>p.coeff j.val)=p:=by
 classical
 apply Polynomial.ext
 intro j
 by_cases a:j< d
 ·exact u3N _ ⟨j,a⟩
 ·rw[show p.coeff j=0 from coeff_eq_zero_of_natDegree_lt (by omega)]
  unfold ajB
  rw[finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have b:i.val≠j:=by omega
  simp[coeff_monomial,Finsupp.single_apply,b,Ne.symm b]
lemma hOe (π y:R) (m:ℕ) (v:Fin m->R):
  (ajB ((us9 π y m m).mulVec v)).comp (C y+C π*X)=
   C (π^m)*ajB v:=by
 classical
 have b:ajB ((us9 π y m m).mulVec v)=
   ∑ j:Fin m,C (π^(m-j.val)*v j)*(X-C y)^j.val:=by
  apply Polynomial.ext
  intro k
  by_cases c:k< m
  ·rw[show (ajB ((us9 π y m m).mulVec v)).coeff k=
     ((us9 π y m m).mulVec v) ⟨k,c⟩ from u3N _ ⟨k,c⟩]
   simp only[finsetSum_coeff,coeff_C_mul,Matrix.mulVec,dotProduct,us9,Matrix.of_apply]
   apply Finset.sum_congr rfl
   intro j _
   ring
  ·unfold ajB
   rw[finsetSum_coeff,finsetSum_coeff]
   apply Finset.sum_congr rfl
   intro j _
   have e:j.val≠k:=by omega
   rw[coeff_monomial,Finsupp.single_apply,if_neg e,coeff_C_mul]
   have d:((X-C y)^j.val:R[X]).natDegree=j.val:=by simp[natDegree_pow]
   rw[coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
 rw[b,sum_comp];unfold ajB;rw[Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 have a:(X-C y).comp (C y+C π*X)=C π*X:=by
  rw[sub_comp,X_comp,C_comp]
  ring
 rw[mul_comp,C_comp,pow_comp,a,mul_pow,<-C_pow,<-mul_assoc,<-C_mul]
 rw[show monomial j.val (v j)=C (v j)*X^j.val from C_mul_X_pow_eq_monomial.symm,
  <-mul_assoc,<-C_mul]
 congr 2
 rw[mul_right_comm,<-pow_add,Nat.sub_add_cancel j.isLt.le]
lemma l7C (π y:R) (f:π≠0) (m:ℕ) (a:R[X]->Prop)
  (p:R[X]) (b:p.natDegree< m):
  (∃ q:R[X],p.comp (C y+C π*X)=C (π^m)*q/\a q) ↔
   ∃ v:Fin m->R,
    p=ajB ((us9 π y m m).mulVec v)/\a (ajB v):=by
 constructor
 ·rintro⟨q,eq,child⟩
  have h:aLf π y 1 m p:=by
   unfold aLf
   rw[pow_one]
   exact⟨q,eq⟩
  obtain⟨v,hv⟩:=l7B π y f m m p b h
  have e:p=ajB ((us9 π y m m).mulVec v):=by
   rw[<-u3O p b]
   congr 1
   funext i
   exact hv i
  have d:q=ajB v:=by
   have c:=hOe π y m v
   rw[<-e,eq] at c
   exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero _ f)) c
  exact⟨v,e,d ▸ child⟩
 ·rintro⟨v,rfl,child⟩
  exact⟨ajB v,hOe π y m v,child⟩
end
section
variable {R:Type*} [CommRing R] [IsDomain R]
noncomputable def meC (d:ℕ):(Fin d->R)→ₗ[R] R[X] where
 toFun:=ajB
 map_add' u v:=by
  unfold ajB
  simp only[Pi.add_apply,map_add,Finset.sum_add_distrib]
 map_smul' a u:=by
  unfold ajB
  rw[Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only[Pi.smul_apply,smul_eq_mul,smul_monomial,RingHom.id_apply]
noncomputable def emM {n:ℕ} (T:Fin n->R[X]):
  (Fin (∑ i,(T i).natDegree)->R)→ₗ[R] (Fin (∑ i,(T i).natDegree)->R):=
 LinearMap.pi fun j=>
  let k:=(finSigmaFinEquiv (n:=fun i=>(T i).natDegree)).symm j
  (lcoeff R k.2.val).comp ((modByMonicHom (T k.1)).comp (meC _))
lemma eer {n:ℕ} (T:Fin n->R[X])
  (v:Fin (∑ i,(T i).natDegree)->R) (i:Fin n) (j:Fin (T i).natDegree):
  emM T v (finSigmaFinEquiv ⟨i,j⟩)=((ajB v) %ₘ T i).coeff j.val:=by
 change ((ajB v) %ₘ T ((finSigmaFinEquiv (n:=fun i=>(T i).natDegree)).symm
  (finSigmaFinEquiv ⟨i,j⟩)).1).coeff _=_
 rw[Equiv.symm_apply_apply]
lemma ltL {n:ℕ} (T:Fin n->R[X])
  (f:∀ i,(T i).Monic) (h:Pairwise fun i j=>IsCoprime (T i) (T j))
  (g:∀ i,0<(T i).natDegree) (m:0< n):
  Function.Bijective (emM T):=by
 classical
 let d:= ∑ i,(T i).natDegree
 have c:(∏ i,T i).natDegree=d:=by
  rw[natDegree_prod Finset.univ T (fun i _=>(f i).ne_zero)]
 have l:0< d:=(g ⟨0,m⟩).trans_le
  (Finset.single_le_sum (fun i _=>Nat.zero_le ((T i).natDegree)) (Finset.mem_univ (⟨0,m⟩:Fin n)))
 have b (v:Fin d->R) (i:Fin n):
   ((ajB v) %ₘ T i).natDegree<(T i).natDegree:=
  natDegree_modByMonic_lt _ (f i) (fun e=>by have p:=g i;simp[e] at p)
 have a (v:Fin d->R):(ajB v).natDegree<(∏ i,T i).natDegree:=by
  rw[c]
  exact bOv v l
 constructor
 ·intro u v o
  have t (i:Fin n):(ajB u) %ₘ T i=(ajB v) %ₘ T i:=by
   rw[<-u3O _ (b u i),<-u3O _ (b v i)]
   congr 1
   funext j
   exact(eer T u i j).symm.trans
    ((congrFun o (finSigmaFinEquiv ⟨i,j⟩)).trans (eer T v i j))
  obtain⟨p,_,unique⟩:=fQL T (fun i=>(ajB u) %ₘ T i) f h (b u)
   (by rw[c];exact l)
  have s:=(unique _ ⟨a u,fun _=>rfl⟩).trans
   (unique _ ⟨a v,fun i=>(t i).symm⟩).symm
  funext i
  exact(u3N u i).symm.trans
   ((congrArg (fun p:R[X]=>p.coeff i.val) s).trans (u3N v i))
 ·intro v
  let r (i:Fin n):R[X]:=ajB (fun j:Fin (T i).natDegree=>v (finSigmaFinEquiv ⟨i,j⟩))
  obtain⟨p,prop,_⟩:=fQL T r f h (fun i=>bOv _ (g i))
   (by rw[c];exact l)
  have q:p.natDegree< d:=by rw[<-c];exact prop.1
  refine⟨fun j:Fin d=>p.coeff j.val,?_⟩
  funext j
  obtain⟨⟨i,k⟩,rfl⟩:=(finSigmaFinEquiv (n:=fun i=>(T i).natDegree)).surjective j
  rw[eer,u3O _ q,prop.2]
  exact u3N _ k
end
section
local notation (priority:=high) "X" => Polynomial.X
variable {R:Type*} [CommRing R] [IsDomain R]
noncomputable def u2R (T:R[X]) (d e:ℕ):
  Matrix (Fin (d+e)) (Fin (d+e)) R:=
 Matrix.of fun i j=>if j.val< d then if j.val=i.val then 1 else 0
  else (T*X^(j.val-d)).coeff i.val
lemma l3k (T:R[X]) (c:T.Monic)
  (d e:ℕ) (deg:T.natDegree=d):
  (u2R T d e).det=1:=by
 classical
 have a (j:Fin (d+e)) (hj:¬ j.val< d):
   (T*X^(j.val-d)).natDegree=j.val:=by
  rw[natDegree_mul c.ne_zero (pow_ne_zero _ X_ne_zero),natDegree_X_pow,deg]
  omega
 have l:(u2R T d e).IsUpperTriangular:=by
  intro i j k
  have f:j.val < i.val:=k
  simp only[u2R,Matrix.of_apply]
  split_ifs with h m
  ·omega
  ·rfl
  ·exact coeff_eq_zero_of_natDegree_lt ((a j h).trans_lt f)
 rw[Matrix.det_of_isUpperTriangular l]
 have b (j:Fin (d+e)):u2R T d e j j=1:=by
  simp only[u2R,Matrix.of_apply,ite_self,if_true]
  split_ifs with h
  ·rfl
  ·have g:=(c.mul (monic_X_pow (j.val-d))).leadingCoeff
   rw[<-coeff_natDegree,a j h] at g
   exact g
 simp[b]
lemma l3m (T p:R[X]) (a:T.Monic)
  (d e:ℕ) (deg:T.natDegree=d) (c:p.natDegree< d+e) (b:0< d):
  ∃ r v:R[X],r.natDegree< d/\(v=0\/v.natDegree< e)/\p=r+T*v:=by
 refine⟨p %ₘ T,p/ₘ T,?_,?_,(modByMonic_add_div p T).symm⟩
 ·rw[<-deg]
  exact natDegree_modByMonic_lt p a (fun h=>by simp[h] at deg;omega)
 ·by_cases zero:e=0
  ·left
   apply(divByMonic_eq_zero_iff a).2
   apply degree_lt_degree
   omega
  ·right
   rw[natDegree_divByMonic p a,deg]
   omega
end
end ProximityPrize.SubmissionBinaryLower.Ew
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial
open scoped Classical BigOperators
variable {R:Type*} [CommRing R] [IsDomain R]
structure ay6 (π:R) {d:ℕ} (P:(Fin d->R)->Prop) (total:ℕ) where
 M:Matrix (Fin d) (Fin d) R
 image:∀ v,P v↔∃ u,M.mulVec u=v
 unit:R
 isUnit_unit:IsUnit unit
 determinant:M.det=π^total*unit
noncomputable def ay6.transport {π:R} {d total:ℕ}
  {P Q:(Fin d->R)->Prop} (QZ:ay6 π P total)
  (A:Matrix (Fin d) (Fin d) R) (a:ℕ) (u:R) (uu:IsUnit u)
  (ad:A.det=π^a*u)
  (e:∀ v,Q v↔∃ k,P k/\A.mulVec k=v):
  ay6 π Q (a+total) where
 M:=A*QZ.M
 image v:=by
  rw[e]
  constructor
  ·rintro⟨k,hk,rfl⟩
   obtain⟨z,rfl⟩:=(QZ.image k).mp hk
   exact⟨z,Matrix.mulVec_mulVec _ _ _ |>.symm⟩
  ·rintro⟨z,rfl⟩
   exact⟨QZ.M.mulVec z,(QZ.image _).mpr ⟨z,rfl⟩,Matrix.mulVec_mulVec _ _ _⟩
 unit:=u*QZ.unit
 isUnit_unit:=uu.mul QZ.isUnit_unit
 determinant:=by
  rw[Matrix.det_mul,ad,QZ.determinant,pow_add]
  ring
noncomputable def ay6.root {π y:R} (d:π≠0) {m a:ℕ} (c:0< m)
  (C₀:R[X]->Prop) (b:ay6 π (fun v:Fin m->R=>C₀ (ajB v)) a):
  ay6 π
   (fun v:Fin m->R=> ∃ q:R[X],(ajB v).comp
    (C y+C π*Polynomial.X)=C (π^m)*q/\C₀ q) (triangle m+a):=by
 apply b.transport (us9 π y m m) (triangle m) 1 isUnit_one
 ·rw[l7A _ _ _ _ le_rfl,mul_one]
 ·intro v
  rw[l7C π y d m C₀ _ (bOv v c)]
  constructor
  ·rintro⟨k,eq,cond⟩
   refine⟨k,cond,?_⟩
   funext i
   exact(u3N _ i).symm.trans
    ((congrArg (fun p:R[X]=>p.coeff i.val) eq.symm).trans (u3N _ i))
  ·rintro⟨k,cond,rfl⟩
   exact⟨k,rfl,cond⟩
private lemma mmD {n:ℕ} {d:Fin n->ℕ}
  (M:∀ i,Matrix (Fin (d i)) (Fin (d i)) R):
  (Matrix.blockDiagonal' M).det=∏ i,(M i).det:=by
 classical
 rw[(Matrix.blockTriangular_blockDiagonal' M).det_fintype]
 apply Finset.prod_congr rfl
 intro i _
 let e:{j:(i:Fin n)×Fin (d i) // j.1=i} ≃ Fin (d i):=
  {toFun:=fun j=>j.2 ▸ j.1.2
   invFun:=fun j=>⟨⟨i,j⟩,rfl⟩
   left_inv:=by rintro⟨⟨k,j⟩,rfl⟩;rfl
   right_inv:=fun _=>rfl}
 rw[<-Matrix.det_reindex_self e]
 congr 1
 ext a b
 exact Matrix.blockDiagonal'_apply_eq M i a b
private lemma mmE {n:ℕ} {d:Fin n->ℕ}
  (M:∀ i,Matrix (Fin (d i)) (Fin (d i)) R)
  (v:((i:Fin n)×Fin (d i))->R) (i:Fin n) (j:Fin (d i)):
  (Matrix.blockDiagonal' M).mulVec v ⟨i,j⟩=(M i).mulVec (fun k=>v ⟨i,k⟩) j:=by
 classical
 unfold Matrix.mulVec dotProduct
 rw[Fintype.sum_sigma]
 rw[Finset.sum_eq_single i]
 ·simp
 ·intro k _ a
  apply Finset.sum_eq_zero
  intro l _
  change Matrix.blockDiagonal' M ⟨i,j⟩ ⟨k,l⟩ * v ⟨k,l⟩=0
  rw[Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm a),zero_mul]
 ·simp
noncomputable def ay6.blocks {π:R} {n:ℕ} {d:Fin n->ℕ}
  {P:∀ i,(Fin (d i)->R)->Prop} {num:Fin n->ℕ}
  (b:∀ i,ay6 π (P i) (num i)):
  ay6 π (fun v=> ∀ i,P i (fun j=>v (finSigmaFinEquiv ⟨i,j⟩)))
   (∑ i,num i):=by
 classical
 let M:=(Matrix.blockDiagonal' fun i=>(b i).M).reindex finSigmaFinEquiv finSigmaFinEquiv
 have a (v:Fin (∑ i,d i)->R) (i:Fin n) (j:Fin (d i)):
   M.mulVec v (finSigmaFinEquiv ⟨i,j⟩)=
    (b i).M.mulVec (fun k=>v (finSigmaFinEquiv ⟨i,k⟩)) j:=by
  unfold Matrix.mulVec dotProduct
  rw[<- (Fintype.sum_equiv (finSigmaFinEquiv (n:=d)) _ _ (fun _=>rfl))]
  have c (k:(i:Fin n)×Fin (d i)):
    M (finSigmaFinEquiv ⟨i,j⟩) (finSigmaFinEquiv k)=
     (Matrix.blockDiagonal' fun i=>(b i).M) ⟨i,j⟩ k:=by
   unfold M
   change (Matrix.blockDiagonal' fun i=>(b i).M)
    ((finSigmaFinEquiv (n:=d)).symm (finSigmaFinEquiv ⟨i,j⟩))
    ((finSigmaFinEquiv (n:=d)).symm (finSigmaFinEquiv k))=_
   rw[Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  simp only[c]
  exact mmE (fun i=>(b i).M) (fun k=>v (finSigmaFinEquiv k)) i j
 refine⟨M,?_,∏ i,(b i).unit,?_,?_⟩
 ·intro v
  constructor
  ·intro h
   choose coords hc using fun i=>((b i).image _).mp (h i)
   refine⟨fun k=>coords (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2,?_⟩
   funext k
   obtain⟨⟨i,j⟩,rfl⟩:=(finSigmaFinEquiv (n:=d)).surjective k
   rw[a]
   have c:(fun k:Fin (d i)=>
     coords (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i,k⟩)).1
      (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i,k⟩)).2)=coords i:=by
    funext l
    have e:=(finSigmaFinEquiv (n:=d)).symm_apply_apply ⟨i,l⟩
    exact congrArg (fun t:(k:Fin n)×Fin (d k)=>coords t.1 t.2) e
   rw[c]
   exact congrFun (hc i) j
  ·rintro⟨u,rfl⟩ i
   apply((b i).image _).mpr
   refine⟨fun j=>u (finSigmaFinEquiv ⟨i,j⟩),?_⟩
   funext j
   exact(a u i j).symm
 ·exact IsUnit.prod_univ_iff.mpr fun i=>(b i).isUnit_unit
 ·rw[Matrix.det_reindex_self,mmD]
  simp only[ay6.determinant,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
noncomputable def ay6.crt {π:R} {n:ℕ}
  (T:Fin n->R[X]) (c:∀ i,(T i).Monic) (f:Pairwise fun i j=>IsCoprime (T i) (T j))
  (d:∀ i,0<(T i).natDegree) (q:0< n)
  (P:Fin n->R[X]->Prop) (num:Fin n->ℕ)
  (b:∀ i,ay6 π (fun v:Fin (T i).natDegree->R=>P i (ajB v)) (num i)):
  ay6 π (fun v:Fin (∑ i,(T i).natDegree)->R=>
   ∀ i,P i (ajB v %ₘ T i)) (∑ i,num i):=by
 let e:=LinearEquiv.ofBijective (emM T) (ltL T c f d q)
 let A:=e.symm.toLinearMap.toMatrix'
 have o:IsUnit A.det:=by
  apply Matrix.isUnit_det_of_left_inverse (B:=e.toLinearMap.toMatrix')
  have g:e.toLinearMap.comp e.symm.toLinearMap=LinearMap.id:=by
   apply LinearMap.ext
   exact e.apply_symm_apply
  rw[<-LinearMap.toMatrix'_comp,g,LinearMap.toMatrix'_id]
 have m (v):A.mulVec v=e.symm v:=by
  rw[<-Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  rfl
 have l (v):(∀ i,P i (ajB v %ₘ T i)) ↔
   ∀ i,P i (ajB (fun j=>(e v) (finSigmaFinEquiv ⟨i,j⟩))):=by
  apply forall_congr'
  intro i
  have g:(fun j=>(e v) (finSigmaFinEquiv ⟨i,j⟩))=
    (fun j:Fin (T i).natDegree=>((ajB v) %ₘ T i).coeff j.val):=by
   funext j
   exact eer T v i j
  rw[g,u3O]
  exact natDegree_modByMonic_lt _ (c i) (fun h=>by have p:=d i;simp[h] at p)
 have h:=(ay6.blocks b).transport A 0 A.det o (by simp) (Q:=fun v=>
  ∀ i,P i (ajB v %ₘ T i)) (fun v=>by
   rw[l]
   constructor
   ·intro a
    exact⟨e v,a,(m _).trans (e.symm_apply_apply v)⟩
   ·rintro⟨k,a,h⟩
    rw[m] at h
    rwa [<-h,e.apply_symm_apply])
 simpa only[zero_add] using h
end ProximityPrize.SubmissionBinaryLower.Ew
end
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial
open scoped Classical BigOperators
variable {R:Type*} [CommRing R] [IsDomain R]
private lemma l3l (T:R[X]) (d e:ℕ)
  (u:Fin d->R) (v:Fin e->R) (i:Fin (d+e)):
  ((u2R T d e).mulVec (fun j=>j.addCases u v)) i
   = (ajB u+T*ajB v).coeff i.val:=by
 classical
 unfold Matrix.mulVec dotProduct
 rw[Fin.sum_univ_add]
 simp only[Fin.addCases_left,Fin.addCases_right,u2R,Matrix.of_apply,
  Fin.val_castAdd,Fin.val_natAdd]
 rw[coeff_add]
 unfold ajB
 rw[Finset.mul_sum,finsetSum_coeff,finsetSum_coeff]
 congr 1
 ·apply Finset.sum_congr rfl
  intro j _
  rw[if_pos j.isLt]
  simp only[coeff_monomial,Finsupp.single_apply]
  split_ifs<;>simp_all
 ·apply Finset.sum_congr rfl
  intro j _
  rw[if_neg (by omega:¬ d+j.val< d),Nat.add_sub_cancel_left]
  rw[<-C_mul_X_pow_eq_monomial]
  have a:T*(C (v j)*Polynomial.X^j.val)=C (v j)*(T*Polynomial.X^j.val):=by ring
  rw[a,coeff_C_mul,mul_comm]
private lemma hBy (T:R[X]) (d e:ℕ)
  (f:T.Monic) (deg:T.natDegree=d) (b:0< d)
  (u:Fin d->R) (v:Fin e->R):
  ajB ((u2R T d e).mulVec (fun j=>j.addCases u v))=
   ajB u+T*ajB v:=by
 have a:(ajB u+T*ajB v).natDegree< d+e:=by
  by_cases c:0< e
  ·apply(natDegree_add_le _ _).trans_lt
   refine max_lt (by have q:=bOv u b;omega) ?_
   have p:=bOv v c
   exact(natDegree_mul_le (p:=T) (q:=ajB v)).trans_lt (by omega)
  ·have g:e=0:=by omega
   subst e
   have z:v=0:=Subsingleton.elim _ _
   rw[z,ehI,mul_zero,add_zero,Nat.add_zero]
   exact bOv u b
 rw[<-u3O _ a]
 congr 1
 funext i
 exact l3l T d e u v i
noncomputable def ay6.extend {π:R} {d a:ℕ}
  (T:R[X]) (c:T.Monic) (deg:T.natDegree=d) (m:0< d) (e:ℕ)
  (P:R[X]->Prop) (b:ay6 π (fun v:Fin d->R=>P (ajB v)) a)
  (f:∀ p q:R[X],P (p+T*q)↔P p):
  ay6 π (fun v:Fin (d+e)->R=>P (ajB v)) a:=by
 classical
 let B:=(Matrix.fromBlocks b.M (0:Matrix (Fin d) (Fin e) R) (0:Matrix (Fin e) (Fin d) R) (1:Matrix (Fin e) (Fin e) R)).reindex
  finSumFinEquiv finSumFinEquiv
 have n:B.det=π^a*b.unit:=by
  unfold B
  rw[Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one,b.determinant]
 have w (z:Fin (d+e)->R) (u:Fin d->R) (v:Fin e->R)
   (zz:z=fun j=>j.addCases u v) (i:Fin (d+e)):
   B.mulVec z i=i.addCases (b.M.mulVec u) v:=by
  rw[zz]
  induction i using Fin.addCases with
  | left k=>
   simp only[Fin.addCases_left,Matrix.mulVec,dotProduct]
   rw[Fin.sum_univ_add]
   simp[B,Matrix.reindex_apply,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂]
  | right k=>
   simp only[Fin.addCases_right,Matrix.mulVec,dotProduct]
   rw[Fin.sum_univ_add]
   simp[B,Matrix.reindex_apply,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.one_apply]
 let E:=u2R T d e
 refine⟨E*B,?_,b.unit,b.isUnit_unit,?_⟩
 ·intro z
  constructor
  ·intro G
   obtain⟨r,h,rd,t,decomp⟩:=l3m T (ajB z) c d e deg
    (bOv z (by omega)) m
   have D:P r:=(f r h).mp (decomp ▸ G)
   let s (i:Fin d):=r.coeff i.val
   let g (i:Fin e):=h.coeff i.val
   have l:ajB s=r:=u3O r rd
   have o:ajB g=h:=by
    rcases t with I | t
    ·subst h
     have e:g=0:=by funext i;simp[g]
     rw[e,ehI]
    ·exact u3O h t
   obtain⟨u,ue⟩:=(b.image s).mp (l ▸ D)
   refine⟨fun j=>j.addCases u g,?_⟩
   rw[<-Matrix.mulVec_mulVec]
   have A:B.mulVec (fun j=>j.addCases u g)=(fun j=>j.addCases s g):=by
    funext j
    rw[w _ u g rfl,ue]
   rw[A]
   have C:ajB (E.mulVec (fun j=>j.addCases s g))=ajB z:=by
    rw[hBy T d e c deg m,l,o,<-decomp]
   funext i
   exact(u3N _ i).symm.trans
    ((congrArg (fun p:R[X]=>p.coeff i.val) C).trans (u3N _ i))
  ·rintro⟨x,rfl⟩
   let u:Fin d->R:=fun i=>x (Fin.castAdd e i)
   let v:Fin e->R:=fun i=>x (Fin.natAdd d i)
   have H:x=fun j=>j.addCases u v:=by
    funext j
    induction j using Fin.addCases<;>simp[u,v]
   rw[<-Matrix.mulVec_mulVec]
   have y:B.mulVec x=fun j=>j.addCases (b.M.mulVec u) v:=by
    funext j
    exact w x u v H j
   rw[y,hBy T d e c deg m,f]
   exact(b.image _).mpr ⟨u,rfl⟩
 ·rw[Matrix.det_mul,l3k T c d e deg,one_mul,n]
end ProximityPrize.SubmissionBinaryLower.Ew
end
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
variable {R k:Type*} [CommRing R] [IsDomain R] [Field k]
def TJ.cost:{h:ℕ}->TJ R h->ℕ
 | 0,node=>triangle node.2
 | _+1,node=>triangle node.2.1+(node.2.2.map TJ.cost).sum
def TJ.admissible (c:R→+*k):{h:ℕ}->TJ R h->Prop
 | 0,node=>0< node.2
 | _+1,node=>
  0< node.2.1/\(node.2.2.map TJ.mass).sum<=node.2.1 /\
   node.2.2.Pairwise (fun a b=>c a.center≠c b.center) /\
   ∀ child∈node.2.2,TJ.admissible c child
lemma TJ.ic7 (b:R→+*k) {h:ℕ} {T:TJ R h}
  (a:T.admissible b):0< T.mass:=by
 cases h with
 | zero=>exact a
 | succ _=>exact a.1
lemma TJ.ia8 (b:R→+*k) {h:ℕ} {T:TJ R h}
  (a:T.admissible b):T.eo6:=by
 induction h with
 | zero=>trivial
 | succ h ih=>
  exact⟨a.2.1,fun c d=>ih (a.2.2.2 c d)⟩
noncomputable def ay6.free (π:R) (d:ℕ):
  ay6 π (fun _:Fin d->R=>True) 0 where
 M:=1
 image _:=by simp
 unit:=1
 isUnit_unit:=isUnit_one
 determinant:=by simp
private lemma TJ.irh (π:R) {h:ℕ} (a:TJ R h)
  {T p q:R[X]} (b:a.satisfies π T):
  a.satisfies π (p+T*q)↔a.satisfies π p:=by
 constructor
 ·intro h
  have e:=TJ.add π a _ _ h (TJ.mul_right π a _ (-q) b)
  simpa only[mul_neg,add_neg_cancel_right] using e
 ·intro h
  exact TJ.add π a _ _ h (TJ.mul_right π a _ _ b)
private noncomputable def ay6.resize {π:R} {d e a:ℕ}
  (P:R[X]->Prop) (c:d=e)
  (b:ay6 π (fun v:Fin d->R=>P (ajB v)) a):
  ay6 π (fun v:Fin e->R=>P (ajB v)) a:=by
 subst e
 exact b
private noncomputable def fBA (π:R) (d:R→+*k) (s:d π=0)
  (t:∀ x,d x≠0->IsUnit x) {h n:ℕ} (F:Fin n->TJ R h)
  (m:∀ i,(F i).admissible d)
  (f:Pairwise fun i j=>d (F i).center≠d (F j).center)
  (D:ℕ) (Q:(∑ i,(F i).mass)<=D)
  (b:∀ i,ay6 π (fun v:Fin (F i).mass->R=>
   (F i).satisfies π (ajB v)) (F i).cost):
  ay6 π (fun v:Fin D->R=> ∀ i,(F i).satisfies π (ajB v))
   (∑ i,(F i).cost):=by
 classical
 by_cases E:0< n
 ·choose roots len satisfies RG using fun i=>
   (F i).ia3 π ((F i).ia8 d (m i))
  let T (i:Fin n):=aCA (roots i)
  have r (i:Fin n):(T i).Monic:=hzJ _
  have o (i:Fin n):(T i).natDegree=(F i).mass:=
   (lZU _).trans (len i)
  have y (i:Fin n):0<(T i).natDegree:=by
   rw[o]
   exact(F i).ic7 d (m i)
  have g (i:Fin n) (x:R) (hx:x∈roots i):d x=d (F i).center:=by
   apply sub_eq_zero.mp
   rw[<-map_sub]
   obtain⟨z,e⟩:=RG i x hx
   rw[e,map_mul,s,zero_mul]
  have B (i j:Fin n) (C:i≠j):IsCoprime (T i) (T j):=by
   apply lZT
   intro a L b N
   apply t
   rw[map_sub,g i a L,g j b N]
   exact sub_ne_zero.mpr (f C)
  have I (i:Fin n):ay6 π (fun v:Fin (T i).natDegree->R=>
    (F i).satisfies π (ajB v)) (F i).cost:=by
   exact ay6.resize ((F i).satisfies π) (o i).symm (b i)
  let M:= ∑ i,(T i).natDegree
  have J:M<=D:=by simp[M,o,Q]
  have H:0< M:=(y ⟨0,E⟩).trans_le
   (Finset.single_le_sum (fun i _=>Nat.zero_le ((T i).natDegree)) (Finset.mem_univ (⟨0,E⟩:Fin n)))
  have A (v:Fin M->R):
    (∀ i,(F i).satisfies π (ajB v %ₘ T i)) ↔
     ∀ i,(F i).satisfies π (ajB v):=
   forall_congr' fun i=>(F i).imC π (T i) _ (satisfies i)
  let c:=ay6.crt T r (fun _ _ C=>B _ _ C) y E
   (fun i=>(F i).satisfies π) (fun i=>(F i).cost) I
  let K:ay6 π (fun v:Fin M->R=> ∀ i,(F i).satisfies π (ajB v))
    (∑ i,(F i).cost):=
   ⟨c.M,fun v=>(A v).symm.trans (c.image v),c.unit,c.isUnit_unit,c.determinant⟩
  let P:R[X]:= ∏ i,T i
  have w:P.Monic:=monic_prod_of_monic _ _ fun i _=>r i
  have u:P.natDegree=M:=natDegree_prod Finset.univ T fun i _=>(r i).ne_zero
  have l (p q:R[X]):
    (∀ i,(F i).satisfies π (p+P*q))↔∀ i,(F i).satisfies π p:=by
   apply forall_congr'
   intro i
   obtain⟨z,e⟩:=(Finset.dvd_prod_of_mem T (Finset.mem_univ i):T i∣P)
   have O:(F i).satisfies π P:=by
    unfold P
    rw[e]
    exact TJ.mul_right π (F i) _ z (satisfies i)
   exact TJ.irh π (F i) O
  have G:=ay6.extend P w u H (D-M) (fun p=>
   ∀ i,(F i).satisfies π p) K l
  exact ay6.resize (fun p=> ∀ i,(F i).satisfies π p) (Nat.add_sub_of_le J) G
 ·have S:n=0:=by omega
  subst n
  simpa using ay6.free π D
noncomputable def eop (π:R) (N:π≠0) (o:R→+*k) (z:o π=0)
  (A:∀ x,o x≠0->IsUnit x) {h n:ℕ} (F:Fin n->TJ R h)
  (s:∀ i,(F i).admissible o)
  (p:Pairwise fun i j=>o (F i).center≠o (F j).center)
  (D:ℕ) (L:(∑ i,(F i).mass)<=D):
  ay6 π (fun v:Fin D->R=> ∀ i,(F i).satisfies π (ajB v))
   (∑ i,(F i).cost):=by
 induction h generalizing n D with
 | zero=>
  apply fBA π o z A F s p D L
  intro i
  let d:=F i
  change R×ℕ at d
  let m:=d.2
  let y:=d.1
  have B:0< m:=s i
  let b:=ay6.root (y:=y) N B (fun _=>True) (ay6.free π m)
  have e (v:Fin m->R):
    TJ.satisfies π (h:=0) d (ajB v)↔∃ q:R[X],(ajB v).comp
     (C y+C π*Polynomial.X)=C (π^m)*q/\True:=by
   change aLf π y 1 m (ajB v)↔_
   simp[aLf,dvd_def]
  exact⟨b.M,fun v=>(e v).trans (b.image v),b.unit,b.isUnit_unit,
   by change b.M.det=π^triangle m*b.unit;simpa only[add_zero] using b.determinant⟩
 | succ h ih=>
  apply fBA π o z A F s p D L
  intro i
  let d:=F i
  change R×ℕ×List (TJ R h) at d
  let m:=d.2.1
  let y:=d.1
  let g:=d.2.2
  let G (j:Fin g.length):=g.get j
  have H:TJ.admissible o (h:=h+1) d:=s i
  have B:0< m:=H.1
  have t (j:Fin g.length):G j∈g:=List.get_mem _ _
  have P (j:Fin g.length):(G j).admissible o:=H.2.2.2 _ (t j)
  have w:g.Pairwise (fun a b=>o a.center≠o b.center):=H.2.2.1
  have E:Pairwise fun j l=>o (G j).center≠o (G l).center:=by
   intro j l Q
   rcases lt_or_gt_of_ne Q with J | K
   ·exact List.pairwise_iff_get.mp w _ _ J
   ·exact Ne.symm (List.pairwise_iff_get.mp w _ _ K)
  have u {f:TJ R h->ℕ}:(∑ j,f (G j))=(g.map f).sum:=by
   rw[<-List.sum_ofFn]
   congr 1
   apply List.ext_getElem<;>simp[G]
  have I:(∑ j,(G j).mass)<=m:=by rw[u];exact H.2.1
  let r:=ih G P E m I
  let b:=ay6.root (y:=y) N B
   (fun q=> ∀ j,(G j).satisfies π q) r
  have e (v:Fin m->R):
    TJ.satisfies π (h:=h+1) d (ajB v)↔∃ q:R[X],(ajB v).comp
     (C y+C π*Polynomial.X)=C (π^m)*q/\∀ j,(G j).satisfies π q:=by
   change (∃ q:R[X],(ajB v).comp (C y+C π*Polynomial.X)=C (π^m)*q /\
    ∀ c∈g,c.satisfies π q)↔_
   constructor
   ·rintro⟨q,eq,all⟩
    exact⟨q,eq,fun j=>all _ (t j)⟩
   ·rintro⟨q,eq,all⟩
    refine⟨q,eq,?_⟩
    intro c O
    obtain⟨j,hj⟩:=List.mem_iff_get.mp O
    exact hj ▸ all j
  refine⟨b.M,fun v=>(e v).trans (b.image v),b.unit,b.isUnit_unit,?_⟩
  change b.M.det=π^(triangle m+(g.map TJ.cost).sum)*b.unit
  rw[<-u]
  exact b.determinant
end ProximityPrize.SubmissionBinaryLower.Ew
end
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
variable {R k:Type*} [CommRing R] [IsDomain R] [Field k]
def TJ.aCD:{h:ℕ}->TJ R h->ℕ
 | 0,t=>t.2^2
 | _+1,t=>t.2.1^2+(t.2.2.map TJ.aCD).sum
def TJ.aSv:{h:ℕ}->TJ R h->TJ R h
 | 0,t=>(t.1,2*t.2)
 | _+1,t=>(t.1,2*t.2.1,t.2.2.map TJ.aSv)
@[simp] theorem TJ.double_center {h:ℕ} (t:TJ R h):
 t.aSv.center=t.center:=by cases h<;>rfl
@[simp] theorem TJ.double_mass {h:ℕ} (t:TJ R h):
 t.aSv.mass=2*t.mass:=by cases h<;>rfl
private lemma hT2 (m:ℕ):triangle (2*m)=2*triangle m+m^2:=by
 have a:=eip m
 have b:=eip (2*m)
 nlinarith
lemma TJ.irP {h:ℕ} (t:TJ R h):
  t.aSv.cost=2*t.cost+t.aCD:=by
 induction h with
 | zero=>
  change triangle (2*t.2)=2*triangle t.2+t.2^2
  exact hT2 _
 | succ h ih=>
  change triangle (2*t.2.1)+((t.2.2.map TJ.aSv).map TJ.cost).sum=
   2*(triangle t.2.1+(t.2.2.map TJ.cost).sum)+
    (t.2.1^2+(t.2.2.map TJ.aCD).sum)
  rw[hT2,List.map_map]
  generalize t.2.2=k
  induction k with
  | nil=>simp
  | cons s k step=>
   simp only[List.map_cons,List.sum_cons,Function.comp_apply,ih]
   omega
lemma TJ.ib1 (d:R→+*k) {h:ℕ} (t:TJ R h)
  (e:t.admissible d):t.aSv.admissible d:=by
 induction h with
 | zero=>
  change 0< t.2 at e
  change 0<2*t.2
  omega
 | succ h ih=>
  change 0< t.2.1/\_ at e
  change 0<2*t.2.1/\((t.2.2.map TJ.aSv).map TJ.mass).sum<=2*t.2.1 /\
   (t.2.2.map TJ.aSv).Pairwise (fun a b=>d a.center≠d b.center) /\
   ∀ c∈t.2.2.map TJ.aSv,c.admissible d
  refine⟨by omega,?_,?_,?_⟩
  ·rw[List.map_map]
   have g (l:List (TJ R h)):
     (l.map (TJ.mass∘TJ.aSv)).sum=2*(l.map TJ.mass).sum:=by
    induction l with
    | nil=>simp
    | cons a l ih=>simp[ih,Nat.mul_add]
   rw[g]
   exact Nat.mul_le_mul_left 2 e.2.1
  ·rw[List.pairwise_map]
   simpa only[TJ.double_center] using e.2.2.1
  ·intro c f
   obtain⟨s,hs,rfl⟩:=List.mem_map.mp f
   exact ih s (e.2.2.2 _ hs)
lemma TJ.iiD (π:R) {h:ℕ} (t:TJ R h):
  t.satisfies π 0:=by
 induction h with
 | zero=>simp[TJ.satisfies,aLf]
 | succ h ih=>
  exact⟨0,by simp,fun c _=>ih c⟩
lemma TJ.ia0 (π:R) {h:ℕ} (t:TJ R h) (p q:R[X])
  (a:t.satisfies π p) (b:t.satisfies π q):t.aSv.satisfies π (p*q):=by
 induction h generalizing p q with
 | zero=>
  change aLf π t.1 1 (2*t.2) (p*q)
  rw[two_mul]
  exact lpb _ _ _ _ _ a b
 | succ h ih=>
  obtain⟨u,eu,hu⟩:=a
  obtain⟨v,ev,hv⟩:=b
  refine⟨u*v,?_,?_⟩
  ·change (p*q).comp (C t.1+C π*Polynomial.X)=C (π^(2*t.2.1))*(u*v)
   rw[mul_comp,eu,ev,two_mul,pow_add,map_mul]
   ring
  ·intro c d
   obtain⟨s,hs,rfl⟩:=List.mem_map.mp d
   exact ih s _ _ (hu s hs) (hv s hs)
noncomputable def ay6.polynomial {π:R} {n idx:ℕ}
  (P:R[X]->Prop) (B:ay6 π (fun v:Fin n->R=>P (ajB v)) idx):
  dtS π P n idx where
 matrix:=B.M
 a2m j:=by
  apply(B.image _).mpr
  exact⟨Pi.single j 1,by funext i;simp⟩
 spans p h hp:=by
  have r:=u3O p h
  obtain⟨v,eq⟩:=(B.image (fun i=>p.coeff i.val)).mp (by rw[r];exact hp)
  exact⟨v,fun i=>(congrFun eq i).symm⟩
 unit:=B.unit
 unit_isUnit:=B.isUnit_unit
 det_eq:=B.determinant
lemma lP1 (π:R) (z:π≠0)
  (l:R→+*k) (m:l π=0) (o:∀ x,l x≠0->IsUnit x)
  {h n:ℕ} (F:Fin n->TJ R h)
  (A:∀ i,(F i).admissible l)
  (c:Pairwise fun i j=>l (F i).center≠l (F j).center)
  (f g:R[X]) (d e:ℕ) (E:0< d) (G:0< e)
  (H:f.natDegree<=d) (I:g.natDegree<=e)
  (q:(∑ i,(F i).mass)<=d) (r:(∑ i,(F i).mass)<=e)
  (J:∀ i,(F i).satisfies π f) (K:∀ i,(F i).satisfies π g):
  π^(∑ i,(F i).aCD)∣resultant f g d e:=by
 let P (p:R[X]):= ∀ i,(F i).satisfies π p
 let Q (p:R[X]):= ∀ i,(F i).aSv.satisfies π p
 let w:=(eop π z l m o F A c d q).polynomial P
 let y:=(eop π z l m o F A c e r).polynomial P
 have v (i:Fin n):(F i).aSv.admissible l:=TJ.ib1 l _ (A i)
 have s:Pairwise fun i j=>l (F i).aSv.center≠l (F j).aSv.center:=by
  simpa only[TJ.double_center] using c
 have u:(∑ i,(F i).aSv.mass)<=d+e:=by
  simp only[TJ.double_mass,<-Finset.mul_sum]
  omega
 have t:(∑ i,(F i).aSv.cost)=2*(∑ i,(F i).cost)+(∑ i,(F i).aCD):=by
  simp only[TJ.irP,Finset.sum_add_distrib,Finset.mul_sum]
 have D:=(eop π z l m o (fun i=>(F i).aSv)
  v s (d+e) u).polynomial Q
 apply ljB π z P Q (fun _=>TJ.iiD _ _)
  (fun a b B C i=>TJ.ia0 _ _ a b (B i) (C i))
  (fun a b B C i=>TJ.add _ _ a b (B i) (C i)) f g d e E G H I J K _ _ w y
 rwa [<-t]
