import ProximityPrize.SubmissionBinaryLower.PrefixLatticeBudget6407
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Taylor
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {R:Type*} [CommRing R] [IsDomain R]
def B83 (π y:R) (s m:ℕ) (p:R[X]):Prop:=
 C (π^m)∣p.comp (C y+C (π^s)*X)
theorem Rod (π y:R) (s m:ℕ) {p q:R[X]}
  (hp:B83 π y s m p) (hq:B83 π y s m q):
  B83 π y s m (p+q):=by
 unfold B83 at*
 rw[add_comp]
 exact dvd_add hp hq
theorem Roe (π y:R) (s m n:ℕ) {p q:R[X]}
  (hp:B83 π y s m p) (hq:B83 π y s n q):
  B83 π y s (m+n) (p*q):=by
 unfold B83 at*
 rw[mul_comp,pow_add,C_mul]
 exact mul_dvd_mul hp hq
theorem SUC (π y:R) (pn:π≠0) (m:ℕ) (p:R[X]):
  B83 π y 1 m p↔∀ j,π^(m-j)∣(taylor y p).coeff j:=by
 unfold B83
 simp only[pow_one]
 have shift:p.comp (C y+C π*X)=(taylor y p).comp (C π*X):=by
  rw[taylor_apply,comp_assoc,add_comp,X_comp,C_comp,add_comm]
 rw[shift,C_dvd_iff_dvd_coeff]
 simp only[comp_C_mul_X_coeff]
 constructor
 .intro h j
  by_cases jle:j<=m
  .have d:=h j
   rw[show m=j+(m-j) by omega,pow_add,mul_comm ((taylor y p).coeff j)] at d
   exact (mul_dvd_mul_iff_left (pow_ne_zero _ pn)).mp d
  .rw[Nat.sub_eq_zero_of_le (by omega),pow_zero]
   exact one_dvd _
 .intro h j
  by_cases jle:j<=m
  .rw[show m=j+(m-j) by omega,pow_add,mul_comm ((taylor y p).coeff j)]
   exact mul_dvd_mul dvd_rfl (h j)
  .exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega:m<=j)) _
noncomputable def us9 (π y:R) (m D:ℕ):Matrix (Fin D) (Fin D) R:=
 Matrix.of fun i j=>π^(m-j.val)*(((X-C y)^j.val).coeff i.val)
private theorem Jk0 (m D:ℕ) (mD:m<=D):
  (∑ j:Fin D,(m-j.val))=triangle m:=by
 rw[Fin.sum_univ_eq_sum_range (fun j:ℕ=>m-j)]
 have MG:(∑ j∈Finset.range D,(m-j))=∑ j∈Finset.range m,(m-j):=by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr mD)
  intro j _ not
  exact Nat.sub_eq_zero_of_le (by have:¬j<m:=fun h=>not (Finset.mem_range.mpr h);omega)
 rw[MG]
 clear MG mD
 induction m with
 | zero=>simp[triangle]
 | succ m ih=>
  rw[Finset.sum_range_succ']
  simp only[tsub_zero,Nat.succ_eq_add_one,Nat.add_sub_add_right]
  rw[ih]
  have u:=IEF m
  have v:=IEF (m+1)
  nlinarith
theorem ST7 (π y:R) (m D:ℕ) (mD:m<=D):
  (us9 π y m D).det=π^(triangle m):=by
 have upper:(us9 π y m D).IsUpperTriangular:=by
  intro i j hi
  change j.val< i.val at hi
  unfold us9
  rw[Matrix.of_apply]
  have deg:((X-C y)^j.val:R[X]).natDegree<=j.val:=by
   rw[natDegree_pow,natDegree_X_sub_C,mul_one]
  rw[coeff_eq_zero_of_natDegree_lt (deg.trans_lt hi),mul_zero]
 rw[Matrix.det_of_isUpperTriangular upper]
 have diag (i:Fin D):us9 π y m D i i=π^(m-i.val):=by
  unfold us9
  rw[Matrix.of_apply]
  have mono:=(monic_X_sub_C y).pow i.val
  have deg:((X-C y)^i.val:R[X]).natDegree=i.val:=by
   rw[natDegree_pow,natDegree_X_sub_C,mul_one]
  have lc:=mono.leadingCoeff
  rw[<-coeff_natDegree,deg] at lc
  rw[lc,mul_one]
 simp only[diag]
 have powers:(∏ i∈Finset.univ,π^(m-(i:Fin D).val))=
   π^(∑ i∈Finset.univ,(m-(i:Fin D).val)):=by
  have gen (s:Finset (Fin D)):(∏ i∈s,π^(m-i.val))=π^(∑ i∈s,(m-i.val)):=by
   induction s using Finset.induction_on with
   | empty=>simp
   | @insert x s h ih=>rw[Finset.prod_insert h,Finset.sum_insert h,ih,pow_add]
  exact gen _
 rw[powers,Jk0 m D mD]
theorem ST8 (π y:R) (pn:π≠0) (m D:ℕ)
  (p:R[X]) (degree:p.natDegree<D) (Kw:B83 π y 1 m p):
  ∃ v:Fin D->R,∀ i:Fin D,p.coeff i.val=
   ∑ j:Fin D,us9 π y m D i j*v j:=by
 have Fru:=(SUC π y pn m p).mp Kw
 choose v hv using fun j:Fin D=>Fru j.val
 have td:(taylor y p).natDegree<D:=(natDegree_taylor _ _).trans_lt degree
 have e:=(taylor y p).as_sum_range_C_mul_X_pow' td
 rw[<-Fin.sum_univ_eq_sum_range (fun j:ℕ=>C ((taylor y p).coeff j)*X^j)] at e
 have ex:=congrArg (taylorAlgHom (-y)) e
 change taylor (-y) (taylor y p)=taylorAlgHom (-y)
  (∑ j:Fin D,C ((taylor y p).coeff j)*X^j.val) at ex
 rw[taylor_taylor,neg_add_cancel,taylor_zero,map_sum] at ex
 refine ⟨v,?_⟩
 intro i
 rw[ex,finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro j _
 have yy:X+C (-y)=X-C y:=by simp[sub_eq_add_neg]
 change (taylor (-y) (C ((taylor y p).coeff j.val)*X^j.val)).coeff i.val=
  us9 π y m D i j*v j
 rw[taylor_mul,taylor_C,taylor_X_pow,yy,coeff_C_mul,hv]
 simp only[us9,Matrix.of_apply]
 ring
end ProximityPrize.SubmissionBinaryLower.ucD
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {R:Type*} [CommRing R] [IsDomain R]
def AJ1 (R:Type*):ℕ->Type _
 | 0=>R × ℕ
 | h+1=>R × ℕ × List (AJ1 R h)
def AJ1.center:{h:ℕ}->AJ1 R h->R
 | 0,node=>node.1
 | _+1,node=>node.1
def AJ1.mass:{h:ℕ}->AJ1 R h->ℕ
 | 0,node=>node.2
 | _+1,node=>node.2.1
def AJ1.consistent:{h:ℕ}->AJ1 R h->Prop
 | 0,_=>True
 | _+1,node=>
   (node.2.2.map AJ1.mass).sum<=node.2.1/\
    ∀ child∈node.2.2,AJ1.consistent child
noncomputable def AJ1.satisfies (π:R):{h:ℕ}->AJ1 R h->R[X]->Prop
 | 0,node,p=>B83 π node.1 1 node.2 p
 | _+1,node,p=>
   ∃ q:R[X],p.comp (C node.1+C π*X)=C (π^node.2.1)*q/\
    ∀ child∈node.2.2,AJ1.satisfies π child q
theorem AJ1.mul_right (π:R) {h:ℕ} (node:AJ1 R h) (p q:R[X])
  (hp:node.satisfies π p):node.satisfies π (p*q):=by
 induction h generalizing p q with
 | zero=>
  change R × ℕ at node
  rcases node with ⟨y,m⟩
  change B83 π y 1 m (p*q)
  change B83 π y 1 m p at hp
  unfold B83 at hp ⊢
  rw[mul_comp]
  exact dvd_mul_of_dvd_left hp _
 | succ h ih=>
  change R × ℕ × List (AJ1 R h) at node
  rcases node with ⟨y,m,children⟩
  obtain ⟨r,e,child⟩:=hp
  refine ⟨r*q.comp (C y+C π*X),?_,?_⟩
  .rw[mul_comp,e,mul_assoc]
  .intro c hc
   exact ih c _ _ (child c hc)
theorem AJ1.add (π:R) {h:ℕ} (node:AJ1 R h) (p q:R[X])
  (hp:node.satisfies π p) (hq:node.satisfies π q):node.satisfies π (p+q):=by
 induction h generalizing p q with
 | zero=>
  change R × ℕ at node
  rcases node with ⟨y,m⟩
  exact Rod π y 1 m hp hq
 | succ h ih=>
  change R × ℕ × List (AJ1 R h) at node
  rcases node with ⟨y,m,children⟩
  obtain ⟨v,ev,cv⟩:=hp
  obtain ⟨w,ew,cw⟩:=hq
  refine ⟨v+w,?_,?_⟩
  .rw[add_comp,ev,ew,mul_add]
  .intro c hc
   exact ih c _ _ (cv c hc) (cw c hc)
theorem AJ1.remainder_iff (π:R) {h:ℕ} (node:AJ1 R h) (T p:R[X])
  (hT:node.satisfies π T):
  node.satisfies π (p %ₘ T)↔node.satisfies π p:=by
 have d:=AJ1.mul_right π node T (p/ₘ T) hT
 constructor
 .intro hr
  rw[<-modByMonic_add_div p T]
  exact AJ1.add π node _ _ hr d
 .intro hp
  rw[modByMonic_eq_sub_mul_div,sub_eq_add_neg]
  apply AJ1.add π node _ _ hp
  rw[<-mul_neg]
  exact AJ1.mul_right π node T _ hT
noncomputable def BmD (roots:List R):R[X]:=
 (roots.map fun x=>X-C x).prod
theorem Mp2 (a b:List R):
  BmD (a++b)=BmD a*BmD b:=by
 simp[BmD,List.map_append,List.prod_append]
theorem Mp4 (roots:List R):(BmD roots).Monic:=by
 induction roots with
 | nil=>simp[BmD]
 | cons x xs ih=>
  exact (monic_X_sub_C x).mul ih
theorem SNx (roots:List R):(BmD roots).natDegree=roots.length:=by
 induction roots with
 | nil=>simp[BmD]
 | cons x xs ih=>
  change ((X-C x)*BmD xs).natDegree=xs.length+1
  rw[natDegree_mul (X_sub_C_ne_zero _) (Mp4 xs).ne_zero,natDegree_X_sub_C,ih,Nat.add_comm]
theorem Mp3 (π y:R) (roots:List R):
  (BmD (roots.map fun x=>y+π*x)).comp (C y+C π*X)=
   C (π^roots.length)*BmD roots:=by
 induction roots with
 | nil=>simp[BmD]
 | cons x xs ih=>
  change ((X-C (y+π*x))*BmD (xs.map fun z=>y+π*z)).comp (C y+C π*X)=
   C (π^(xs.length+1))*((X-C x)*BmD xs)
  have one:(X-C (y+π*x)).comp (C y+C π*X)=C π*(X-C x):=by
   rw[sub_comp,X_comp,C_comp,map_add,map_mul]
   ring
  rw[mul_comp,one,ih,pow_succ,map_mul]
  ring
private theorem Lo {T:Type*} (roots:T->List R) (children:List T) (c:T)
  (AFa:c∈children):BmD (roots c)∣BmD (children.flatMap roots):=by
 induction children with
 | nil=>simp at AFa
 | cons b bs ih=>
  rw[List.flatMap_cons,Mp2]
  rcases List.mem_cons.mp AFa with rfl | stay
  .exact dvd_mul_right _ _
  .exact dvd_mul_of_dvd_right (ih stay) _
theorem AJ1.monic_annihilator_chart (π:R) {h:ℕ} (T:AJ1 R h)
  (good:T.consistent):
  ∃ roots:List R,roots.length=T.mass/\T.satisfies π (BmD roots)/\
   ∀ x∈roots,π∣x-T.center:=by
 classical
 induction h with
 | zero=>
  change R × ℕ at T
  rcases T with ⟨y,m⟩
  let roots:=(List.replicate m (0:R)).map (fun z=>y+π*z)
  have AHN (x:R) (hx:x∈roots):π∣x-y:=by
   obtain ⟨z,_,rfl⟩:=List.mem_map.mp hx
   exact ⟨z,by ring⟩
  refine ⟨roots,by simp[roots,AJ1.mass],?_,AHN⟩
  change B83 π y 1 m (BmD roots)
  unfold B83
  rw[pow_one,show (BmD roots).comp (C y+C π*X)=_ from
   Mp3 π y (List.replicate m (0:R))]
  simp
 | succ h ih=>
  change R × ℕ × List (AJ1 R h) at T
  rcases T with ⟨y,m,children⟩
  have gl:(children.map AJ1.mass).sum<=m:=good.1
  have gc (c:AJ1 R h) (hc:c∈children):=ih c (good.2 c hc)
  let sub (c:AJ1 R h):List R:=
   if hc:c∈children then Classical.choose (gc c hc) else []
  have props (c:AJ1 R h) (hc:c∈children):
    (sub c).length=c.mass/\c.satisfies π (BmD (sub c)):=by
   unfold sub
   rw[dif_pos hc]
   exact ⟨(Classical.choose_spec (gc c hc)).1,(Classical.choose_spec (gc c hc)).2.1⟩
  let extra:=List.replicate (m-(children.map AJ1.mass).sum) (0:R)
  let K2:=children.flatMap sub++extra
  have Daa:(children.flatMap sub).length=(children.map AJ1.mass).sum:=by
   rw[List.length_flatMap]
   congr 1
   exact List.map_congr_left fun c hc=>(props c hc).1
  have len:K2.length=m:=by
   simp only[K2,extra,List.length_append,List.length_replicate,Daa]
   omega
  let roots:=K2.map (fun z=>y+π*z)
  have AHN (x:R) (hx:x∈roots):π∣x-y:=by
   obtain ⟨z,_,rfl⟩:=List.mem_map.mp hx
   exact ⟨z,by ring⟩
  refine ⟨roots,by simpa [roots,AJ1.mass] using len,?_,AHN⟩
  change ∃ q,(BmD roots).comp (C y+C π*X)=C (π^m)*q/\
   ∀ c∈children,c.satisfies π q
  refine ⟨BmD K2,?_,?_⟩
  .have e:=Mp3 π y K2
   rwa [len] at e
  .intro c hc
   have d:BmD (sub c)∣BmD K2:=by
    unfold K2
    rw[Mp2]
    exact dvd_mul_of_dvd_left (Lo sub children c hc) _
   obtain ⟨p,e⟩:=d
   rw[e]
   exact AJ1.mul_right π c _ p (props c hc).2
end ProximityPrize.SubmissionBinaryLower.ucD
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial
open scoped Classical BigOperators
variable {R I:Type*} [CommRing R] [IsDomain R] [Fintype I]
theorem LIw (T r:I->R[X]) (mono:∀ i,(T i).Monic)
  (WU:Pairwise (fun i j=>IsCoprime (T i) (T j)))
  (small:∀ i,(r i).natDegree<(T i).natDegree)
  (pos:0<(∏ i,T i).natDegree):
  ∃! p:R[X],p.natDegree<(∏ i,T i).natDegree/\∀ i,p %ₘ T i=r i:=by
 classical
 let E (i:I):R[X]:=∏ j∈Finset.univ.erase i,T j
 have copE (i:I):IsCoprime (T i) (E i):=IsCoprime.prod_right fun j hj=>
  WU (Ne.symm (Finset.mem_erase.mp hj).1)
 choose u v bez using copE
 let p₀:R[X]:=∑ i,v i*E i*r i
 have md (i:I):T i∣p₀-r i:=by
  have diag:T i∣v i*E i*r i-r i:=by
   refine ⟨-(u i*r i),?_⟩
   calc
    _=(v i*E i-1)*r i:=by ring
    _=(v i*E i-(u i*T i+v i*E i))*r i:=by rw[bez]
    _=_:=by ring
  have off:T i∣∑ j∈Finset.univ.erase i,v j*E j*r j:=by
   apply Finset.dvd_sum
   intro j hj
   have h:i∈Finset.univ.erase j:=Finset.mem_erase.mpr
    ⟨Ne.symm (Finset.mem_erase.mp hj).1,Finset.mem_univ _⟩
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem T h) _) _
  have eq:=Finset.sum_erase_add Finset.univ (fun i=>v i*E i*r i) (Finset.mem_univ i)
  unfold p₀
  rw[<-eq,add_sub_assoc]
  exact dvd_add off diag
 let P:R[X]:=∏ i,T i
 change 0<P.natDegree at pos
 have LC:P.Monic:=monic_prod_of_monic _ _ fun i _=>mono i
 let p:=p₀ %ₘ P
 have lt:p.natDegree<P.natDegree:=natDegree_modByMonic_lt p₀ LC (fun eq=>by rw[eq,natDegree_one] at pos;omega)
 have pmd (i:I):p %ₘ T i=r i:=by
  have d:T i∣p-p₀:=
   (Finset.dvd_prod_of_mem T (Finset.mem_univ i)).trans (dvd_modByMonic_sub p₀ P)
  have total:=dvd_add d (md i)
  rw[sub_add_sub_cancel] at total
  rw[modByMonic_eq_of_dvd_sub (mono i) total]
  exact (modByMonic_eq_self_iff (mono i)).2 (degree_lt_degree (small i))
 refine ⟨p,⟨lt,pmd⟩,?_⟩
 intro z hz
 have d:P∣z-p:=Fintype.prod_dvd_of_coprime WU fun i=>by
  have one:=dvd_modByMonic_sub z (T i)
  have two:=dvd_modByMonic_sub p (T i)
  rw[hz.2 i] at one
  rw[pmd i] at two
  have e:=dvd_sub two one
  rwa [show r i-p-(r i-z)=z-p by ring] at e
 by_contra ne
 have nz:z-p≠0:=sub_ne_zero.mpr ne
 have le:=natDegree_le_of_dvd d nz
 have M5:=(natDegree_sub_le z p).trans_lt (max_lt hz.1 lt)
 exact (not_lt_of_ge le) M5
theorem SNw (a b:List R)
  (units:∀ x∈a,∀ y∈b,IsUnit (x-y)):
  IsCoprime (BmD a) (BmD b):=by
 have one (x:R) (xs:List R) (h:∀ y∈xs,IsUnit (x-y)):
   IsCoprime (X-C x) (BmD xs):=by
  induction xs with
  | nil=>exact ⟨0,1,by simp[BmD]⟩
  | cons y ys ih=>
   change IsCoprime (X-C x) ((X-C y)*BmD ys)
   exact (isCoprime_X_sub_C_of_isUnit_sub (h y (by simp))).mul_right
    (ih (fun z hz=>h z (by simp[hz])))
 induction a with
 | nil=>exact ⟨1,0,by simp[BmD]⟩
 | cons x xs ih=>
  change IsCoprime ((X-C x)*BmD xs) (BmD b)
  exact (one x b (units x (by simp))).mul_left
   (ih (fun z hz=>units z (by simp[hz])))
end ProximityPrize.SubmissionBinaryLower.ucD
end
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial
open scoped Classical BigOperators
section
set_option maxHeartbeats 2700000
set_option maxRecDepth 5500
variable {R I:Type*} [CommRing R] [IsDomain R]
noncomputable def Au7 {d:ℕ} (v:Fin d->R):R[X]:=
 ∑ j:Fin d,monomial j.val (v j)
theorem IDd (d:ℕ):Au7 (0:Fin d->R)=0:=by
 unfold Au7
 simp
theorem EWA {d:ℕ} (v:Fin d->R) (pos:0<d):
  (Au7 v).natDegree<d:=by
 apply (show (Au7 v).natDegree<=d-1 from ?_).trans_lt (by omega)
 apply natDegree_sum_le_of_forall_le
 intro i _
 exact (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt i.isLt)
private theorem K7 (p:R[X]) {d:ℕ} (v:Fin d->R) (i:ℕ):
  (Au7 v*p).coeff i=
   ∑ j:Fin d,if j.val<=i then p.coeff (i-j.val)*v j else 0:=by
 unfold Au7
 rw[Finset.sum_mul,finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro j _
 by_cases h:j.val<=i
 .rw[if_pos h]
  conv_lhs=>rw[<-Nat.sub_add_cancel h]
  rw[coeff_monomial_mul,mul_comm]
 .rw[if_neg h,<-C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_neg h,mul_zero]
theorem S1n (f g:R[X]) (d e:ℕ)
  (fd:f.natDegree<=d) (gd:g.natDegree<=e)
  (u:Fin d->R) (v:Fin e->R) (i:Fin (d+e)):
  (Au7 u*g+Au7 v*f).coeff i.val=
   ∑ j:Fin (d+e),sylvester f g d e i j*(j.addCases u v):=by
 have AeD:
   (∑ j:Fin (d+e),sylvester f g d e i j*(j.addCases u v))=
    ∑ j:Fin d⊕Fin e,
     sylvester f g d e i (finSumFinEquiv j)*((finSumFinEquiv j).addCases u v):=
  (Fintype.sum_equiv (finSumFinEquiv:(Fin d⊕Fin e)≃Fin (d+e)) _ _ (fun _=>rfl)).symm
 rw[AeD,Fintype.sum_sum_type,coeff_add,K7,K7]
 simp only[sylvester,Matrix.of_apply,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
  Fin.addCases_left,Fin.addCases_right,Set.mem_Icc]
 congr 1
 .apply Finset.sum_congr rfl
  intro j _
  by_cases CBD:j.val<=i.val
  .rw[if_pos CBD]
   by_cases Cc0:i.val<=j.val+e
   .rw[if_pos ⟨CBD,Cc0⟩]
   .rw[if_neg (fun h=>Cc0 h.2),zero_mul]
    rw[coeff_eq_zero_of_natDegree_lt (by omega:g.natDegree< i.val-j.val),zero_mul]
  .rw[if_neg CBD,if_neg (fun h=>CBD h.1),zero_mul]
 .apply Finset.sum_congr rfl
  intro j _
  by_cases CBD:j.val<=i.val
  .rw[if_pos CBD]
   by_cases Cc0:i.val<=j.val+d
   .rw[if_pos ⟨CBD,Cc0⟩]
   .rw[if_neg (fun h=>Cc0 h.2),zero_mul]
    rw[coeff_eq_zero_of_natDegree_lt (by omega:f.natDegree< i.val-j.val),zero_mul]
  .rw[if_neg CBD,if_neg (fun h=>CBD h.1),zero_mul]
structure HRW (π:R) (P:R[X]->Prop) (d idx:ℕ) where
 matrix:Matrix (Fin d) (Fin d) R
 CxO:∀ j,P (Au7 (fun i=>matrix i j))
 LqT:∀ p:R[X],p.natDegree<d ->P p ->
  ∃ v:Fin d->R,∀ i:Fin d,p.coeff i.val=∑ j,matrix i j*v j
 unit:R
 Ibd:IsUnit unit
 det_eq:matrix.det=π^idx*unit
theorem Rjx (π:R) (pn:π≠0)
  (P Q:R[X]->Prop) (BLD:P 0)
  (pq:∀ a b:R[X],P a->P b->Q (a*b))
  (Ln:∀ a b:R[X],Q a->Q b->Q (a+b))
  (f g:R[X]) (d e:ℕ) (EMn:0<d) (I7b:0<e)
  (fd:f.natDegree<=d) (gd:g.natDegree<=e)
  (L7:P f) (L8:P g) (cost APy:ℕ)
  (left:HRW π P d cost)
  (right:HRW π P e cost)
  (out:HRW π Q (d+e) (2*cost+APy)):
  π^APy∣resultant f g d e:=by
 let eqv:(Fin d⊕Fin e) ≃ Fin (d+e):=finSumFinEquiv
 let B:=(Matrix.fromBlocks left.matrix (0:Matrix (Fin d) (Fin e) R)
  (0:Matrix (Fin e) (Fin d) R) right.matrix).reindex eqv eqv
 let u (j:Fin (d+e)) (k:Fin d):=B (eqv (.inl k)) j
 let v (j:Fin (d+e)) (k:Fin e):=B (eqv (.inr k)) j
 have uT (j:Fin (d+e)):P (Au7 (u j)):=by
  induction j using Fin.addCases with
  | left j=>
   have e:u (Fin.castAdd e j)=(fun i=>left.matrix i j):=by
    funext i
    simp[u,B,eqv,Matrix.reindex_apply,Matrix.fromBlocks_apply₁₁]
   rw[e]
   exact left.CxO j
  | right j=>
   have r:u (Fin.natAdd d j)=0:=by
    funext i
    simp[u,B,eqv,Matrix.reindex_apply,Matrix.fromBlocks_apply₁₂]
   rw[r,IDd]
   exact BLD
 have vT (j:Fin (d+e)):P (Au7 (v j)):=by
  induction j using Fin.addCases with
  | left j=>
   have r:v (Fin.castAdd e j)=0:=by
    funext i
    simp[v,B,eqv,Matrix.reindex_apply,Matrix.fromBlocks_apply₂₁]
   rw[r,IDd]
   exact BLD
  | right j=>
   have r:v (Fin.natAdd d j)=(fun i=>right.matrix i j):=by
    funext i
    simp[v,B,eqv,Matrix.reindex_apply,Matrix.fromBlocks_apply₂₂]
   rw[r]
   exact right.CxO j
 let M (j:Fin (d+e)):=Au7 (u j)*g+Au7 (v j)*f
 have Mp (j:Fin (d+e)):(M j).natDegree<d+e:=by
  have p:=EWA (u j) EMn
  have q:=EWA (v j) I7b
  exact (natDegree_add_le _ _).trans_lt (max_lt
   (natDegree_mul_le.trans_lt (by omega)) (natDegree_mul_le.trans_lt (by omega)))
 have mt (j:Fin (d+e)):Q (M j):=
  Ln _ _ (pq _ _ (uT j) L8) (pq _ _ (vT j) L7)
 choose col hcol using fun j:Fin (d+e)=>out.LqT (M j) (Mp j) (mt j)
 let D:Matrix (Fin (d+e)) (Fin (d+e)) R:=Matrix.of fun i j=>col j i
 have eq:sylvester f g d e*B=out.matrix*D:=by
  ext i j
  rw[Matrix.mul_apply,Matrix.mul_apply]
  dsimp only[D,Matrix.of_apply]
  rw[<-hcol j i]
  have hs:=S1n f g d e fd gd (u j) (v j) i
  change _=(M j).coeff i.val
  rw[hs]
  apply Finset.sum_congr rfl
  intro k _
  induction k using Fin.addCases<;>simp[u,v,eqv]
 have det:B.det=π^(2*(cost))*(left.unit*right.unit):=by
  dsimp only[B]
  rw[Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,left.det_eq,right.det_eq]
  rw[two_mul,pow_add]
  ring
 exact SND π pn (2*cost) APy (sylvester f g d e) B out.matrix D _ _
  (left.Ibd.mul right.Ibd) det out.det_eq eq
end
section
local notation (priority := high) "X" => Polynomial.X
variable {R:Type*} [CommRing R] [IsDomain R]
theorem u3N {d:ℕ} (v:Fin d->R) (i:Fin d):
  (Au7 v).coeff i.val=v i:=by
 classical
 unfold Au7
 rw[finsetSum_coeff,Finset.sum_eq_single i]
 .simp
 .intro j _ not
  simp only[coeff_monomial,Finsupp.single_apply,if_neg]
  have ne:i.val≠j.val:=fun eq=>not (Fin.ext eq.symm)
  simp[ne,Ne.symm ne]
 .simp
theorem u3O {d:ℕ} (p:R[X]) (lt:p.natDegree<d):
  Au7 (fun j:Fin d=>p.coeff j.val)=p:=by
 classical
 apply Polynomial.ext
 intro j
 by_cases small:j<d
 .exact u3N _ ⟨j,small⟩
 .rw[show p.coeff j=0 from coeff_eq_zero_of_natDegree_lt (by omega)]
  unfold Au7
  rw[finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have ne:i.val≠j:=by omega
  simp[coeff_monomial,Finsupp.single_apply,ne,Ne.symm ne]
theorem M1s (π y:R) (m:ℕ) (v:Fin m->R):
  (Au7 ((us9 π y m m).mulVec v)).comp (C y+C π*X)=
   C (π^m)*Au7 v:=by
 classical
 have OJ:Au7 ((us9 π y m m).mulVec v)=
   ∑ j:Fin m,C (π^(m-j.val)*v j)*(X-C y)^j.val:=by
  apply Polynomial.ext
  intro k
  by_cases lk:k<m
  .rw[show (Au7 ((us9 π y m m).mulVec v)).coeff k=
     ((us9 π y m m).mulVec v) ⟨k,lk⟩ from u3N _ ⟨k,lk⟩]
   simp only[finsetSum_coeff,coeff_C_mul,Matrix.mulVec,dotProduct,us9,Matrix.of_apply]
   apply Finset.sum_congr rfl
   intro j _
   ring
  .unfold Au7
   rw[finsetSum_coeff,finsetSum_coeff]
   apply Finset.sum_congr rfl
   intro j _
   have ne:j.val≠k:=by omega
   rw[coeff_monomial,Finsupp.single_apply,if_neg ne,coeff_C_mul]
   have deg:((X-C y)^j.val:R[X]).natDegree=j.val:=by simp[natDegree_pow]
   rw[coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
 rw[OJ,sum_comp];unfold Au7;rw[Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 have inner:(X-C y).comp (C y+C π*X)=C π*X:=by
  rw[sub_comp,X_comp,C_comp]
  ring
 rw[mul_comp,C_comp,pow_comp,inner,mul_pow,<-C_pow,<-mul_assoc,<-C_mul]
 rw[show monomial j.val (v j)=C (v j)*X^j.val from C_mul_X_pow_eq_monomial.symm,
  <-mul_assoc,<-C_mul]
 congr 2
 rw[mul_right_comm,<-pow_add,Nat.sub_add_cancel j.isLt.le]
theorem ST9 (π y:R) (pn:π≠0) (m:ℕ) (children:R[X]->Prop)
  (p:R[X]) (degree:p.natDegree<m):
  (∃ q:R[X],p.comp (C y+C π*X)=C (π^m)*q/\children q)↔
   ∃ v:Fin m->R,
    p=Au7 ((us9 π y m m).mulVec v)/\children (Au7 v):=by
 constructor
 .rintro ⟨q,eq,child⟩
  have h:B83 π y 1 m p:=by
   unfold B83
   rw[pow_one]
   exact ⟨q,eq⟩
  obtain ⟨v,hv⟩:=ST8 π y pn m m p degree h
  have e:p=Au7 ((us9 π y m m).mulVec v):=by
   rw[<-u3O p degree]
   congr 1
   funext i
   exact hv i
  have qeq:q=Au7 v:=by
   have eq':=M1s π y m v
   rw[<-e,eq] at eq'
   exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero _ pn)) eq'
  exact ⟨v,e,qeq ▸ child⟩
 .rintro ⟨v,rfl,child⟩
  exact ⟨Au7 v,M1s π y m v,child⟩
end
section
variable {R:Type*} [CommRing R] [IsDomain R]
noncomputable def Sd6 (d:ℕ):(Fin d->R)→ₗ[R] R[X] where
 toFun:=Au7
 map_add' u v:=by
  unfold Au7
  simp only[Pi.add_apply,map_add,Finset.sum_add_distrib]
 map_smul' a u:=by
  unfold Au7
  rw[Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only[Pi.smul_apply,smul_eq_mul,smul_monomial,RingHom.id_apply]
noncomputable def IZ7 {n:ℕ} (T:Fin n->R[X]):
  (Fin (∑ i,(T i).natDegree)->R)→ₗ[R] (Fin (∑ i,(T i).natDegree)->R):=
 LinearMap.pi fun j=>
  let k:=(finSigmaFinEquiv (n:=fun i=>(T i).natDegree)).symm j
  (lcoeff R k.2.val).comp ((modByMonicHom (T k.1)).comp (Sd6 _))
theorem IBD {n:ℕ} (T:Fin n->R[X])
  (v:Fin (∑ i,(T i).natDegree)->R) (i:Fin n) (j:Fin (T i).natDegree):
  IZ7 T v (finSigmaFinEquiv ⟨i,j⟩)=((Au7 v) %ₘ T i).coeff j.val:=by
 change ((Au7 v) %ₘ T ((finSigmaFinEquiv (n:=fun i=>(T i).natDegree)).symm
  (finSigmaFinEquiv ⟨i,j⟩)).1).coeff _=_
 rw[Equiv.symm_apply_apply]
theorem RsL {n:ℕ} (T:Fin n->R[X])
  (mon:∀ i,(T i).Monic) (WU:Pairwise fun i j=>IsCoprime (T i) (T j))
  (pos:∀ i,0<(T i).natDegree) (np:0<n):
  Function.Bijective (IZ7 T):=by
 classical
 let d:=∑ i,(T i).natDegree
 have deg:(∏ i,T i).natDegree=d:=by
  rw[natDegree_prod Finset.univ T (fun i _=>(mon i).ne_zero)]
 have dp:0<d:=(pos ⟨0,np⟩).trans_le
  (Finset.single_le_sum (fun i _=>Nat.zero_le ((T i).natDegree)) (Finset.mem_univ (⟨0,np⟩:Fin n)))
 have small (v:Fin d->R) (i:Fin n):
   ((Au7 v) %ₘ T i).natDegree<(T i).natDegree:=
  natDegree_modByMonic_lt _ (mon i) (fun e=>by have p:=pos i;simp[e] at p)
 have small₀ (v:Fin d->R):(Au7 v).natDegree<(∏ i,T i).natDegree:=by
  rw[deg]
  exact EWA v dp
 constructor
 .intro u v eq
  have re (i:Fin n):(Au7 u) %ₘ T i=(Au7 v) %ₘ T i:=by
   rw[<-u3O _ (small u i),<-u3O _ (small v i)]
   congr 1
   funext j
   exact (IBD T u i j).symm.trans
    ((congrFun eq (finSigmaFinEquiv ⟨i,j⟩)).trans (IBD T v i j))
  obtain ⟨p,_,unique⟩:=LIw T (fun i=>(Au7 u) %ₘ T i) mon WU (small u)
   (by rw[deg];exact dp)
  have pe:=(unique _ ⟨small₀ u,fun _=>rfl⟩).trans
   (unique _ ⟨small₀ v,fun i=>(re i).symm⟩).symm
  funext i
  exact (u3N u i).symm.trans
   ((congrArg (fun p:R[X]=>p.coeff i.val) pe).trans (u3N v i))
 .intro v
  let r (i:Fin n):R[X]:=Au7 (fun j:Fin (T i).natDegree=>v (finSigmaFinEquiv ⟨i,j⟩))
  obtain ⟨p,prop,_⟩:=LIw T r mon WU (fun i=>EWA _ (pos i))
   (by rw[deg];exact dp)
  have lt:p.natDegree<d:=by rw[<-deg];exact prop.1
  refine ⟨fun j:Fin d=>p.coeff j.val,?_⟩
  funext j
  obtain ⟨⟨i,k⟩,rfl⟩:=(finSigmaFinEquiv (n:=fun i=>(T i).natDegree)).surjective j
  rw[IBD,u3O _ lt,prop.2]
  exact u3N _ k
end
section
local notation (priority := high) "X" => Polynomial.X
variable {R:Type*} [CommRing R] [IsDomain R]
noncomputable def u2R (T:R[X]) (d e:ℕ):
  Matrix (Fin (d+e)) (Fin (d+e)) R:=
 Matrix.of fun i j=>if j.val<d then if j.val=i.val then 1 else 0
  else (T*X^(j.val-d)).coeff i.val
theorem SQT (T:R[X]) (mon:T.Monic)
  (d e:ℕ) (deg:T.natDegree=d):
  (u2R T d e).det=1:=by
 classical
 have degcol (j:Fin (d+e)) (hj:¬ j.val<d):
   (T*X^(j.val-d)).natDegree=j.val:=by
  rw[natDegree_mul mon.ne_zero (pow_ne_zero _ X_ne_zero),natDegree_X_pow,deg]
  omega
 have up:(u2R T d e).IsUpperTriangular:=by
  intro i j gt
  have Lx:j.val< i.val:=gt
  simp only[u2R,Matrix.of_apply]
  split_ifs with h he
  .omega
  .rfl
  .exact coeff_eq_zero_of_natDegree_lt ((degcol j h).trans_lt Lx)
 rw[Matrix.det_of_isUpperTriangular up]
 have diag (j:Fin (d+e)):u2R T d e j j=1:=by
  simp only[u2R,Matrix.of_apply,ite_self,if_true]
  split_ifs with h
  .rfl
  .have lc:=(mon.mul (monic_X_pow (j.val-d))).leadingCoeff
   rw[<-coeff_natDegree,degcol j h] at lc
   exact lc
 simp[diag]
theorem SQU (T p:R[X]) (mon:T.Monic)
  (d e:ℕ) (deg:T.natDegree=d) (pd:p.natDegree<d+e) (EMn:0<d):
  ∃ r v:R[X],r.natDegree<d/\(v=0\/v.natDegree<e)/\p=r+T*v:=by
 refine ⟨p %ₘ T,p/ₘ T,?_,?_,(modByMonic_add_div p T).symm⟩
 .rw[<-deg]
  exact natDegree_modByMonic_lt p mon (fun h=>by simp[h] at deg;omega)
 .by_cases zero:e=0
  .left
   apply (divByMonic_eq_zero_iff mon).2
   apply degree_lt_degree
   omega
  .right
   rw[natDegree_divByMonic p mon,deg]
   omega
end
end ProximityPrize.SubmissionBinaryLower.ucD
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial
open scoped Classical BigOperators
variable {R:Type*} [CommRing R] [IsDomain R]
structure Bcd (π:R) {d:ℕ} (P:(Fin d->R)->Prop) (total:ℕ) where
 M:Matrix (Fin d) (Fin d) R
 image:∀ v,P v↔∃ u,M.mulVec u=v
 unit:R
 isUnit_unit:IsUnit unit
 oA:M.det=π^total*unit
noncomputable def Bcd.transport {π:R} {d total:ℕ}
  {P Q:(Fin d->R)->Prop} (yL:Bcd π P total)
  (A:Matrix (Fin d) (Fin d) R) (a:ℕ) (u:R) (uu:IsUnit u)
  (ad:A.det=π^a*u)
  (e:∀ v,Q v↔∃ k,P k/\A.mulVec k=v):
  Bcd π Q (a+total) where
 M:=A*yL.M
 image v:=by
  rw[e]
  constructor
  .rintro ⟨k,hk,rfl⟩
   obtain ⟨z,rfl⟩:=(yL.image k).mp hk
   exact ⟨z,Matrix.mulVec_mulVec _ _ _ |>.symm⟩
  .rintro ⟨z,rfl⟩
   exact ⟨yL.M.mulVec z,(yL.image _).mpr ⟨z,rfl⟩,Matrix.mulVec_mulVec _ _ _⟩
 unit:=u*yL.unit
 isUnit_unit:=uu.mul yL.isUnit_unit
 oA:=by
  rw[Matrix.det_mul,ad,yL.oA,pow_add]
  ring
noncomputable def Bcd.root {π y:R} (pn:π≠0) {m total:ℕ} (pos:0<m)
  (XP:R[X]->Prop) (b:Bcd π (fun v:Fin m->R=>XP (Au7 v)) total):
  Bcd π
   (fun v:Fin m->R=>∃ q:R[X],(Au7 v).comp
    (C y+C π*Polynomial.X)=C (π^m)*q/\XP q) (triangle m+total):=by
 apply b.transport (us9 π y m m) (triangle m) 1 isUnit_one
 .rw[ST7 _ _ _ _ le_rfl,mul_one]
 .intro v
  rw[ST9 π y pn m XP _ (EWA v pos)]
  constructor
  .rintro ⟨k,eq,cond⟩
   refine ⟨k,cond,?_⟩
   funext i
   exact (u3N _ i).symm.trans
    ((congrArg (fun p:R[X]=>p.coeff i.val) eq.symm).trans (u3N _ i))
  .rintro ⟨k,cond,rfl⟩
   exact ⟨k,rfl,cond⟩
private theorem Ls {n:ℕ} {d:Fin n->ℕ}
  (M:∀ i,Matrix (Fin (d i)) (Fin (d i)) R):
  (Matrix.blockDiagonal' M).det=∏ i,(M i).det:=by
 classical
 rw[(Matrix.blockTriangular_blockDiagonal' M).det_fintype]
 apply Finset.prod_congr rfl
 intro i _
 let e:{j:(i:Fin n) × Fin (d i)//j.1=i} ≃ Fin (d i):=
  {toFun:=fun j=>j.2 ▸ j.1.2
   invFun:=fun j=>⟨⟨i,j⟩,rfl⟩
   left_inv:=by rintro ⟨⟨k,j⟩,rfl⟩;rfl
   right_inv:=fun _=>rfl}
 rw[<-Matrix.det_reindex_self e]
 congr 1
 ext a b
 exact Matrix.blockDiagonal'_apply_eq M i a b
private theorem Lw {n:ℕ} {d:Fin n->ℕ}
  (M:∀ i,Matrix (Fin (d i)) (Fin (d i)) R)
  (v:((i:Fin n) × Fin (d i))->R) (i:Fin n) (j:Fin (d i)):
  (Matrix.blockDiagonal' M).mulVec v ⟨i,j⟩=(M i).mulVec (fun k=>v ⟨i,k⟩) j:=by
 classical
 unfold Matrix.mulVec dotProduct
 rw[Fintype.sum_sigma]
 rw[Finset.sum_eq_single i]
 .simp
 .intro k _ ne
  apply Finset.sum_eq_zero
  intro l _
  change Matrix.blockDiagonal' M ⟨i,j⟩ ⟨k,l⟩*v ⟨k,l⟩=0
  rw[Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm ne),zero_mul]
 .simp
noncomputable def Bcd.blocks {π:R} {n:ℕ} {d:Fin n->ℕ}
  {P:∀ i,(Fin (d i)->R)->Prop} {num:Fin n->ℕ}
  (b:∀ i,Bcd π (P i) (num i)):
  Bcd π (fun v=>∀ i,P i (fun j=>v (finSigmaFinEquiv ⟨i,j⟩)))
   (∑ i,num i):=by
 classical
 let M:=(Matrix.blockDiagonal' fun i=>(b i).M).reindex finSigmaFinEquiv finSigmaFinEquiv
 have AwS (v:Fin (∑ i,d i)->R) (i:Fin n) (j:Fin (d i)):
   M.mulVec v (finSigmaFinEquiv ⟨i,j⟩)=
    (b i).M.mulVec (fun k=>v (finSigmaFinEquiv ⟨i,k⟩)) j:=by
  unfold Matrix.mulVec dotProduct
  rw[<-(Fintype.sum_equiv (finSigmaFinEquiv (n:=d)) _ _ (fun _=>rfl))]
  have eq (k:(i:Fin n) × Fin (d i)):
    M (finSigmaFinEquiv ⟨i,j⟩) (finSigmaFinEquiv k)=
     (Matrix.blockDiagonal' fun i=>(b i).M) ⟨i,j⟩ k:=by
   unfold M
   change (Matrix.blockDiagonal' fun i=>(b i).M)
    ((finSigmaFinEquiv (n:=d)).symm (finSigmaFinEquiv ⟨i,j⟩))
    ((finSigmaFinEquiv (n:=d)).symm (finSigmaFinEquiv k))=_
   rw[Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  simp only[eq]
  exact Lw (fun i=>(b i).M) (fun k=>v (finSigmaFinEquiv k)) i j
 refine ⟨M,?_,∏ i,(b i).unit,?_,?_⟩
 .intro v
  constructor
  .intro h
   choose coords hc using fun i=>((b i).image _).mp (h i)
   refine ⟨fun k=>coords (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2,?_⟩
   funext k
   obtain ⟨⟨i,j⟩,rfl⟩:=(finSigmaFinEquiv (n:=d)).surjective k
   rw[AwS]
   have eq:(fun k:Fin (d i)=>
     coords (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i,k⟩)).1
      (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i,k⟩)).2)=coords i:=by
    funext l
    have e:=(finSigmaFinEquiv (n:=d)).symm_apply_apply ⟨i,l⟩
    exact congrArg (fun t:(k:Fin n) × Fin (d k)=>coords t.1 t.2) e
   rw[eq]
   exact congrFun (hc i) j
  .rintro ⟨u,rfl⟩ i
   apply ((b i).image _).mpr
   refine ⟨fun j=>u (finSigmaFinEquiv ⟨i,j⟩),?_⟩
   funext j
   exact (AwS u i j).symm
 .exact IsUnit.prod_univ_iff.mpr fun i=>(b i).isUnit_unit
 .rw[Matrix.det_reindex_self,Ls]
  simp only[Bcd.oA,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
noncomputable def Bcd.crt {π:R} {n:ℕ}
  (T:Fin n->R[X]) (mon:∀ i,(T i).Monic) (WU:Pairwise fun i j=>IsCoprime (T i) (T j))
  (pos:∀ i,0<(T i).natDegree) (np:0<n)
  (P:Fin n->R[X]->Prop) (num:Fin n->ℕ)
  (b:∀ i,Bcd π (fun v:Fin (T i).natDegree->R=>P i (Au7 v)) (num i)):
  Bcd π (fun v:Fin (∑ i,(T i).natDegree)->R=>
   ∀ i,P i (Au7 v %ₘ T i)) (∑ i,num i):=by
 let e:=LinearEquiv.ofBijective (IZ7 T) (RsL T mon WU pos np)
 let A:=e.symm.toLinearMap.toMatrix'
 have lu:IsUnit A.det:=by
  apply Matrix.isUnit_det_of_left_inverse (B:=e.toLinearMap.toMatrix')
  have eq:e.toLinearMap.comp e.symm.toLinearMap=LinearMap.id:=by
   apply LinearMap.ext
   exact e.apply_symm_apply
  rw[<-LinearMap.toMatrix'_comp,eq,LinearMap.toMatrix'_id]
 have mv (v):A.mulVec v=e.symm v:=by
  rw[<-Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  rfl
 have inv (v):(∀ i,P i (Au7 v %ₘ T i))↔
   ∀ i,P i (Au7 (fun j=>(e v) (finSigmaFinEquiv ⟨i,j⟩))):=by
  apply forall_congr'
  intro i
  have eq:(fun j=>(e v) (finSigmaFinEquiv ⟨i,j⟩))=
    (fun j:Fin (T i).natDegree=>((Au7 v) %ₘ T i).coeff j.val):=by
   funext j
   exact IBD T v i j
  rw[eq,u3O]
  exact natDegree_modByMonic_lt _ (mon i) (fun h=>by have p:=pos i;simp[h] at p)
 have h:=(Bcd.blocks b).transport A 0 A.det lu (by simp) (Q:=fun v=>
  ∀ i,P i (Au7 v %ₘ T i)) (fun v=>by
   rw[inv]
   constructor
   .intro AwS
    exact ⟨e v,AwS,(mv _).trans (e.symm_apply_apply v)⟩
   .rintro ⟨k,AwS,h⟩
    rw[mv] at h
    rwa [<-h,e.apply_symm_apply])
 simpa only [zero_add] using h
end ProximityPrize.SubmissionBinaryLower.ucD
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial
open scoped Classical BigOperators
variable {R:Type*} [CommRing R] [IsDomain R]
private theorem Lq (T:R[X]) (d e:ℕ)
  (u:Fin d->R) (v:Fin e->R) (i:Fin (d+e)):
  ((u2R T d e).mulVec (fun j=>j.addCases u v)) i
   =(Au7 u+T*Au7 v).coeff i.val:=by
 classical
 unfold Matrix.mulVec dotProduct
 rw[Fin.sum_univ_add]
 simp only[Fin.addCases_left,Fin.addCases_right,u2R,Matrix.of_apply,
  Fin.val_castAdd,Fin.val_natAdd]
 rw[coeff_add]
 unfold Au7
 rw[Finset.mul_sum,finsetSum_coeff,finsetSum_coeff]
 congr 1
 .apply Finset.sum_congr rfl
  intro j _
  rw[if_pos j.isLt]
  simp only[coeff_monomial,Finsupp.single_apply]
  split_ifs<;>simp_all
 .apply Finset.sum_congr rfl
  intro j _
  rw[if_neg (by omega:¬ d+j.val<d),Nat.add_sub_cancel_left]
  rw[<-C_mul_X_pow_eq_monomial]
  have eq:T*(C (v j)*Polynomial.X^j.val)=C (v j)*(T*Polynomial.X^j.val):=by ring
  rw[eq,coeff_C_mul,mul_comm]
private theorem K6 (T:R[X]) (d e:ℕ)
  (mon:T.Monic) (deg:T.natDegree=d) (pos:0<d)
  (u:Fin d->R) (v:Fin e->R):
  Au7 ((u2R T d e).mulVec (fun j=>j.addCases u v))=
   Au7 u+T*Au7 v:=by
 have bound:(Au7 u+T*Au7 v).natDegree<d+e:=by
  by_cases ep:0<e
  .apply (natDegree_add_le _ _).trans_lt
   refine max_lt (by have q:=EWA u pos;omega) ?_
   have p:=EWA v ep
   exact (natDegree_mul_le (p:=T) (q:=Au7 v)).trans_lt (by omega)
  .have e0:e=0:=by omega
   subst e
   have z:v=0:=Subsingleton.elim _ _
   rw[z,IDd,mul_zero,add_zero,Nat.add_zero]
   exact EWA u pos
 rw[<-u3O _ bound]
 congr 1
 funext i
 exact Lq T d e u v i
noncomputable def Bcd.extend {π:R} {d total:ℕ}
  (T:R[X]) (mono:T.Monic) (deg:T.natDegree=d) (pos:0<d) (e:ℕ)
  (P:R[X]->Prop) (b:Bcd π (fun v:Fin d->R=>P (Au7 v)) total)
  (ASX:∀ p q:R[X],P (p+T*q)↔P p):
  Bcd π (fun v:Fin (d+e)->R=>P (Au7 v)) total:=by
 classical
 let B:=(Matrix.fromBlocks b.M (0:Matrix (Fin d) (Fin e) R) (0:Matrix (Fin e) (Fin d) R) (1:Matrix (Fin e) (Fin e) R)).reindex
  finSumFinEquiv finSumFinEquiv
 have LP:B.det=π^total*b.unit:=by
  unfold B
  rw[Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one,b.oA]
 have bi (z:Fin (d+e)->R) (u:Fin d->R) (v:Fin e->R)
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
 refine ⟨E*B,?_,b.unit,b.isUnit_unit,?_⟩
 .intro z
  constructor
  .intro pz
   obtain ⟨r,h,rd,hd,decomp⟩:=SQU T (Au7 z) mono d e deg
    (EWA z (by omega)) pos
   have pr:P r:=(ASX r h).mp (decomp ▸ pz)
   let rc (i:Fin d):=r.coeff i.val
   let hc (i:Fin e):=h.coeff i.val
   have K5:Au7 rc=r:=u3O r rd
   have LR:Au7 hc=h:=by
    rcases hd with eh | hd
    .subst h
     have e:hc=0:=by funext i;simp[hc]
     rw[e,IDd]
    .exact u3O h hd
   obtain ⟨u,ue⟩:=(b.image rc).mp (K5 ▸ pr)
   refine ⟨fun j=>j.addCases u hc,?_⟩
   rw[<-Matrix.mulVec_mulVec]
   have eq:B.mulVec (fun j=>j.addCases u hc)=(fun j=>j.addCases rc hc):=by
    funext j
    rw[bi _ u hc rfl,ue]
   rw[eq]
   have pe:Au7 (E.mulVec (fun j=>j.addCases rc hc))=Au7 z:=by
    rw[K6 T d e mono deg pos,K5,LR,<-decomp]
   funext i
   exact (u3N _ i).symm.trans
    ((congrArg (fun p:R[X]=>p.coeff i.val) pe).trans (u3N _ i))
  .rintro ⟨x,rfl⟩
   let u:Fin d->R:=fun i=>x (Fin.castAdd e i)
   let v:Fin e->R:=fun i=>x (Fin.natAdd d i)
   have xx:x=fun j=>j.addCases u v:=by
    funext j
    induction j using Fin.addCases<;>simp[u,v]
   rw[<-Matrix.mulVec_mulVec]
   have bx:B.mulVec x=fun j=>j.addCases (b.M.mulVec u) v:=by
    funext j
    exact bi x u v xx j
   rw[bx,K6 T d e mono deg pos,ASX]
   exact (b.image _).mpr ⟨u,rfl⟩
 .rw[Matrix.det_mul,SQT T mono d e deg,one_mul,LP]
end ProximityPrize.SubmissionBinaryLower.ucD
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
variable {R k:Type*} [CommRing R] [IsDomain R] [Field k]
def AJ1.cost:{h:ℕ}->AJ1 R h->ℕ
 | 0,node=>triangle node.2
 | _+1,node=>triangle node.2.1+(node.2.2.map AJ1.cost).sum
def AJ1.admissible (red:R→+*k):{h:ℕ}->AJ1 R h->Prop
 | 0,node=>0<node.2
 | _+1,node=>
  0<node.2.1/\(node.2.2.map AJ1.mass).sum<=node.2.1/\
   node.2.2.Pairwise (fun a b=>red a.center≠red b.center)/\
   ∀ child∈node.2.2,AJ1.admissible red child
theorem AJ1.admissible_mass (red:R→+*k) {h:ℕ} {T:AJ1 R h}
  (good:T.admissible red):0<T.mass:=by
 cases h with
 | zero=>exact good
 | succ _=>exact good.1
theorem AJ1.admissible_consistent (red:R→+*k) {h:ℕ} {T:AJ1 R h}
  (good:T.admissible red):T.consistent:=by
 induction h with
 | zero=>trivial
 | succ h ih=>
  exact ⟨good.2.1,fun c hc=>ih (good.2.2.2 c hc)⟩
noncomputable def Bcd.free (π:R) (d:ℕ):
  Bcd π (fun _:Fin d->R=>True) 0 where
 M:=1
 image _:=by simp
 unit:=1
 isUnit_unit:=isUnit_one
 oA:=by simp
private theorem AJ1.add_mul_iff (π:R) {h:ℕ} (node:AJ1 R h)
  {T p q:R[X]} (ht:node.satisfies π T):
  node.satisfies π (p+T*q)↔node.satisfies π p:=by
 constructor
 .intro h
  have e:=AJ1.add π node _ _ h (AJ1.mul_right π node _ (-q) ht)
  simpa only [mul_neg,add_neg_cancel_right] using e
 .intro h
  exact AJ1.add π node _ _ h (AJ1.mul_right π node _ _ ht)
private noncomputable def Bcd.resize {π:R} {d e idx:ℕ}
  (P:R[X]->Prop) (eq:d=e)
  (b:Bcd π (fun v:Fin d->R=>P (Au7 v)) idx):
  Bcd π (fun v:Fin e->R=>P (Au7 v)) idx:=by
 subst e
 exact b
private noncomputable def K3 (π:R) (red:R→+*k) (EJe:red π=0)
  (units:∀ x,red x≠0->IsUnit x) {h n:ℕ} (F:Fin n->AJ1 R h)
  (good:∀ i,(F i).admissible red)
  (distinct:Pairwise fun i j=>red (F i).center≠red (F j).center)
  (D:ℕ) (le:(∑ i,(F i).mass)<=D)
  (b:∀ i,Bcd π (fun v:Fin (F i).mass->R=>
   (F i).satisfies π (Au7 v)) (F i).cost):
  Bcd π (fun v:Fin D->R=>∀ i,(F i).satisfies π (Au7 v))
   (∑ i,(F i).cost):=by
 classical
 by_cases nz:0<n
 .choose roots len satisfies AHN using fun i=>
   (F i).monic_annihilator_chart π ((F i).admissible_consistent red (good i))
  let T (i:Fin n):=BmD (roots i)
  have mon (i:Fin n):(T i).Monic:=Mp4 _
  have deg (i:Fin n):(T i).natDegree=(F i).mass:=
   (SNx _).trans (len i)
  have pos (i:Fin n):0<(T i).natDegree:=by
   rw[deg]
   exact (F i).admissible_mass red (good i)
  have lifts (i:Fin n) (x:R) (hx:x∈roots i):red x=red (F i).center:=by
   apply sub_eq_zero.mp
   rw[<-map_sub]
   obtain ⟨z,e⟩:=AHN i x hx
   rw[e,map_mul,EJe,zero_mul]
  have WU (i j:Fin n) (ne:i≠j):IsCoprime (T i) (T j):=by
   apply SNw
   intro a ha b hb
   apply units
   rw[map_sub,lifts i a ha,lifts j b hb]
   exact sub_ne_zero.mpr (distinct ne)
  have bb (i:Fin n):Bcd π (fun v:Fin (T i).natDegree->R=>
    (F i).satisfies π (Au7 v)) (F i).cost:=by
   exact Bcd.resize ((F i).satisfies π) (deg i).symm (b i)
  let M:=∑ i,(T i).natDegree
  have bd:M<=D:=by simp[M,deg,le]
  have MP:0<M:=(pos ⟨0,nz⟩).trans_le
   (Finset.single_le_sum (fun i _=>Nat.zero_le ((T i).natDegree)) (Finset.mem_univ (⟨0,nz⟩:Fin n)))
  have col (v:Fin M->R):
    (∀ i,(F i).satisfies π (Au7 v %ₘ T i))↔
     ∀ i,(F i).satisfies π (Au7 v):=
   forall_congr' fun i=>(F i).remainder_iff π (T i) _ (satisfies i)
  let c:=Bcd.crt T mon (fun _ _ ne=>WU _ _ ne) pos nz
   (fun i=>(F i).satisfies π) (fun i=>(F i).cost) bb
  let cc:Bcd π (fun v:Fin M->R=>∀ i,(F i).satisfies π (Au7 v))
    (∑ i,(F i).cost):=
   ⟨c.M,fun v=>(col v).symm.trans (c.image v),c.unit,c.isUnit_unit,c.oA⟩
  let P:R[X]:=∏ i,T i
  have LL:P.Monic:=monic_prod_of_monic _ _ fun i _=>mon i
  have LI:P.natDegree=M:=natDegree_prod Finset.univ T fun i _=>(mon i).ne_zero
  have ASX (p q:R[X]):
    (∀ i,(F i).satisfies π (p+P*q))↔∀ i,(F i).satisfies π p:=by
   apply forall_congr'
   intro i
   obtain ⟨z,e⟩:=(Finset.dvd_prod_of_mem T (Finset.mem_univ i):T i∣P)
   have hp:(F i).satisfies π P:=by
    unfold P
    rw[e]
    exact AJ1.mul_right π (F i) _ z (satisfies i)
   exact AJ1.add_mul_iff π (F i) hp
  have out:=Bcd.extend P LL LI MP (D-M) (fun p=>
   ∀ i,(F i).satisfies π p) cc ASX
  exact Bcd.resize (fun p=>∀ i,(F i).satisfies π p) (Nat.add_sub_of_le bd) out
 .have eq:n=0:=by omega
  subst n
  simpa using Bcd.free π D
noncomputable def IbA (π:R) (pn:π≠0) (red:R→+*k) (EJe:red π=0)
  (units:∀ x,red x≠0->IsUnit x) {h n:ℕ} (F:Fin n->AJ1 R h)
  (good:∀ i,(F i).admissible red)
  (distinct:Pairwise fun i j=>red (F i).center≠red (F j).center)
  (D:ℕ) (le:(∑ i,(F i).mass)<=D):
  Bcd π (fun v:Fin D->R=>∀ i,(F i).satisfies π (Au7 v))
   (∑ i,(F i).cost):=by
 induction h generalizing n D with
 | zero=>
  apply K3 π red EJe units F good distinct D le
  intro i
  let node:=F i
  change R × ℕ at node
  let m:=node.2
  let y:=node.1
  have pos:0<m:=good i
  let b:=Bcd.root (y:=y) pn pos (fun _=>True) (Bcd.free π m)
  have e (v:Fin m->R):
    AJ1.satisfies π (h:=0) node (Au7 v)↔∃ q:R[X],(Au7 v).comp
     (C y+C π*Polynomial.X)=C (π^m)*q/\True:=by
   change B83 π y 1 m (Au7 v)↔_
   simp[B83,dvd_def]
  exact ⟨b.M,fun v=>(e v).trans (b.image v),b.unit,b.isUnit_unit,
   by change b.M.det=π^triangle m*b.unit;simpa only [add_zero] using b.oA⟩
 | succ h ih=>
  apply K3 π red EJe units F good distinct D le
  intro i
  let node:=F i
  change R × ℕ × List (AJ1 R h) at node
  let m:=node.2.1
  let y:=node.1
  let C2W:=node.2.2
  let G (j:Fin C2W.length):=C2W.get j
  have hi:AJ1.admissible red (h:=h+1) node:=good i
  have pos:0<m:=hi.1
  have inKids (j:Fin C2W.length):G j∈C2W:=List.get_mem _ _
  have kg (j:Fin C2W.length):(G j).admissible red:=hi.2.2.2 _ (inKids j)
  have K4:C2W.Pairwise (fun a b=>red a.center≠red b.center):=hi.2.2.1
  have Lg:Pairwise fun j l=>red (G j).center≠red (G l).center:=by
   intro j l ne
   rcases lt_or_gt_of_ne ne with jlt | llt
   .exact List.pairwise_iff_get.mp K4 _ _ jlt
   .exact Ne.symm (List.pairwise_iff_get.mp K4 _ _ llt)
  have sum_eq {f:AJ1 R h->ℕ}:(∑ j,f (G j))=(C2W.map f).sum:=by
   rw[<-List.sum_ofFn]
   congr 1
   apply List.ext_getElem<;>simp[G]
  have Kw:(∑ j,(G j).mass)<=m:=by rw[sum_eq];exact hi.2.1
  let K9:=ih G kg Lg m Kw
  let b:=Bcd.root (y:=y) pn pos
   (fun q=>∀ j,(G j).satisfies π q) K9
  have e (v:Fin m->R):
    AJ1.satisfies π (h:=h+1) node (Au7 v)↔∃ q:R[X],(Au7 v).comp
     (C y+C π*Polynomial.X)=C (π^m)*q/\∀ j,(G j).satisfies π q:=by
   change (∃ q:R[X],(Au7 v).comp (C y+C π*Polynomial.X)=C (π^m)*q/\
    ∀ c∈C2W,c.satisfies π q)↔_
   constructor
   .rintro ⟨q,eq,all⟩
    exact ⟨q,eq,fun j=>all _ (inKids j)⟩
   .rintro ⟨q,eq,all⟩
    refine ⟨q,eq,?_⟩
    intro c hc
    obtain ⟨j,hj⟩:=List.mem_iff_get.mp hc
    exact hj ▸ all j
  refine ⟨b.M,fun v=>(e v).trans (b.image v),b.unit,b.isUnit_unit,?_⟩
  change b.M.det=π^(triangle m+(C2W.map AJ1.cost).sum)*b.unit
  rw[<-sum_eq]
  exact b.oA
end ProximityPrize.SubmissionBinaryLower.ucD
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
variable {R k:Type*} [CommRing R] [IsDomain R] [Field k]
def AJ1.squareMass:{h:ℕ}->AJ1 R h->ℕ
 | 0,t=>t.2^2
 | _+1,t=>t.2.1^2+(t.2.2.map AJ1.squareMass).sum
def AJ1.CC1:{h:ℕ}->AJ1 R h->AJ1 R h
 | 0,t=>(t.1,2*t.2)
 | _+1,t=>(t.1,2*t.2.1,t.2.2.map AJ1.CC1)
@[simp] theorem AJ1.double_center {h:ℕ} (t:AJ1 R h):
  t.CC1.center=t.center:=by cases h<;>rfl
@[simp] theorem AJ1.double_mass {h:ℕ} (t:AJ1 R h):
  t.CC1.mass=2*t.mass:=by cases h<;>rfl
private theorem K8 (m:ℕ):triangle (2*m)=2*triangle m+m^2:=by
 have a:=IEF m
 have b:=IEF (2*m)
 nlinarith
theorem AJ1.double_cost {h:ℕ} (t:AJ1 R h):
  t.CC1.cost=2*t.cost+t.squareMass:=by
 induction h with
 | zero=>
  change triangle (2*t.2)=2*triangle t.2+t.2^2
  exact K8 _
 | succ h ih=>
  change triangle (2*t.2.1)+((t.2.2.map AJ1.CC1).map AJ1.cost).sum=
   2*(triangle t.2.1+(t.2.2.map AJ1.cost).sum)+
    (t.2.1^2+(t.2.2.map AJ1.squareMass).sum)
  rw[K8,List.map_map]
  generalize t.2.2=k
  induction k with
  | nil=>simp
  | cons s k step=>
   simp only[List.map_cons,List.sum_cons,Function.comp_apply,ih]
   omega
theorem AJ1.double_admissible (red:R→+*k) {h:ℕ} (t:AJ1 R h)
  (ad:t.admissible red):t.CC1.admissible red:=by
 induction h with
 | zero=>
  change 0<t.2 at ad
  change 0<2*t.2
  omega
 | succ h ih=>
  change 0<t.2.1/\_ at ad
  change 0<2*t.2.1/\((t.2.2.map AJ1.CC1).map AJ1.mass).sum<=2*t.2.1/\
   (t.2.2.map AJ1.CC1).Pairwise (fun a b=>red a.center≠red b.center)/\
   ∀ c∈t.2.2.map AJ1.CC1,c.admissible red
  refine ⟨by omega,?_,?_,?_⟩
  .rw[List.map_map]
   have sq (l:List (AJ1 R h)):
     (l.map (AJ1.mass ∘ AJ1.CC1)).sum=2*(l.map AJ1.mass).sum:=by
    induction l with
    | nil=>simp
    | cons a l ih=>simp[ih,Nat.mul_add]
   rw[sq]
   exact Nat.mul_le_mul_left 2 ad.2.1
  .rw[List.pairwise_map]
   simpa only [AJ1.double_center] using ad.2.2.1
  .intro c hc
   obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hc
   exact ih s (ad.2.2.2 _ hs)
theorem AJ1.satisfies_zero (π:R) {h:ℕ} (t:AJ1 R h):
  t.satisfies π 0:=by
 induction h with
 | zero=>simp[AJ1.satisfies,B83]
 | succ h ih=>
  exact ⟨0,by simp,fun c _=>ih c⟩
theorem AJ1.satisfies_double_product (π:R) {h:ℕ} (t:AJ1 R h) (p q:R[X])
  (hp:t.satisfies π p) (hq:t.satisfies π q):t.CC1.satisfies π (p*q):=by
 induction h generalizing p q with
 | zero=>
  change B83 π t.1 1 (2*t.2) (p*q)
  rw[two_mul]
  exact Roe _ _ _ _ _ hp hq
 | succ h ih=>
  obtain ⟨u,eu,hu⟩:=hp
  obtain ⟨v,ev,hv⟩:=hq
  refine ⟨u*v,?_,?_⟩
  .change (p*q).comp (C t.1+C π*Polynomial.X)=C (π^(2*t.2.1))*(u*v)
   rw[mul_comp,eu,ev,two_mul,pow_add,map_mul]
   ring
  .intro c hc
   obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hc
   exact ih s _ _ (hu s hs) (hv s hs)
noncomputable def Bcd.polynomial {π:R} {n idx:ℕ}
  (P:R[X]->Prop) (B:Bcd π (fun v:Fin n->R=>P (Au7 v)) idx):
  HRW π P n idx where
 matrix:=B.M
 CxO j:=by
  apply (B.image _).mpr
  exact ⟨Pi.single j 1,by funext i;simp⟩
 LqT p h hp:=by
  have r:=u3O p h
  obtain ⟨v,eq⟩:=(B.image (fun i=>p.coeff i.val)).mp (by rw[r];exact hp)
  exact ⟨v,fun i=>(congrFun eq i).symm⟩
 unit:=B.unit
 Ibd:=B.isUnit_unit
 det_eq:=B.oA
theorem SEZ (π:R) (pn:π≠0)
  (red:R→+*k) (EJe:red π=0) (units:∀ x,red x≠0->IsUnit x)
  {h n:ℕ} (F:Fin n->AJ1 R h)
  (ad:∀ i,(F i).admissible red)
  (separated:Pairwise fun i j=>red (F i).center≠red (F j).center)
  (f g:R[X]) (d e:ℕ) (dp:0<d) (ep:0<e)
  (fd:f.natDegree<=d) (gd:g.natDegree<=e)
  (Kj:(∑ i,(F i).mass)<=d) (IlB:(∑ i,(F i).mass)<=e)
  (hf:∀ i,(F i).satisfies π f) (hg:∀ i,(F i).satisfies π g):
  π^(∑ i,(F i).squareMass)∣resultant f g d e:=by
 let P (p:R[X]):=∀ i,(F i).satisfies π p
 let Q (p:R[X]):=∀ i,(F i).CC1.satisfies π p
 let AZK:=(IbA π pn red EJe units F ad separated d Kj).polynomial P
 let Ahd:=(IbA π pn red EJe units F ad separated e IlB).polynomial P
 have jO (i:Fin n):(F i).CC1.admissible red:=AJ1.double_admissible red _ (ad i)
 have L5:Pairwise fun i j=>red (F i).CC1.center≠red (F j).CC1.center:=by
  simpa only [AJ1.double_center] using separated
 have L9:(∑ i,(F i).CC1.mass)<=d+e:=by
  simp only[AJ1.double_mass,<-Finset.mul_sum]
  omega
 have L6:(∑ i,(F i).CC1.cost)=2*(∑ i,(F i).cost)+(∑ i,(F i).squareMass):=by
  simp only[AJ1.double_cost,Finset.sum_add_distrib,Finset.mul_sum]
 have BiF:=(IbA π pn red EJe units (fun i=>(F i).CC1)
  jO L5 (d+e) L9).polynomial Q
 apply Rjx π pn P Q (fun _=>AJ1.satisfies_zero _ _)
  (fun a b ha hb i=>AJ1.satisfies_double_product _ _ a b (ha i) (hb i))
  (fun a b ha hb i=>AJ1.add _ _ a b (ha i) (hb i)) f g d e dp ep fd gd hf hg _ _ AZK Ahd
 rwa [<-L6]
