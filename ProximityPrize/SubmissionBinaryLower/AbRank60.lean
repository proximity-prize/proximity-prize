import ProximityPrize.SubmissionBinaryLower.GroupOfFourthLinearEquiv47
set_option Elab.async false
set_option linter.all false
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
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ}(f:ubr S q)
noncomputable section
namespace udK
variable {f} {s:f.udK}
namespace Square
open ucb
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
namespace uzy
section
abbrev Six:=Matrix (Fin 6) (Fin 6) K[X]
abbrev Col:=Fin 6->K[X]
lemma det_deg (R:Six)(a c:Fin 6->ℕ)(e:∀j k,(R j k).natDegree<=a j+c k):
  R.det.natDegree<=(∑j,a j)+(∑j,c j):=by
 rw[Matrix.det_apply'];apply natDegree_sum_le_of_forall_le;intro σ _;refine natDegree_mul_le.trans ?_
 have h:((↑(↑(Equiv.Perm.sign σ):ℤ)):K[X]).natDegree=0:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h<;>simp[h]
 rw[h,zero_add];refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _=>e (σ j) j).trans ?_)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ]
lemma prodA {J:Type*}(x:F)(P:J->K[X])(V:Finset J)(n:J->ℤ)(e:∀j∈V,At4 i x (P j) (n j)):At4 i x (∏j∈V,P j) (∑j∈V,n j):=by
 classical
 induction V using Finset.induction_on with
 | empty=>simpa using a40 i x (1:K[X])
 | @insert a V ha ih=>
  rw[Finset.prod_insert ha,Finset.sum_insert ha];exact (e a (Finset.mem_insert_self _ _)).mul (ih fun j hj=>e j (Finset.mem_insert_of_mem hj))
lemma detA (x:F)(R:Six)(a c:Fin 6->ℤ)(e:∀j k,At4 i x (R j k) (a j+c k)):
  At4 i x R.det ((∑j,a j)+(∑j,c j)):=by
 rw[Matrix.det_apply'];apply Batch.sumA;intro σ _
 have b:=prodA (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>a (σ j)+c j)
  (fun j _=>e (σ j) j)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ] at b;simpa only [zero_add] using (a40 i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul b
lemma col (R:Six)(j:Fin 6)(v:Col):
 (R.updateCol j (R *ᵥ v)).det=v j*R.det:=by
 change (R.updateCol j (fun k=>∑a,R k a*v a)).det=_
 simpa only [smul_eq_mul,mul_comm] using Matrix.det_updateCol_sum R j v
lemma uDHS (R:Six) {j k:Fin 6}(f:j≠k)(v w:Col)(b:w j=0)(c:w k=v j):
  ((R.updateCol j (R *ᵥ v)).updateCol k (R *ᵥ w)).det=v j^2*R.det:=by
 have e:(R.updateCol j (R *ᵥ v)) *ᵥ w=R *ᵥ w:=by
  ext u:1;change (∑a,(R.updateCol j (R *ᵥ v)) u a*w a)=∑a,R u a*w a;apply Finset.sum_congr rfl;intro a _
  by_cases h:a=j
  .rw[h,b,mul_zero,mul_zero]
  rw[Matrix.updateCol_ne h]
 have d:=col (R.updateCol j (R *ᵥ v)) k w;rw[e,c,col,<-mul_assoc,<-pow_two] at d;exact d
lemma two70 (δ:Fin 6->ℤ)(x:F)(R:Six)(q:R.det≠0)(v w:Col) {j k:Fin 6}(o:j≠k)(n:v j≠0)(s:w j=0)(g:w k=v j)
  {u h y:ℤ}(v0:v4 i x (v j)=u)(p:∀a,At4 i x (R a ⬝ᵥ v) (h+u-δ a) /\
   At4 i x (R a ⬝ᵥ w) (h+u-δ a))(r:∀a b,At4 i x (R a b) (y-δ a)):
  2*h+4*y<=v4 i x R.det+∑a,δ a:=by
 let T:=(R.updateCol j (R *ᵥ v)).updateCol k (R *ᵥ w);let a:Fin 6->ℤ:=fun l=> -δ l
 let c:Fin 6->ℤ:=fun l=> if l=j\/l=k then h+u else y
 have d:At4 i x T.det ((∑l,a l)+(∑l,c l)):=by
  apply detA;intro l m
  by_cases e:m=k
  .subst m;rw[show a l+c k=h+u-δ l by simp[a,c];ring]
   simpa only [T,Matrix.updateCol_self,Matrix.mulVec] using (p l).2
  by_cases f:m=j
  .subst m;rw[show a l+c j=h+u-δ l by simp[a,c];ring]
   simpa only [T,Matrix.updateCol_ne o,Matrix.updateCol_self,Matrix.mulVec] using (p l).1
  rw[show a l+c m=y-δ l by simp[a,c,e,f];ring]
  simpa only [T,Matrix.updateCol_ne e,Matrix.updateCol_ne f] using r l m
 have t:(∑l,a l)= -(∑l,δ l):=by simp[a]
 have z:(∑l,c l)=2*(h+u)+4*y:=by
  have g:c=fun l=>y+(if l=j then h+u-y else 0)+(if l=k then h+u-y else 0):=by
   ext l;unfold c
   by_cases e:l=j
   .subst l;simp[o]
   by_cases f:l=k
   .subst l;simp[e]
   simp[e,f]
  rw[g,Finset.sum_add_distrib,Finset.sum_add_distrib];simp;ring
 unfold T at d;rw[uDHS R o v w s g,t,z] at d;have H:=d (mul_ne_zero (pow_ne_zero 2 n) q);rw[vmul i x (pow_ne_zero 2 n) q,vpow i x n,v0] at H;norm_num only [Nat.cast_ofNat] at H;omega
end
section
def left6 (w:Fin 4->K[X]):Col:=![w 0,w 1,0,w 2,w 3,0]
def right6 (w:Fin 4->K[X]):Col:=![0,w 0,w 1,0,w 2,w 3]
def pt (A b zz:K[X]):Col:=![A,zz*A,zz^2*A,b,zz*b,zz^2*b]
lemma uBA7 (δ:Fin 6->ℤ)(x:F)(R:Six)(f:R.det≠0)(c:Fin 4->K[X])(j:Fin 4)(e:c j≠0)
  {m h y:ℤ}(g:v4 i x (c j)=m)(k:∀a,At4 i x (R a ⬝ᵥ left6 c) (h+m-δ a) /\
   At4 i x (R a ⬝ᵥ right6 c) (h+m-δ a))(d:∀a b,At4 i x (R a b) (y-δ a)):
  2*h+4*y<=v4 i x R.det+∑a,δ a:=by
 have l:=fun a=>(k a).symm
 fin_cases j
 .exact two70 (h:=h) (u:=m) (y:=y) (i:=i) δ x R f (left6 c) (right6 c) (by decide:(0:Fin 6)≠1) e rfl rfl g k d
 .exact two70 (h:=h) (u:=m) (y:=y) (i:=i) δ x R f (right6 c) (left6 c) (by decide:(2:Fin 6)≠1) e rfl rfl g l d
 .exact two70 (h:=h) (u:=m) (y:=y) (i:=i) δ x R f (left6 c) (right6 c) (by decide:(3:Fin 6)≠4) e rfl rfl g k d
 .exact two70 (h:=h) (u:=m) (y:=y) (i:=i) δ x R f (right6 c) (left6 c) (by decide:(5:Fin 6)≠4) e rfl rfl g l d
lemma two77 (δ:Fin 6->ℤ)(x:F)(R:Six)(z:R.det≠0)(v w:Col) {j k:Fin 6}(s:j≠k)(r:v j≠0)(ac:w j=0)(q:w k=v j)
  {u h y:ℤ}(v0:v4 i x (v j)=u)(t:∀a,At4 i x (R a ⬝ᵥ v) (h+u-δ a) /\
   At4 i x (R a ⬝ᵥ w) (h+u-δ a))(aa:∀a b,At4 i x (R a b) (y-δ a))(o:Fin 6)(g:o≠j)(n:o≠k)(ab:∀a,At4 i x (R a o) (y+1-δ a)):
  2*h+4*y+1<=v4 i x R.det+∑a,δ a:=by
 let T:=(R.updateCol j (R *ᵥ v)).updateCol k (R *ᵥ w);let a:Fin 6->ℤ:=fun l=> -δ l
 let c:Fin 6->ℤ:=fun l=> if l=j\/l=k then h+u else if l=o then y+1 else y
 have d:At4 i x T.det ((∑l,a l)+(∑l,c l)):=by
  apply detA;intro l m
  by_cases e:m=k
  .subst m;rw[show a l+c k=h+u-δ l by simp[a,c];ring]
   simpa only [T,Matrix.updateCol_self,Matrix.mulVec] using (t l).2
  by_cases f:m=j
  .subst m;rw[show a l+c j=h+u-δ l by simp[a,c];ring]
   simpa only [T,Matrix.updateCol_ne s,Matrix.updateCol_self,Matrix.mulVec] using (t l).1
  by_cases p:m=o
  .subst m
   rw[show a l+c o=y+1-δ l by simp[a,c,g,n];ring]
   simpa only [T,Matrix.updateCol_ne n,Matrix.updateCol_ne g] using ab l
  rw[show a l+c m=y-δ l by simp[a,c,e,f,p];ring]
  simpa only [T,Matrix.updateCol_ne e,Matrix.updateCol_ne f] using aa l m
 have qa:(∑l,a l)= -(∑l,δ l):=by simp[a]
 have qc:(∑l,c l)=2*(h+u)+4*y+1:=by
  have q:c=fun l=>y+(if l=j then h+u-y else 0)+(if l=k then h+u-y else 0)+(if l=o then 1 else 0):=by
   ext l;unfold c
   by_cases e:l=j
   .subst l;simp[s,Ne.symm g]
   by_cases f:l=k
   .subst l;simp[e,Ne.symm n]
   by_cases p:l=o<;>simp[e,f,p,g,n]
  rw[q,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib];simp;ring
 unfold T at d;rw[uDHS R s v w ac q,qa,qc] at d;have H:=d (mul_ne_zero (pow_ne_zero 2 r) z);rw[vmul i x (pow_ne_zero 2 r) z,vpow i x r,v0] at H;norm_num only [Nat.cast_ofNat] at H;omega
lemma pivot77 (δ:Fin 6->ℤ)(x:F)(R:Six)(g:R.det≠0)(c:Fin 4->K[X])(j:Fin 4)(f:c j≠0)
  {m h y:ℤ}(k:v4 i x (c j)=m)(l:∀a,At4 i x (R a ⬝ᵥ left6 c) (h+m-δ a) /\
   At4 i x (R a ⬝ᵥ right6 c) (h+m-δ a))(d:∀a b,At4 i x (R a b) (y-δ a))(e:∀a (o:Fin 6),o.val<3->At4 i x (R a (o:Fin 6)) (y+1-δ a)):
  2*h+4*y+1<=v4 i x R.det+∑a,δ a:=by
 have n:=fun a=>(l a).symm
 fin_cases j
 .exact two77 (h:=h) (u:=m) (y:=y) (i:=i) δ x R g (left6 c) (right6 c) (by decide:(0:Fin 6)≠1) f rfl rfl k l d 2 (by decide) (by decide) (fun a=>e a _ (by decide))
 .exact two77 (h:=h) (u:=m) (y:=y) (i:=i) δ x R g (right6 c) (left6 c) (by decide:(2:Fin 6)≠1) f rfl rfl k n d 0 (by decide) (by decide) (fun a=>e a _ (by decide))
 .exact two77 (h:=h) (u:=m) (y:=y) (i:=i) δ x R g (left6 c) (right6 c) (by decide:(3:Fin 6)≠4) f rfl rfl k l d 0 (by decide) (by decide) (fun a=>e a _ (by decide))
 .exact two77 (h:=h) (u:=m) (y:=y) (i:=i) δ x R g (right6 c) (left6 c) (by decide:(5:Fin 6)≠4) f rfl rfl k n d 0 (by decide) (by decide) (fun a=>e a _ (by decide))
lemma pivot (d:Fin 6)(x:F)(R:Six)(l:R.det≠0)(c:Fin 4->K[X])(j:Fin 4)(g:c j≠0)
  {m h y δ:ℤ}(n:v4 i x (c j)=m)(k:∀a,At4 i x (R a ⬝ᵥ left6 c) (h+m-(if a=d then δ else 0)) /\
   At4 i x (R a ⬝ᵥ right6 c) (h+m-(if a=d then δ else 0)))(e:∀a b,At4 i x (R a b) (y-(if a=d then δ else 0))):
  2*h+4*y<=v4 i x R.det+δ:=by
 have f:=uBA7 (i:=i) (m:=m) (h:=h) (y:=y) (fun a=>if a=d then δ else 0) x R l c j g n k e
 simpa only [Finset.sum_ite_eq',Finset.mem_univ,if_true] using f
lemma atLR (x:F)(c:Fin 4->K[X]) {m:ℤ}(a:∀j,At4 i x (c j) m)(v:Col):
 At4 i x (v ⬝ᵥ left6 c) m/\At4 i x (v ⬝ᵥ right6 c) m:=by
 constructor<;>apply Batch.sumA<;>intro j _ <;>
  refine ((a40 i x (v j)).mul (show At4 i x _ m from ?_)).weaken (by omega)
 .fin_cases j<;>simp[left6]<;>first | exact a _ | intro h;contradiction
 .fin_cases j<;>simp[right6]<;>first | exact a _ | intro h;contradiction
lemma pos6 (R:Six)(x:F)(n y:ℤ)(a:Fin 6->ℤ)(p:∀j k,At4 i x (R j k) ((if k.val<3 then n else y)+a j)):
  At4 i x R.det (3*n+3*y+∑j,a j):=by
 have d:=detA (i:=i) x R a (fun k=>if k.val<3 then n else y)
  (fun j k=>by rw[add_comm];exact p _ _)
 apply d.weaken;norm_num[Fin.sum_univ_succ];omega
lemma pte (x:F) {A b:K[X]}(zz:K[X]) {n y:ℤ}(a:At4 i x A n)(c:At4 i x b y)(j:Fin 6):
 At4 i x (pt A b zz j) (if j.val<3 then n else y):=by
 fin_cases j<;>simp[pt]
 .exact a
 .exact ((a40 i x zz).mul a).weaken (by omega)
 .exact ((a40 i x (zz^2)).mul a).weaken (by omega)
 .exact c
 .exact ((a40 i x zz).mul c).weaken (by omega)
 .exact ((a40 i x (zz^2)).mul c).weaken (by omega)
lemma ptd (A b zz:K[X])(a c:ℕ)(d:A.natDegree<=a)(e:b.natDegree<=c)(f:zz.natDegree=0)(j:Fin 6):(pt A b zz j).natDegree<= if j.val<3 then a else c:=by
 have g:(zz^2).natDegree=0:=by rw[natDegree_pow,f,mul_zero]
 fin_cases j<;>simp[pt]
 .exact d
 .exact natDegree_mul_le.trans (by omega)
 .exact natDegree_mul_le.trans (by omega)
 .exact e
 .exact natDegree_mul_le.trans (by omega)
 .exact natDegree_mul_le.trans (by omega)
end
section
lemma unitdet {n:ℕ}(R:Matrix (Fin n.succ) (Fin n.succ) K[X])(j k:Fin n.succ)(a:R j=Pi.single k 1)(b:(R.submatrix j.succAbove k.succAbove).det≠0):
 R.det≠0:=by
 rw[Matrix.det_succ_row R j,Fintype.sum_eq_single k]
 .rw[a,Pi.single_eq_same,mul_one];exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) b
 intro t ne;rw[a,Pi.single_eq_of_ne ne,mul_zero,zero_mul]
lemma inj4 (R:Matrix (Fin 4) (Fin 4) K[X])(a:R.det≠0)(v:Fin 4->K[X])(e:R *ᵥ v=0):v=0:=by
 have h:=congrArg (fun y=>R.adjugate *ᵥ y) e
 change R.adjugate *ᵥ (R *ᵥ v)=R.adjugate *ᵥ 0 at h
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
  Matrix.mulVec_zero] at h
 exact (smul_eq_zero.mp h).resolve_left a
def j4 (j:Fin 4):Fin 6:=j.castSucc.castSucc
def k4 (k:Fin 4):Fin 6:=![0,1,3,4] k
lemma minor (R:Six)(h5:R 5=Pi.single 5 1)(a:(R.submatrix j4 k4).det≠0):R.adjugate 2 4≠0:=by
 rw[Matrix.adjugate_apply];apply unitdet _ 5 5 (by rw[Matrix.updateRow_ne (by decide:(5:Fin 6)≠4)];exact h5)
 apply unitdet _ 4 2
 .funext k
  fin_cases k<;>simp[Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Matrix.updateRow_apply]
 convert a using 2
 ext j k:1
 fin_cases j<;>fin_cases k<;>rfl
lemma csum (R:Six)(c:Col)(e:c 5=0)(a:∀k,(∑j,c j*R j k)=0)(k:Fin 6):
 (∑j:Fin 4,c (j4 j)*R (j4 j) k)+c 4*R 4 k=0:=by
 have t:=a k
 rw[Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,show Fin.last 5=(5:Fin 6) from rfl,
  e,zero_mul,add_zero] at t
 exact t
lemma rank (R:Six)(h5:R 5=Pi.single 5 1)(f:(R.submatrix j4 k4).det≠0)(b:Fin 6->K[X])(g:∀j,b (j4 j)-b 4≠0)(e:∀j,j≠5->∀k,R j (k4 k+1)=b j*R j (k4 k))(o:R 4 3≠0):
 ∃v:Col,(R.updateRow 5 v).det≠0:=by
 by_contra! no
 let c:=R.adjugate 2
 have h4:c 4≠0:=minor R h5 f
 have h:c 5=0:=by unfold c;rw[Matrix.adjugate_apply];exact no _
 have m:R.det=0:=by simpa using no (R 5)
 have n (k:Fin 6):(∑j,c j*R j k)=0:=by
  change (R.adjugate*R) 2 k=0
  rw[Matrix.adjugate_mul,m,zero_smul];rfl
 have a:=csum R c h n
 let d:Fin 4->K[X]:=fun j=>c (j4 j)*(b (j4 j)-b 4)
 have l:d=0:=by
  refine inj4 _ (by rw[Matrix.det_transpose];exact f:(R.submatrix j4 k4).transpose.det≠0) d ?_
  funext k
  have u:=a (k4 k+1)
  rw[e 4 (by decide) k] at u
  change (∑j:Fin 4,R (j4 j) (k4 k)*d j)=0
  calc
   _=(∑j:Fin 4,c (j4 j)*R (j4 j) (k4 k+1))-b 4*(∑j:Fin 4,c (j4 j)*R (j4 j) (k4 k)):=by
    rw[Finset.mul_sum,<-Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw[e _ (by fin_cases j<;>decide) k]
    unfold d;ring
   _=0:=by linear_combination u-b 4*(a (k4 k))
 have i (j:Fin 4):c (j4 j)=0:=(mul_eq_zero.mp (congrFun l j:c (j4 j)*(b (j4 j)-b 4)=0)).resolve_right (g j)
 have u:=a 3
 simp only[i,zero_mul,Finset.sum_const_zero,zero_add] at u
 exact mul_ne_zero h4 o u
