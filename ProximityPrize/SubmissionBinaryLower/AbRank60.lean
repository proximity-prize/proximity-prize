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
variable {S:Finset K} {q:ℕ} (f:ubr S q)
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
theorem det_deg (R:Six) (a c:Fin 6->ℕ) (e:∀j k,(R j k).natDegree<=a j+c k):
  R.det.natDegree<=(∑j,a j)+(∑j,c j):=by
 rw[Matrix.det_apply']
 apply natDegree_sum_le_of_forall_le
 intro σ _
 refine natDegree_mul_le.trans ?_
 have h:((↑(↑(Equiv.Perm.sign σ):ℤ)):K[X]).natDegree=0:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h<;>simp[h]
 rw[h,zero_add]
 refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _=>e (σ j) j).trans ?_)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ]
theorem prodA {J:Type*} (x:F) (P:J->K[X]) (V:Finset J) (n:J->ℤ)
 (e:∀j∈V,At4 i x (P j) (n j)):At4 i x (∏j∈V,P j) (∑j∈V,n j):=by
 classical
 induction V using Finset.induction_on with
 | empty=>simpa using a40 i x (1:K[X])
 | @insert a V ha ih=>
  rw[Finset.prod_insert ha,Finset.sum_insert ha]
  exact (e a (Finset.mem_insert_self _ _)).mul (ih fun j hj=>e j (Finset.mem_insert_of_mem hj))
theorem detA (x:F) (R:Six) (a c:Fin 6->ℤ) (e:∀j k,At4 i x (R j k) (a j+c k)):
  At4 i x R.det ((∑j,a j)+(∑j,c j)):=by
 rw[Matrix.det_apply']
 apply Batch.sumA
 intro σ _
 have b:=prodA (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>a (σ j)+c j)
  (fun j _=>e (σ j) j)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ] at b
 simpa only [zero_add] using (a40 i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul b
theorem col (R:Six) (j:Fin 6) (v:Col):
 (R.updateCol j (R *ᵥ v)).det=v j*R.det:=by
 change (R.updateCol j (fun k=>∑a,R k a*v a)).det=_
 simpa only [smul_eq_mul,mul_comm] using Matrix.det_updateCol_sum R j v
theorem uDHS (R:Six) {j k:Fin 6} (ne:j≠k) (v w:Col) (zero:w j=0)
 (eq:w k=v j):
  ((R.updateCol j (R *ᵥ v)).updateCol k (R *ᵥ w)).det=v j^2*R.det:=by
 have e:(R.updateCol j (R *ᵥ v)) *ᵥ w=R *ᵥ w:=by
  ext u:1
  change (∑a,(R.updateCol j (R *ᵥ v)) u a*w a)=∑a,R u a*w a
  apply Finset.sum_congr rfl
  intro a _
  by_cases h:a=j
  .rw[h,zero,mul_zero,mul_zero]
  rw[Matrix.updateCol_ne h]
 have d:=col (R.updateCol j (R *ᵥ v)) k w
 rw[e,eq,col,<-mul_assoc,<-pow_two] at d
 exact d
theorem two70 (δ:Fin 6->ℤ) (x:F) (R:Six) (rn:R.det≠0)
  (v w:Col) {j k:Fin 6} (ne:j≠k) (jn:v j≠0) (zero:w j=0) (eq:w k=v j)
  {u h y:ℤ}
  (v0:v4 i x (v j)=u)
  (good:∀a,At4 i x (R a ⬝ᵥ v) (h+u-δ a) /\
   At4 i x (R a ⬝ᵥ w) (h+u-δ a))
  (entry:∀a b,At4 i x (R a b) (y-δ a)):
  2*h+4*y<=v4 i x R.det+∑a,δ a:=by
 let T:=(R.updateCol j (R *ᵥ v)).updateCol k (R *ᵥ w)
 let a:Fin 6->ℤ:=fun l=> -δ l
 let c:Fin 6->ℤ:=fun l=> if l=j\/l=k then h+u else y
 have d:At4 i x T.det ((∑l,a l)+(∑l,c l)):=by
  apply detA
  intro l m
  by_cases e:m=k
  .subst m;rw[show a l+c k=h+u-δ l by simp[a,c];ring]
   simpa only [T,Matrix.updateCol_self,Matrix.mulVec] using (good l).2
  by_cases e':m=j
  .subst m;rw[show a l+c j=h+u-δ l by simp[a,c];ring]
   simpa only [T,Matrix.updateCol_ne ne,Matrix.updateCol_self,Matrix.mulVec] using (good l).1
  rw[show a l+c m=y-δ l by simp[a,c,e,e'];ring]
  simpa only [T,Matrix.updateCol_ne e,Matrix.updateCol_ne e'] using entry l m
 have qa:(∑l,a l)= -(∑l,δ l):=by simp[a]
 have qc:(∑l,c l)=2*(h+u)+4*y:=by
  have eq:c=fun l=>y+(if l=j then h+u-y else 0)+(if l=k then h+u-y else 0):=by
   ext l
   unfold c
   by_cases e:l=j
   .subst l;simp[ne]
   by_cases e':l=k
   .subst l;simp[e]
   simp[e,e']
  rw[eq,Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp;ring
 unfold T at d
 rw[uDHS R ne v w zero eq,qa,qc] at d
 have H:=d (mul_ne_zero (pow_ne_zero 2 jn) rn)
 rw[vmul i x (pow_ne_zero 2 jn) rn,vpow i x jn,v0] at H
 norm_num only [Nat.cast_ofNat] at H
 omega
end
section
def left6 (w:Fin 4->K[X]):Col:=![w 0,w 1,0,w 2,w 3,0]
def right6 (w:Fin 4->K[X]):Col:=![0,w 0,w 1,0,w 2,w 3]
def pt (A b zz:K[X]):Col:= ![A,zz*A,zz^2*A,b,zz*b,zz^2*b]
theorem uBA7 (δ:Fin 6->ℤ) (x:F) (R:Six) (rn:R.det≠0)
  (c:Fin 4->K[X]) (j:Fin 4) (jn:c j≠0)
  {m h y:ℤ} (v0:v4 i x (c j)=m)
  (ok:∀a,At4 i x (R a ⬝ᵥ left6 c) (h+m-δ a) /\
   At4 i x (R a ⬝ᵥ right6 c) (h+m-δ a))
  (entry:∀a b,At4 i x (R a b) (y-δ a)):
  2*h+4*y<=v4 i x R.det+∑a,δ a:=by
 have sw:=fun a=>(ok a).symm
 fin_cases j
 .exact two70 (h:=h) (u:=m) (y:=y) (i:=i) δ x R rn (left6 c) (right6 c) (by decide:(0:Fin 6)≠1) jn rfl rfl v0 ok entry
 .exact two70 (h:=h) (u:=m) (y:=y) (i:=i) δ x R rn (right6 c) (left6 c) (by decide:(2:Fin 6)≠1) jn rfl rfl v0 sw entry
 .exact two70 (h:=h) (u:=m) (y:=y) (i:=i) δ x R rn (left6 c) (right6 c) (by decide:(3:Fin 6)≠4) jn rfl rfl v0 ok entry
 .exact two70 (h:=h) (u:=m) (y:=y) (i:=i) δ x R rn (right6 c) (left6 c) (by decide:(5:Fin 6)≠4) jn rfl rfl v0 sw entry
theorem two77 (δ:Fin 6->ℤ) (x:F) (R:Six) (rn:R.det≠0)
  (v w:Col) {j k:Fin 6} (ne:j≠k) (jn:v j≠0) (zero:w j=0) (eq:w k=v j)
  {u h y:ℤ}
  (v0:v4 i x (v j)=u)
  (good:∀a,At4 i x (R a ⬝ᵥ v) (h+u-δ a) /\
   At4 i x (R a ⬝ᵥ w) (h+u-δ a))
  (entry:∀a b,At4 i x (R a b) (y-δ a))
  (o:Fin 6) (oj:o≠j) (ok:o≠k) (more:∀a,At4 i x (R a o) (y+1-δ a)):
  2*h+4*y+1<=v4 i x R.det+∑a,δ a:=by
 let T:=(R.updateCol j (R *ᵥ v)).updateCol k (R *ᵥ w)
 let a:Fin 6->ℤ:=fun l=> -δ l
 let c:Fin 6->ℤ:=fun l=> if l=j\/l=k then h+u else if l=o then y+1 else y
 have d:At4 i x T.det ((∑l,a l)+(∑l,c l)):=by
  apply detA
  intro l m
  by_cases e:m=k
  .subst m;rw[show a l+c k=h+u-δ l by simp[a,c];ring]
   simpa only [T,Matrix.updateCol_self,Matrix.mulVec] using (good l).2
  by_cases e':m=j
  .subst m;rw[show a l+c j=h+u-δ l by simp[a,c];ring]
   simpa only [T,Matrix.updateCol_ne ne,Matrix.updateCol_self,Matrix.mulVec] using (good l).1
  by_cases e2:m=o
  .subst m
   rw[show a l+c o=y+1-δ l by simp[a,c,oj,ok];ring]
   simpa only [T,Matrix.updateCol_ne ok,Matrix.updateCol_ne oj] using more l
  rw[show a l+c m=y-δ l by simp[a,c,e,e',e2];ring]
  simpa only [T,Matrix.updateCol_ne e,Matrix.updateCol_ne e'] using entry l m
 have qa:(∑l,a l)= -(∑l,δ l):=by simp[a]
 have qc:(∑l,c l)=2*(h+u)+4*y+1:=by
  have eq:c=fun l=>y+(if l=j then h+u-y else 0)+(if l=k then h+u-y else 0)+(if l=o then 1 else 0):=by
   ext l
   unfold c
   by_cases e:l=j
   .subst l;simp[ne,Ne.symm oj]
   by_cases e':l=k
   .subst l;simp[e,Ne.symm ok]
   by_cases e2:l=o<;>simp[e,e',e2,oj,ok]
  rw[eq,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp;ring
 unfold T at d
 rw[uDHS R ne v w zero eq,qa,qc] at d
 have H:=d (mul_ne_zero (pow_ne_zero 2 jn) rn)
 rw[vmul i x (pow_ne_zero 2 jn) rn,vpow i x jn,v0] at H
 norm_num only [Nat.cast_ofNat] at H
 omega
theorem pivot77 (δ:Fin 6->ℤ) (x:F) (R:Six) (rn:R.det≠0)
  (c:Fin 4->K[X]) (j:Fin 4) (jn:c j≠0)
  {m h y:ℤ} (v0:v4 i x (c j)=m)
  (ok:∀a,At4 i x (R a ⬝ᵥ left6 c) (h+m-δ a) /\
   At4 i x (R a ⬝ᵥ right6 c) (h+m-δ a))
  (entry:∀a b,At4 i x (R a b) (y-δ a))
  (more:∀a (o:Fin 6),o.val<3->At4 i x (R a (o:Fin 6)) (y+1-δ a)):
  2*h+4*y+1<=v4 i x R.det+∑a,δ a:=by
 have sw:=fun a=>(ok a).symm
 fin_cases j
 .exact two77 (h:=h) (u:=m) (y:=y) (i:=i) δ x R rn (left6 c) (right6 c) (by decide:(0:Fin 6)≠1) jn rfl rfl v0 ok entry 2 (by decide) (by decide) (fun a=>more a _ (by decide))
 .exact two77 (h:=h) (u:=m) (y:=y) (i:=i) δ x R rn (right6 c) (left6 c) (by decide:(2:Fin 6)≠1) jn rfl rfl v0 sw entry 0 (by decide) (by decide) (fun a=>more a _ (by decide))
 .exact two77 (h:=h) (u:=m) (y:=y) (i:=i) δ x R rn (left6 c) (right6 c) (by decide:(3:Fin 6)≠4) jn rfl rfl v0 ok entry 0 (by decide) (by decide) (fun a=>more a _ (by decide))
 .exact two77 (h:=h) (u:=m) (y:=y) (i:=i) δ x R rn (right6 c) (left6 c) (by decide:(5:Fin 6)≠4) jn rfl rfl v0 sw entry 0 (by decide) (by decide) (fun a=>more a _ (by decide))
theorem pivot (idx:Fin 6) (x:F) (R:Six) (rn:R.det≠0)
  (c:Fin 4->K[X]) (j:Fin 4) (jn:c j≠0)
  {m h y δ:ℤ} (v0:v4 i x (c j)=m)
  (ok:∀a,At4 i x (R a ⬝ᵥ left6 c) (h+m-(if a=idx then δ else 0)) /\
   At4 i x (R a ⬝ᵥ right6 c) (h+m-(if a=idx then δ else 0)))
  (entry:∀a b,At4 i x (R a b) (y-(if a=idx then δ else 0))):
  2*h+4*y<=v4 i x R.det+δ:=by
 have hv:=uBA7 (i:=i) (m:=m) (h:=h) (y:=y) (fun a=>if a=idx then δ else 0) x R rn c j jn v0 ok entry
 simpa only [Finset.sum_ite_eq',Finset.mem_univ,if_true] using hv
theorem atLR (x:F) (c:Fin 4->K[X]) {m:ℤ} (lo:∀j,At4 i x (c j) m) (v:Col):
 At4 i x (v ⬝ᵥ left6 c) m/\At4 i x (v ⬝ᵥ right6 c) m:=by
 constructor<;>apply Batch.sumA<;>intro j _ <;>
  refine ((a40 i x (v j)).mul (show At4 i x _ m from ?_)).weaken (by omega)
 .fin_cases j<;>simp[left6]<;>first | exact lo _ | intro h;contradiction
 .fin_cases j<;>simp[right6]<;>first | exact lo _ | intro h;contradiction
theorem pos6 (R:Six) (x:F) (n y:ℤ) (a:Fin 6->ℤ)
  (p:∀j k,At4 i x (R j k) ((if k.val<3 then n else y)+a j)):
  At4 i x R.det (3*n+3*y+∑j,a j):=by
 have d:=detA (i:=i) x R a (fun k=>if k.val<3 then n else y)
  (fun j k=>by rw[add_comm];exact p _ _)
 apply d.weaken
 norm_num[Fin.sum_univ_succ]
 omega
theorem pte (x:F) {A b:K[X]} (zz:K[X]) {n y:ℤ} (aa:At4 i x A n) (bb:At4 i x b y) (j:Fin 6):
 At4 i x (pt A b zz j) (if j.val<3 then n else y):=by
 fin_cases j<;>simp[pt]
 .exact aa
 .exact ((a40 i x zz).mul aa).weaken (by omega)
 .exact ((a40 i x (zz^2)).mul aa).weaken (by omega)
 .exact bb
 .exact ((a40 i x zz).mul bb).weaken (by omega)
 .exact ((a40 i x (zz^2)).mul bb).weaken (by omega)
theorem ptd (A b zz:K[X]) (a b':ℕ) (ad:A.natDegree<=a) (bd:b.natDegree<=b') (hz:zz.natDegree=0)
 (j:Fin 6):(pt A b zz j).natDegree<= if j.val<3 then a else b':=by
 have sq:(zz^2).natDegree=0:=by rw[natDegree_pow,hz,mul_zero]
 fin_cases j<;>simp[pt]
 .exact ad
 .exact natDegree_mul_le.trans (by omega)
 .exact natDegree_mul_le.trans (by omega)
 .exact bd
 .exact natDegree_mul_le.trans (by omega)
 .exact natDegree_mul_le.trans (by omega)
end
section
theorem unitdet {n:ℕ} (R:Matrix (Fin n.succ) (Fin n.succ) K[X]) (j k:Fin n.succ)
 (row:R j=Pi.single k 1) (nz:(R.submatrix j.succAbove k.succAbove).det≠0):
 R.det≠0:=by
 rw[Matrix.det_succ_row R j,Fintype.sum_eq_single k]
 .rw[row,Pi.single_eq_same,mul_one];exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) nz
 intro t ne
 rw[row,Pi.single_eq_of_ne ne,mul_zero,zero_mul]
theorem inj4 (R:Matrix (Fin 4) (Fin 4) K[X]) (rn:R.det≠0) (v:Fin 4->K[X])
 (e:R *ᵥ v=0):v=0:=by
 have h:=congrArg (fun y=>R.adjugate *ᵥ y) e
 change R.adjugate *ᵥ (R *ᵥ v)=R.adjugate *ᵥ 0 at h
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
  Matrix.mulVec_zero] at h
 exact (smul_eq_zero.mp h).resolve_left rn
def j4 (j:Fin 4):Fin 6:=j.castSucc.castSucc
def k4 (k:Fin 4):Fin 6:=![0,1,3,4] k
theorem minor (R:Six) (h5:R 5=Pi.single 5 1)
 (nz:(R.submatrix j4 k4).det≠0):R.adjugate 2 4≠0:=by
 rw[Matrix.adjugate_apply]
 apply unitdet _ 5 5 (by rw[Matrix.updateRow_ne (by decide:(5:Fin 6)≠4)];exact h5)
 apply unitdet _ 4 2
 .funext k
  fin_cases k<;>simp[Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Matrix.updateRow_apply]
 convert nz using 2
 ext j k:1
 fin_cases j<;>fin_cases k<;>rfl
theorem csum (R:Six) (c:Col) (e:c 5=0) (eq:∀k,(∑j,c j*R j k)=0) (k:Fin 6):
 (∑j:Fin 4,c (j4 j)*R (j4 j) k)+c 4*R 4 k=0:=by
 have t:=eq k
 rw[Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,show Fin.last 5=(5:Fin 6) from rfl,
  e,zero_mul,add_zero] at t
 exact t
theorem rank (R:Six) (h5:R 5=Pi.single 5 1)
 (nz:(R.submatrix j4 k4).det≠0)
 (val:Fin 6->K[X]) (dif:∀j,val (j4 j)-val 4≠0)
 (rel:∀j,j≠5->∀k,R j (k4 k+1)=val j*R j (k4 k)) (n4:R 4 3≠0):
 ∃v:Col,(R.updateRow 5 v).det≠0:=by
 by_contra! no
 let c:=R.adjugate 2
 have h4:c 4≠0:=minor R h5 nz
 have h:c 5=0:=by unfold c;rw[Matrix.adjugate_apply];exact no _
 have dn:R.det=0:=by simpa using no (R 5)
 have eq (k:Fin 6):(∑j,c j*R j k)=0:=by
  change (R.adjugate*R) 2 k=0
  rw[Matrix.adjugate_mul,dn,zero_smul];rfl
 have a:=csum R c h eq
 let d:Fin 4->K[X]:=fun j=>c (j4 j)*(val (j4 j)-val 4)
 have d0:d=0:=by
  refine inj4 _ (by rw[Matrix.det_transpose];exact nz:(R.submatrix j4 k4).transpose.det≠0) d ?_
  funext k
  have u:=a (k4 k+1)
  rw[rel 4 (by decide) k] at u
  change (∑j:Fin 4,R (j4 j) (k4 k)*d j)=0
  calc
   _=(∑j:Fin 4,c (j4 j)*R (j4 j) (k4 k+1))-val 4*(∑j:Fin 4,c (j4 j)*R (j4 j) (k4 k)):=by
    rw[Finset.mul_sum,<-Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw[rel _ (by fin_cases j<;>decide) k]
    unfold d;ring
   _=0:=by linear_combination u-val 4*(a (k4 k))
 have ck (j:Fin 4):c (j4 j)=0:=(mul_eq_zero.mp (congrFun d0 j:c (j4 j)*(val (j4 j)-val 4)=0)).resolve_right (dif j)
 have u:=a 3
 simp only[ck,zero_mul,Finset.sum_const_zero,zero_add] at u
 exact mul_ne_zero h4 n4 u
