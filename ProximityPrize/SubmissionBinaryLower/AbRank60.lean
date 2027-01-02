import ProximityPrize.SubmissionBinaryLower.GroupOfFourthLinearEquiv47
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace TD
variable {f}{s:f.TD}
namespace adR
open ucb
variable {r:f.abH}{F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.adR}{p:age (s:=s) r}
namespace uzy
section
abbrev Six:=Matrix (Fin 6) (Fin 6) K[X]
abbrev Col:=Fin 6->K[X]
lemma bG6(R:Six)(a c:Fin 6->ℕ)(e:∀j k,(R j k).natDegree<=a j+c k):
  R.det.natDegree<=(∑j,a j)+(∑j,c j):=by
 rw[Matrix.det_apply']
 apply natDegree_sum_le_of_forall_le
 intro σ _
 refine natDegree_mul_le.trans ?_
 have h:((↑(↑(Equiv.Perm.sign σ):ℤ)):K[X]).natDegree=0:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h<;>simp[h]
 rw[h,zero_add]
 refine(natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _=>e (σ j) j).trans ?_)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ]
lemma eki{J:Type*}(x:F)(P:J->K[X])(V:Finset J)(n:J->ℤ)
 (e:∀j∈V,GF i x (P j) (n j)):GF i x (∏j∈V,P j) (∑j∈V,n j):=by
 classical
 induction V using Finset.induction_on with
 | empty=>simpa using PY i x (1:K[X])
 | @insert a V ha ih=>
  rw[Finset.prod_insert ha,Finset.sum_insert ha]
  exact(e a (Finset.mem_insert_self _ _)).mul (ih fun j b=>e j (Finset.mem_insert_of_mem b))
lemma c5V(x:F)(R:Six)(a c:Fin 6->ℤ)(e:∀j k,GF i x (R j k) (a j+c k)):
  GF i x R.det ((∑j,a j)+(∑j,c j)):=by
 rw[Matrix.det_apply']
 apply Batch.cqK
 intro σ _
 have b:=eki (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>a (σ j)+c j)
  (fun j _=>e (σ j) j)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ] at b
 simpa only[zero_add] using (PY i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul b
lemma col(R:Six)(j:Fin 6)(v:Col):
 (R.updateCol j (R*ᵥ v)).det=v j*R.det:=by
 change (R.updateCol j (fun k=>∑a,R k a*v a)).det=_
 simpa only[smul_eq_mul,mul_comm] using Matrix.det_updateCol_sum R j v
lemma hWm(R:Six){j k:Fin 6}(c:j≠k)(v w:Col)(zero:w j=0)
 (b:w k=v j):
  ((R.updateCol j (R*ᵥ v)).updateCol k (R*ᵥ w)).det=v j^2*R.det:=by
 have e:(R.updateCol j (R*ᵥ v))*ᵥ w=R*ᵥ w:=by
  ext u:1
  change (∑a,(R.updateCol j (R*ᵥ v)) u a*w a)=∑a,R u a*w a
  apply Finset.sum_congr rfl
  intro a _
  by_cases h:a=j
  ·rw[h,zero,mul_zero,mul_zero]
  rw[Matrix.updateCol_ne h]
 have d:=col (R.updateCol j (R*ᵥ v)) k w
 rw[e,b,col,<-mul_assoc,<-pow_two] at d
 exact d
lemma dN2(δ:Fin 6->ℤ)(x:F)(R:Six)(r:R.det≠0)
  (v w:Col){j k:Fin 6}(q:j≠k)(p:v j≠0)(zero:w j=0)(o:w k=v j)
  {u h y:ℤ}
  (z:v4 i x (v j)=u)
  (f:∀a,GF i x (R a ⬝ᵥ v) (h+u-δ a) /\
   GF i x (R a ⬝ᵥ w) (h+u-δ a))
  (g:∀a b,GF i x (R a b) (y-δ a)):
  2*h+4*y<=v4 i x R.det+∑a,δ a:=by
 let T:=(R.updateCol j (R*ᵥ v)).updateCol k (R*ᵥ w)
 let a:Fin 6->ℤ:=fun l=> -δ l
 let c:Fin 6->ℤ:=fun l=>if l=j\/l=k then h+u else y
 have d:GF i x T.det ((∑l,a l)+(∑l,c l)):=by
  apply c5V
  intro l m
  by_cases e:m=k
  ·subst m;rw[show a l+c k=h+u-δ l by simp[a,c];ring]
   simpa only[T,Matrix.updateCol_self,Matrix.mulVec] using (f l).2
  by_cases n:m=j
  ·subst m;rw[show a l+c j=h+u-δ l by simp[a,c];ring]
   simpa only[T,Matrix.updateCol_ne q,Matrix.updateCol_self,Matrix.mulVec] using (f l).1
  rw[show a l+c m=y-δ l by simp[a,c,e,n];ring]
  simpa only[T,Matrix.updateCol_ne e,Matrix.updateCol_ne n] using g l m
 have s:(∑l,a l)= -(∑l,δ l):=by simp[a]
 have t:(∑l,c l)=2*(h+u)+4*y:=by
  have o:c=fun l=>y+(if l=j then h+u-y else 0)+(if l=k then h+u-y else 0):=by
   ext l
   unfold c
   by_cases e:l=j
   ·subst l;simp[q]
   by_cases n:l=k
   ·subst l;simp[e]
   simp[e,n]
  rw[o,Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp;ring
 unfold T at d
 rw[hWm R q v w zero o,s,t] at d
 have H:=d (mul_ne_zero (pow_ne_zero 2 p) r)
 rw[Kh i x (pow_ne_zero 2 p) r,Qg i x p,z] at H
 norm_num only[Nat.cast_ofNat] at H
 omega
end
section
def aTn(w:Fin 4->K[X]):Col:=![w 0,w 1,0,w 2,w 3,0]
def aTb(w:Fin 4->K[X]):Col:=![0,w 0,w 1,0,w 2,w 3]
def pt(A b zz:K[X]):Col:= ![A,zz*A,zz^2*A,b,zz*b,zz^2*b]
lemma hNW(δ:Fin 6->ℤ)(x:F)(R:Six)(f:R.det≠0)
  (c:Fin 4->K[X])(j:Fin 4)(e:c j≠0)
  {m h y:ℤ}(g:v4 i x (c j)=m)
  (k:∀a,GF i x (R a ⬝ᵥ aTn c) (h+m-δ a) /\
   GF i x (R a ⬝ᵥ aTb c) (h+m-δ a))
  (d:∀a b,GF i x (R a b) (y-δ a)):
  2*h+4*y<=v4 i x R.det+∑a,δ a:=by
 have l:=fun a=>(k a).symm
 fin_cases j
 ·exact dN2 (h:=h) (u:=m) (y:=y) (i:=i) δ x R f (aTn c) (aTb c) (by decide:(0:Fin 6)≠1) e rfl rfl g k d
 ·exact dN2 (h:=h) (u:=m) (y:=y) (i:=i) δ x R f (aTb c) (aTn c) (by decide:(2:Fin 6)≠1) e rfl rfl g l d
 ·exact dN2 (h:=h) (u:=m) (y:=y) (i:=i) δ x R f (aTn c) (aTb c) (by decide:(3:Fin 6)≠4) e rfl rfl g k d
 ·exact dN2 (h:=h) (u:=m) (y:=y) (i:=i) δ x R f (aTb c) (aTn c) (by decide:(5:Fin 6)≠4) e rfl rfl g l d
lemma cBU(δ:Fin 6->ℤ)(x:F)(R:Six)(B:R.det≠0)
  (v w:Col){j k:Fin 6}(A:j≠k)(z:v j≠0)(zero:w j=0)(t:w k=v j)
  {u h y:ℤ}
  (E:v4 i x (v j)=u)
  (f:∀a,GF i x (R a ⬝ᵥ v) (h+u-δ a) /\
   GF i x (R a ⬝ᵥ w) (h+u-δ a))
  (g:∀a b,GF i x (R a b) (y-δ a))
  (o:Fin 6)(q:o≠j)(r:o≠k)(n:∀a,GF i x (R a o) (y+1-δ a)):
  2*h+4*y+1<=v4 i x R.det+∑a,δ a:=by
 let T:=(R.updateCol j (R*ᵥ v)).updateCol k (R*ᵥ w)
 let a:Fin 6->ℤ:=fun l=> -δ l
 let c:Fin 6->ℤ:=fun l=>if l=j\/l=k then h+u else if l=o then y+1 else y
 have d:GF i x T.det ((∑l,a l)+(∑l,c l)):=by
  apply c5V
  intro l m
  by_cases e:m=k
  ·subst m;rw[show a l+c k=h+u-δ l by simp[a,c];ring]
   simpa only[T,Matrix.updateCol_self,Matrix.mulVec] using (f l).2
  by_cases p:m=j
  ·subst m;rw[show a l+c j=h+u-δ l by simp[a,c];ring]
   simpa only[T,Matrix.updateCol_ne A,Matrix.updateCol_self,Matrix.mulVec] using (f l).1
  by_cases s:m=o
  ·subst m
   rw[show a l+c o=y+1-δ l by simp[a,c,q,r];ring]
   simpa only[T,Matrix.updateCol_ne r,Matrix.updateCol_ne q] using n l
  rw[show a l+c m=y-δ l by simp[a,c,e,p,s];ring]
  simpa only[T,Matrix.updateCol_ne e,Matrix.updateCol_ne p] using g l m
 have C:(∑l,a l)= -(∑l,δ l):=by simp[a]
 have D:(∑l,c l)=2*(h+u)+4*y+1:=by
  have t:c=fun l=>y+(if l=j then h+u-y else 0)+(if l=k then h+u-y else 0)+(if l=o then 1 else 0):=by
   ext l
   unfold c
   by_cases e:l=j
   ·subst l;simp[A,Ne.symm q]
   by_cases p:l=k
   ·subst l;simp[e,Ne.symm r]
   by_cases s:l=o<;>simp[e,p,s,q,r]
  rw[t,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp;ring
 unfold T at d
 rw[hWm R A v w zero t,C,D] at d
 have H:=d (mul_ne_zero (pow_ne_zero 2 z) B)
 rw[Kh i x (pow_ne_zero 2 z) B,Qg i x z,E] at H
 norm_num only[Nat.cast_ofNat] at H
 omega
lemma iXX(δ:Fin 6->ℤ)(x:F)(R:Six)(g:R.det≠0)
  (c:Fin 4->K[X])(j:Fin 4)(f:c j≠0)
  {m h y:ℤ}(k:v4 i x (c j)=m)
  (l:∀a,GF i x (R a ⬝ᵥ aTn c) (h+m-δ a) /\
   GF i x (R a ⬝ᵥ aTb c) (h+m-δ a))
  (d:∀a b,GF i x (R a b) (y-δ a))
  (e:∀a (o:Fin 6),o.val<3->GF i x (R a (o:Fin 6)) (y+1-δ a)):
  2*h+4*y+1<=v4 i x R.det+∑a,δ a:=by
 have n:=fun a=>(l a).symm
 fin_cases j
 ·exact cBU (h:=h) (u:=m) (y:=y) (i:=i) δ x R g (aTn c) (aTb c) (by decide:(0:Fin 6)≠1) f rfl rfl k l d 2 (by decide) (by decide) (fun a=>e a _ (by decide))
 ·exact cBU (h:=h) (u:=m) (y:=y) (i:=i) δ x R g (aTb c) (aTn c) (by decide:(2:Fin 6)≠1) f rfl rfl k n d 0 (by decide) (by decide) (fun a=>e a _ (by decide))
 ·exact cBU (h:=h) (u:=m) (y:=y) (i:=i) δ x R g (aTn c) (aTb c) (by decide:(3:Fin 6)≠4) f rfl rfl k l d 0 (by decide) (by decide) (fun a=>e a _ (by decide))
 ·exact cBU (h:=h) (u:=m) (y:=y) (i:=i) δ x R g (aTb c) (aTn c) (by decide:(5:Fin 6)≠4) f rfl rfl k n d 0 (by decide) (by decide) (fun a=>e a _ (by decide))
lemma pivot(d:Fin 6)(x:F)(R:Six)(l:R.det≠0)
  (c:Fin 4->K[X])(j:Fin 4)(g:c j≠0)
  {m h y δ:ℤ}(n:v4 i x (c j)=m)
  (k:∀a,GF i x (R a ⬝ᵥ aTn c) (h+m-(if a=d then δ else 0)) /\
   GF i x (R a ⬝ᵥ aTb c) (h+m-(if a=d then δ else 0)))
  (e:∀a b,GF i x (R a b) (y-(if a=d then δ else 0))):
  2*h+4*y<=v4 i x R.det+δ:=by
 have f:=hNW (i:=i) (m:=m) (h:=h) (y:=y) (fun a=>if a=d then δ else 0) x R l c j g n k e
 simpa only[Finset.sum_ite_eq',Finset.mem_univ,if_true] using f
lemma kgB(x:F)(c:Fin 4->K[X]){m:ℤ}(a:∀j,GF i x (c j) m)(v:Col):
 GF i x (v ⬝ᵥ aTn c) m/\GF i x (v ⬝ᵥ aTb c) m:=by
 constructor<;>apply Batch.cqK<;>intro j _<;>
  refine((PY i x (v j)).mul (show GF i x _ m from ?_)).weaken (by omega)
 ·fin_cases j<;>simp[aTn]<;>first | exact a _ | intro h;contradiction
 ·fin_cases j<;>simp[aTb]<;>first | exact a _ | intro h;contradiction
lemma coX(R:Six)(x:F)(n y:ℤ)(a:Fin 6->ℤ)
  (p:∀j k,GF i x (R j k) ((if k.val<3 then n else y)+a j)):
  GF i x R.det (3*n+3*y+∑j,a j):=by
 have d:=c5V (i:=i) x R a (fun k=>if k.val<3 then n else y)
  (fun j k=>by rw[add_comm];exact p _ _)
 apply d.weaken
 norm_num[Fin.sum_univ_succ]
 omega
lemma VP(x:F){A b:K[X]}(zz:K[X]){n y:ℤ}(a:GF i x A n)(c:GF i x b y)(j:Fin 6):
 GF i x (pt A b zz j) (if j.val<3 then n else y):=by
 fin_cases j<;>simp[pt]
 ·exact a
 ·exact((PY i x zz).mul a).weaken (by omega)
 ·exact((PY i x (zz^2)).mul a).weaken (by omega)
 ·exact c
 ·exact((PY i x zz).mul c).weaken (by omega)
 ·exact((PY i x (zz^2)).mul c).weaken (by omega)
lemma ptd(A b zz:K[X])(a c:ℕ)(d:A.natDegree<=a)(bd:b.natDegree<=c)(e:zz.natDegree=0)
 (j:Fin 6):(pt A b zz j).natDegree<=if j.val<3 then a else c:=by
 have f:(zz^2).natDegree=0:=by rw[natDegree_pow,e,mul_zero]
 fin_cases j<;>simp[pt]
 ·exact d
 ·exact natDegree_mul_le.trans (by omega)
 ·exact natDegree_mul_le.trans (by omega)
 ·exact bd
 ·exact natDegree_mul_le.trans (by omega)
 ·exact natDegree_mul_le.trans (by omega)
end
section
lemma f4f{n:ℕ}(R:Matrix (Fin n.succ) (Fin n.succ) K[X])(j k:Fin n.succ)
 (a:R j=Pi.single k 1)(c:(R.submatrix j.succAbove k.succAbove).det≠0):
 R.det≠0:=by
 rw[Matrix.det_succ_row R j,Fintype.sum_eq_single k]
 ·rw[a,Pi.single_eq_same,mul_one];exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) c
 intro t b
 rw[a,Pi.single_eq_of_ne b,mul_zero,zero_mul]
lemma gOs(R:Matrix (Fin 4) (Fin 4) K[X])(a:R.det≠0)(v:Fin 4->K[X])
 (e:R*ᵥ v=0):v=0:=by
 have h:=congrArg (fun y=>R.adjugate*ᵥ y) e
 change R.adjugate*ᵥ (R*ᵥ v)=R.adjugate*ᵥ 0 at h
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
  Matrix.mulVec_zero] at h
 exact(smul_eq_zero.mp h).resolve_left a
def j4(j:Fin 4):Fin 6:=j.castSucc.castSucc
def k4(k:Fin 4):Fin 6:=![0,1,3,4] k
lemma minor(R:Six)(h5:R 5=Pi.single 5 1)
 (a:(R.submatrix j4 k4).det≠0):R.adjugate 2 4≠0:=by
 rw[Matrix.adjugate_apply]
 apply f4f _ 5 5 (by rw[Matrix.updateRow_ne (by decide:(5:Fin 6)≠4)];exact h5)
 apply f4f _ 4 2
 ·funext k
  fin_cases k<;>simp[Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Matrix.updateRow_apply]
 convert a using 2
 ext j k:1
 fin_cases j<;>fin_cases k<;>rfl
lemma kjK(R:Six)(c:Col)(e:c 5=0)(a:∀k,(∑j,c j*R j k)=0)(k:Fin 6):
 (∑j:Fin 4,c (j4 j)*R (j4 j) k)+c 4*R 4 k=0:=by
 have t:=a k
 rw[Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,show Fin.last 5=(5:Fin 6) from rfl,
  e,zero_mul,add_zero] at t
 exact t
lemma rank(R:Six)(h5:R 5=Pi.single 5 1)
 (l:(R.submatrix j4 k4).det≠0)
 (b:Fin 6->K[X])(f:∀j,b (j4 j)-b 4≠0)
 (e:∀j,j≠5->∀k,R j (k4 k+1)=b j*R j (k4 k))(r:R 4 3≠0):
 ∃v:Col,(R.updateRow 5 v).det≠0:=by
 by_contra! g
 let c:=R.adjugate 2
 have q:c 4≠0:=minor R h5 l
 have h:c 5=0:=by unfold c;rw[Matrix.adjugate_apply];exact g _
 have o:R.det=0:=by simpa using g (R 5)
 have p (k:Fin 6):(∑j,c j*R j k)=0:=by
  change (R.adjugate*R) 2 k=0
  rw[Matrix.adjugate_mul,o,zero_smul];rfl
 have a:=kjK R c h p
 let d:Fin 4->K[X]:=fun j=>c (j4 j)*(b (j4 j)-b 4)
 have n:d=0:=by
  refine gOs _ (by rw[Matrix.det_transpose];exact l:(R.submatrix j4 k4).transpose.det≠0) d ?_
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
 have m (j:Fin 4):c (j4 j)=0:=(mul_eq_zero.mp (congrFun n j:c (j4 j)*(b (j4 j)-b 4)=0)).resolve_right (f j)
 have u:=a 3
 simp only[m,zero_mul,Finset.sum_const_zero,zero_add] at u
 exact mul_ne_zero q r u
