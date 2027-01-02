import ProximityPrize.SubmissionBinaryLower.AbRank60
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
namespace oct81
section
abbrev Eight:=Matrix (Fin 8) (Fin 8) K[X]
abbrev Col:=Fin 8->K[X]
lemma bG6(R:Eight)(a c:Fin 8->ℕ)(e:∀j k,(R j k).natDegree<=a j+c k):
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
lemma c5V(x:F)(R:Eight)(a c:Fin 8->ℤ)(e:∀j k,GF i x (R j k) (a j+c k)):
  GF i x R.det ((∑j,a j)+(∑j,c j)):=by
 rw[Matrix.det_apply']
 apply Batch.cqK
 intro σ _
 have b:=eki (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>a (σ j)+c j)
  (fun j _=>e (σ j) j)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ] at b
 simpa only[zero_add] using (PY i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul b
lemma col(R:Eight)(j:Fin 8)(v:Col):
 (R.updateCol j (R*ᵥ v)).det=v j*R.det:=by
 change (R.updateCol j (fun k=>∑a,R k a*v a)).det=_
 simpa only[smul_eq_mul,mul_comm] using Matrix.det_updateCol_sum R j v
lemma hWm(R:Eight){j k:Fin 8}(c:j≠k)(v w:Col)(zero:w j=0)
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
lemma one81(R:Eight){j:Fin 8}(v w:Col)(zero:w j=0):
 (R.updateCol j (R*ᵥ v))*ᵥ w=R*ᵥ w:=by
 ext u:1
 change (∑a,(R.updateCol j (R*ᵥ v)) u a*w a)=∑a,R u a*w a
 apply Finset.sum_congr rfl
 intro a _
 by_cases h:a=j
 ·rw[h,zero,mul_zero,mul_zero]
 rw[Matrix.updateCol_ne h]
lemma three81(δ:Fin 8->ℤ)(x:F)(R:Eight)(r:R.det≠0)
  (v w z:Col){j k l:Fin 8}(q:j≠k)(b:j≠l)(c₀:k≠l)
  (p:v j≠0)(zero:w j=0)(o:w k=v j)(a0:z j=0)(b0:z k=0)(c0:z l=v j)
  {u h y:ℤ}(e:v4 i x (v j)=u)
  (f:∀a,GF i x (R a ⬝ᵥ v) (h+u-δ a) /\
   GF i x (R a ⬝ᵥ w) (h+u-δ a) /\ GF i x (R a ⬝ᵥ z) (h+u-δ a))
  (g:∀a d,GF i x (R a d) (y-δ a)):
  3*h+5*y<=v4 i x R.det+∑a,δ a:=by
 let S:=R.updateCol j (R*ᵥ v)
 let M:=S.updateCol k (R*ᵥ w)
 let T:=M.updateCol l (R*ᵥ z)
 have me:M.det=v j^2*R.det:=hWm R q v w zero o
 have te:T.det=v j^3*R.det:=by
  have eq:M*ᵥ z=R*ᵥ z:=by
   unfold M S
   rw[←one81 R v w zero,one81 _ w z b0,one81 _ v z a0]
  unfold T
  rw[←eq,col,c0,me,pow_succ];ring
 let a:Fin 8->ℤ:=fun m=> -δ m
 let c:Fin 8->ℤ:=fun m=>if m=j\/m=k\/m=l then h+u else y
 have d:GF i x T.det ((∑m,a m)+(∑m,c m)):=by
  apply c5V
  intro s m
  by_cases e₁:m=l
  ·subst m;rw[show a s+c l=h+u-δ s by simp[a,c];ring]
   simpa only[T,Matrix.updateCol_self,Matrix.mulVec] using (f s).2.2
  by_cases e₂:m=k
  ·subst m;rw[show a s+c k=h+u-δ s by simp[a,c];ring]
   simpa only[T,M,Matrix.updateCol_ne c₀,Matrix.updateCol_self,Matrix.mulVec] using (f s).2.1
  by_cases e₃:m=j
  ·subst m;rw[show a s+c j=h+u-δ s by simp[a,c];ring]
   simpa only[T,M,S,Matrix.updateCol_ne b,Matrix.updateCol_ne q,Matrix.updateCol_self,Matrix.mulVec] using (f s).1
  rw[show a s+c m=y-δ s by simp[a,c,e₁,e₂,e₃];ring]
  simpa only[T,M,S,Matrix.updateCol_ne e₁,Matrix.updateCol_ne e₂,Matrix.updateCol_ne e₃] using g s m
 have s:(∑m,a m)= -(∑m,δ m):=by simp[a]
 have t:(∑m,c m)=3*(h+u)+5*y:=by
  have e₀:c=fun m=>y+(if m=j then h+u-y else 0)+(if m=k then h+u-y else 0)+(if m=l then h+u-y else 0):=by
   funext m
   unfold c
   by_cases hj:m=j
   ·subst m;simp[q,b]
   by_cases hk:m=k
   ·subst m;simp[hj,c₀]
   by_cases hl:m=l
   ·subst m;simp[hj,hk]
   simp[hj,hk,hl]
  rw[e₀,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp;ring
 rw[te,s,t] at d
 have H:=d (mul_ne_zero (pow_ne_zero 3 p) r)
 rw[Kh i x (pow_ne_zero 3 p) r,Qg i x p,e] at H
 norm_num only[Nat.cast_ofNat] at H
 omega
end
section
def aTn(w:Fin 4->K[X]):Col:=![w 0,w 1,0,0,w 2,w 3,0,0]
def mid8(w:Fin 4->K[X]):Col:=![0,w 0,w 1,0,0,w 2,w 3,0]
def aTb(w:Fin 4->K[X]):Col:=![0,0,w 0,w 1,0,0,w 2,w 3]
def pt(A b zz:K[X]):Col:= ![A,zz*A,zz^2*A,zz^3*A,b,zz*b,zz^2*b,zz^3*b]
lemma hNW(δ:Fin 8->ℤ)(x:F)(R:Eight)(f:R.det≠0)
  (c:Fin 4->K[X])(j:Fin 4)(e:c j≠0)
  {m h y:ℤ}(g:v4 i x (c j)=m)
  (k:∀a,GF i x (R a ⬝ᵥ aTn c) (h+m-δ a) /\
   GF i x (R a ⬝ᵥ mid8 c) (h+m-δ a) /\ GF i x (R a ⬝ᵥ aTb c) (h+m-δ a))
  (d:∀a b,GF i x (R a b) (y-δ a)):
  3*h+5*y<=v4 i x R.det+∑a,δ a:=by
 have l:=fun a=>And.intro (k a).2.2 (And.intro (k a).2.1 (k a).1)
 fin_cases j
 ·exact three81 (h:=h) (u:=m) (y:=y) (i:=i) δ x R f (aTn c) (mid8 c) (aTb c) (j:=0) (k:=1) (l:=2) (by decide) (by decide) (by decide) e rfl rfl rfl rfl rfl g k d
 ·exact three81 (h:=h) (u:=m) (y:=y) (i:=i) δ x R f (aTb c) (mid8 c) (aTn c) (j:=3) (k:=2) (l:=1) (by decide) (by decide) (by decide) e rfl rfl rfl rfl rfl g l d
 ·exact three81 (h:=h) (u:=m) (y:=y) (i:=i) δ x R f (aTn c) (mid8 c) (aTb c) (j:=4) (k:=5) (l:=6) (by decide) (by decide) (by decide) e rfl rfl rfl rfl rfl g k d
 ·exact three81 (h:=h) (u:=m) (y:=y) (i:=i) δ x R f (aTb c) (mid8 c) (aTn c) (j:=7) (k:=6) (l:=5) (by decide) (by decide) (by decide) e rfl rfl rfl rfl rfl g l d
lemma kgB(x:F)(c:Fin 4->K[X]){m:ℤ}(a:∀j,GF i x (c j) m)(v:Col):
 GF i x (v ⬝ᵥ aTn c) m/\GF i x (v ⬝ᵥ mid8 c) m/\GF i x (v ⬝ᵥ aTb c) m:=by
 refine ⟨?_,?_,?_⟩<;>apply Batch.cqK<;>intro j _<;>
  refine((PY i x (v j)).mul (show GF i x _ m from ?_)).weaken (by omega)
 ·fin_cases j<;>simp[aTn]<;>first | exact a _ | intro h;contradiction
 ·fin_cases j<;>simp[mid8]<;>first | exact a _ | intro h;contradiction
 ·fin_cases j<;>simp[aTb]<;>first | exact a _ | intro h;contradiction
lemma coX(R:Eight)(x:F)(n y:ℤ)(a:Fin 8->ℤ)
  (p:∀j k,GF i x (R j k) ((if k.val<4 then n else y)+a j)):
  GF i x R.det (4*n+4*y+∑j,a j):=by
 have d:=c5V (i:=i) x R a (fun k=>if k.val<4 then n else y)
  (fun j k=>by rw[add_comm];exact p _ _)
 apply d.weaken
 norm_num[Fin.sum_univ_succ]
 omega
lemma VP(x:F){A b:K[X]}(zz:K[X]){n y:ℤ}(a:GF i x A n)(c:GF i x b y)(j:Fin 8):
 GF i x (pt A b zz j) (if j.val<4 then n else y):=by
 fin_cases j<;>simp[pt]
 ·exact a
 ·exact((PY i x zz).mul a).weaken (by omega)
 ·exact((PY i x (zz^2)).mul a).weaken (by omega)
 ·exact((PY i x (zz^3)).mul a).weaken (by omega)
 ·exact c
 ·exact((PY i x zz).mul c).weaken (by omega)
 ·exact((PY i x (zz^2)).mul c).weaken (by omega)
 ·exact((PY i x (zz^3)).mul c).weaken (by omega)
lemma ptd(A b zz:K[X])(a c:ℕ)(d:A.natDegree<=a)(bd:b.natDegree<=c)(e:zz.natDegree=0)
 (j:Fin 8):(pt A b zz j).natDegree<=if j.val<4 then a else c:=by
 have f3:(zz^3).natDegree=0:=by rw[natDegree_pow,e,mul_zero]
 have f:(zz^2).natDegree=0:=by rw[natDegree_pow,e,mul_zero]
 fin_cases j<;>simp[pt]
 ·exact d
 ·exact natDegree_mul_le.trans (by omega)
 ·exact natDegree_mul_le.trans (by omega)
 ·exact natDegree_mul_le.trans (by omega)
 ·exact bd
 ·exact natDegree_mul_le.trans (by omega)
 ·exact natDegree_mul_le.trans (by omega)
 ·exact natDegree_mul_le.trans (by omega)
end
open uzy (f4f)
lemma inj6(R:Matrix (Fin 6) (Fin 6) K[X])(a:R.det≠0)(v:Fin 6->K[X])
 (e:R*ᵥ v=0):v=0:=by
 have h:=congrArg (fun y=>R.adjugate*ᵥ y) e
 change R.adjugate*ᵥ (R*ᵥ v)=R.adjugate*ᵥ 0 at h
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
  Matrix.mulVec_zero] at h
 exact(smul_eq_zero.mp h).resolve_left a
def j6(j:Fin 6):Fin 8:=j.castSucc.castSucc
def k6(k:Fin 6):Fin 8:=![0,1,2,4,5,6] k
lemma minor(R:Eight)(h5:R 7=Pi.single 7 1)
 (a:(R.submatrix j6 k6).det≠0):R.adjugate 3 6≠0:=by
 rw[Matrix.adjugate_apply]
 apply f4f _ 7 7 (by rw[Matrix.updateRow_ne (by decide:(7:Fin 8)≠6)];exact h5)
 apply f4f _ 6 3
 ·funext k
  fin_cases k<;>simp[Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Matrix.updateRow_apply]
 convert a using 2
 ext j k:1
 fin_cases j<;>fin_cases k<;>rfl
lemma kjK(R:Eight)(c:Col)(e:c 7=0)(a:∀k,(∑j,c j*R j k)=0)(k:Fin 8):
 (∑j:Fin 6,c (j6 j)*R (j6 j) k)+c 6*R 6 k=0:=by
 have t:=a k
 rw[Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,show Fin.last 7=(7:Fin 8) from rfl,
  e,zero_mul,add_zero] at t
 exact t
lemma rank(R:Eight)(h5:R 7=Pi.single 7 1)
 (l:(R.submatrix j6 k6).det≠0)
 (b:Fin 8->K[X])(f:∀j,b (j6 j)-b 6≠0)
 (e:∀j,j≠7->∀k,R j (k6 k+1)=b j*R j (k6 k))(r:R 6 4≠0):
 ∃v:Col,(R.updateRow 7 v).det≠0:=by
 by_contra! g
 let c:=R.adjugate 3
 have q:c 6≠0:=minor R h5 l
 have h:c 7=0:=by unfold c;rw[Matrix.adjugate_apply];exact g _
 have o:R.det=0:=by simpa using g (R 7)
 have p (k:Fin 8):(∑j,c j*R j k)=0:=by
  change (R.adjugate*R) 3 k=0
  rw[Matrix.adjugate_mul,o,zero_smul];rfl
 have a:=kjK R c h p
 let d:Fin 6->K[X]:=fun j=>c (j6 j)*(b (j6 j)-b 6)
 have n:d=0:=by
  refine inj6 _ (by rw[Matrix.det_transpose];exact l:(R.submatrix j6 k6).transpose.det≠0) d ?_
  funext k
  have u:=a (k6 k+1)
  rw[e 6 (by decide) k] at u
  change (∑j:Fin 6,R (j6 j) (k6 k)*d j)=0
  calc
   _=(∑j:Fin 6,c (j6 j)*R (j6 j) (k6 k+1))-b 6*(∑j:Fin 6,c (j6 j)*R (j6 j) (k6 k)):=by
    rw[Finset.mul_sum,<-Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw[e _ (by fin_cases j<;>decide) k]
    unfold d;ring
   _=0:=by linear_combination u-b 6*(a (k6 k))
 have m (j:Fin 6):c (j6 j)=0:=(mul_eq_zero.mp (congrFun n j:c (j6 j)*(b (j6 j)-b 6)=0)).resolve_right (f j)
 have u:=a 4
 simp only[m,zero_mul,Finset.sum_const_zero,zero_add] at u
 exact mul_ne_zero q r u
