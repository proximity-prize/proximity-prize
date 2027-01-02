import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic
import CompPoly.ToMathlib.Polynomial.BivariateMultiplicity
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower
namespace BCHKSSubstitutionVanish
noncomputable def aqI {F:Type*} [Field F]
  (Q:Polynomial (Polynomial (Polynomial F)))(z:F):
  Polynomial (Polynomial F):=
 Polynomial.map (Polynomial.mapRingHom (Polynomial.evalRingHom z)) Q
noncomputable def triEval {F:Type*} [Field F]
 (Q:Polynomial (Polynomial (Polynomial F)))(z:F)(P:Polynomial F):
 Polynomial F:=Polynomial.eval P (aqI Q z)
lemma l2t{F:Type*} [Field F]
  (A:Polynomial (Polynomial F))(x:Polynomial F)(z:F):
  Polynomial.map (Polynomial.evalRingHom z)
    (A.comp (Polynomial.X+Polynomial.C x))=
   (Polynomial.map (Polynomial.evalRingHom z) A).comp
    (Polynomial.X+Polynomial.C (Polynomial.eval z x)):=by
 rw[Polynomial.map_comp]
 simp
lemma fv4{F:Type*} [Field F]
  (Q:Polynomial (Polynomial (Polynomial F)))(x y:Polynomial F)(z:F):
  aqI (Polynomial.Bivariate.shift Q x y) z=
   Polynomial.Bivariate.shift (aqI Q z)
    (Polynomial.eval z x) (Polynomial.eval z y):=by
 induction Q using Polynomial.induction_on' with
 | add Q R hQ hR=>
   calc
    aqI (Polynomial.Bivariate.shift (Q+R) x y) z=
      aqI (Polynomial.Bivariate.shift Q x y) z +
       aqI (Polynomial.Bivariate.shift R x y) z:=by
        simp[Polynomial.Bivariate.shift,aqI]
    _=Polynomial.Bivariate.shift (aqI Q z)
       (Polynomial.eval z x) (Polynomial.eval z y) +
      Polynomial.Bivariate.shift (aqI R z)
       (Polynomial.eval z x) (Polynomial.eval z y):=by rw[hQ,hR]
    _=Polynomial.Bivariate.shift (aqI (Q+R) z)
       (Polynomial.eval z x) (Polynomial.eval z y):=by
        simp[Polynomial.Bivariate.shift,aqI]
 | monomial n A=>
   simp[Polynomial.Bivariate.shift,aqI,Polynomial.monomial_comp,
    Polynomial.map_monomial,l2t]
lemma hHy{F:Type*} [Field F]
  (B:Polynomial (Polynomial F))(P:Polynomial F)(ω y:F):
  (Polynomial.eval P B).comp (Polynomial.X+Polynomial.C ω)=
   Polynomial.eval (P.comp (Polynomial.X+Polynomial.C ω)-Polynomial.C y)
    (Polynomial.Bivariate.shift B ω y):=by
 induction B using Polynomial.induction_on' with
 | add B C hB hC=>
   calc
    (Polynomial.eval P (B+C)).comp (Polynomial.X+Polynomial.C ω)=
      (Polynomial.eval P B).comp (Polynomial.X+Polynomial.C ω) +
       (Polynomial.eval P C).comp (Polynomial.X+Polynomial.C ω):=by simp
    _=Polynomial.eval (P.comp (Polynomial.X+Polynomial.C ω)-Polynomial.C y)
       (Polynomial.Bivariate.shift B ω y) +
      Polynomial.eval (P.comp (Polynomial.X+Polynomial.C ω)-Polynomial.C y)
       (Polynomial.Bivariate.shift C ω y):=by rw[hB,hC]
    _=Polynomial.eval (P.comp (Polynomial.X+Polynomial.C ω)-Polynomial.C y)
       (Polynomial.Bivariate.shift (B+C) ω y):=by
        simp[Polynomial.Bivariate.shift]
 | monomial n A=>
   simp[Polynomial.Bivariate.shift,Polynomial.monomial_comp,
    Polynomial.eval_monomial,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.coe_compRingHom_apply]
lemma ia7{F:Type*} [Field F]
  (P:Polynomial F)(ω y:F)(a:Polynomial.eval ω P=y):
  Polynomial.X∣P.comp (Polynomial.X+Polynomial.C ω)-Polynomial.C y:=by
 rw[Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero,
  Polynomial.eval_sub,Polynomial.eval_comp]
 simp[a]
lemma iaP{F:Type*} [Field F]
  {A U:Polynomial F}{m b:Nat}
  (l:Polynomial.X∣U)
  (e: ∀ a,a+b < m->A.coeff a=0):
  Polynomial.X^m∣A*U^b:=by
 by_cases n:b < m
 ·have q:Polynomial.X^(m-b)∣A:=by
   rw[Polynomial.X_pow_dvd_iff]
   intro d r
   exact e d (by omega)
  have c:Polynomial.X^b∣U^b:=pow_dvd_pow_of_dvd l b
  rcases q with ⟨o,f⟩
  rcases c with ⟨p,g⟩
  refine⟨o*p, ?_⟩
  rw[f,g]
  ring_nf
  rw[<- pow_add]
  have k:m-b+b=m:=Nat.sub_add_cancel (Nat.le_of_lt n)
  rw[k]
 ·have j:m<=b:=Nat.le_of_not_gt n
  have h:(Polynomial.X:Polynomial F)^m∣Polynomial.X^b:=
   pow_dvd_pow Polynomial.X j
  have c:Polynomial.X^b∣U^b:=pow_dvd_pow_of_dvd l b
  exact dvd_mul_of_dvd_right (dvd_trans h c) A
lemma iaQ{F:Type*} [Field F]
  {B:Polynomial (Polynomial F)}{U:Polynomial F}{m:Nat}
  (d:Polynomial.X∣U)
  (c: ∀ a b,a+b < m->(B.coeff b).coeff a=0):
  Polynomial.X^m∣Polynomial.eval U B:=by
 rw[Polynomial.eval_eq_sum]
 apply Finset.dvd_sum
 intro b f
 exact iaP (m:=m) (b:=b) d
  (fun a e=>c a b e)
lemma mGY{F:Type*} [Field F]
  (Q:Polynomial (Polynomial (Polynomial F)))(ω z:F)(d:Polynomial F)
  (m:Nat)
  (c: ∀ s t h,s+t < m ->
   ((((Polynomial.Bivariate.shift Q (Polynomial.C ω) d).coeff t).coeff s).coeff h)=0):
  ∀ s t,s+t < m ->
   (((Polynomial.Bivariate.shift (aqI Q z) ω (Polynomial.eval z d)).coeff t).coeff s)=0:=by
 intro s t e
 have b:
   ((Polynomial.Bivariate.shift Q (Polynomial.C ω) d).coeff t).coeff s=0:=by
  apply Polynomial.ext
  intro h
  exact c s t h e
 have a:=fv4 Q (Polynomial.C ω) d z
 simp only[Polynomial.eval_C] at a
 rw[<- a]
 simp[aqI,b]
lemma mk3
  {F:Type*} [Field F]
  (Q:Polynomial (Polynomial (Polynomial F)))(ω z:F)
  (j P:Polynomial F)(m:Nat)
  (g: ∀ s t h,s+t < m ->
   ((((Polynomial.Bivariate.shift Q (Polynomial.C ω) j).coeff t).coeff s).coeff h)=0)
  (d:Polynomial.eval ω P=Polynomial.eval z j)
  (k:triEval Q z P≠0):
  m<=(triEval Q z P).rootMultiplicity ω:=by
 let y:=Polynomial.eval z j
 let B:=aqI Q z
 let U:=P.comp (Polynomial.X+Polynomial.C ω)-Polynomial.C y
 have e: ∀ a b,a+b < m ->
   (((Polynomial.Bivariate.shift B ω y).coeff b).coeff a)=0:=by
  exact mGY Q ω z j m g
 have l:Polynomial.X∣U:=
  ia7 P ω y (by simpa [y] using d)
 have f:Polynomial.X^m ∣
   (triEval Q z P).comp (Polynomial.X+Polynomial.C ω):=by
  rw[show triEval Q z P=Polynomial.eval P B by rfl]
  rw[hHy B P ω y]
  exact iaQ l e
 rw[Polynomial.rootMultiplicity_eq_rootMultiplicity]
 have c:
   (triEval Q z P).comp (Polynomial.X+Polynomial.C ω)≠0:=by
  exact(Polynomial.comp_X_add_C_eq_zero_iff.not.mpr k)
 rw[Polynomial.le_rootMultiplicity_iff c]
 simpa using f
lemma fvU
  {F:Type*} [Field F]
  (Q:Polynomial (Polynomial (Polynomial F)))(z:F)(P:Polynomial F)
  (k h:Nat)(m:P.natDegree<=k)
  (g: ∀ j a,((Q.coeff j).coeff a)≠0->a+k*j<=h):
  (triEval Q z P).natDegree<=h:=by
 rw[triEval,Polynomial.eval_eq_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro j n
 let A:Polynomial F:=(aqI Q z).coeff j
 have f:A=Polynomial.map (Polynomial.evalRingHom z) (Q.coeff j):=by
  simp[A,aqI]
 have l:A≠0:=by
  exact Polynomial.mem_support_iff.mp n
 have c:A.natDegree+k*j<=h:=by
  have d:A.coeff A.natDegree≠0:=by
   rw[Polynomial.coeff_natDegree]
   exact Polynomial.leadingCoeff_ne_zero.mpr l
  have e:(Q.coeff j).coeff A.natDegree≠0:=by
   intro b
   apply d
   calc
    A.coeff A.natDegree=
      Polynomial.eval z ((Q.coeff j).coeff A.natDegree):=by
     rw[f,Polynomial.coeff_map]
     rfl
    _=0:=by rw[b];simp
  exact g j A.natDegree e
 calc
  (A*P^j).natDegree<=A.natDegree+(P^j).natDegree:=
   Polynomial.natDegree_mul_le
  _<=A.natDegree+j*k:=by
   exact Nat.add_le_add_left (Polynomial.natDegree_pow_le_of_le j m) A.natDegree
  _=A.natDegree+k*j:=by rw[Nat.mul_comm j k]
  _<=h:=c
end BCHKSSubstitutionVanish
namespace Fa
open Polynomial
section Homog
variable {K:Type*} [CommRing K]
noncomputable def eB3:K[X] →+* Polynomial (Polynomial (Polynomial K)):=
 Polynomial.eval₂RingHom (R:=K) (S:=Polynomial (Polynomial (Polynomial K)))
  ((Polynomial.C:Polynomial (Polynomial K) →+* Polynomial (Polynomial (Polynomial K))).comp
   ((Polynomial.C:Polynomial K →+* Polynomial (Polynomial K)).comp Polynomial.C))
  (Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X)
noncomputable def cY5:Polynomial (Polynomial K) →+* Polynomial (Polynomial (Polynomial K)):=
 Polynomial.eval₂RingHom (R:=Polynomial K) (S:=Polynomial (Polynomial (Polynomial K)))
  eB3 (Polynomial.C Polynomial.X*Polynomial.X)
lemma lWF(a:ℕ)(c:K):
  eB3 (monomial a c)=monomial a (Polynomial.C (monomial a c)):=by
 simp only[eB3,coe_eval₂RingHom,eval₂_monomial,RingHom.coe_comp,Function.comp_apply]
 rw[<- C_mul_X_pow_eq_monomial,<- C_mul_X_pow_eq_monomial]
 simp only[map_mul,map_pow]
 ring
lemma lWG(a b:ℕ)(c:K):
  cY5 (monomial b (monomial a c))=monomial (a+b) (monomial b (monomial a c)):=by
 simp only[cY5,coe_eval₂RingHom,eval₂_monomial,lWF]
 rw[<- C_mul_X_pow_eq_monomial,<- C_mul_X_pow_eq_monomial (n:=a+b),
  <- C_mul_X_pow_eq_monomial (n:=b)]
 simp only[map_mul,map_pow]
 ring
lemma fnT(S:Polynomial (Polynomial K))(k b a:ℕ):
  (((cY5 S).coeff k).coeff b).coeff a=if a+b=k then (S.coeff b).coeff a else 0:=by
 induction S using Polynomial.induction_on' with
 | add p q hp hq=>
   rw[map_add,coeff_add,coeff_add,coeff_add,hp,hq,coeff_add,coeff_add]
   split_ifs<;>simp
 | monomial b' f=>
   induction f using Polynomial.induction_on' with
   | add f g hf hg=>
     rw[map_add,map_add,coeff_add,coeff_add,coeff_add,hf,hg,coeff_add,coeff_add]
     split_ifs<;>simp
   | monomial a' c=>
     rw[lWG]
     simp only[coeff_monomial,Finsupp.single_apply]
     by_cases e:b'=b
     ·subst e
      by_cases d:a'=a
      ·subst d
       split_ifs<;>simp_all
      ·have:((monomial a') c).coeff a=0:=by simp[coeff_monomial,Finsupp.single_apply,d]
       split_ifs<;>simp[Finsupp.single_apply,d]
     ·split_ifs<;>simp[coeff_monomial,Finsupp.single_apply,e]
lemma ftc(S:Polynomial (Polynomial K)):cY5 S=0↔S=0:=by
 constructor
 ·intro h
  ext b a
  have:=fnT S (a+b) b a
  simp only[h,coeff_zero,ite_true] at this
  simpa using this.symm
 ·rintro rfl
  simp
noncomputable def api (S:Polynomial (Polynomial K)):ℕ:=(cY5 S).natTrailingDegree
lemma u7c{S:Polynomial (Polynomial K)}(e:S≠0){r:ℕ}:
  r<=api S↔∀ a b,a+b < r->(S.coeff b).coeff a=0:=by
 constructor
 ·intro h a b c
  have d:=coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le c h)
  have:=fnT S (a+b) b a
  rw[d] at this
  simpa using this.symm
 ·intro h
  apply le_natTrailingDegree ((ftc S).not.mpr e)
  intro k f
  ext b a
  rw[fnT]
  split_ifs with c
  ·simpa using h a b (by omega)
  ·simp
lemma fUr[IsDomain K]{S a:Polynomial (Polynomial K)}(c:S≠0)(b:a≠0):
  api (S*a)=api S+api a:=by
 unfold api
 rw[map_mul]
 exact natTrailingDegree_mul ((ftc S).not.mpr c)
  ((ftc a).not.mpr b)
end Homog
section Line
variable {F:Type*} [Field F]
noncomputable def ad8 (G:Polynomial (Polynomial (Polynomial F)))(x:F)(y:F[X]):
  Polynomial (Polynomial (Polynomial F)):=
 Polynomial.Bivariate.shift G (Polynomial.C x) y
lemma hzD(G H:Polynomial (Polynomial (Polynomial F)))(x:F)(y:F[X]):
  ad8 (G*H) x y=ad8 G x y*ad8 H x y:=by
 simp[ad8,Polynomial.Bivariate.shift,mul_comp,Polynomial.map_mul]
lemma u4k(G:Polynomial (Polynomial (Polynomial F)))(x:F)(y:F[X]):
  ad8 G x y=0↔G=0:=by
 unfold ad8 Polynomial.Bivariate.shift
 have a:Function.Injective
   (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C x)):
    Polynomial (Polynomial F) →+* Polynomial (Polynomial F)):=by
  rw[injective_iff_map_eq_zero]
  intro q b
  rw[Polynomial.coe_compRingHom_apply] at b
  exact comp_X_add_C_eq_zero_iff.mp b
 rw[Polynomial.map_eq_zero_iff a,comp_X_add_C_eq_zero_iff]
lemma l0u(G:Polynomial (Polynomial (Polynomial F)))(x:F)(y:F[X]):
  ad8 (derivative G) x y=derivative (ad8 G x y):=by
 simp[ad8,Polynomial.Bivariate.shift,derivative_map,derivative_comp]
def ahY(G:Polynomial (Polynomial (Polynomial F)))(x:F)(y:F[X])(r:ℕ):Prop:=
 ∀ a b,a+b < r->((ad8 G x y).coeff b).coeff a=0
noncomputable def Da (G:Polynomial (Polynomial (Polynomial F)))(x:F)(y:F[X]):ℕ:=
 api (ad8 G x y)
lemma aOZ{G:Polynomial (Polynomial (Polynomial F))}(a:G≠0)(x:F)(y:F[X])
  (r:ℕ):ahY G x y r↔r<=Da G x y:=
 (u7c ((u4k G x y).not.mpr a)).symm
lemma djl(G:Polynomial (Polynomial (Polynomial F)))(x:F)(y:F[X]):
  ahY G x y (Da G x y):=by
 by_cases c:G=0
 ·subst c
  intro a b _
  simp[ad8,Polynomial.Bivariate.shift]
 ·exact(aOZ c x y _).mpr le_rfl
lemma u7g{G H:Polynomial (Polynomial (Polynomial F))}(a:G≠0)(b:H≠0)
  (x:F)(y:F[X]):Da (G*H) x y=Da G x y+Da H x y:=by
 unfold Da
 rw[hzD]
 exact fUr ((u4k G x y).not.mpr a)
  ((u4k H x y).not.mpr b)
lemma dig{G:Polynomial (Polynomial (Polynomial F))}(b:G≠0)(x:F)
  (y:F[X])(a:ℕ):Da (G^a) x y=a*Da G x y:=by
 induction a with
 | zero=>
   have d:Da (1:Polynomial (Polynomial (Polynomial F))) x y=0:=by
    apply Nat.eq_zero_of_le_zero
    by_contra c
    have h:=(aOZ one_ne_zero x y 1).mpr (by omega) 0 0 (by omega)
    simp[ad8,Polynomial.Bivariate.shift] at h
   simpa using d
 | succ a ih=>
   rw[pow_succ,u7g (pow_ne_zero a b) b,ih]
   ring
lemma l7R{G H:Polynomial (Polynomial (Polynomial F))}(b:G≠0)(a:H≠0)
  (x:F)(y:F[X])(r:ℕ)(h:ahY (G*H) x y r):
  ahY H x y (r-Da G x y):=by
 rw[aOZ (mul_ne_zero b a),u7g b a] at h
 rw[aOZ a]
 omega
lemma dh9(G:Polynomial (Polynomial (Polynomial F)))(x z:F)
  (y P:F[X])(s:ℕ)(d:ahY G x y s)(c:P.eval x=y.eval z)
  (f:BCHKSSubstitutionVanish.triEval G z P≠0):
  s<=(BCHKSSubstitutionVanish.triEval G z P).rootMultiplicity x:=by
 apply BCHKSSubstitutionVanish.mk3 G x z y P s
  _ c f
 intro a b k e
 have:=d a b e
 simp only[ad8] at this
 rw[this,coeff_zero]
lemma l7S(G:Polynomial (Polynomial (Polynomial F)))(x:F)(y:F[X])
  (r:ℕ)(h:ahY G x y r):ahY (derivative G) x y (r-1):=by
 intro a b c
 rw[l0u,coeff_derivative]
 have d:((b:Polynomial (Polynomial F))+1)=Polynomial.C ((b:Polynomial F)+1):=by
  simp
 rw[d,coeff_mul_C,h a (b+1) (by omega),zero_mul]
noncomputable def GU (G:Polynomial (Polynomial (Polynomial F)))(x:F):
  Polynomial (Polynomial F):=
 G.map (Polynomial.evalRingHom (Polynomial.C x))
lemma dii(G:Polynomial (Polynomial (Polynomial F)))(x:F)(y:F[X])
  (b:ℕ):((ad8 G x y).coeff b).coeff 0=((GU G x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)).coeff b:=by
 have a:(GU G x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)=
   (G.comp ((Polynomial.X:Polynomial (Polynomial (Polynomial F)))+C (C y))).map
    (Polynomial.evalRingHom (Polynomial.C x)):=by
  rw[Polynomial.map_comp]
  simp[GU]
 rw[a,coeff_map]
 simp[ad8,Polynomial.Bivariate.shift,coeff_map,Polynomial.coe_compRingHom_apply,
  coeff_zero_eq_eval_zero,eval_comp]
lemma fs1{G:Polynomial (Polynomial (Polynomial F))}(x:F)(y:F[X])
  (c:GU G x≠0):Da G x y<=G.natDegree:=by
 have e:G≠0:=by
  rintro rfl
  simp[GU] at c
 have h:(GU G x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)≠0:=comp_X_add_C_ne_zero_iff.mpr c
 obtain⟨b,hbdef⟩: ∃ b,b=((GU G x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)).natDegree:=⟨_,rfl⟩
 have f:((GU G x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)).coeff b≠0:=by
  rw[hbdef,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr h
 have g:b<=G.natDegree:=by
  have d:b=(GU G x).natDegree:=by
   rw[hbdef,natDegree_comp,natDegree_X_add_C,mul_one]
  rw[d]
  exact natDegree_map_le
 by_contra a
 push Not at a
 have:=(aOZ e x y (b+1)).mpr (by omega) 0 b (by omega)
 rw[dii] at this
 exact f this
lemma fpU{G:Polynomial (Polynomial (Polynomial F))}
  (d:Irreducible G)(g:1<=G.natDegree)(x:F):GU G x≠0:=by
 intro h
 have b:Polynomial.C (Polynomial.X-Polynomial.C (Polynomial.C x))∣G:=by
  rw[Polynomial.C_dvd_iff_dvd_coeff]
  intro j
  rw[Polynomial.dvd_iff_isRoot]
  have:=congrArg (fun p=>p.coeff j) h
  simpa [GU,coeff_map] using this
 rcases b with ⟨c,f⟩
 have a:=d.isUnit_or_isUnit f
 rcases a with e | e
 ·have:IsUnit (Polynomial.X-Polynomial.C (Polynomial.C x):Polynomial (Polynomial F)):=
   Polynomial.isUnit_C.mp e
  exact(Polynomial.not_isUnit_X_sub_C _) this
 ·have k:G.natDegree=0:=by
   rw[f,natDegree_mul (by
     rw[Ne,Polynomial.C_eq_zero];exact Polynomial.X_sub_C_ne_zero _)
    (by rintro rfl;simp at e),natDegree_C,natDegree_eq_zero_of_isUnit e]
  omega
lemma uy0{G:Polynomial (Polynomial (Polynomial F))}
  (b:Irreducible G)(a:1<=G.natDegree)(x:F)(y:F[X]):
  Da G x y<=G.natDegree:=
 fs1 x y (fpU b a x)
end Line
end Fa
namespace Fe
open Polynomial
namespace Gl
variable {A:Type*} [CommSemiring A]
noncomputable def tG (p:Polynomial (Polynomial A))(k:Nat):Nat:=
 p.support.sup fun j=>(p.coeff j).natDegree+k*j
lemma ukg(p:Polynomial (Polynomial A))(k j:Nat)
  (a:p.coeff j≠0):
  (p.coeff j).natDegree+k*j<=tG p k:=by
 classical
 unfold tG
 exact Finset.le_sup (f:=fun i=>(p.coeff i).natDegree+k*i)
  (Polynomial.mem_support_iff.mpr a)
lemma fwR[IsDomain A]
  (p q:Polynomial (Polynomial A))(k:Nat)(u:p≠0)(v:q≠0):
  tG (p*q) k <=
   tG p k+tG q k:=by
 classical
 change (p*q).support.sup
  (fun n=>((p*q).coeff n).natDegree+k*n)<=_
 apply Finset.sup_le
 intro n x
 have l:n<=p.natDegree+q.natDegree:=by
  have h:=Polynomial.le_natDegree_of_mem_supp (p:=p*q) n x
  rw[Polynomial.natDegree_mul u v] at h
  exact h
 have e:(p.coeff p.natDegree).natDegree+k*p.natDegree <=
   tG p k:=
  ukg p k p.natDegree (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr u)
 have g:(q.coeff q.natDegree).natDegree+k*q.natDegree <=
   tG q k:=
  ukg q k q.natDegree (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr v)
 have w:k*n<=tG p k+tG q k:=by
  calc
   k*n<=k*(p.natDegree+q.natDegree):=Nat.mul_le_mul_left k l
   _=k*p.natDegree+k*q.natDegree:=Nat.mul_add _ _ _
   _<=tG p k+tG q k:=by
    apply Nat.add_le_add
    ·exact(Nat.le_add_left _ _).trans e
    ·exact(Nat.le_add_left _ _).trans g
 rw[Polynomial.coeff_mul]
 have m:=Polynomial.natDegree_sum_le_of_forall_le
  (s:=Finset.antidiagonal n)
  (f:=fun a:Nat×Nat=>p.coeff a.1*q.coeff a.2)
  (n:=tG p k+tG q k-k*n)
 have j: ∀ a∈Finset.antidiagonal n,
   (p.coeff a.1*q.coeff a.2).natDegree <=
    tG p k+tG q k-k*n:=by
  intro a o
  by_cases c:p.coeff a.1=0
  ·simp[c]
  by_cases d:q.coeff a.2=0
  ·simp[d]
  have b:a.1+a.2=n:=by simpa [Finset.mem_antidiagonal] using o
  have y:=ukg p k a.1 c
  have z:=ukg q k a.2 d
  have B:=Polynomial.natDegree_mul_le (p:=p.coeff a.1) (q:=q.coeff a.2)
  have r:k*a.1+k*a.2=k*n:=by
   rw[<- Nat.mul_add,b]
  omega
 have t:=m j
 omega
lemma hJL(p:Polynomial (Polynomial A))(k:Nat)
  (q:p≠0):
  ∃ m∈p.support,
   (p.coeff m).natDegree+k*m=tG p k /\
   ∀ n,m<n ->
    (p.coeff n).natDegree+k*n<tG p k\/p.coeff n=0:=by
 classical
 let s:Finset Nat:=p.support.filter fun n=>
  (p.coeff n).natDegree+k*n=tG p k
 have o:s.Nonempty:=by
  have d:p.support.Nonempty:=(Polynomial.support_nonempty).2 q
  obtain⟨m,hm,hsup⟩:=Finset.exists_mem_eq_sup (s:=p.support) d
   (fun n=>(p.coeff n).natDegree+k*n)
  refine⟨m,Finset.mem_filter.mpr ⟨hm, ?_⟩⟩
  unfold tG
  exact hsup.symm
 let l:=s.max' o
 have e:l∈s:=Finset.max'_mem s o
 refine⟨l,(Finset.mem_filter.mp e).1,(Finset.mem_filter.mp e).2, ?_⟩
 intro n h
 by_cases b:p.coeff n=0
 ·exact Or.inr b
 left
 have c:n∈p.support:=Polynomial.mem_support_iff.mpr b
 have f:=ukg p k n b
 apply lt_of_le_of_ne f
 intro g
 have j:n∈s:=by simp[s,c,g]
 have a:n<=l:=Finset.le_max' s n j
 exact(Nat.not_le_of_lt h) a
lemma mfB[IsDomain A]
  (p q:Polynomial (Polynomial A))(k:Nat)(hp:p≠0)(hq:q≠0):
  tG p k+tG q k <=
   tG (p*q) k:=by
 classical
 rcases hJL p k hp with ⟨mp,K,D,o⟩
 rcases hJL q k hq with ⟨g,L,E,r⟩
 let N:=mp+g
 let c:=(p.coeff mp).natDegree+(q.coeff g).natDegree
 let a:Nat×Nat->Polynomial A:=fun U=>p.coeff U.1*q.coeff U.2
 have w:(mp,g)∈Finset.antidiagonal N:=by simp[N,Finset.mem_antidiagonal]
 have x:p.coeff mp≠0:=Polynomial.mem_support_iff.mp K
 have z:q.coeff g≠0:=Polynomial.mem_support_iff.mp L
 have f:(a (mp,g)).natDegree=c:=by
  simpa [a,c] using Polynomial.natDegree_mul x z
 have h:c+k*N=
   tG p k+tG q k:=by
  dsimp[c,N]
  rw[Nat.mul_add]
  omega
 have b: ∀ y∈Finset.antidiagonal N,y≠(mp,g) ->
   (a y).natDegree<c\/a y=0:=by
  intro y O m
  rcases y with ⟨i,j⟩
  have u:i+j=mp+g:=by
   simpa [N,Finset.mem_antidiagonal] using O
  have v:mp < i\/g<j:=by
   by_contra M
   push Not at M
   have Q:i<=mp:=M.1
   have R:j<=g:=M.2
   have:i=mp/\j=g:=by omega
   exact m (Prod.ext this.1 this.2)
  rcases v with Q | R
  ·rcases o i Q with W | H
   ·by_cases C:q.coeff j=0
    ·right;simp[a,C]
    ·left
     have l:=Polynomial.natDegree_mul_le (p:=p.coeff i) (q:=q.coeff j)
     have T:=ukg q k j C
     have s:k*i+k*j=k*N:=by
      rw[<- Nat.mul_add,u]
     dsimp[a] at l ⊢
     omega
   ·right;simp[a,H]
  ·rcases r j R with F | I
   ·by_cases B:p.coeff i=0
    ·right;simp[a,B]
    ·left
     have l:=Polynomial.natDegree_mul_le (p:=p.coeff i) (q:=q.coeff j)
     have S:=ukg p k i B
     have s:k*i+k*j=k*N:=by
      rw[<- Nat.mul_add,u]
     dsimp[a] at l ⊢
     omega
   ·right;simp[a,I]
 have e:(∑ y∈Finset.antidiagonal N,a y).natDegree=c:=
  Polynomial.Bivariate.natDegree_sum_eq_of_unique
   (mx:=(mp,g)) w f b
 have n:((p*q).coeff N).natDegree=c:=by
  rw[Polynomial.coeff_mul]
  exact e
 have t:(∑ y∈Finset.antidiagonal N,a y)≠0:=by
  by_cases V:c=0
  ·have G:(∑ y∈Finset.antidiagonal N,a y)=a (mp,g):=by
    apply Finset.sum_eq_single_of_mem (mp,g) w
    intro y O m
    rcases b y O m with v | P
    ·omega
    ·exact P
   rw[G]
   exact mul_ne_zero x z
  ·intro P
   rw[P] at e
   simp at e
   exact V e.symm
 have d:(p*q).coeff N≠0:=by
  rw[Polynomial.coeff_mul]
  exact t
 have J:=ukg (p*q) k N d
 rw[n] at J
 omega
lemma uwM[IsDomain A]
  (p q:Polynomial (Polynomial A))(k:Nat)(a:p≠0)(b:q≠0):
  tG (p*q) k=
   tG p k+tG q k:=
 le_antisymm (fwR p q k a b)
  (mfB p q k a b)
end Gl
namespace Gl
variable {A:Type*} [CommSemiring A]
lemma mfA
  (p:Polynomial (Polynomial A))(k B:Nat)(g:p≠0)
  (b: ∀ j a,(p.coeff j).coeff a≠0->a+k*j<B):
  tG p k<B:=by
 classical
 have f:0<B:=by
  obtain⟨j,e⟩:=(Polynomial.support_nonempty.mpr g)
  have d:p.coeff j≠0:=Polynomial.mem_support_iff.mp e
  have c:(p.coeff j).coeff (p.coeff j).natDegree≠0:=by
   rw[Polynomial.coeff_natDegree]
   exact Polynomial.leadingCoeff_ne_zero.mpr d
  exact lt_of_le_of_lt (Nat.zero_le _) (b j _ c)
 rw[tG,Finset.sup_lt_iff f]
 intro j e
 have d:p.coeff j≠0:=Polynomial.mem_support_iff.mp e
 have c:(p.coeff j).coeff (p.coeff j).natDegree≠0:=by
  rw[Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr d
 exact b j _ c
end Gl
namespace Gl
variable {F:Type*} [Field F]
end Gl
namespace YZ
variable {F:Type*} [CommSemiring F]
lemma l4T{α:Type*}(s:Finset α)
  (f:α->Polynomial F)(n:ℕ)(h: ∀ a∈s,(f a).natDegree<=n):
  (∑ a∈s,f a).natDegree<=n:=by
 letI:=Classical.decEq α
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih=>
   rw[Finset.sum_insert ha]
   exact(Polynomial.natDegree_add_le _ _).trans
    (max_le (h a (by simp)) (ih (fun b c=>h b (by simp[c]))))
lemma hHo{α:Type*}(s:Finset α)
  (f:α->Polynomial (Polynomial F))(n:ℕ)(h: ∀ a∈s,Polynomial.Bivariate.degreeX (f a)<=n):
  Polynomial.Bivariate.degreeX (∑ a∈s,f a)<=n:=by
 classical
 unfold Polynomial.Bivariate.degreeX
 apply Finset.sup_le
 intro i d
 have b:(∑ a∈s,f a).coeff i= ∑ a∈s,(f a).coeff i:=by simp
 rw[b]
 exact l4T _ _ _ (fun a c=>
  (Polynomial.Bivariate.coeff_natDegree_le_degreeX (f a) i).trans (h a c))
lemma luW{α:Type*} [DecidableEq α]{s:Finset α}
  {f:α->Polynomial (Polynomial F)}{deg:ℕ}(mx:α)(k:mx∈s)
  (e:f mx≠0)(c:Polynomial.Bivariate.degreeX (f mx)=deg)
  (a: ∀ y∈s,y≠mx ->
   Polynomial.Bivariate.degreeX (f y)<deg\/f y=0):
  Polynomial.Bivariate.degreeX (∑ y∈s,f y)=deg:=by
 have j:=hHo s f deg (by
  intro y m
  by_cases h:y=mx
  ·subst y;exact c.le
  ·rcases a y m h with d | n
   ·exact d.le
   ·rw[n]
    exact Nat.zero_le _)
 obtain⟨r,hr,hrdeg,-⟩:=Polynomial.Bivariate.exists_max_index_degreeX (f mx) e
 have b:((∑ y∈s,f y).coeff r).natDegree=deg:=by
  have g:(∑ y∈s,f y).coeff r= ∑ y∈s,(f y).coeff r:=by simp
  rw[g]
  apply Polynomial.Bivariate.natDegree_sum_eq_of_unique mx k
  ·exact hrdeg.trans c
  ·intro y m l
   rcases a y m l with d | n
   ·left
    exact(Polynomial.Bivariate.coeff_natDegree_le_degreeX (f y) r).trans_lt d
   ·right;simp[n]
 apply le_antisymm j
  ((by rw[<- b];exact Polynomial.Bivariate.coeff_natDegree_le_degreeX _ r))
noncomputable def uiM (p:Polynomial (Polynomial (Polynomial F)))(k:Nat):Nat:=
 p.support.sup fun j=>Polynomial.Bivariate.degreeX (p.coeff j)+k*j
lemma ukg(p:Polynomial (Polynomial (Polynomial F)))(k j:Nat)
  (a:p.coeff j≠0):
  Polynomial.Bivariate.degreeX (p.coeff j)+k*j<=uiM p k:=by
 classical
 unfold uiM
 exact Finset.le_sup (f:=fun i=>Polynomial.Bivariate.degreeX (p.coeff i)+k*i)
  (Polynomial.mem_support_iff.mpr a)
lemma mfg[IsDomain F]
  (p q:Polynomial (Polynomial (Polynomial F)))(k:Nat)(u:p≠0)(v:q≠0):
  uiM (p*q) k <=
   uiM p k+uiM q k:=by
 classical
 change (p*q).support.sup
  (fun n=>Polynomial.Bivariate.degreeX ((p*q).coeff n)+k*n)<=_
 apply Finset.sup_le
 intro n x
 have l:n<=p.natDegree+q.natDegree:=by
  have h:=Polynomial.le_natDegree_of_mem_supp (p:=p*q) n x
  rw[Polynomial.natDegree_mul u v] at h
  exact h
 have e:Polynomial.Bivariate.degreeX (p.coeff p.natDegree)+k*p.natDegree <=
   uiM p k:=
  ukg p k p.natDegree (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr u)
 have g:Polynomial.Bivariate.degreeX (q.coeff q.natDegree)+k*q.natDegree <=
   uiM q k:=
  ukg q k q.natDegree (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr v)
 have w:k*n<=uiM p k+uiM q k:=by
  calc
   k*n<=k*(p.natDegree+q.natDegree):=Nat.mul_le_mul_left k l
   _=k*p.natDegree+k*q.natDegree:=Nat.mul_add _ _ _
   _<=uiM p k+uiM q k:=by
    apply Nat.add_le_add
    ·exact(Nat.le_add_left _ _).trans e
    ·exact(Nat.le_add_left _ _).trans g
 rw[Polynomial.coeff_mul]
 have m:=hHo
  (s:=Finset.antidiagonal n)
  (f:=fun a:Nat×Nat=>p.coeff a.1*q.coeff a.2)
  (n:=uiM p k+uiM q k-k*n)
 have j: ∀ a∈Finset.antidiagonal n,
   Polynomial.Bivariate.degreeX (p.coeff a.1*q.coeff a.2) <=
    uiM p k+uiM q k-k*n:=by
  intro a o
  by_cases c:p.coeff a.1=0
  ·rw[c,zero_mul]
   change 0<=_
   omega
  by_cases d:q.coeff a.2=0
  ·rw[d,mul_zero]
   change 0<=_
   omega
  have b:a.1+a.2=n:=by simpa [Finset.mem_antidiagonal] using o
  have y:=ukg p k a.1 c
  have z:=ukg q k a.2 d
  have A:=Polynomial.Bivariate.degreeX_mul_le (p.coeff a.1) (q.coeff a.2)
  have r:k*a.1+k*a.2=k*n:=by
   rw[<- Nat.mul_add,b]
  omega
 have t:=m j
 omega
lemma hJM(p:Polynomial (Polynomial (Polynomial F)))(k:Nat)
  (q:p≠0):
  ∃ m∈p.support,
   Polynomial.Bivariate.degreeX (p.coeff m)+k*m=uiM p k /\
   ∀ n,m<n ->
    Polynomial.Bivariate.degreeX (p.coeff n)+k*n<uiM p k\/p.coeff n=0:=by
 classical
 let s:Finset Nat:=p.support.filter fun n=>
  Polynomial.Bivariate.degreeX (p.coeff n)+k*n=uiM p k
 have o:s.Nonempty:=by
  have d:p.support.Nonempty:=(Polynomial.support_nonempty).2 q
  obtain⟨m,hm,hsup⟩:=Finset.exists_mem_eq_sup (s:=p.support) d
   (fun n=>Polynomial.Bivariate.degreeX (p.coeff n)+k*n)
  refine⟨m,Finset.mem_filter.mpr ⟨hm, ?_⟩⟩
  unfold uiM
  exact hsup.symm
 let l:=s.max' o
 have e:l∈s:=Finset.max'_mem s o
 refine⟨l,(Finset.mem_filter.mp e).1,(Finset.mem_filter.mp e).2, ?_⟩
 intro n h
 by_cases b:p.coeff n=0
 ·exact Or.inr b
 left
 have c:n∈p.support:=Polynomial.mem_support_iff.mpr b
 have f:=ukg p k n b
 apply lt_of_le_of_ne f
 intro g
 have j:n∈s:=by simp[s,c,g]
 have a:n<=l:=Finset.le_max' s n j
 exact(Nat.not_le_of_lt h) a
lemma mff[IsDomain F]
  (p q:Polynomial (Polynomial (Polynomial F)))(k:Nat)(hp:p≠0)(hq:q≠0):
  uiM p k+uiM q k <=
   uiM (p*q) k:=by
 classical
 rcases hJM p k hp with ⟨mp,J,C,o⟩
 rcases hJM q k hq with ⟨g,K,D,r⟩
 let N:=mp+g
 let c:=Polynomial.Bivariate.degreeX (p.coeff mp)+Polynomial.Bivariate.degreeX (q.coeff g)
 let a:Nat×Nat->Polynomial (Polynomial F):=fun T=>p.coeff T.1*q.coeff T.2
 have z:(mp,g)∈Finset.antidiagonal N:=by simp[N,Finset.mem_antidiagonal]
 have t:p.coeff mp≠0:=Polynomial.mem_support_iff.mp J
 have u:q.coeff g≠0:=Polynomial.mem_support_iff.mp K
 have f:Polynomial.Bivariate.degreeX (a (mp,g))=c:=by
  simpa [a,c] using Polynomial.Bivariate.degreeX_mul _ _ t u
 have h:c+k*N=
   uiM p k+uiM q k:=by
  dsimp[c,N]
  rw[Nat.mul_add]
  omega
 have b: ∀ y∈Finset.antidiagonal N,y≠(mp,g) ->
   Polynomial.Bivariate.degreeX (a y)<c\/a y=0:=by
  intro y M m
  rcases y with ⟨i,j⟩
  have w:i+j=mp+g:=by
   simpa [N,Finset.mem_antidiagonal] using M
  have x:mp < i\/g<j:=by
   by_contra L
   push Not at L
   have P:i<=mp:=L.1
   have Q:j<=g:=L.2
   have:i=mp/\j=g:=by omega
   exact m (Prod.ext this.1 this.2)
  rcases x with P | Q
  ·rcases o i P with V | G
   ·by_cases B:q.coeff j=0
    ·right;simp[a,B]
    ·left
     have l:=Polynomial.Bivariate.degreeX_mul_le (p.coeff i) (q.coeff j)
     have S:=ukg q k j B
     have s:k*i+k*j=k*N:=by
      rw[<- Nat.mul_add,w]
     dsimp[a] at l ⊢
     omega
   ·right;simp[a,G]
  ·rcases r j Q with W | H
   ·by_cases A:p.coeff i=0
    ·right;simp[a,A]
    ·left
     have l:=Polynomial.Bivariate.degreeX_mul_le (p.coeff i) (q.coeff j)
     have R:=ukg p k i A
     have s:k*i+k*j=k*N:=by
      rw[<- Nat.mul_add,w]
     dsimp[a] at l ⊢
     omega
   ·right;simp[a,H]
 have e:Polynomial.Bivariate.degreeX (∑ y∈Finset.antidiagonal N,a y)=c:=
  luW
   (mx:=(mp,g)) z (mul_ne_zero t u) f b
 have n:Polynomial.Bivariate.degreeX ((p*q).coeff N)=c:=by
  rw[Polynomial.coeff_mul]
  exact e
 have v:(∑ y∈Finset.antidiagonal N,a y)≠0:=by
  by_cases U:c=0
  ·have E:(∑ y∈Finset.antidiagonal N,a y)=a (mp,g):=by
    apply Finset.sum_eq_single_of_mem (mp,g) z
    intro y M m
    rcases b y M m with x | O
    ·omega
    ·exact O
   rw[E]
   exact mul_ne_zero t u
  ·intro O
   rw[O] at e
   have:Polynomial.Bivariate.degreeX (0:Polynomial (Polynomial F))=0:=rfl
   rw[this] at e
   exact U e.symm
 have d:(p*q).coeff N≠0:=by
  rw[Polynomial.coeff_mul]
  exact v
 have I:=ukg (p*q) k N d
 rw[n] at I
 omega
lemma hUD[IsDomain F]
  (p q:Polynomial (Polynomial (Polynomial F)))(k:Nat)(a:p≠0)(b:q≠0):
  uiM (p*q) k=
   uiM p k+uiM q k:=
 le_antisymm (mfg p q k a b)
  (mff p q k a b)
end YZ
namespace YZ
variable {F:Type*} [CommSemiring F]
end YZ
end Fe
namespace uiw
open Polynomial Fa BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F]
noncomputable def bOt (z:F)(P:F[X]):
  Polynomial (Polynomial (Polynomial F)) →+* F[X]:=
 (Polynomial.evalRingHom P).comp
  (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.evalRingHom z)))
lemma dqN(z:F)(P:F[X])(G:Polynomial (Polynomial (Polynomial F))):
 bOt z P G=triEval G z P:=rfl
lemma u89(z:F)(P:F[X])(G H:Polynomial (Polynomial (Polynomial F))):
  triEval (G*H) z P=triEval G z P*triEval H z P:=by
 simp only[<- dqN,map_mul]
lemma uzU[DecidableEq F](f:F[X])(ω:ι ↪ F)
  (A:Finset ι): ∑ i∈A,f.rootMultiplicity (ω i)<=f.natDegree:=by
 classical
 let b:Finset F:=A.map ω
 have a: ∑ x∈b,Multiset.count x f.roots<=f.roots.card:=by
  calc
   ∑ x∈b,Multiset.count x f.roots <=
     ∑ x∈b∪f.roots.toFinset,Multiset.count x f.roots:=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by simp)
   _= ∑ x∈f.roots.toFinset,Multiset.count x f.roots:=by
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro x _ c
    exact Multiset.count_eq_zero.mpr (by simpa using c)
   _=f.roots.card:=Multiset.toFinset_sum_count_eq f.roots
 calc
  ∑ i∈A,f.rootMultiplicity (ω i)= ∑ x∈b,f.rootMultiplicity x:=
   (Finset.sum_map A ω (fun x=>f.rootMultiplicity x)).symm
  _= ∑ x∈b,Multiset.count x f.roots:=
   Finset.sum_congr rfl fun x _=>(count_roots f).symm
  _<=f.roots.card:=a
  _<=f.natDegree:=card_roots' f
section Gl
open Fe.Gl
lemma fwS(R:Polynomial (Polynomial (Polynomial F)))(b:R≠0)
  (k a:ℕ):tG (R^a) k=a*tG R k:=by
 induction a with
 | zero=>
   rw[pow_zero,zero_mul,<- C_1]
   unfold tG
   rw[support_C one_ne_zero]
   simp
 | succ a ih=>
   rw[pow_succ,uwM _ _ _ (pow_ne_zero a b) b,ih]
   ring
lemma hBM(R:Polynomial (Polynomial (Polynomial F)))
  (a:R≠0)(k:ℕ):k*R.natDegree<=tG R k:=by
 have h:=ukg R k R.natDegree (by
  rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr a)
 omega
lemma hBN(G:Polynomial (Polynomial (Polynomial F)))(z:F)(P:F[X])
  (k:ℕ)(c:P.natDegree<=k):
  (triEval G z P).natDegree<=tG G k:=by
 apply fvU G z P k _ c
 intro j a b
 have d:G.coeff j≠0:=fun h=>b (by simp[h])
 have e:=ukg G k j d
 have f:a<=(G.coeff j).natDegree:=le_natDegree_of_ne_zero b
 omega
end Gl
open Fe.Gl
lemma hJO[DecidableEq F] [NormalizationMonoid F]
  (G:Polynomial (Polynomial (Polynomial F)))(c:G≠0)(z:F)(P:F[X])
  (h0:triEval G z P=0):
  ∃ p∈UniqueFactorizationMonoid.normalizedFactors G,triEval p z P=0:=by
 classical
 have b:=UniqueFactorizationMonoid.prod_normalizedFactors (α:=Polynomial (Polynomial (Polynomial F))) c
 obtain⟨u,hu⟩:=b
 have a:bOt z P (UniqueFactorizationMonoid.normalizedFactors G).prod=0:=by
  have:bOt z P G=0:=h0
  rw[<- hu,map_mul] at this
  rcases mul_eq_zero.mp this with h | h
  ·exact h
  ·exact absurd h ((u.isUnit.map (bOt z P)).ne_zero)
 rw[map_multiset_prod,Multiset.prod_eq_zero_iff] at a
 obtain⟨q,hq,hq0⟩:=Multiset.mem_map.mp a
 exact⟨q,hq,hq0⟩
end uiw
namespace usk
open Polynomial Fa BCHKSSubstitutionVanish uiw
variable {F:Type*} [Field F] [DecidableEq F] [NormalizationMonoid F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable abbrev factors (Q:Tri):Finset Tri:=
 (UniqueFactorizationMonoid.normalizedFactors (α:=Tri) Q).toFinset
noncomputable def bty (Q:Tri)(S:Finset F):Finset F:=
 S.filter fun z=>aqI Q z=0
noncomputable def a5y (Q:Tri)(S:Finset F)(P:F->F[X]):Finset F:=
 S.filter fun z=>aqI Q z≠0 /\
  ∃ R∈factors Q,∃ R'∈factors Q,R≠R'/\triEval R z (P z)=0/\triEval R' z (P z)=0
noncomputable def bhH (Q:Tri)(S:Finset F)(P:F->F[X])(R:Tri):Finset F:=
 S.filter fun z=>aqI Q z≠0/\triEval R z (P z)=0 /\
  ∀ R'∈factors Q,triEval R' z (P z)=0->R'=R
lemma mKi(Q:Tri)(j:Q≠0)(S:Finset F)(P:F->F[X])
  (f: ∀ z∈S,triEval Q z (P z)=0):
  S⊆bty Q S∪a5y Q S P∪(factors Q).biUnion (bhH Q S P):=by
 classical
 intro z g
 by_cases c:aqI Q z=0
 ·simp[bty,g,c]
 obtain⟨R,hR,hR0⟩:=hJO Q j z (P z) (f z g)
 by_cases a: ∃ e∈factors Q,e≠R/\triEval e z (P z)=0
 ·obtain⟨e,b,d,hR'0⟩:=a
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  simp only[a5y,Finset.mem_filter]
  exact⟨g,c,R,Multiset.mem_toFinset.mpr hR,e,b,d.symm,hR0,hR'0⟩
 ·push Not at a
  apply Finset.mem_union_right
  rw[Finset.mem_biUnion]
  refine⟨R,Multiset.mem_toFinset.mpr hR, ?_⟩
  simp only[bhH,Finset.mem_filter]
  refine⟨g,c,hR0,fun e b h=> ?_⟩
  by_contra d
  exact a e b d h
lemma lkD(Q:Tri)(b:Q≠0)(S:Finset F)(P:F->F[X])
  (a: ∀ z∈S,triEval Q z (P z)=0):
  S.card<=(bty Q S).card+(a5y Q S P).card +
   ∑ R∈factors Q,(bhH Q S P R).card:=by
 classical
 calc
  S.card<=(bty Q S∪a5y Q S P∪(factors Q).biUnion (bhH Q S P)).card:=
    Finset.card_le_card (mKi Q b S P a)
  _<=(bty Q S∪a5y Q S P).card+((factors Q).biUnion (bhH Q S P)).card:=
    Finset.card_union_le _ _
  _<=(bty Q S).card+(a5y Q S P).card +
     ∑ R∈factors Q,(bhH Q S P R).card:=by
    gcongr
    ·exact Finset.card_union_le _ _
    ·exact Finset.card_biUnion_le
noncomputable def mGW (z:F):Tri →+* Polynomial (Polynomial F):=
 Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.evalRingHom z))
omit [DecidableEq F] [NormalizationMonoid F] in
lemma eh5(z:F)(G:Tri):mGW z G=aqI G z:=rfl
lemma lkL(Q:Tri)(S:Finset F)(P:F->F[X])
  (R:Tri)(f:R∈factors Q)(h0:R.natDegree=0):bhH Q S P R= ∅ :=by
 classical
 apply Finset.eq_empty_of_forall_notMem
 intro z e
 simp only[bhH,Finset.mem_filter] at e
 obtain⟨_,hY0,hRz,_⟩:=e
 apply hY0
 have b:R=C (R.coeff 0):=eq_C_of_natDegree_eq_zero h0
 have a:aqI R z=0:=by
  have:triEval R z (P z)=Polynomial.map (Polynomial.evalRingHom z) (R.coeff 0):=by
   rw[b]
   simp[triEval,aqI]
  rw[this] at hRz
  rw[b]
  simp[aqI,hRz]
 have d:R∣Q:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (α:=Tri)
  (Multiset.mem_toFinset.mp f)
 obtain⟨c,hc⟩:=d
 rw[hc,<- eh5,map_mul,eh5,a,zero_mul]
lemma fwf(φ:Tri->ℕ)(h: ∀ G H:Tri,G≠0->H≠0→φ (G*H)=φ G+φ H)
  (Q:Tri)(m:Q≠0): ∑ R∈factors Q,φ R<=φ Q:=by
 classical
 have l: ∀ R∈factors Q,R≠0:=fun R j=>
  (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R
   (Multiset.mem_toFinset.mp j)).ne_zero
 have b: ∀ s:Finset Tri,(∀ R∈s,R≠0) ->
   s.prod id≠0/\φ (s.prod id)= ∑ R∈s,φ R+φ 1:=by
  intro s o
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert a s ha ih=>
    have d:=ih (fun R j=>o R (Finset.mem_insert_of_mem j))
    have e:=o a (Finset.mem_insert_self a s)
    rw[Finset.prod_insert ha,Finset.sum_insert ha,id,h _ _ e d.1,d.2]
    exact⟨mul_ne_zero e d.1,by ring⟩
 have f:(factors Q).prod id∣Q:=by
  have g:=Multiset.toFinset_prod_dvd_prod
   (UniqueFactorizationMonoid.normalizedFactors (α:=Tri) Q)
  exact g.trans (UniqueFactorizationMonoid.prod_normalizedFactors (α:=Tri) m).dvd
 obtain⟨c,hc⟩:=f
 have k:c≠0:=by
  rintro rfl
  exact m (by simpa using hc)
 obtain⟨hp0,hpφ⟩:=b (factors Q) l
 have n:φ Q= ∑ R∈factors Q,φ R+φ 1+φ c:=by
  conv_lhs=>rw[hc]
  rw[h _ _ hp0 k,hpφ]
 omega
lemma fwh(Q:Tri)(c:Q≠0):
  ∑ R∈factors Q,R.natDegree<=Q.natDegree:=
 fwf _ (fun _ _ a b=>natDegree_mul a b) Q c
lemma mKr(Q:Tri)(c:Q≠0)(k:ℕ):
  ∑ R∈factors Q,Fe.Gl.tG R k <=
   Fe.Gl.tG Q k:=
 fwf _ (fun G H a b=>Fe.Gl.uwM G H k a b) Q c
lemma fRl(Q:Tri)(c:Q≠0)(k:ℕ):
  ∑ R∈factors Q,Fe.YZ.uiM R k<=Fe.YZ.uiM Q k:=
 fwf _ (fun G H a b=>Fe.YZ.hUD G H k a b) Q c
