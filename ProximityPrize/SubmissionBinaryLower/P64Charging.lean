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
noncomputable def YQA {F:Type*} [Field F]
  (Q:Polynomial (Polynomial (Polynomial F))) (z:F):
  Polynomial (Polynomial F):=
 Polynomial.map (Polynomial.mapRingHom (Polynomial.evalRingHom z)) Q
noncomputable def triEval {F:Type*} [Field F]
 (Q:Polynomial (Polynomial (Polynomial F))) (z:F) (P:Polynomial F):
 Polynomial F:=Polynomial.eval P (YQA Q z)
lemma qNS {F:Type*} [Field F]
  (A:Polynomial (Polynomial F)) (x:Polynomial F) (z:F):
  Polynomial.map (Polynomial.evalRingHom z)
    (A.comp (Polynomial.X+Polynomial.C x)) =
   (Polynomial.map (Polynomial.evalRingHom z) A).comp
    (Polynomial.X+Polynomial.C (Polynomial.eval z x)):=by
 rw[Polynomial.map_comp]
 simp
lemma YQR {F:Type*} [Field F]
  (Q:Polynomial (Polynomial (Polynomial F))) (x y:Polynomial F) (z:F):
  YQA (Polynomial.Bivariate.shift Q x y) z =
   Polynomial.Bivariate.shift (YQA Q z)
    (Polynomial.eval z x) (Polynomial.eval z y):=by
 induction Q using Polynomial.induction_on' with
 | add Q R hQ hR=>
   calc
    YQA (Polynomial.Bivariate.shift (Q+R) x y) z =
      YQA (Polynomial.Bivariate.shift Q x y) z +
       YQA (Polynomial.Bivariate.shift R x y) z:=by
        simp[Polynomial.Bivariate.shift,YQA]
    _=Polynomial.Bivariate.shift (YQA Q z)
       (Polynomial.eval z x) (Polynomial.eval z y) +
      Polynomial.Bivariate.shift (YQA R z)
       (Polynomial.eval z x) (Polynomial.eval z y):=by rw[hQ,hR]
    _=Polynomial.Bivariate.shift (YQA (Q+R) z)
       (Polynomial.eval z x) (Polynomial.eval z y):=by
        simp[Polynomial.Bivariate.shift,YQA]
 | monomial n A=>
   simp[Polynomial.Bivariate.shift,YQA,Polynomial.monomial_comp,
    Polynomial.map_monomial,qNS]
lemma YR1 {F:Type*} [Field F]
  (B:Polynomial (Polynomial F)) (P:Polynomial F) (ω y:F):
  (Polynomial.eval P B).comp (Polynomial.X+Polynomial.C ω) =
   Polynomial.eval (P.comp (Polynomial.X+Polynomial.C ω)-Polynomial.C y)
    (Polynomial.Bivariate.shift B ω y):=by
 induction B using Polynomial.induction_on' with
 | add B C hB hC=>
   calc
    (Polynomial.eval P (B+C)).comp (Polynomial.X+Polynomial.C ω) =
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
lemma qND {F:Type*} [Field F]
  (P:Polynomial F) (ω y:F) (a7:Polynomial.eval ω P=y):
  Polynomial.X∣P.comp (Polynomial.X+Polynomial.C ω)-Polynomial.C y:=by
 rw[Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero,
  Polynomial.eval_sub,Polynomial.eval_comp]
 simp[a7]
lemma qNB {F:Type*} [Field F]
  {A U:Polynomial F} {m b:Nat}
  (hU:Polynomial.X∣U)
  (a8: ∀ a,a+b < m->A.coeff a=0):
  Polynomial.X^m∣A*U^b:=by
 by_cases hb:b < m
 ·have hA:Polynomial.X^(m-b)∣A:=by
   rw[Polynomial.X_pow_dvd_iff]
   intro d hd
   exact a8 d (by omega)
  have a7:Polynomial.X^b∣U^b:=pow_dvd_pow_of_dvd hU b
  rcases hA with ⟨A',hA'⟩
  rcases a7 with ⟨U',hU'⟩
  refine ⟨A'*U',?_⟩
  rw[hA',hU']
  ring_nf
  rw[← pow_add]
  have ab:m-b+b=m:=Nat.sub_add_cancel (Nat.le_of_lt hb)
  rw[ab]
 ·have ai:m<=b:=Nat.le_of_not_gt hb
  have a9:(Polynomial.X:Polynomial F)^m∣Polynomial.X^b:=
   pow_dvd_pow Polynomial.X ai
  have a7:Polynomial.X^b∣U^b:=pow_dvd_pow_of_dvd hU b
  exact dvd_mul_of_dvd_right (dvd_trans a9 a7) A
lemma qNC {F:Type*} [Field F]
  {B:Polynomial (Polynomial F)} {U:Polynomial F} {m:Nat}
  (hU:Polynomial.X∣U)
  (a7: ∀ a b,a+b < m->(B.coeff b).coeff a=0):
  Polynomial.X^m∣Polynomial.eval U B:=by
 rw[Polynomial.eval_eq_sum]
 apply Finset.dvd_sum
 intro b hb
 exact qNB (m:=m) (b:=b) hU
  (fun a ha=> a7 a b ha)
lemma qOA {F:Type*} [Field F]
  (Q:Polynomial (Polynomial (Polynomial F))) (ω z:F) (yZ:Polynomial F)
  (m:Nat)
  (hvan: ∀ s t h,s+t < m →
   ((((Polynomial.Bivariate.shift Q (Polynomial.C ω) yZ).coeff t).coeff s).coeff h)=0):
  ∀ s t,s+t < m →
   (((Polynomial.Bivariate.shift (YQA Q z) ω (Polynomial.eval z yZ)).coeff t).coeff s)=0:=by
 intro s t hst
 have hpoly:
   ((Polynomial.Bivariate.shift Q (Polynomial.C ω) yZ).coeff t).coeff s=0:=by
  apply Polynomial.ext
  intro h
  exact hvan s t h hst
 have hshift:=YQR Q (Polynomial.C ω) yZ z
 simp only[Polynomial.eval_C] at hshift
 rw[← hshift]
 simp[YQA,hpoly]
theorem qPk
  {F:Type*} [Field F]
  (Q:Polynomial (Polynomial (Polynomial F))) (ω z:F)
  (yZ P:Polynomial F) (m:Nat)
  (hvan: ∀ s t h,s+t < m →
   ((((Polynomial.Bivariate.shift Q (Polynomial.C ω) yZ).coeff t).coeff s).coeff h)=0)
  (a8:Polynomial.eval ω P=Polynomial.eval z yZ)
  (ai:triEval Q z P≠0):
  m<=(triEval Q z P).rootMultiplicity ω:=by
 let y:=Polynomial.eval z yZ
 let B:=YQA Q z
 let U:=P.comp (Polynomial.X+Polynomial.C ω)-Polynomial.C y
 have a9: ∀ a b,a+b < m →
   (((Polynomial.Bivariate.shift B ω y).coeff b).coeff a)=0:=by
  exact qOA Q ω z yZ m hvan
 have hU:Polynomial.X∣U:=
  qND P ω y (by simpa [y] using a8)
 have ab:Polynomial.X^m ∣
   (triEval Q z P).comp (Polynomial.X+Polynomial.C ω):=by
  rw[show triEval Q z P=Polynomial.eval P B by rfl]
  rw[YR1 B P ω y]
  exact qNC hU a9
 rw[Polynomial.rootMultiplicity_eq_rootMultiplicity]
 have a7:
   (triEval Q z P).comp (Polynomial.X+Polynomial.C ω)≠0:=by
  exact (Polynomial.comp_X_add_C_eq_zero_iff.not.mpr ai)
 rw[Polynomial.le_rootMultiplicity_iff a7]
 simpa using ab
theorem YQS
  {F:Type*} [Field F]
  (Q:Polynomial (Polynomial (Polynomial F))) (z:F) (P:Polynomial F)
  (k DX:Nat) (hP:P.natDegree<=k)
  (hcap: ∀ j a,((Q.coeff j).coeff a)≠0->a+k*j<=DX):
  (triEval Q z P).natDegree<=DX:=by
 rw[triEval,Polynomial.eval_eq_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro j hj
 let A:Polynomial F:=(YQA Q z).coeff j
 have ab:A=Polynomial.map (Polynomial.evalRingHom z) (Q.coeff j):=by
  simp[A,YQA]
 have ai:A≠0:=by
  exact Polynomial.mem_support_iff.mp hj
 have a7:A.natDegree+k*j<=DX:=by
  have a8:A.coeff A.natDegree≠0:=by
   rw[Polynomial.coeff_natDegree]
   exact Polynomial.leadingCoeff_ne_zero.mpr ai
  have a9:(Q.coeff j).coeff A.natDegree≠0:=by
   intro horig0
   apply a8
   calc
    A.coeff A.natDegree =
      Polynomial.eval z ((Q.coeff j).coeff A.natDegree):=by
     rw[ab,Polynomial.coeff_map]
     rfl
    _=0:=by rw[horig0];simp
  exact hcap j A.natDegree a9
 calc
  (A*P^j).natDegree<=A.natDegree+(P^j).natDegree:=
   Polynomial.natDegree_mul_le
  _<=A.natDegree+j*k:=by
   exact Nat.add_le_add_left (Polynomial.natDegree_pow_le_of_le j hP) A.natDegree
  _=A.natDegree+k*j:=by rw[Nat.mul_comm j k]
  _<=DX:=a7
end BCHKSSubstitutionVanish
namespace ucV
open Polynomial
section Homog
variable {K:Type*} [CommRing K]
noncomputable def qNE:K[X] →+* Polynomial (Polynomial (Polynomial K)):=
 Polynomial.eval₂RingHom (R:=K) (S:=Polynomial (Polynomial (Polynomial K)))
  ((Polynomial.C:Polynomial (Polynomial K) →+* Polynomial (Polynomial (Polynomial K))).comp
   ((Polynomial.C:Polynomial K →+* Polynomial (Polynomial K)).comp Polynomial.C))
  (Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X)
noncomputable def homog:Polynomial (Polynomial K) →+* Polynomial (Polynomial (Polynomial K)):=
 Polynomial.eval₂RingHom (R:=Polynomial K) (S:=Polynomial (Polynomial (Polynomial K)))
  qNE (Polynomial.C Polynomial.X*Polynomial.X)
lemma qPl (a:ℕ) (c:K):
  qNE (monomial a c)=monomial a (Polynomial.C (monomial a c)):=by
 simp only[qNE,coe_eval₂RingHom,eval₂_monomial,RingHom.coe_comp,Function.comp_apply]
 rw[← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial]
 simp only[map_mul,map_pow]
 ring
lemma qPm (a b:ℕ) (c:K):
  homog (monomial b (monomial a c))=monomial (a+b) (monomial b (monomial a c)):=by
 simp only[homog,coe_eval₂RingHom,eval₂_monomial,qPl]
 rw[← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial (n:=a+b),
  ← C_mul_X_pow_eq_monomial (n:=b)]
 simp only[map_mul,map_pow]
 ring
lemma qNF (S:Polynomial (Polynomial K)) (k b a:ℕ):
  (((homog S).coeff k).coeff b).coeff a=if a+b=k then (S.coeff b).coeff a else 0:=by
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
     rw[qPm]
     simp only[coeff_monomial,Finsupp.single_apply]
     by_cases h2:b'=b
     ·subst h2
      by_cases h3:a'=a
      ·subst h3
       split_ifs<;>simp_all
      ·have:((monomial a') c).coeff a=0:=by simp[coeff_monomial,Finsupp.single_apply,h3]
       split_ifs<;>simp[Finsupp.single_apply,h3]
     ·split_ifs<;>simp[coeff_monomial,Finsupp.single_apply,h2]
lemma qNG (S:Polynomial (Polynomial K)):homog S=0↔S=0:=by
 constructor
 ·intro h
  ext b a
  have:=qNF S (a+b) b a
  simp only[h,coeff_zero,ite_true] at this
  simpa using this.symm
 ·rintro rfl
  simp
noncomputable def tord (S:Polynomial (Polynomial K)):ℕ:=(homog S).natTrailingDegree
lemma u7c {S:Polynomial (Polynomial K)} (hS:S≠0) {r:ℕ}:
  r<=tord S↔∀ a b,a+b < r->(S.coeff b).coeff a=0:=by
 constructor
 ·intro h a b hab
  have h0:=coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hab h)
  have:=qNF S (a+b) b a
  rw[h0] at this
  simpa using this.symm
 ·intro h
  apply le_natTrailingDegree ((qNG S).not.mpr hS)
  intro k hk
  ext b a
  rw[qNF]
  split_ifs with hab
  ·simpa using h a b (by omega)
  ·simp
lemma tord_mul [IsDomain K] {S S':Polynomial (Polynomial K)} (hS:S≠0) (hS':S'≠0):
  tord (S*S')=tord S+tord S':=by
 unfold tord
 rw[map_mul]
 exact natTrailingDegree_mul ((qNG S).not.mpr hS)
  ((qNG S').not.mpr hS')
end Homog
section Line
variable {F:Type*} [Field F]
noncomputable def YQz (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):
  Polynomial (Polynomial (Polynomial F)):=
 Polynomial.Bivariate.shift G (Polynomial.C x) y
lemma YR2 (G H:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):
  YQz (G*H) x y=YQz G x y*YQz H x y:=by
 simp[YQz,Polynomial.Bivariate.shift,mul_comp,Polynomial.map_mul]
lemma u4k (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):
  YQz G x y=0↔G=0:=by
 unfold YQz Polynomial.Bivariate.shift
 have a7:Function.Injective
   (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C x)):
    Polynomial (Polynomial F) →+* Polynomial (Polynomial F)):=by
  rw[injective_iff_map_eq_zero]
  intro q hq
  rw[Polynomial.coe_compRingHom_apply] at hq
  exact comp_X_add_C_eq_zero_iff.mp hq
 rw[Polynomial.map_eq_zero_iff a7,comp_X_add_C_eq_zero_iff]
lemma qPn (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):
  YQz (derivative G) x y=derivative (YQz G x y):=by
 simp[YQz,Polynomial.Bivariate.shift,derivative_map,derivative_comp]
def YQB (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]) (r:ℕ):Prop:=
 ∀ a b,a+b < r->((YQz G x y).coeff b).coeff a=0
noncomputable def lineOrd (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):ℕ:=
 tord (YQz G x y)
lemma YQC {G:Polynomial (Polynomial (Polynomial F))} (hG:G≠0) (x:F) (y:F[X])
  (r:ℕ):YQB G x y r↔r<=lineOrd G x y:=
 (u7c ((u4k G x y).not.mpr hG)).symm
lemma YQJ (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):
  YQB G x y (lineOrd G x y):=by
 by_cases hG:G=0
 ·subst hG
  intro a b _
  simp[YQz,Polynomial.Bivariate.shift]
 ·exact (YQC hG x y _).mpr le_rfl
theorem u7g {G H:Polynomial (Polynomial (Polynomial F))} (hG:G≠0) (hH:H≠0)
  (x:F) (y:F[X]):lineOrd (G*H) x y=lineOrd G x y+lineOrd H x y:=by
 unfold lineOrd
 rw[YR2]
 exact tord_mul ((u4k G x y).not.mpr hG)
  ((u4k H x y).not.mpr hH)
theorem YQK {G:Polynomial (Polynomial (Polynomial F))} (hG:G≠0) (x:F)
  (y:F[X]) (a:ℕ):lineOrd (G^a) x y=a*lineOrd G x y:=by
 induction a with
 | zero=>
   have h1:lineOrd (1:Polynomial (Polynomial (Polynomial F))) x y=0:=by
    apply Nat.eq_zero_of_le_zero
    by_contra hpos
    have h:=(YQC one_ne_zero x y 1).mpr (by omega) 0 0 (by omega)
    simp[YQz,Polynomial.Bivariate.shift] at h
   simpa using h1
 | succ a ih=>
   rw[pow_succ,u7g (pow_ne_zero a hG) hG,ih]
   ring
theorem YR8 {G H:Polynomial (Polynomial (Polynomial F))} (hG:G≠0) (hH:H≠0)
  (x:F) (y:F[X]) (r:ℕ) (h:YQB (G*H) x y r):
  YQB H x y (r-lineOrd G x y):=by
 rw[YQC (mul_ne_zero hG hH),u7g hG hH] at h
 rw[YQC hH]
 omega
theorem YQL (G:Polynomial (Polynomial (Polynomial F))) (x z:F)
  (y P:F[X]) (s:ℕ) (a8:YQB G x y s) (a7:P.eval x=y.eval z)
  (a9:BCHKSSubstitutionVanish.triEval G z P≠0):
  s<=(BCHKSSubstitutionVanish.triEval G z P).rootMultiplicity x:=by
 apply BCHKSSubstitutionVanish.qPk G x z y P s
  _ a7 a9
 intro a b k hab
 have:=a8 a b hab
 simp only[YQz] at this
 rw[this,coeff_zero]
theorem YR9 (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X])
  (r:ℕ) (h:YQB G x y r):YQB (derivative G) x y (r-1):=by
 intro a b hab
 rw[qPn,coeff_derivative]
 have hc:((b:Polynomial (Polynomial F))+1)=Polynomial.C ((b:Polynomial F)+1):=by
  simp
 rw[hc,coeff_mul_C,h a (b+1) (by omega),zero_mul]
noncomputable def evalXAt (G:Polynomial (Polynomial (Polynomial F))) (x:F):
  Polynomial (Polynomial F):=
 G.map (Polynomial.evalRingHom (Polynomial.C x))
lemma YQM (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X])
  (b:ℕ):((YQz G x y).coeff b).coeff 0=((evalXAt G x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)).coeff b:=by
 have a7:(evalXAt G x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y) =
   (G.comp ((Polynomial.X:Polynomial (Polynomial (Polynomial F)))+C (C y))).map
    (Polynomial.evalRingHom (Polynomial.C x)):=by
  rw[Polynomial.map_comp]
  simp[evalXAt]
 rw[a7,coeff_map]
 simp[YQz,Polynomial.Bivariate.shift,coeff_map,Polynomial.coe_compRingHom_apply,
  coeff_zero_eq_eval_zero,eval_comp]
theorem YQV {G:Polynomial (Polynomial (Polynomial F))} (x:F) (y:F[X])
  (hx:evalXAt G x≠0):lineOrd G x y<=G.natDegree:=by
 have hG:G≠0:=by
  rintro rfl
  simp[evalXAt] at hx
 have hc:(evalXAt G x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)≠0:=comp_X_add_C_ne_zero_iff.mpr hx
 obtain ⟨b,a7⟩: ∃ b,b=((evalXAt G x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)).natDegree:=⟨_,rfl⟩
 have hb:((evalXAt G x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)).coeff b≠0:=by
  rw[a7,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hc
 have hbG:b<=G.natDegree:=by
  have h1:b=(evalXAt G x).natDegree:=by
   rw[a7,natDegree_comp,natDegree_X_add_C,mul_one]
  rw[h1]
  exact natDegree_map_le
 by_contra hlt
 push Not at hlt
 have:=(YQC hG x y (b+1)).mpr (by omega) 0 b (by omega)
 rw[YQM] at this
 exact hb this
theorem YQW {G:Polynomial (Polynomial (Polynomial F))}
  (a8:Irreducible G) (hdeg:1<=G.natDegree) (x:F):evalXAt G x≠0:=by
 intro h0
 have a9:Polynomial.C (Polynomial.X-Polynomial.C (Polynomial.C x))∣G:=by
  rw[Polynomial.C_dvd_iff_dvd_coeff]
  intro j
  rw[Polynomial.dvd_iff_isRoot]
  have:=congrArg (fun p=> p.coeff j) h0
  simpa [evalXAt,coeff_map] using this
 rcases a9 with ⟨c,hc⟩
 have a7:=a8.isUnit_or_isUnit hc
 rcases a7 with hu|hu
 ·have:IsUnit (Polynomial.X-Polynomial.C (Polynomial.C x):Polynomial (Polynomial F)):=
   Polynomial.isUnit_C.mp hu
  exact (Polynomial.not_isUnit_X_sub_C _) this
 ·have h1:G.natDegree=0:=by
   rw[hc,natDegree_mul (by
     rw[Ne,Polynomial.C_eq_zero];exact Polynomial.X_sub_C_ne_zero _)
    (by rintro rfl;simp at hu),natDegree_C,natDegree_eq_zero_of_isUnit hu]
  omega
theorem uy0 {G:Polynomial (Polynomial (Polynomial F))}
  (a7:Irreducible G) (hdeg:1<=G.natDegree) (x:F) (y:F[X]):
  lineOrd G x y<=G.natDegree:=
 YQV x y (YQW a7 hdeg x)
end Line
end ucV
namespace ucT
open Polynomial
namespace Weighted
variable {A:Type*} [CommSemiring A]
noncomputable def ubm (p:Polynomial (Polynomial A)) (k:Nat):Nat:=
 p.support.sup fun j=> (p.coeff j).natDegree+k*j
theorem ukg (p:Polynomial (Polynomial A)) (k j:Nat)
  (hj:p.coeff j≠0):
  (p.coeff j).natDegree+k*j<=ubm p k:=by
 classical
 unfold ubm
 exact Finset.le_sup (f:=fun i=> (p.coeff i).natDegree+k*i)
  (Polynomial.mem_support_iff.mpr hj)
theorem YQX [IsDomain A]
  (p q:Polynomial (Polynomial A)) (k:Nat) (hp:p≠0) (hq:q≠0):
  ubm (p*q) k<=
   ubm p k+ubm q k:=by
 classical
 change (p*q).support.sup
  (fun n=> ((p*q).coeff n).natDegree+k*n)<=_
 apply Finset.sup_le
 intro n hn
 have ai:n<=p.natDegree+q.natDegree:=by
  have h:=Polynomial.le_natDegree_of_mem_supp (p:=p*q) n hn
  rw[Polynomial.natDegree_mul hp hq] at h
  exact h
 have a8:(p.coeff p.natDegree).natDegree+k*p.natDegree<=
   ubm p k:=
  ukg p k p.natDegree (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hp)
 have ab:(q.coeff q.natDegree).natDegree+k*q.natDegree<=
   ubm q k:=
  ukg q k q.natDegree (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hq)
 have hkn:k*n<=ubm p k+ubm q k:=by
  calc
   k*n<=k*(p.natDegree+q.natDegree):=Nat.mul_le_mul_left k ai
   _=k*p.natDegree+k*q.natDegree:=Nat.mul_add _ _ _
   _<=ubm p k+ubm q k:=by
    apply Nat.add_le_add
    ·exact (Nat.le_add_left _ _).trans a8
    ·exact (Nat.le_add_left _ _).trans ab
 rw[Polynomial.coeff_mul]
 have aj:=Polynomial.natDegree_sum_le_of_forall_le
  (s:=Finset.antidiagonal n)
  (f:=fun ij:Nat × Nat=> p.coeff ij.1*q.coeff ij.2)
  (n:=ubm p k+ubm q k-k*n)
 have a9: ∀ ij∈Finset.antidiagonal n,
   (p.coeff ij.1*q.coeff ij.2).natDegree<=
    ubm p k+ubm q k-k*n:=by
  intro ij hij
  by_cases hpij:p.coeff ij.1=0
  ·simp[hpij]
  by_cases hqij:q.coeff ij.2=0
  ·simp[hqij]
  have a7:ij.1+ij.2=n:=by simpa [Finset.mem_antidiagonal] using hij
  have hpw:=ukg p k ij.1 hpij
  have hqw:=ukg q k ij.2 hqij
  have hm:=Polynomial.natDegree_mul_le (p:=p.coeff ij.1) (q:=q.coeff ij.2)
  have hkidx:k*ij.1+k*ij.2=k*n:=by
   rw[← Nat.mul_add,a7]
  omega
 have hdeg:=aj a9
 omega
theorem qNI (p:Polynomial (Polynomial A)) (k:Nat)
  (hp:p≠0):
  ∃ m∈p.support,
   (p.coeff m).natDegree+k*m=ubm p k/\
   ∀ n,m<n →
    (p.coeff n).natDegree+k*n<ubm p k\/p.coeff n=0:=by
 classical
 let s:Finset Nat:=p.support.filter fun n=>
  (p.coeff n).natDegree+k*n=ubm p k
 have hs:s.Nonempty:=by
  have a8:p.support.Nonempty:=(Polynomial.support_nonempty).2 hp
  obtain ⟨m,hm,aj⟩:=Finset.exists_mem_eq_sup (s:=p.support) a8
   (fun n=> (p.coeff n).natDegree+k*n)
  refine ⟨m,Finset.mem_filter.mpr ⟨hm,?_⟩⟩
  unfold ubm
  exact aj.symm
 let mm:=s.max' hs
 have ai:mm∈s:=Finset.max'_mem s hs
 refine ⟨mm,(Finset.mem_filter.mp ai).1,(Finset.mem_filter.mp ai).2,?_⟩
 intro n hmn
 by_cases hn0:p.coeff n=0
 ·exact Or.inr hn0
 left
 have a9:n∈p.support:=Polynomial.mem_support_iff.mpr hn0
 have ab:=ukg p k n hn0
 apply lt_of_le_of_ne ab
 intro heq
 have ak:n∈s:=by simp[s,a9,heq]
 have a7:n<=mm:=Finset.le_max' s n ak
 exact (Nat.not_le_of_lt hmn) a7
theorem qPo [IsDomain A]
  (p q:Polynomial (Polynomial A)) (k:Nat) (hp:p≠0) (hq:q≠0):
  ubm p k+ubm q k<=
   ubm (p*q) k:=by
 classical
 rcases qNI p k hp with ⟨mp,hmp,hmpdeg,hmpmax⟩
 rcases qNI q k hq with ⟨mq,hmq,hmqdeg,hmqmax⟩
 let N:=mp+mq
 let deg:=(p.coeff mp).natDegree+(q.coeff mq).natDegree
 let term:Nat × Nat->Polynomial A:=fun ij=> p.coeff ij.1*q.coeff ij.2
 have av:(mp,mq)∈Finset.antidiagonal N:=by simp[N,Finset.mem_antidiagonal]
 have ap:p.coeff mp≠0:=Polynomial.mem_support_iff.mp hmp
 have hq0:q.coeff mq≠0:=Polynomial.mem_support_iff.mp hmq
 have ab:(term (mp,mq)).natDegree=deg:=by
  simpa [term,deg] using Polynomial.natDegree_mul ap hq0
 have hleaderWeight:deg+k*N =
   ubm p k+ubm q k:=by
  dsimp[deg,N]
  rw[Nat.mul_add]
  omega
 have a7: ∀ y∈Finset.antidiagonal N,y≠(mp,mq) →
   (term y).natDegree<deg\/term y=0:=by
  intro y hy hyne
  rcases y with ⟨i,j⟩
  have ao:i+j=mp+mq:=by
   simpa [N,Finset.mem_antidiagonal] using hy
  have aq:mp < i\/mq<j:=by
   by_contra hn
   push Not at hn
   have hi:i<=mp:=hn.1
   have hj:j<=mq:=hn.2
   have:i=mp/\j=mq:=by omega
   exact hyne (Prod.ext this.1 this.2)
  rcases aq with hi|hj
  ·rcases hmpmax i hi with hiw|hi0
   ·by_cases qj0:q.coeff j=0
    ·right;simp[term,qj0]
    ·left
     have aj:=Polynomial.natDegree_mul_le (p:=p.coeff i) (q:=q.coeff j)
     have hqle:=ukg q k j qj0
     have am:k*i+k*j=k*N:=by
      rw[← Nat.mul_add,ao]
     dsimp[term] at aj ⊢
     omega
   ·right;simp[term,hi0]
  ·rcases hmqmax j hj with hjw|hj0
   ·by_cases pi0:p.coeff i=0
    ·right;simp[term,pi0]
    ·left
     have aj:=Polynomial.natDegree_mul_le (p:=p.coeff i) (q:=q.coeff j)
     have hple:=ukg p k i pi0
     have am:k*i+k*j=k*N:=by
      rw[← Nat.mul_add,ao]
     dsimp[term] at aj ⊢
     omega
   ·right;simp[term,hj0]
 have a9:(∑ y∈Finset.antidiagonal N,term y).natDegree=deg:=
  Polynomial.Bivariate.natDegree_sum_eq_of_unique
   (mx:=(mp,mq)) av ab a7
 have ak:((p*q).coeff N).natDegree=deg:=by
  rw[Polynomial.coeff_mul]
  exact a9
 have al:(∑ y∈Finset.antidiagonal N,term y)≠0:=by
  by_cases hd:deg=0
  ·have aA:(∑ y∈Finset.antidiagonal N,term y)=term (mp,mq):=by
    apply Finset.sum_eq_single_of_mem (mp,mq) av
    intro y hy hyne
    rcases a7 y hy hyne with aq|hz
    ·omega
    ·exact hz
   rw[aA]
   exact mul_ne_zero ap hq0
  ·intro hz
   rw[hz] at a9
   simp at a9
   exact hd a9.symm
 have a8:(p*q).coeff N≠0:=by
  rw[Polynomial.coeff_mul]
  exact al
 have aw:=ukg (p*q) k N a8
 rw[ak] at aw
 omega
theorem uwM [IsDomain A]
  (p q:Polynomial (Polynomial A)) (k:Nat) (hp:p≠0) (hq:q≠0):
  ubm (p*q) k =
   ubm p k+ubm q k:=
 le_antisymm (YQX p q k hp hq)
  (qPo p q k hp hq)
end Weighted
namespace Weighted
variable {A:Type*} [CommSemiring A]
theorem YRa
  (p:Polynomial (Polynomial A)) (k B:Nat) (hp:p≠0)
  (hcap: ∀ j a,(p.coeff j).coeff a≠0->a+k*j<B):
  ubm p k<B:=by
 classical
 have hB:0<B:=by
  obtain ⟨j,hj⟩:=(Polynomial.support_nonempty.mpr hp)
  have hc:p.coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have a7:(p.coeff j).coeff (p.coeff j).natDegree≠0:=by
   rw[Polynomial.coeff_natDegree]
   exact Polynomial.leadingCoeff_ne_zero.mpr hc
  exact lt_of_le_of_lt (Nat.zero_le _) (hcap j _ a7)
 rw[ubm,Finset.sup_lt_iff hB]
 intro j hj
 have hc:p.coeff j≠0:=Polynomial.mem_support_iff.mp hj
 have a7:(p.coeff j).coeff (p.coeff j).natDegree≠0:=by
  rw[Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr hc
 exact hcap j _ a7
end Weighted
namespace Weighted
variable {F:Type*} [Field F]
end Weighted
namespace YZ
variable {F:Type*} [CommSemiring F]
lemma qPp {α:Type*} (s:Finset α)
  (f:α->Polynomial F) (n:ℕ) (h: ∀ a∈s,(f a).natDegree<=n):
  (∑ a∈s,f a).natDegree<=n:=by
 letI:=Classical.decEq α
 induction s using Finset.induction_on with
 | empty=> simp
 | @insert a s ha ih=>
   rw[Finset.sum_insert ha]
   exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (h a (by simp)) (ih (fun b hb=> h b (by simp[hb]))))
theorem qNJ {α:Type*} (s:Finset α)
  (f:α->Polynomial (Polynomial F)) (n:ℕ) (h: ∀ a∈s,Polynomial.Bivariate.degreeX (f a)<=n):
  Polynomial.Bivariate.degreeX (∑ a∈s,f a)<=n:=by
 classical
 unfold Polynomial.Bivariate.degreeX
 apply Finset.sup_le
 intro i hi
 have a7:(∑ a∈s,f a).coeff i = ∑ a∈s,(f a).coeff i:=by simp
 rw[a7]
 exact qPp _ _ _ (fun a ha=>
  (Polynomial.Bivariate.coeff_natDegree_le_degreeX (f a) i).trans (h a ha))
theorem qPq {α:Type*} [DecidableEq α] {s:Finset α}
  {f:α->Polynomial (Polynomial F)} {deg:ℕ} (mx:α) (ak:mx∈s)
  (ab:f mx≠0) (hdeg:Polynomial.Bivariate.degreeX (f mx)=deg)
  (a7: ∀ y∈s,y≠mx →
   Polynomial.Bivariate.degreeX (f y)<deg\/f y=0):
  Polynomial.Bivariate.degreeX (∑ y∈s,f y)=deg:=by
 have ai:=qNJ s f deg (by
  intro y hy
  by_cases h:y=mx
  ·subst y;exact hdeg.le
  ·rcases a7 y hy h with hlt|hz
   ·exact hlt.le
   ·rw[hz]
    exact Nat.zero_le _)
 obtain ⟨r,hr,a9,-⟩:=Polynomial.Bivariate.exists_max_index_degreeX (f mx) ab
 have a8:((∑ y∈s,f y).coeff r).natDegree=deg:=by
  have aj:(∑ y∈s,f y).coeff r = ∑ y∈s,(f y).coeff r:=by simp
  rw[aj]
  apply Polynomial.Bivariate.natDegree_sum_eq_of_unique mx ak
  ·exact a9.trans hdeg
  ·intro y hy hne
   rcases a7 y hy hne with hlt|hz
   ·left
    exact (Polynomial.Bivariate.coeff_natDegree_le_degreeX (f y) r).trans_lt hlt
   ·right;simp[hz]
 apply le_antisymm ai
  ((by rw[← a8];exact Polynomial.Bivariate.coeff_natDegree_le_degreeX _ r))
noncomputable def uiM (p:Polynomial (Polynomial (Polynomial F))) (k:Nat):Nat:=
 p.support.sup fun j=> Polynomial.Bivariate.degreeX (p.coeff j)+k*j
theorem ukg (p:Polynomial (Polynomial (Polynomial F))) (k j:Nat)
  (hj:p.coeff j≠0):
  Polynomial.Bivariate.degreeX (p.coeff j)+k*j<=uiM p k:=by
 classical
 unfold uiM
 exact Finset.le_sup (f:=fun i=> Polynomial.Bivariate.degreeX (p.coeff i)+k*i)
  (Polynomial.mem_support_iff.mpr hj)
theorem qPr [IsDomain F]
  (p q:Polynomial (Polynomial (Polynomial F))) (k:Nat) (hp:p≠0) (hq:q≠0):
  uiM (p*q) k<=
   uiM p k+uiM q k:=by
 classical
 change (p*q).support.sup
  (fun n=> Polynomial.Bivariate.degreeX ((p*q).coeff n)+k*n)<=_
 apply Finset.sup_le
 intro n hn
 have ai:n<=p.natDegree+q.natDegree:=by
  have h:=Polynomial.le_natDegree_of_mem_supp (p:=p*q) n hn
  rw[Polynomial.natDegree_mul hp hq] at h
  exact h
 have a8:Polynomial.Bivariate.degreeX (p.coeff p.natDegree)+k*p.natDegree<=
   uiM p k:=
  ukg p k p.natDegree (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hp)
 have ab:Polynomial.Bivariate.degreeX (q.coeff q.natDegree)+k*q.natDegree<=
   uiM q k:=
  ukg q k q.natDegree (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hq)
 have hkn:k*n<=uiM p k+uiM q k:=by
  calc
   k*n<=k*(p.natDegree+q.natDegree):=Nat.mul_le_mul_left k ai
   _=k*p.natDegree+k*q.natDegree:=Nat.mul_add _ _ _
   _<=uiM p k+uiM q k:=by
    apply Nat.add_le_add
    ·exact (Nat.le_add_left _ _).trans a8
    ·exact (Nat.le_add_left _ _).trans ab
 rw[Polynomial.coeff_mul]
 have aj:=qNJ
  (s:=Finset.antidiagonal n)
  (f:=fun ij:Nat × Nat=> p.coeff ij.1*q.coeff ij.2)
  (n:=uiM p k+uiM q k-k*n)
 have a9: ∀ ij∈Finset.antidiagonal n,
   Polynomial.Bivariate.degreeX (p.coeff ij.1*q.coeff ij.2)<=
    uiM p k+uiM q k-k*n:=by
  intro ij hij
  by_cases hpij:p.coeff ij.1=0
  ·rw[hpij,zero_mul]
   change 0<=_
   omega
  by_cases hqij:q.coeff ij.2=0
  ·rw[hqij,mul_zero]
   change 0<=_
   omega
  have a7:ij.1+ij.2=n:=by simpa [Finset.mem_antidiagonal] using hij
  have hpw:=ukg p k ij.1 hpij
  have hqw:=ukg q k ij.2 hqij
  have hm:=Polynomial.Bivariate.degreeX_mul_le (p.coeff ij.1) (q.coeff ij.2)
  have hkidx:k*ij.1+k*ij.2=k*n:=by
   rw[← Nat.mul_add,a7]
  omega
 have hdeg:=aj a9
 omega
theorem qNK (p:Polynomial (Polynomial (Polynomial F))) (k:Nat)
  (hp:p≠0):
  ∃ m∈p.support,
   Polynomial.Bivariate.degreeX (p.coeff m)+k*m=uiM p k/\
   ∀ n,m<n →
    Polynomial.Bivariate.degreeX (p.coeff n)+k*n<uiM p k\/p.coeff n=0:=by
 classical
 let s:Finset Nat:=p.support.filter fun n=>
  Polynomial.Bivariate.degreeX (p.coeff n)+k*n=uiM p k
 have hs:s.Nonempty:=by
  have a8:p.support.Nonempty:=(Polynomial.support_nonempty).2 hp
  obtain ⟨m,hm,aj⟩:=Finset.exists_mem_eq_sup (s:=p.support) a8
   (fun n=> Polynomial.Bivariate.degreeX (p.coeff n)+k*n)
  refine ⟨m,Finset.mem_filter.mpr ⟨hm,?_⟩⟩
  unfold uiM
  exact aj.symm
 let mm:=s.max' hs
 have ai:mm∈s:=Finset.max'_mem s hs
 refine ⟨mm,(Finset.mem_filter.mp ai).1,(Finset.mem_filter.mp ai).2,?_⟩
 intro n hmn
 by_cases hn0:p.coeff n=0
 ·exact Or.inr hn0
 left
 have a9:n∈p.support:=Polynomial.mem_support_iff.mpr hn0
 have ab:=ukg p k n hn0
 apply lt_of_le_of_ne ab
 intro heq
 have ak:n∈s:=by simp[s,a9,heq]
 have a7:n<=mm:=Finset.le_max' s n ak
 exact (Nat.not_le_of_lt hmn) a7
theorem qPs [IsDomain F]
  (p q:Polynomial (Polynomial (Polynomial F))) (k:Nat) (hp:p≠0) (hq:q≠0):
  uiM p k+uiM q k<=
   uiM (p*q) k:=by
 classical
 rcases qNK p k hp with ⟨mp,hmp,hmpdeg,hmpmax⟩
 rcases qNK q k hq with ⟨mq,hmq,hmqdeg,hmqmax⟩
 let N:=mp+mq
 let deg:=Polynomial.Bivariate.degreeX (p.coeff mp)+Polynomial.Bivariate.degreeX (q.coeff mq)
 let term:Nat × Nat->Polynomial (Polynomial F):=fun ij=> p.coeff ij.1*q.coeff ij.2
 have av:(mp,mq)∈Finset.antidiagonal N:=by simp[N,Finset.mem_antidiagonal]
 have am:p.coeff mp≠0:=Polynomial.mem_support_iff.mp hmp
 have hq0:q.coeff mq≠0:=Polynomial.mem_support_iff.mp hmq
 have ab:Polynomial.Bivariate.degreeX (term (mp,mq))=deg:=by
  simpa [term,deg] using Polynomial.Bivariate.degreeX_mul _ _ am hq0
 have hleaderWeight:deg+k*N =
   uiM p k+uiM q k:=by
  dsimp[deg,N]
  rw[Nat.mul_add]
  omega
 have a7: ∀ y∈Finset.antidiagonal N,y≠(mp,mq) →
   Polynomial.Bivariate.degreeX (term y)<deg\/term y=0:=by
  intro y hy hyne
  rcases y with ⟨i,j⟩
  have ap:i+j=mp+mq:=by
   simpa [N,Finset.mem_antidiagonal] using hy
  have aq:mp < i\/mq<j:=by
   by_contra hn
   push Not at hn
   have hi:i<=mp:=hn.1
   have hj:j<=mq:=hn.2
   have:i=mp/\j=mq:=by omega
   exact hyne (Prod.ext this.1 this.2)
  rcases aq with hi|hj
  ·rcases hmpmax i hi with hiw|hi0
   ·by_cases qj0:q.coeff j=0
    ·right;simp[term,qj0]
    ·left
     have aj:=Polynomial.Bivariate.degreeX_mul_le (p.coeff i) (q.coeff j)
     have hqle:=ukg q k j qj0
     have ao:k*i+k*j=k*N:=by
      rw[← Nat.mul_add,ap]
     dsimp[term] at aj ⊢
     omega
   ·right;simp[term,hi0]
  ·rcases hmqmax j hj with hjw|hj0
   ·by_cases pi0:p.coeff i=0
    ·right;simp[term,pi0]
    ·left
     have aj:=Polynomial.Bivariate.degreeX_mul_le (p.coeff i) (q.coeff j)
     have hple:=ukg p k i pi0
     have ao:k*i+k*j=k*N:=by
      rw[← Nat.mul_add,ap]
     dsimp[term] at aj ⊢
     omega
   ·right;simp[term,hj0]
 have a9:Polynomial.Bivariate.degreeX (∑ y∈Finset.antidiagonal N,term y)=deg:=
  qPq
   (mx:=(mp,mq)) av (mul_ne_zero am hq0) ab a7
 have ak:Polynomial.Bivariate.degreeX ((p*q).coeff N)=deg:=by
  rw[Polynomial.coeff_mul]
  exact a9
 have al:(∑ y∈Finset.antidiagonal N,term y)≠0:=by
  by_cases hd:deg=0
  ·have aA:(∑ y∈Finset.antidiagonal N,term y)=term (mp,mq):=by
    apply Finset.sum_eq_single_of_mem (mp,mq) av
    intro y hy hyne
    rcases a7 y hy hyne with aq|hz
    ·omega
    ·exact hz
   rw[aA]
   exact mul_ne_zero am hq0
  ·intro hz
   rw[hz] at a9
   have:Polynomial.Bivariate.degreeX (0:Polynomial (Polynomial F))=0:=rfl
   rw[this] at a9
   exact hd a9.symm
 have a8:(p*q).coeff N≠0:=by
  rw[Polynomial.coeff_mul]
  exact al
 have aw:=ukg (p*q) k N a8
 rw[ak] at aw
 omega
theorem YR3 [IsDomain F]
  (p q:Polynomial (Polynomial (Polynomial F))) (k:Nat) (hp:p≠0) (hq:q≠0):
  uiM (p*q) k =
   uiM p k+uiM q k:=
 le_antisymm (qPr p q k hp hq)
  (qPs p q k hp hq)
end YZ
namespace YZ
variable {F:Type*} [CommSemiring F]
end YZ
end ucT
namespace uiw
open Polynomial ucV BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F]
noncomputable def YQF (z:F) (P:F[X]):
  Polynomial (Polynomial (Polynomial F)) →+* F[X]:=
 (Polynomial.evalRingHom P).comp
  (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.evalRingHom z)))
lemma YQO (z:F) (P:F[X]) (G:Polynomial (Polynomial (Polynomial F))):
 YQF z P G=triEval G z P:=rfl
lemma u89 (z:F) (P:F[X]) (G H:Polynomial (Polynomial (Polynomial F))):
  triEval (G*H) z P=triEval G z P*triEval H z P:=by
 simp only[← YQO,map_mul]
theorem uzU [DecidableEq F] (f:F[X]) (ω:ι ↪ F)
  (A:Finset ι): ∑ i∈A,f.rootMultiplicity (ω i)<=f.natDegree:=by
 classical
 let xs:Finset F:=A.map ω
 have a7: ∑ x∈xs,Multiset.count x f.roots<=f.roots.card:=by
  calc
   ∑ x∈xs,Multiset.count x f.roots<=
     ∑ x∈xs ∪ f.roots.toFinset,Multiset.count x f.roots:=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by simp)
   _ = ∑ x∈f.roots.toFinset,Multiset.count x f.roots:=by
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro x _ hx
    exact Multiset.count_eq_zero.mpr (by simpa using hx)
   _=f.roots.card:=Multiset.toFinset_sum_count_eq f.roots
 calc
  ∑ i∈A,f.rootMultiplicity (ω i) = ∑ x∈xs,f.rootMultiplicity x:=
   (Finset.sum_map A ω (fun x=> f.rootMultiplicity x)).symm
  _ = ∑ x∈xs,Multiset.count x f.roots:=
   Finset.sum_congr rfl fun x _=> (count_roots f).symm
  _<=f.roots.card:=a7
  _<=f.natDegree:=card_roots' f
section Weighted
open ucT.Weighted
lemma YQZ (R:Polynomial (Polynomial (Polynomial F))) (hR:R≠0)
  (k a:ℕ):ubm (R^a) k=a*ubm R k:=by
 induction a with
 | zero=>
   rw[pow_zero,zero_mul,← C_1]
   unfold ubm
   rw[support_C one_ne_zero]
   simp
 | succ a ih=>
   rw[pow_succ,uwM _ _ _ (pow_ne_zero a hR) hR,ih]
   ring
lemma YR5 (R:Polynomial (Polynomial (Polynomial F)))
  (hR:R≠0) (k:ℕ):k*R.natDegree<=ubm R k:=by
 have h:=ukg R k R.natDegree (by
  rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hR)
 omega
lemma YR6 (G:Polynomial (Polynomial (Polynomial F))) (z:F) (P:F[X])
  (k:ℕ) (hP:P.natDegree<=k):
  (triEval G z P).natDegree<=ubm G k:=by
 apply YQS G z P k _ hP
 intro j a ha
 have hj:G.coeff j≠0:=fun h=> ha (by simp[h])
 have h1:=ukg G k j hj
 have h2:a<=(G.coeff j).natDegree:=le_natDegree_of_ne_zero ha
 omega
end Weighted
open ucT.Weighted
theorem YR7 [DecidableEq F] [NormalizationMonoid F]
  (G:Polynomial (Polynomial (Polynomial F))) (hG:G≠0) (z:F) (P:F[X])
  (h0:triEval G z P=0):
  ∃ p∈UniqueFactorizationMonoid.normalizedFactors G,triEval p z P=0:=by
 classical
 have a8:=UniqueFactorizationMonoid.prod_normalizedFactors (α:=Polynomial (Polynomial (Polynomial F))) hG
 obtain ⟨u,hu⟩:=a8
 have a7:YQF z P (UniqueFactorizationMonoid.normalizedFactors G).prod=0:=by
  have:YQF z P G=0:=h0
  rw[← hu,map_mul] at this
  rcases mul_eq_zero.mp this with h|h
  ·exact h
  ·exact absurd h ((u.isUnit.map (YQF z P)).ne_zero)
 rw[map_multiset_prod,Multiset.prod_eq_zero_iff] at a7
 obtain ⟨q,hq,hq0⟩:=Multiset.mem_map.mp a7
 exact ⟨q,hq,hq0⟩
end uiw
namespace usk
open Polynomial ucV BCHKSSubstitutionVanish uiw
variable {F:Type*} [Field F] [DecidableEq F] [NormalizationMonoid F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable abbrev factors (Q:Tri):Finset Tri:=
 (UniqueFactorizationMonoid.normalizedFactors (α:=Tri) Q).toFinset
noncomputable def YQH (Q:Tri) (S:Finset F):Finset F:=
 S.filter fun z=> YQA Q z=0
noncomputable def YQE (Q:Tri) (S:Finset F) (P:F->F[X]):Finset F:=
 S.filter fun z=> YQA Q z≠0/\
  ∃ R∈factors Q,∃ R'∈factors Q,R≠R'/\triEval R z (P z)=0/\triEval R' z (P z)=0
noncomputable def YQD (Q:Tri) (S:Finset F) (P:F->F[X]) (R:Tri):Finset F:=
 S.filter fun z=> YQA Q z≠0/\triEval R z (P z)=0/\
  ∀ R'∈factors Q,triEval R' z (P z)=0->R'=R
theorem qPt (Q:Tri) (hQ:Q≠0) (S:Finset F) (P:F->F[X])
  (a8: ∀ z∈S,triEval Q z (P z)=0):
  S ⊆ YQH Q S ∪ YQE Q S P ∪ (factors Q).biUnion (YQD Q S P):=by
 classical
 intro z hz
 by_cases hY0:YQA Q z=0
 ·simp[YQH,hz,hY0]
 obtain ⟨R,hR,a9⟩:=YR7 Q hQ z (P z) (a8 z hz)
 by_cases hpair: ∃ R'∈factors Q,R'≠R/\triEval R' z (P z)=0
 ·obtain ⟨R',hR',a7,hR'0⟩:=hpair
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  simp only[YQE,Finset.mem_filter]
  exact ⟨hz,hY0,R,Multiset.mem_toFinset.mpr hR,R',hR',a7.symm,a9,hR'0⟩
 ·push Not at hpair
  apply Finset.mem_union_right
  rw[Finset.mem_biUnion]
  refine ⟨R,Multiset.mem_toFinset.mpr hR,?_⟩
  simp only[YQD,Finset.mem_filter]
  refine ⟨hz,hY0,a9,fun R' hR' h0=> ?_⟩
  by_contra a7
  exact hpair R' hR' a7 h0
theorem YRb (Q:Tri) (hQ:Q≠0) (S:Finset F) (P:F->F[X])
  (a7: ∀ z∈S,triEval Q z (P z)=0):
  S.card<=(YQH Q S).card+(YQE Q S P).card +
   ∑ R∈factors Q,(YQD Q S P R).card:=by
 classical
 calc
  S.card<=(YQH Q S ∪ YQE Q S P ∪ (factors Q).biUnion (YQD Q S P)).card:=
    Finset.card_le_card (qPt Q hQ S P a7)
  _<=(YQH Q S ∪ YQE Q S P).card+((factors Q).biUnion (YQD Q S P)).card:=
    Finset.card_union_le _ _
  _<=(YQH Q S).card+(YQE Q S P).card +
     ∑ R∈factors Q,(YQD Q S P R).card:=by
    gcongr
    ·exact Finset.card_union_le _ _
    ·exact Finset.card_biUnion_le
noncomputable def qPu (z:F):Tri →+* Polynomial (Polynomial F):=
 Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.evalRingHom z))
omit [DecidableEq F] [NormalizationMonoid F] in
lemma YQP (z:F) (G:Tri):qPu z G=YQA G z:=rfl
theorem YRc (Q:Tri) (S:Finset F) (P:F->F[X])
  (R:Tri) (hR:R∈factors Q) (h0:R.natDegree=0):YQD Q S P R = ∅ :=by
 classical
 apply Finset.eq_empty_of_forall_notMem
 intro z hz
 simp only[YQD,Finset.mem_filter] at hz
 obtain ⟨_,ai,ab,_⟩:=hz
 apply ai
 have a9:R=C (R.coeff 0):=eq_C_of_natDegree_eq_zero h0
 have a7:YQA R z=0:=by
  have:triEval R z (P z)=Polynomial.map (Polynomial.evalRingHom z) (R.coeff 0):=by
   rw[a9]
   simp[triEval,YQA]
  rw[this] at ab
  rw[a9]
  simp[YQA,ab]
 have a8:R∣Q:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (α:=Tri)
  (Multiset.mem_toFinset.mp hR)
 obtain ⟨c,hc⟩:=a8
 rw[hc,← YQP,map_mul,YQP,a7,zero_mul]
theorem qNH (φ:Tri->ℕ) (hφ: ∀ G H:Tri,G≠0->H≠0->φ (G*H)=φ G+φ H)
  (Q:Tri) (hQ:Q≠0): ∑ R∈factors Q,φ R<=φ Q:=by
 classical
 have ai: ∀ R∈factors Q,R≠0:=fun R hR=>
  (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R
   (Multiset.mem_toFinset.mp hR)).ne_zero
 have a7: ∀ s:Finset Tri,(∀ R∈s,R≠0) →
   s.prod id≠0/\φ (s.prod id) = ∑ R∈s,φ R+φ 1:=by
  intro s hs
  induction s using Finset.induction_on with
  | empty=> simp
  | @insert a s ha ih=>
    have ih':=ih (fun R hR=> hs R (Finset.mem_insert_of_mem hR))
    have ab:=hs a (Finset.mem_insert_self a s)
    rw[Finset.prod_insert ha,Finset.sum_insert ha,id,hφ _ _ ab ih'.1,ih'.2]
    exact ⟨mul_ne_zero ab ih'.1,by ring⟩
 have a8:(factors Q).prod id∣Q:=by
  have a9:=Multiset.toFinset_prod_dvd_prod
   (UniqueFactorizationMonoid.normalizedFactors (α:=Tri) Q)
  exact a9.trans (UniqueFactorizationMonoid.prod_normalizedFactors (α:=Tri) hQ).dvd
 obtain ⟨c,hc⟩:=a8
 have aj:c≠0:=by
  rintro rfl
  exact hQ (by simpa using hc)
 obtain ⟨ak,hpφ⟩:=a7 (factors Q) ai
 have hQφ:φ Q = ∑ R∈factors Q,φ R+φ 1+φ c:=by
  conv_lhs=> rw[hc]
  rw[hφ _ _ ak aj,hpφ]
 omega
theorem YR0 (Q:Tri) (hQ:Q≠0):
  ∑ R∈factors Q,R.natDegree<=Q.natDegree:=
 qNH _ (fun _ _ hG hH=> natDegree_mul hG hH) Q hQ
theorem YRd (Q:Tri) (hQ:Q≠0) (k:ℕ):
  ∑ R∈factors Q,ucT.Weighted.ubm R k<=
   ucT.Weighted.ubm Q k:=
 qNH _ (fun G H hG hH=> ucT.Weighted.uwM G H k hG hH) Q hQ
theorem sum_yz_le (Q:Tri) (hQ:Q≠0) (k:ℕ):
  ∑ R∈factors Q,ucT.YZ.uiM R k<=ucT.YZ.uiM Q k:=
 qNH _ (fun G H hG hH=> ucT.YZ.YR3 G H k hG hH) Q hQ
