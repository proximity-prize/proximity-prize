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
noncomputable def BFx {F:Type*} [Field F]
  (Q:Polynomial (Polynomial (Polynomial F))) (z:F):
  Polynomial (Polynomial F):=
 Polynomial.map (Polynomial.mapRingHom (Polynomial.evalRingHom z)) Q
noncomputable def triEval {F:Type*} [Field F]
  (Q:Polynomial (Polynomial (Polynomial F))) (z:F) (P:Polynomial F):
  Polynomial F:=Polynomial.eval P (BFx Q z)
lemma SPp {F:Type*} [Field F]
  (A:Polynomial (Polynomial F)) (x:Polynomial F) (z:F):
  Polynomial.map (Polynomial.evalRingHom z)
    (A.comp (Polynomial.X+Polynomial.C x))=
   (Polynomial.map (Polynomial.evalRingHom z) A).comp
    (Polynomial.X+Polynomial.C (Polynomial.eval z x)):=by
 rw[Polynomial.map_comp]
 simp
lemma Jr1 {F:Type*} [Field F]
  (Q:Polynomial (Polynomial (Polynomial F))) (x y:Polynomial F) (z:F):
  BFx (Polynomial.Bivariate.shift Q x y) z=
   Polynomial.Bivariate.shift (BFx Q z)
    (Polynomial.eval z x) (Polynomial.eval z y):=by
 induction Q using Polynomial.induction_on' with
 | add Q R hQ hR=>
   calc
    BFx (Polynomial.Bivariate.shift (Q+R) x y) z=
      BFx (Polynomial.Bivariate.shift Q x y) z+
       BFx (Polynomial.Bivariate.shift R x y) z:=by
        simp[Polynomial.Bivariate.shift,BFx]
    _=Polynomial.Bivariate.shift (BFx Q z)
       (Polynomial.eval z x) (Polynomial.eval z y)+
      Polynomial.Bivariate.shift (BFx R z)
       (Polynomial.eval z x) (Polynomial.eval z y):=by rw[hQ,hR]
    _=Polynomial.Bivariate.shift (BFx (Q+R) z)
       (Polynomial.eval z x) (Polynomial.eval z y):=by
        simp[Polynomial.Bivariate.shift,BFx]
 | monomial n A=>
   simp[Polynomial.Bivariate.shift,BFx,Polynomial.monomial_comp,
    Polynomial.map_monomial,SPp]
lemma Mv4 {F:Type*} [Field F]
  (B:Polynomial (Polynomial F)) (P:Polynomial F) (ω y:F):
  (Polynomial.eval P B).comp (Polynomial.X+Polynomial.C ω)=
   Polynomial.eval (P.comp (Polynomial.X+Polynomial.C ω)-Polynomial.C y)
    (Polynomial.Bivariate.shift B ω y):=by
 induction B using Polynomial.induction_on' with
 | add B C hB hC=>
   calc
    (Polynomial.eval P (B+C)).comp (Polynomial.X+Polynomial.C ω)=
      (Polynomial.eval P B).comp (Polynomial.X+Polynomial.C ω)+
       (Polynomial.eval P C).comp (Polynomial.X+Polynomial.C ω):=by simp
    _=Polynomial.eval (P.comp (Polynomial.X+Polynomial.C ω)-Polynomial.C y)
       (Polynomial.Bivariate.shift B ω y)+
      Polynomial.eval (P.comp (Polynomial.X+Polynomial.C ω)-Polynomial.C y)
       (Polynomial.Bivariate.shift C ω y):=by rw[hB,hC]
    _=Polynomial.eval (P.comp (Polynomial.X+Polynomial.C ω)-Polynomial.C y)
       (Polynomial.Bivariate.shift (B+C) ω y):=by
        simp[Polynomial.Bivariate.shift]
 | monomial n A=>
   simp[Polynomial.Bivariate.shift,Polynomial.monomial_comp,
    Polynomial.eval_monomial,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.coe_compRingHom_apply]
lemma OIa {F:Type*} [Field F]
  (P:Polynomial F) (ω y:F) (AV1:Polynomial.eval ω P=y):
  Polynomial.X∣P.comp (Polynomial.X+Polynomial.C ω)-Polynomial.C y:=by
 rw[Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero,
  Polynomial.eval_sub,Polynomial.eval_comp]
 simp[AV1]
lemma OHq {F:Type*} [Field F]
  {A U:Polynomial F} {m b:Nat}
  (hU:Polynomial.X∣U)
  (hzero:∀ a,a+b<m→A.coeff a=0):
  Polynomial.X^m∣A*U^b:=by
 by_cases hb:b<m
 ·have hA:Polynomial.X^(m-b)∣A:=by
   rw[Polynomial.X_pow_dvd_iff]
   intro d hd
   exact hzero d (by omega)
  have L7:Polynomial.X^b∣U^b:=pow_dvd_pow_of_dvd hU b
  rcases hA with ⟨A',hA'⟩
  rcases L7 with ⟨U',hU'⟩
  refine ⟨A'*U',?_⟩
  rw[hA',hU']
  ring_nf
  rw[← pow_add]
  have hmb:m-b+b=m:=Nat.sub_add_cancel (Nat.le_of_lt hb)
  rw[hmb]
 ·have hbm:m≤b:=Nat.le_of_not_gt hb
  have Lq:(Polynomial.X:Polynomial F)^m∣Polynomial.X^b:=
   pow_dvd_pow Polynomial.X hbm
  have L7:Polynomial.X^b∣U^b:=pow_dvd_pow_of_dvd hU b
  exact dvd_mul_of_dvd_right (dvd_trans Lq L7) A
lemma OHr {F:Type*} [Field F]
  {B:Polynomial (Polynomial F)} {U:Polynomial F} {m:Nat}
  (hU:Polynomial.X∣U)
  (hzero:∀ a b,a+b<m→(B.coeff b).coeff a=0):
  Polynomial.X^m∣Polynomial.eval U B:=by
 rw[Polynomial.eval_eq_sum]
 apply Finset.dvd_sum
 intro b hb
 exact OHq (m:=m) (b:=b) hU
  (fun a ha=>hzero a b ha)
lemma SyF {F:Type*} [Field F]
  (Q:Polynomial (Polynomial (Polynomial F))) (ω z:F) (yZ:Polynomial F)
  (m:Nat)
  (Amv:∀ s t h,s+t<m→
   ((((Polynomial.Bivariate.shift Q (Polynomial.C ω) yZ).coeff t).coeff s).coeff h)=0):
  ∀ s t,s+t<m→
   (((Polynomial.Bivariate.shift (BFx Q z) ω (Polynomial.eval z yZ)).coeff t).coeff s)=0:=by
 intro s t hst
 have ByL:
   ((Polynomial.Bivariate.shift Q (Polynomial.C ω) yZ).coeff t).coeff s=0:=by
  apply Polynomial.ext
  intro h
  exact Amv s t h hst
 have BQq:=Jr1 Q (Polynomial.C ω) yZ z
 simp only[Polynomial.eval_C] at BQq
 rw[← BQq]
 simp[BFx,ByL]
theorem Sjt
  {F:Type*} [Field F]
  (Q:Polynomial (Polynomial (Polynomial F))) (ω z:F)
  (yZ P:Polynomial F) (m:Nat)
  (Amv:∀ s t h,s+t<m→
   ((((Polynomial.Bivariate.shift Q (Polynomial.C ω) yZ).coeff t).coeff s).coeff h)=0)
  (AV1:Polynomial.eval ω P=Polynomial.eval z yZ)
  (UA:triEval Q z P≠0):
  m≤(triEval Q z P).rootMultiplicity ω:=by
 let y:=Polynomial.eval z yZ
 let B:=BFx Q z
 let U:=P.comp (Polynomial.X+Polynomial.C ω)-Polynomial.C y
 have hzero:∀ a b,a+b<m→
   (((Polynomial.Bivariate.shift B ω y).coeff b).coeff a)=0:=by
  exact SyF Q ω z yZ m Amv
 have hU:Polynomial.X∣U:=
  OIa P ω y (by simpa [y] using AV1)
 have AuL:Polynomial.X^m∣
   (triEval Q z P).comp (Polynomial.X+Polynomial.C ω):=by
  rw[show triEval Q z P=Polynomial.eval P B by rfl]
  rw[Mv4 B P ω y]
  exact OHr hU hzero
 rw[Polynomial.rootMultiplicity_eq_rootMultiplicity]
 have LL:
   (triEval Q z P).comp (Polynomial.X+Polynomial.C ω)≠0:=by
  exact (Polynomial.comp_X_add_C_eq_zero_iff.not.mpr UA)
 rw[Polynomial.le_rootMultiplicity_iff LL]
 simpa using AuL
theorem Jrs
  {F:Type*} [Field F]
  (Q:Polynomial (Polynomial (Polynomial F))) (z:F) (P:Polynomial F)
  (k DX:Nat) (hP:P.natDegree≤k)
  (Abb:∀ j a,((Q.coeff j).coeff a)≠0→a+k*j≤DX):
  (triEval Q z P).natDegree≤DX:=by
 rw[triEval,Polynomial.eval_eq_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro j hj
 let A:Polynomial F:=(BFx Q z).coeff j
 have DeL:A=Polynomial.map (Polynomial.evalRingHom z) (Q.coeff j):=by
  simp[A,BFx]
 have Lo:A≠0:=by
  exact Polynomial.mem_support_iff.mp hj
 have It7:A.natDegree+k*j≤DX:=by
  have CjL:A.coeff A.natDegree≠0:=by
   rw[Polynomial.coeff_natDegree]
   exact Polynomial.leadingCoeff_ne_zero.mpr Lo
  have LP:(Q.coeff j).coeff A.natDegree≠0:=by
   intro horig0
   apply CjL
   calc
    A.coeff A.natDegree=
      Polynomial.eval z ((Q.coeff j).coeff A.natDegree):=by
     rw[DeL,Polynomial.coeff_map]
     rfl
    _=0:=by rw[horig0];simp
  exact Abb j A.natDegree LP
 calc
  (A*P^j).natDegree≤A.natDegree+(P^j).natDegree:=
   Polynomial.natDegree_mul_le
  _≤A.natDegree+j*k:=by
   exact Nat.add_le_add_left (Polynomial.natDegree_pow_le_of_le j hP) A.natDegree
  _=A.natDegree+k*j:=by rw[Nat.mul_comm j k]
  _≤DX:=It7
end BCHKSSubstitutionVanish
namespace ucV
open Polynomial
section Homog
variable {K:Type*} [CommRing K]
noncomputable def Ilx:K[X]→+*Polynomial (Polynomial (Polynomial K)):=
 Polynomial.eval₂RingHom (R:=K) (S:=Polynomial (Polynomial (Polynomial K)))
  ((Polynomial.C:Polynomial (Polynomial K)→+*Polynomial (Polynomial (Polynomial K))).comp
   ((Polynomial.C:Polynomial K→+*Polynomial (Polynomial K)).comp Polynomial.C))
  (Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X)
noncomputable def GcW:Polynomial (Polynomial K)→+*Polynomial (Polynomial (Polynomial K)):=
 Polynomial.eval₂RingHom (R:=Polynomial K) (S:=Polynomial (Polynomial (Polynomial K)))
  Ilx (Polynomial.C Polynomial.X*Polynomial.X)
lemma SKy (a:ℕ) (c:K):
  Ilx (monomial a c)=monomial a (Polynomial.C (monomial a c)):=by
 simp only[Ilx,coe_eval₂RingHom,eval₂_monomial,RingHom.coe_comp,Function.comp_apply]
 rw[← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial]
 simp only[map_mul,map_pow]
 ring
lemma SKz (a b:ℕ) (c:K):
  GcW (monomial b (monomial a c))=monomial (a+b) (monomial b (monomial a c)):=by
 simp only[GcW,coe_eval₂RingHom,eval₂_monomial,SKy]
 rw[← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial (n:=a+b),
  ← C_mul_X_pow_eq_monomial (n:=b)]
 simp only[map_mul,map_pow]
 ring
lemma Jjs (S:Polynomial (Polynomial K)) (k b a:ℕ):
  (((GcW S).coeff k).coeff b).coeff a=if a+b=k then (S.coeff b).coeff a else 0:=by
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
     rw[SKz]
     simp only[coeff_monomial,Finsupp.single_apply]
     by_cases h2:b'=b
     ·subst h2
      by_cases h3:a'=a
      ·subst h3
       split_ifs<;>simp_all
      ·have:((monomial a') c).coeff a=0:=by simp[coeff_monomial,Finsupp.single_apply,h3]
       split_ifs<;>simp[Finsupp.single_apply,h3]
     ·split_ifs<;>simp[coeff_monomial,Finsupp.single_apply,h2]
lemma Joq (S:Polynomial (Polynomial K)):GcW S=0↔S=0:=by
 constructor
 ·intro h
  ext b a
  have:=Jjs S (a+b) b a
  simp only[h,coeff_zero,ite_true] at this
  simpa using this.symm
 ·rintro rfl
  simp
noncomputable def A51 (S:Polynomial (Polynomial K)):ℕ:=(GcW S).natTrailingDegree
lemma u7c {S:Polynomial (Polynomial K)} (hS:S≠0) {r:ℕ}:
  r≤A51 S↔∀ a b,a+b<r→(S.coeff b).coeff a=0:=by
 constructor
 ·intro h a b hab
  have h0:=coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hab h)
  have:=Jjs S (a+b) b a
  rw[h0] at this
  simpa using this.symm
 ·intro h
  apply le_natTrailingDegree ((Joq S).not.mpr hS)
  intro k hk
  ext b a
  rw[Jjs]
  split_ifs with hab
  ·simpa using h a b (by omega)
  ·simp
lemma LK4 [IsDomain K] {S S':Polynomial (Polynomial K)} (hS:S≠0) (hS':S'≠0):
  A51 (S*S')=A51 S+A51 S':=by
 unfold A51
 rw[map_mul]
 exact natTrailingDegree_mul ((Joq S).not.mpr hS)
  ((Joq S').not.mpr hS')
end Homog
section Line
variable {F:Type*} [Field F]
noncomputable def AaO (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):
  Polynomial (Polynomial (Polynomial F)):=
 Polynomial.Bivariate.shift G (Polynomial.C x) y
lemma Mpz (G H:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):
  AaO (G*H) x y=AaO G x y*AaO H x y:=by
 simp[AaO,Polynomial.Bivariate.shift,mul_comp,Polynomial.map_mul]
lemma u4k (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):
  AaO G x y=0↔G=0:=by
 unfold AaO Polynomial.Bivariate.shift
 have hinj:Function.Injective
   (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C x)):
    Polynomial (Polynomial F)→+*Polynomial (Polynomial F)):=by
  rw[injective_iff_map_eq_zero]
  intro q hq
  rw[Polynomial.coe_compRingHom_apply] at hq
  exact comp_X_add_C_eq_zero_iff.mp hq
 rw[Polynomial.map_eq_zero_iff hinj,comp_X_add_C_eq_zero_iff]
lemma SOS (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):
  AaO (derivative G) x y=derivative (AaO G x y):=by
 simp[AaO,Polynomial.Bivariate.shift,derivative_map,derivative_comp]
def Asn (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]) (r:ℕ):Prop:=
 ∀ a b,a+b<r→((AaO G x y).coeff b).coeff a=0
noncomputable def YJ (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):ℕ:=
 A51 (AaO G x y)
lemma CRI {G:Polynomial (Polynomial (Polynomial F))} (hG:G≠0) (x:F) (y:F[X])
  (r:ℕ):Asn G x y r↔r≤YJ G x y:=
 (u7c ((u4k G x y).not.mpr hG)).symm
lemma G3T (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):
  Asn G x y (YJ G x y):=by
 by_cases hG:G=0
 ·subst hG
  intro a b _
  simp[AaO,Polynomial.Bivariate.shift]
 ·exact (CRI hG x y _).mpr le_rfl
theorem u7g {G H:Polynomial (Polynomial (Polynomial F))} (hG:G≠0) (hH:H≠0)
  (x:F) (y:F[X]):YJ (G*H) x y=YJ G x y+YJ H x y:=by
 unfold YJ
 rw[Mpz]
 exact LK4 ((u4k G x y).not.mpr hG)
  ((u4k H x y).not.mpr hH)
theorem G2Y {G:Polynomial (Polynomial (Polynomial F))} (hG:G≠0) (x:F)
  (y:F[X]) (a:ℕ):YJ (G^a) x y=a*YJ G x y:=by
 induction a with
 | zero=>
   have h1:YJ (1:Polynomial (Polynomial (Polynomial F))) x y=0:=by
    apply Nat.eq_zero_of_le_zero
    by_contra AGG
    have h:=(CRI one_ne_zero x y 1).mpr (by omega) 0 0 (by omega)
    simp[AaO,Polynomial.Bivariate.shift] at h
   simpa using h1
 | succ a ih=>
   rw[pow_succ,u7g (pow_ne_zero a hG) hG,ih]
   ring
theorem SUO {G H:Polynomial (Polynomial (Polynomial F))} (hG:G≠0) (hH:H≠0)
  (x:F) (y:F[X]) (r:ℕ) (h:Asn (G*H) x y r):
  Asn H x y (r-YJ G x y):=by
 rw[CRI (mul_ne_zero hG hH),u7g hG hH] at h
 rw[CRI hH]
 omega
theorem G2V (G:Polynomial (Polynomial (Polynomial F))) (x z:F)
  (y P:F[X]) (s:ℕ) (AdN:Asn G x y s) (AV1:P.eval x=y.eval z)
  (UA:BCHKSSubstitutionVanish.triEval G z P≠0):
  s≤(BCHKSSubstitutionVanish.triEval G z P).rootMultiplicity x:=by
 apply BCHKSSubstitutionVanish.Sjt G x z y P s
  _ AV1 UA
 intro a b k hab
 have:=AdN a b hab
 simp only[AaO] at this
 rw[this,coeff_zero]
theorem SUP (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X])
  (r:ℕ) (h:Asn G x y r):Asn (derivative G) x y (r-1):=by
 intro a b hab
 rw[SOS,coeff_derivative]
 have hc:((b:Polynomial (Polynomial F))+1)=Polynomial.C ((b:Polynomial F)+1):=by
  simp
 rw[hc,coeff_mul_C,h a (b+1) (by omega),zero_mul]
noncomputable def yN (G:Polynomial (Polynomial (Polynomial F))) (x:F):
  Polynomial (Polynomial F):=
 G.map (Polynomial.evalRingHom (Polynomial.C x))
lemma G2a (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X])
  (b:ℕ):((AaO G x y).coeff b).coeff 0=((yN G x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)).coeff b:=by
 have hcomp:(yN G x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)=
   (G.comp ((Polynomial.X:Polynomial (Polynomial (Polynomial F)))+C (C y))).map
    (Polynomial.evalRingHom (Polynomial.C x)):=by
  rw[Polynomial.map_comp]
  simp[yN]
 rw[hcomp,coeff_map]
 simp[AaO,Polynomial.Bivariate.shift,coeff_map,Polynomial.coe_compRingHom_apply,
  coeff_zero_eq_eval_zero,eval_comp]
theorem Jof {G:Polynomial (Polynomial (Polynomial F))} (x:F) (y:F[X])
  (hx:yN G x≠0):YJ G x y≤G.natDegree:=by
 have hG:G≠0:=by
  rintro rfl
  simp[yN] at hx
 have hc:(yN G x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)≠0:=comp_X_add_C_ne_zero_iff.mpr hx
 obtain ⟨b,hbdef⟩:∃ b,b=((yN G x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)).natDegree:=⟨_,rfl⟩
 have hb:((yN G x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)).coeff b≠0:=by
  rw[hbdef,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hc
 have Lx:b≤G.natDegree:=by
  have h1:b=(yN G x).natDegree:=by
   rw[hbdef,natDegree_comp,natDegree_X_add_C,mul_one]
  rw[h1]
  exact natDegree_map_le
 by_contra hlt
 push Not at hlt
 have:=(CRI hG x y (b+1)).mpr (by omega) 0 b (by omega)
 rw[G2a] at this
 exact hb this
theorem Jlr {G:Polynomial (Polynomial (Polynomial F))}
  (ADE:Irreducible G) (AOH:1≤G.natDegree) (x:F):yN G x≠0:=by
 intro h0
 have AuL:Polynomial.C (Polynomial.X-Polynomial.C (Polynomial.C x))∣G:=by
  rw[Polynomial.C_dvd_iff_dvd_coeff]
  intro j
  rw[Polynomial.dvd_iff_isRoot]
  have:=congrArg (fun p=>p.coeff j) h0
  simpa [yN,coeff_map] using this
 rcases AuL with ⟨c,hc⟩
 have CRy:=ADE.isUnit_or_isUnit hc
 rcases CRy with hu | hu
 ·have:IsUnit (Polynomial.X-Polynomial.C (Polynomial.C x):Polynomial (Polynomial F)):=
   Polynomial.isUnit_C.mp hu
  exact (Polynomial.not_isUnit_X_sub_C _) this
 ·have h1:G.natDegree=0:=by
   rw[hc,natDegree_mul (by
     rw[Ne,Polynomial.C_eq_zero];exact Polynomial.X_sub_C_ne_zero _)
    (by rintro rfl;simp at hu),natDegree_C,natDegree_eq_zero_of_isUnit hu]
  omega
theorem uy0 {G:Polynomial (Polynomial (Polynomial F))}
  (ADE:Irreducible G) (AOH:1≤G.natDegree) (x:F) (y:F[X]):
  YJ G x y≤G.natDegree:=
 Jof x y (Jlr ADE AOH x)
end Line
end ucV
namespace ucT
open Polynomial
namespace Weighted
variable {A:Type*} [CommSemiring A]
noncomputable def Vi (p:Polynomial (Polynomial A)) (k:Nat):Nat:=
 p.support.sup fun j=>(p.coeff j).natDegree+k*j
theorem ukg (p:Polynomial (Polynomial A)) (k j:Nat)
  (hj:p.coeff j≠0):
  (p.coeff j).natDegree+k*j≤Vi p k:=by
 classical
 unfold Vi
 exact Finset.le_sup (f:=fun i=>(p.coeff i).natDegree+k*i)
  (Polynomial.mem_support_iff.mpr hj)
theorem Jsi [IsDomain A]
  (p q:Polynomial (Polynomial A)) (k:Nat) (hp:p≠0) (hq:q≠0):
  Vi (p*q) k≤
   Vi p k+Vi q k:=by
 classical
 change (p*q).support.sup
  (fun n=>((p*q).coeff n).natDegree+k*n)≤_
 apply Finset.sup_le
 intro n hn
 have K2:n≤p.natDegree+q.natDegree:=by
  have h:=Polynomial.le_natDegree_of_mem_supp (p:=p*q) n hn
  rw[Polynomial.natDegree_mul hp hq] at h
  exact h
 have FKS:(p.coeff p.natDegree).natDegree+k*p.natDegree≤
   Vi p k:=
  ukg p k p.natDegree (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hp)
 have L6:(q.coeff q.natDegree).natDegree+k*q.natDegree≤
   Vi q k:=
  ukg q k q.natDegree (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hq)
 have hkn:k*n≤Vi p k+Vi q k:=by
  calc
   k*n≤k*(p.natDegree+q.natDegree):=Nat.mul_le_mul_left k K2
   _=k*p.natDegree+k*q.natDegree:=Nat.mul_add _ _ _
   _≤Vi p k+Vi q k:=by
    apply Nat.add_le_add
    ·exact (Nat.le_add_left _ _).trans FKS
    ·exact (Nat.le_add_left _ _).trans L6
 rw[Polynomial.coeff_mul]
 have ACa:=Polynomial.natDegree_sum_le_of_forall_le
  (s:=Finset.antidiagonal n)
  (f:=fun ij:Nat × Nat=>p.coeff ij.1*q.coeff ij.2)
  (n:=Vi p k+Vi q k-k*n)
 have Axc:∀ ij∈Finset.antidiagonal n,
   (p.coeff ij.1*q.coeff ij.2).natDegree≤
    Vi p k+Vi q k-k*n:=by
  intro ij hij
  by_cases hpij:p.coeff ij.1=0
  ·simp[hpij]
  by_cases hqij:q.coeff ij.2=0
  ·simp[hqij]
  have Kj:ij.1+ij.2=n:=by simpa [Finset.mem_antidiagonal] using hij
  have hpw:=ukg p k ij.1 hpij
  have Ls:=ukg q k ij.2 hqij
  have hm:=Polynomial.natDegree_mul_le (p:=p.coeff ij.1) (q:=q.coeff ij.2)
  have K5:k*ij.1+k*ij.2=k*n:=by
   rw[← Nat.mul_add,Kj]
  omega
 have AOH:=ACa Axc
 omega
theorem Mxt (p:Polynomial (Polynomial A)) (k:Nat)
  (hp:p≠0):
  ∃ m∈p.support,
   (p.coeff m).natDegree+k*m=Vi p k∧
   ∀ n,m<n→
    (p.coeff n).natDegree+k*n<Vi p k∨p.coeff n=0:=by
 classical
 let s:Finset Nat:=p.support.filter fun n=>
  (p.coeff n).natDegree+k*n=Vi p k
 have hs:s.Nonempty:=by
  have D26:p.support.Nonempty:=(Polynomial.support_nonempty).2 hp
  obtain ⟨m,hm,FRy⟩:=Finset.exists_mem_eq_sup (s:=p.support) D26
   (fun n=>(p.coeff n).natDegree+k*n)
  refine ⟨m,Finset.mem_filter.mpr ⟨hm,?_⟩⟩
  unfold Vi
  exact FRy.symm
 let mm:=s.max' hs
 have K6:mm∈s:=Finset.max'_mem s hs
 refine ⟨mm,(Finset.mem_filter.mp K6).1,(Finset.mem_filter.mp K6).2,?_⟩
 intro n hmn
 by_cases Sf:p.coeff n=0
 ·exact Or.inr Sf
 left
 have L5:n∈p.support:=Polynomial.mem_support_iff.mpr Sf
 have K2:=ukg p k n Sf
 apply lt_of_le_of_ne K2
 intro heq
 have L8:n∈s:=by simp[s,L5,heq]
 have K9:n≤mm:=Finset.le_max' s n L8
 exact (Nat.not_le_of_lt hmn) K9
theorem Sek [IsDomain A]
  (p q:Polynomial (Polynomial A)) (k:Nat) (hp:p≠0) (hq:q≠0):
  Vi p k+Vi q k≤
   Vi (p*q) k:=by
 classical
 rcases Mxt p k hp with ⟨mp,hmp,hmpdeg,hmpmax⟩
 rcases Mxt q k hq with ⟨mq,hmq,hmqdeg,hmqmax⟩
 let N:=mp+mq
 let deg:=(p.coeff mp).natDegree+(q.coeff mq).natDegree
 let term:Nat × Nat→Polynomial A:=fun ij=>p.coeff ij.1*q.coeff ij.2
 have K3:(mp,mq)∈Finset.antidiagonal N:=by simp[N,Finset.mem_antidiagonal]
 have hp0:p.coeff mp≠0:=Polynomial.mem_support_iff.mp hmp
 have hq0:q.coeff mq≠0:=Polynomial.mem_support_iff.mp hmq
 have K8:(term (mp,mq)).natDegree=deg:=by
  simpa [term,deg] using Polynomial.natDegree_mul hp0 hq0
 have LC:deg+k*N=
   Vi p k+Vi q k:=by
  dsimp[deg,N]
  rw[Nat.mul_add]
  omega
 have K4:∀ y∈Finset.antidiagonal N,y≠(mp,mq)→
   (term y).natDegree<deg∨term y=0:=by
  intro y hy hyne
  rcases y with ⟨i,j⟩
  have hij:i+j=mp+mq:=by
   simpa [N,Finset.mem_antidiagonal] using hy
  have hlt:mp< i∨mq<j:=by
   by_contra hn
   push Not at hn
   have hi:i≤mp:=hn.1
   have hj:j≤mq:=hn.2
   have:i=mp∧j=mq:=by omega
   exact hyne (Prod.ext this.1 this.2)
  rcases hlt with hi | hj
  ·rcases hmpmax i hi with hiw | hi0
   ·by_cases qj0:q.coeff j=0
    ·right;simp[term,qj0]
    ·left
     have BHX:=Polynomial.natDegree_mul_le (p:=p.coeff i) (q:=q.coeff j)
     have Drs:=ukg q k j qj0
     have K5:k*i+k*j=k*N:=by
      rw[← Nat.mul_add,hij]
     dsimp[term] at BHX ⊢
     omega
   ·right;simp[term,hi0]
  ·rcases hmqmax j hj with hjw | hj0
   ·by_cases pi0:p.coeff i=0
    ·right;simp[term,pi0]
    ·left
     have BHX:=Polynomial.natDegree_mul_le (p:=p.coeff i) (q:=q.coeff j)
     have Lg:=ukg p k i pi0
     have K5:k*i+k*j=k*N:=by
      rw[← Nat.mul_add,hij]
     dsimp[term] at BHX ⊢
     omega
   ·right;simp[term,hj0]
 have ACa:(∑ y∈Finset.antidiagonal N,term y).natDegree=deg:=
  Polynomial.Bivariate.natDegree_sum_eq_of_unique
   (mx:=(mp,mq)) K3 K8 K4
 have A2R:((p*q).coeff N).natDegree=deg:=by
  rw[Polynomial.coeff_mul]
  exact ACa
 have Gcg:(∑ y∈Finset.antidiagonal N,term y)≠0:=by
  by_cases hd:deg=0
  ·have heq:(∑ y∈Finset.antidiagonal N,term y)=term (mp,mq):=by
    apply Finset.sum_eq_single_of_mem (mp,mq) K3
    intro y hy hyne
    rcases K4 y hy hyne with hlt | hz
    ·omega
    ·exact hz
   rw[heq]
   exact mul_ne_zero hp0 hq0
  ·intro hz
   rw[hz] at ACa
   simp at ACa
   exact hd ACa.symm
 have K7:(p*q).coeff N≠0:=by
  rw[Polynomial.coeff_mul]
  exact Gcg
 have hle:=ukg (p*q) k N K7
 rw[A2R] at hle
 omega
theorem uwM [IsDomain A]
  (p q:Polynomial (Polynomial A)) (k:Nat) (hp:p≠0) (hq:q≠0):
  Vi (p*q) k=
   Vi p k+Vi q k:=
 le_antisymm (Jsi p q k hp hq)
  (Sek p q k hp hq)
end Weighted
namespace Weighted
variable {A:Type*} [CommSemiring A]
theorem Sej
  (p:Polynomial (Polynomial A)) (k B:Nat) (hp:p≠0)
  (Abb:∀ j a,(p.coeff j).coeff a≠0→a+k*j<B):
  Vi p k<B:=by
 classical
 have hB:0<B:=by
  obtain ⟨j,hj⟩:=(Polynomial.support_nonempty.mpr hp)
  have hc:p.coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have hlc:(p.coeff j).coeff (p.coeff j).natDegree≠0:=by
   rw[Polynomial.coeff_natDegree]
   exact Polynomial.leadingCoeff_ne_zero.mpr hc
  exact lt_of_le_of_lt (Nat.zero_le _) (Abb j _ hlc)
 rw[Vi,Finset.sup_lt_iff hB]
 intro j hj
 have hc:p.coeff j≠0:=Polynomial.mem_support_iff.mp hj
 have hlc:(p.coeff j).coeff (p.coeff j).natDegree≠0:=by
  rw[Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr hc
 exact Abb j _ hlc
end Weighted
namespace Weighted
variable {F:Type*} [Field F]
end Weighted
namespace YZ
variable {F:Type*} [CommSemiring F]
lemma SRx {α:Type*} (s:Finset α)
  (f:α→Polynomial F) (n:ℕ) (h:∀ a∈s,(f a).natDegree≤n):
  (∑ a∈s,f a).natDegree≤n:=by
 letI:=Classical.decEq α
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih=>
   rw[Finset.sum_insert ha]
   exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (h a (by simp)) (ih (fun b hb=>h b (by simp[hb]))))
theorem Mvv {α:Type*} (s:Finset α)
  (f:α→Polynomial (Polynomial F)) (n:ℕ) (h:∀ a∈s,Polynomial.Bivariate.degreeX (f a)≤n):
  Polynomial.Bivariate.degreeX (∑ a∈s,f a)≤n:=by
 classical
 unfold Polynomial.Bivariate.degreeX
 apply Finset.sup_le
 intro i hi
 have heq:(∑ a∈s,f a).coeff i=∑ a∈s,(f a).coeff i:=by simp
 rw[heq]
 exact SRx _ _ _ (fun a ha=>
  (Polynomial.Bivariate.coeff_natDegree_le_degreeX (f a) i).trans (h a ha))
theorem RtI {α:Type*} [DecidableEq α] {s:Finset α}
  {f:α→Polynomial (Polynomial F)} {deg:ℕ} (mx:α) (K3:mx∈s)
  (LR:f mx≠0) (AOH:Polynomial.Bivariate.degreeX (f mx)=deg)
  (L9:∀ y∈s,y≠mx→
   Polynomial.Bivariate.degreeX (f y)<deg∨f y=0):
  Polynomial.Bivariate.degreeX (∑ y∈s,f y)=deg:=by
 have hle:=Mvv s f deg (by
  intro y hy
  by_cases h:y=mx
  ·subst y;exact AOH.le
  ·rcases L9 y hy h with hlt | hz
   ·exact hlt.le
   ·rw[hz]
    exact Nat.zero_le _)
 obtain ⟨r,hr,hrdeg,-⟩:=Polynomial.Bivariate.exists_max_index_degreeX (f mx) LR
 have A2R:((∑ y∈s,f y).coeff r).natDegree=deg:=by
  have heq:(∑ y∈s,f y).coeff r=∑ y∈s,(f y).coeff r:=by simp
  rw[heq]
  apply Polynomial.Bivariate.natDegree_sum_eq_of_unique mx K3
  ·exact hrdeg.trans AOH
  ·intro y hy UA
   rcases L9 y hy UA with hlt | hz
   ·left
    exact (Polynomial.Bivariate.coeff_natDegree_le_degreeX (f y) r).trans_lt hlt
   ·right;simp[hz]
 apply le_antisymm hle
  ((by rw[← A2R];exact Polynomial.Bivariate.coeff_natDegree_le_degreeX _ r))
noncomputable def uiM (p:Polynomial (Polynomial (Polynomial F))) (k:Nat):Nat:=
 p.support.sup fun j=>Polynomial.Bivariate.degreeX (p.coeff j)+k*j
theorem ukg (p:Polynomial (Polynomial (Polynomial F))) (k j:Nat)
  (hj:p.coeff j≠0):
  Polynomial.Bivariate.degreeX (p.coeff j)+k*j≤uiM p k:=by
 classical
 unfold uiM
 exact Finset.le_sup (f:=fun i=>Polynomial.Bivariate.degreeX (p.coeff i)+k*i)
  (Polynomial.mem_support_iff.mpr hj)
theorem SeU [IsDomain F]
  (p q:Polynomial (Polynomial (Polynomial F))) (k:Nat) (hp:p≠0) (hq:q≠0):
  uiM (p*q) k≤
   uiM p k+uiM q k:=by
 classical
 change (p*q).support.sup
  (fun n=>Polynomial.Bivariate.degreeX ((p*q).coeff n)+k*n)≤_
 apply Finset.sup_le
 intro n hn
 have K2:n≤p.natDegree+q.natDegree:=by
  have h:=Polynomial.le_natDegree_of_mem_supp (p:=p*q) n hn
  rw[Polynomial.natDegree_mul hp hq] at h
  exact h
 have FKS:Polynomial.Bivariate.degreeX (p.coeff p.natDegree)+k*p.natDegree≤
   uiM p k:=
  ukg p k p.natDegree (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hp)
 have L6:Polynomial.Bivariate.degreeX (q.coeff q.natDegree)+k*q.natDegree≤
   uiM q k:=
  ukg q k q.natDegree (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hq)
 have hkn:k*n≤uiM p k+uiM q k:=by
  calc
   k*n≤k*(p.natDegree+q.natDegree):=Nat.mul_le_mul_left k K2
   _=k*p.natDegree+k*q.natDegree:=Nat.mul_add _ _ _
   _≤uiM p k+uiM q k:=by
    apply Nat.add_le_add
    ·exact (Nat.le_add_left _ _).trans FKS
    ·exact (Nat.le_add_left _ _).trans L6
 rw[Polynomial.coeff_mul]
 have ACa:=Mvv
  (s:=Finset.antidiagonal n)
  (f:=fun ij:Nat × Nat=>p.coeff ij.1*q.coeff ij.2)
  (n:=uiM p k+uiM q k-k*n)
 have Axc:∀ ij∈Finset.antidiagonal n,
   Polynomial.Bivariate.degreeX (p.coeff ij.1*q.coeff ij.2)≤
    uiM p k+uiM q k-k*n:=by
  intro ij hij
  by_cases hpij:p.coeff ij.1=0
  ·rw[hpij,zero_mul]
   change 0≤_
   omega
  by_cases hqij:q.coeff ij.2=0
  ·rw[hqij,mul_zero]
   change 0≤_
   omega
  have Kj:ij.1+ij.2=n:=by simpa [Finset.mem_antidiagonal] using hij
  have hpw:=ukg p k ij.1 hpij
  have Ls:=ukg q k ij.2 hqij
  have hm:=Polynomial.Bivariate.degreeX_mul_le (p.coeff ij.1) (q.coeff ij.2)
  have K5:k*ij.1+k*ij.2=k*n:=by
   rw[← Nat.mul_add,Kj]
  omega
 have AOH:=ACa Axc
 omega
theorem Mxu (p:Polynomial (Polynomial (Polynomial F))) (k:Nat)
  (hp:p≠0):
  ∃ m∈p.support,
   Polynomial.Bivariate.degreeX (p.coeff m)+k*m=uiM p k∧
   ∀ n,m<n→
    Polynomial.Bivariate.degreeX (p.coeff n)+k*n<uiM p k∨p.coeff n=0:=by
 classical
 let s:Finset Nat:=p.support.filter fun n=>
  Polynomial.Bivariate.degreeX (p.coeff n)+k*n=uiM p k
 have hs:s.Nonempty:=by
  have D26:p.support.Nonempty:=(Polynomial.support_nonempty).2 hp
  obtain ⟨m,hm,FRy⟩:=Finset.exists_mem_eq_sup (s:=p.support) D26
   (fun n=>Polynomial.Bivariate.degreeX (p.coeff n)+k*n)
  refine ⟨m,Finset.mem_filter.mpr ⟨hm,?_⟩⟩
  unfold uiM
  exact FRy.symm
 let mm:=s.max' hs
 have K6:mm∈s:=Finset.max'_mem s hs
 refine ⟨mm,(Finset.mem_filter.mp K6).1,(Finset.mem_filter.mp K6).2,?_⟩
 intro n hmn
 by_cases Sf:p.coeff n=0
 ·exact Or.inr Sf
 left
 have L5:n∈p.support:=Polynomial.mem_support_iff.mpr Sf
 have K2:=ukg p k n Sf
 apply lt_of_le_of_ne K2
 intro heq
 have L8:n∈s:=by simp[s,L5,heq]
 have K9:n≤mm:=Finset.le_max' s n L8
 exact (Nat.not_le_of_lt hmn) K9
theorem SeT [IsDomain F]
  (p q:Polynomial (Polynomial (Polynomial F))) (k:Nat) (hp:p≠0) (hq:q≠0):
  uiM p k+uiM q k≤
   uiM (p*q) k:=by
 classical
 rcases Mxu p k hp with ⟨mp,hmp,hmpdeg,hmpmax⟩
 rcases Mxu q k hq with ⟨mq,hmq,hmqdeg,hmqmax⟩
 let N:=mp+mq
 let deg:=Polynomial.Bivariate.degreeX (p.coeff mp)+Polynomial.Bivariate.degreeX (q.coeff mq)
 let term:Nat × Nat→Polynomial (Polynomial F):=fun ij=>p.coeff ij.1*q.coeff ij.2
 have K3:(mp,mq)∈Finset.antidiagonal N:=by simp[N,Finset.mem_antidiagonal]
 have hp0:p.coeff mp≠0:=Polynomial.mem_support_iff.mp hmp
 have hq0:q.coeff mq≠0:=Polynomial.mem_support_iff.mp hmq
 have K8:Polynomial.Bivariate.degreeX (term (mp,mq))=deg:=by
  simpa [term,deg] using Polynomial.Bivariate.degreeX_mul _ _ hp0 hq0
 have LC:deg+k*N=
   uiM p k+uiM q k:=by
  dsimp[deg,N]
  rw[Nat.mul_add]
  omega
 have K4:∀ y∈Finset.antidiagonal N,y≠(mp,mq)→
   Polynomial.Bivariate.degreeX (term y)<deg∨term y=0:=by
  intro y hy hyne
  rcases y with ⟨i,j⟩
  have hij:i+j=mp+mq:=by
   simpa [N,Finset.mem_antidiagonal] using hy
  have hlt:mp< i∨mq<j:=by
   by_contra hn
   push Not at hn
   have hi:i≤mp:=hn.1
   have hj:j≤mq:=hn.2
   have:i=mp∧j=mq:=by omega
   exact hyne (Prod.ext this.1 this.2)
  rcases hlt with hi | hj
  ·rcases hmpmax i hi with hiw | hi0
   ·by_cases qj0:q.coeff j=0
    ·right;simp[term,qj0]
    ·left
     have BHX:=Polynomial.Bivariate.degreeX_mul_le (p.coeff i) (q.coeff j)
     have Drs:=ukg q k j qj0
     have K5:k*i+k*j=k*N:=by
      rw[← Nat.mul_add,hij]
     dsimp[term] at BHX ⊢
     omega
   ·right;simp[term,hi0]
  ·rcases hmqmax j hj with hjw | hj0
   ·by_cases pi0:p.coeff i=0
    ·right;simp[term,pi0]
    ·left
     have BHX:=Polynomial.Bivariate.degreeX_mul_le (p.coeff i) (q.coeff j)
     have Lg:=ukg p k i pi0
     have K5:k*i+k*j=k*N:=by
      rw[← Nat.mul_add,hij]
     dsimp[term] at BHX ⊢
     omega
   ·right;simp[term,hj0]
 have ACa:Polynomial.Bivariate.degreeX (∑ y∈Finset.antidiagonal N,term y)=deg:=
  RtI
   (mx:=(mp,mq)) K3 (mul_ne_zero hp0 hq0) K8 K4
 have A2R:Polynomial.Bivariate.degreeX ((p*q).coeff N)=deg:=by
  rw[Polynomial.coeff_mul]
  exact ACa
 have Gcg:(∑ y∈Finset.antidiagonal N,term y)≠0:=by
  by_cases hd:deg=0
  ·have heq:(∑ y∈Finset.antidiagonal N,term y)=term (mp,mq):=by
    apply Finset.sum_eq_single_of_mem (mp,mq) K3
    intro y hy hyne
    rcases K4 y hy hyne with hlt | hz
    ·omega
    ·exact hz
   rw[heq]
   exact mul_ne_zero hp0 hq0
  ·intro hz
   rw[hz] at ACa
   have:Polynomial.Bivariate.degreeX (0:Polynomial (Polynomial F))=0:=rfl
   rw[this] at ACa
   exact hd ACa.symm
 have K7:(p*q).coeff N≠0:=by
  rw[Polynomial.coeff_mul]
  exact Gcg
 have hle:=ukg (p*q) k N K7
 rw[A2R] at hle
 omega
theorem M69 [IsDomain F]
  (p q:Polynomial (Polynomial (Polynomial F))) (k:Nat) (hp:p≠0) (hq:q≠0):
  uiM (p*q) k=
   uiM p k+uiM q k:=
 le_antisymm (SeU p q k hp hq)
  (SeT p q k hp hq)
end YZ
namespace YZ
variable {F:Type*} [CommSemiring F]
end YZ
end ucT
namespace uiw
open Polynomial ucV BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F]
noncomputable def EV8 (z:F) (P:F[X]):
  Polynomial (Polynomial (Polynomial F))→+*F[X]:=
 (Polynomial.evalRingHom P).comp
  (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.evalRingHom z)))
lemma HB4 (z:F) (P:F[X]) (G:Polynomial (Polynomial (Polynomial F))):
  EV8 z P G=triEval G z P:=rfl
lemma u89 (z:F) (P:F[X]) (G H:Polynomial (Polynomial (Polynomial F))):
  triEval (G*H) z P=triEval G z P*triEval H z P:=by
 simp only[← HB4,map_mul]
theorem uzU [DecidableEq F] (f:F[X]) (ω:ι ↪ F)
  (A:Finset ι):∑ i∈A,f.rootMultiplicity (ω i)≤f.natDegree:=by
 classical
 let xs:Finset F:=A.map ω
 have LI:∑ x∈xs,Multiset.count x f.roots≤f.roots.card:=by
  calc
   ∑ x∈xs,Multiset.count x f.roots≤
     ∑ x∈xs ∪ f.roots.toFinset,Multiset.count x f.roots:=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by simp)
   _=∑ x∈f.roots.toFinset,Multiset.count x f.roots:=by
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro x _ hx
    exact Multiset.count_eq_zero.mpr (by simpa using hx)
   _=f.roots.card:=Multiset.toFinset_sum_count_eq f.roots
 calc
  ∑ i∈A,f.rootMultiplicity (ω i)=∑ x∈xs,f.rootMultiplicity x:=
   (Finset.sum_map A ω (fun x=>f.rootMultiplicity x)).symm
  _=∑ x∈xs,Multiset.count x f.roots:=
   Finset.sum_congr rfl fun x _=>(count_roots f).symm
  _≤f.roots.card:=LI
  _≤f.natDegree:=card_roots' f
section Weighted
open ucT.Weighted
lemma Jsj (R:Polynomial (Polynomial (Polynomial F))) (hR:R≠0)
  (k a:ℕ):Vi (R^a) k=a*Vi R k:=by
 induction a with
 | zero=>
   rw[pow_zero,zero_mul,← C_1]
   unfold Vi
   rw[support_C one_ne_zero]
   simp
 | succ a ih=>
   rw[pow_succ,uwM _ _ _ (pow_ne_zero a hR) hR,ih]
   ring
lemma Mrt (R:Polynomial (Polynomial (Polynomial F)))
  (hR:R≠0) (k:ℕ):k*R.natDegree≤Vi R k:=by
 have h:=ukg R k R.natDegree (by
  rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hR)
 omega
lemma Mru (G:Polynomial (Polynomial (Polynomial F))) (z:F) (P:F[X])
  (k:ℕ) (hP:P.natDegree≤k):
  (triEval G z P).natDegree≤Vi G k:=by
 apply Jrs G z P k _ hP
 intro j a ha
 have hj:G.coeff j≠0:=fun h=>ha (by simp[h])
 have h1:=ukg G k j hj
 have h2:a≤(G.coeff j).natDegree:=le_natDegree_of_ne_zero ha
 omega
end Weighted
open ucT.Weighted
theorem Mxw [DecidableEq F] [NormalizationMonoid F]
  (G:Polynomial (Polynomial (Polynomial F))) (hG:G≠0) (z:F) (P:F[X])
  (h0:triEval G z P=0):
  ∃ p∈UniqueFactorizationMonoid.normalizedFactors G,triEval p z P=0:=by
 classical
 have EYS:=UniqueFactorizationMonoid.prod_normalizedFactors (α:=Polynomial (Polynomial (Polynomial F))) hG
 obtain ⟨u,hu⟩:=EYS
 have BCl:EV8 z P (UniqueFactorizationMonoid.normalizedFactors G).prod=0:=by
  have:EV8 z P G=0:=h0
  rw[← hu,map_mul] at this
  rcases mul_eq_zero.mp this with h | h
  ·exact h
  ·exact absurd h ((u.isUnit.map (EV8 z P)).ne_zero)
 rw[map_multiset_prod,Multiset.prod_eq_zero_iff] at BCl
 obtain ⟨q,hq,hq0⟩:=Multiset.mem_map.mp BCl
 exact ⟨q,hq,hq0⟩
end uiw
namespace usk
open Polynomial ucV BCHKSSubstitutionVanish uiw
variable {F:Type*} [Field F] [DecidableEq F] [NormalizationMonoid F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable abbrev factors (Q:Tri):Finset Tri:=
 (UniqueFactorizationMonoid.normalizedFactors (α:=Tri) Q).toFinset
noncomputable def Dno (Q:Tri) (S:Finset F):Finset F:=
 S.filter fun z=>BFx Q z=0
noncomputable def Cw9 (Q:Tri) (S:Finset F) (P:F→F[X]):Finset F:=
 S.filter fun z=>BFx Q z≠0∧
  ∃ R∈factors Q,∃ R'∈factors Q,R≠R'∧triEval R z (P z)=0∧triEval R' z (P z)=0
noncomputable def DPD (Q:Tri) (S:Finset F) (P:F→F[X]) (R:Tri):Finset F:=
 S.filter fun z=>BFx Q z≠0∧triEval R z (P z)=0∧
  ∀ R'∈factors Q,triEval R' z (P z)=0→R'=R
theorem S1U (Q:Tri) (hQ:Q≠0) (S:Finset F) (P:F→F[X])
  (Ar4:∀ z∈S,triEval Q z (P z)=0):
  S ⊆ Dno Q S ∪ Cw9 Q S P ∪ (factors Q).biUnion (DPD Q S P):=by
 classical
 intro z hz
 by_cases hY0:BFx Q z=0
 ·simp[Dno,hz,hY0]
 obtain ⟨R,hR,hR0⟩:=Mxw Q hQ z (P z) (Ar4 z hz)
 by_cases D24:∃ R'∈factors Q,R'≠R∧triEval R' z (P z)=0
 ·obtain ⟨R',hR',UA,hR'0⟩:=D24
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  simp only[Cw9,Finset.mem_filter]
  exact ⟨hz,hY0,R,Multiset.mem_toFinset.mpr hR,R',hR',UA.symm,hR0,hR'0⟩
 ·push Not at D24
  apply Finset.mem_union_right
  rw[Finset.mem_biUnion]
  refine ⟨R,Multiset.mem_toFinset.mpr hR,?_⟩
  simp only[DPD,Finset.mem_filter]
  refine ⟨hz,hY0,hR0,fun R' hR' h0=>?_⟩
  by_contra UA
  exact D24 R' hR' UA h0
theorem RlB (Q:Tri) (hQ:Q≠0) (S:Finset F) (P:F→F[X])
  (Ar4:∀ z∈S,triEval Q z (P z)=0):
  S.card≤(Dno Q S).card+(Cw9 Q S P).card+
   ∑ R∈factors Q,(DPD Q S P R).card:=by
 classical
 calc
  S.card≤(Dno Q S ∪ Cw9 Q S P ∪ (factors Q).biUnion (DPD Q S P)).card:=
    Finset.card_le_card (S1U Q hQ S P Ar4)
  _≤(Dno Q S ∪ Cw9 Q S P).card+((factors Q).biUnion (DPD Q S P)).card:=
    Finset.card_union_le _ _
  _≤(Dno Q S).card+(Cw9 Q S P).card+
     ∑ R∈factors Q,(DPD Q S P R).card:=by
    gcongr
    ·exact Finset.card_union_le _ _
    ·exact Finset.card_biUnion_le
noncomputable def SyD (z:F):Tri→+*Polynomial (Polynomial F):=
 Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.evalRingHom z))
omit [DecidableEq F] [NormalizationMonoid F] in
lemma IDx (z:F) (G:Tri):SyD z G=BFx G z:=rfl
theorem RlI (Q:Tri) (S:Finset F) (P:F→F[X])
  (R:Tri) (hR:R∈factors Q) (h0:R.natDegree=0):DPD Q S P R=∅:=by
 classical
 apply Finset.eq_empty_of_forall_notMem
 intro z hz
 simp only[DPD,Finset.mem_filter] at hz
 obtain ⟨_,hY0,hRz,_⟩:=hz
 apply hY0
 have hRC:R=C (R.coeff 0):=eq_C_of_natDegree_eq_zero h0
 have Gcf:BFx R z=0:=by
  have:triEval R z (P z)=Polynomial.map (Polynomial.evalRingHom z) (R.coeff 0):=by
   rw[hRC]
   simp[triEval,BFx]
  rw[this] at hRz
  rw[hRC]
  simp[BFx,hRz]
 have AuL:R∣Q:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (α:=Tri)
  (Multiset.mem_toFinset.mp hR)
 obtain ⟨c,hc⟩:=AuL
 rw[hc,← IDx,map_mul,IDx,Gcf,zero_mul]
theorem Jr6 (φ:Tri→ℕ) (hφ:∀ G H:Tri,G≠0→H≠0→φ (G*H)=φ G+φ H)
  (Q:Tri) (hQ:Q≠0):∑ R∈factors Q,φ R≤φ Q:=by
 classical
 have UA:∀ R∈factors Q,R≠0:=fun R hR=>
  (UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R
   (Multiset.mem_toFinset.mp hR)).ne_zero
 have BCl:∀ s:Finset Tri,(∀ R∈s,R≠0)→
   s.prod id≠0∧φ (s.prod id)=∑ R∈s,φ R+φ 1:=by
  intro s hs
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert a s ha ih=>
    have ih':=ih (fun R hR=>hs R (Finset.mem_insert_of_mem hR))
    have ha0:=hs a (Finset.mem_insert_self a s)
    rw[Finset.prod_insert ha,Finset.sum_insert ha,id,hφ _ _ ha0 ih'.1,ih'.2]
    exact ⟨mul_ne_zero ha0 ih'.1,by ring⟩
 have AuL:(factors Q).prod id∣Q:=by
  have Ln:=Multiset.toFinset_prod_dvd_prod
   (UniqueFactorizationMonoid.normalizedFactors (α:=Tri) Q)
  exact Ln.trans (UniqueFactorizationMonoid.prod_normalizedFactors (α:=Tri) hQ).dvd
 obtain ⟨c,hc⟩:=AuL
 have hc0:c≠0:=by
  rintro rfl
  exact hQ (by simpa using hc)
 obtain ⟨hp0,hpφ⟩:=BCl (factors Q) UA
 have Lw:φ Q=∑ R∈factors Q,φ R+φ 1+φ c:=by
  conv_lhs=>rw[hc]
  rw[hφ _ _ hp0 hc0,hpφ]
 omega
theorem Jr8 (Q:Tri) (hQ:Q≠0):
  ∑ R∈factors Q,R.natDegree≤Q.natDegree:=
 Jr6 _ (fun _ _ hG hH=>natDegree_mul hG hH) Q hQ
theorem S1c (Q:Tri) (hQ:Q≠0) (k:ℕ):
  ∑ R∈factors Q,ucT.Weighted.Vi R k≤
   ucT.Weighted.Vi Q k:=
 Jr6 _ (fun G H hG hH=>ucT.Weighted.uwM G H k hG hH) Q hQ
theorem LJS (Q:Tri) (hQ:Q≠0) (k:ℕ):
  ∑ R∈factors Q,ucT.YZ.uiM R k≤ucT.YZ.uiM Q k:=
 Jr6 _ (fun G H hG hH=>ucT.YZ.M69 G H k hG hH) Q hQ
