-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart155
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertPolynomial
import ArkLib.ToMathlib.RingTheory.MvPolynomial.MonomialMap
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace dZX.dZY
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1200000
noncomputable section
open K1 (I K p node)
open a6C (L FX Seeds Shape Jet Equation a7X triangle)
open dZW (ftJ SeedField dZ0 dZR kfk l3Y l6k l67 d0b kfX kbG kfL l4Y ke9)
open Polynomial MvPolynomial
open scoped Polynomial BigOperators
abbrev dZ1:=MvPolynomial (Fin 3) (Polynomial ftJ)
abbrev fuu:=MvPolynomial (Fin 3) (Polynomial SeedField)
abbrev kbT(F:Type) [CommSemiring F]:=
 MvPolynomial (Fin 3) (Polynomial (kbE.Seed F))
abbrev ftH(R:Type) [CommSemiring R]:=MvPolynomial (Fin 3) (Polynomial R)
def hasse2{R:Type*} [CommSemiring R](f:Polynomial R):Polynomial R:=
 Polynomial.hasseDeriv 2 f
theorem kdJ{R:Type*} [CommSemiring R](f g:Polynomial R):
  hasse2 (f+g)=hasse2 f+hasse2 g:=
 map_add (Polynomial.hasseDeriv 2) f g
theorem kdH{R:Type*} [CommSemiring R](a:R):
  hasse2 (Polynomial.C a)=0:=by
 unfold hasse2
 ext n
 rw[Polynomial.hasseDeriv_coeff,Polynomial.coeff_zero,Polynomial.coeff_C]
 have hne:n+2≠0:=by omega
 simp[hne]
theorem kdI{R:Type*} [CommSemiring R]:
  hasse2 (Polynomial.X (R:=R))=0:=by
 unfold hasse2
 ext n
 rw[Polynomial.hasseDeriv_coeff,Polynomial.coeff_zero,Polynomial.coeff_X]
 have hne:n+2≠1:=by omega
 simp[hne]
theorem kdL{R:Type*} [CommSemiring R](f g:Polynomial R):
  hasse2 (f*g)=f*hasse2 g+f.derivative*g.derivative+hasse2 f*g:=by
 unfold hasse2
 rw[Polynomial.hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceSub,
  Polynomial.hasseDeriv_zero,Polynomial.hasseDeriv_one,LinearMap.id_apply]
theorem kdK{R S:Type*} [CommSemiring R][CommSemiring S](φ:R →+* S)
  (f:Polynomial R):
  hasse2 (f.map φ)=(hasse2 f).map φ:=by
 unfold hasse2
 ext n
 simp[Polynomial.hasseDeriv_coeff,Polynomial.coeff_map]
def ftU(e:Fin 3 →₀ ℕ):ℕ:=e 0+e 1+e 2
def ft0(e:Fin 3 →₀ ℕ):ℕ:=e 1+2*e 2
def ftM(P:dZ1)(e:Fin 3 →₀ ℕ)(a:ℕ)(u:Fin 2 →₀ ℕ):L:=
 ((P.coeff e).coeff a).coeff u
theorem mjk(e:Fin 3 →₀ ℕ)(a:ℕ)(u:Fin 2 →₀ ℕ):
  ftM 0 e a u=0:=by
 simp[ftM]
theorem ftN(P Q:dZ1)(e:Fin 3 →₀ ℕ)(a:ℕ)(u:Fin 2 →₀ ℕ):
  ftM (P+Q) e a u=ftM P e a u+ftM Q e a u:=by
 simp[ftM]
theorem ftO(b:L)(P:dZ1)(e:Fin 3 →₀ ℕ)(a:ℕ)(u:Fin 2 →₀ ℕ):
  ftM (b•P) e a u=b*ftM P e a u:=by
 simp[ftM,smul_eq_mul]
def kdn{R:Type*} [CommRing R](H lift:Polynomial R):
  MvPolynomial (Fin 3) (Polynomial R) →ₐ[Polynomial R] MvPolynomial (Fin 3) (Polynomial R):=
 MvPolynomial.aeval
  ![MvPolynomial.C H*MvPolynomial.X 0+MvPolynomial.C lift,
   MvPolynomial.C H*MvPolynomial.X 1+MvPolynomial.C H.derivative*MvPolynomial.X 0 +
    MvPolynomial.C lift.derivative,
   MvPolynomial.C H*MvPolynomial.X 2+MvPolynomial.C H.derivative*MvPolynomial.X 1 +
    MvPolynomial.C (hasse2 H)*MvPolynomial.X 0+MvPolynomial.C (hasse2 lift)]
def ftL(x r:L):dZ1 →ₐ[L] dZ1:=
 let base:Polynomial ftJ →ₐ[L] Polynomial ftJ:=
  Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L ftJ (Polynomial ftJ))
   (Polynomial.X (R:=ftJ)+Polynomial.C (MvPolynomial.C x))
   (fun _=>Commute.all _ _)
 let ev:dZ1 →ₐ[Polynomial ftJ] dZ1:=
  MvPolynomial.aeval
   ![MvPolynomial.C (Polynomial.C (MvPolynomial.C r))+MvPolynomial.X 0 +
     MvPolynomial.C (Polynomial.X (R:=ftJ))*MvPolynomial.X 1 -
     MvPolynomial.C ((Polynomial.X (R:=ftJ))^2)*MvPolynomial.X 2,
    MvPolynomial.X 1,
    MvPolynomial.X 2]
 (ev.restrictScalars L).comp (MvPolynomial.mapAlgHom (R:=L) base)
def ft7(word:I→ L)(m:ℕ):Submodule L dZ1 where
 carrier:={P | ∀i e a u,a+3*e 0< m →
  ftM (ftL (d0b i) (word i) P) e a u=0}
 zero_mem':=by intro _ _ _ _ _;simp[ftM]
 add_mem':=by
  intro P Q hP hQ i e a u hlt
  rw[map_add,ftN,hP i e a u hlt,hQ i e a u hlt,add_zero]
 smul_mem':=by
  intro b P hP i e a u hlt
  rw[map_smul,ftO,hP i e a u hlt,mul_zero]
def kc7(z:K):ftJ →+* L:=
 (MvPolynomial.aeval (R:=L) (kfX z)).toRingHom
def kc6(P:dZ1)(z:K)(S:Polynomial K):Polynomial L:=
 let base:Polynomial ftJ →+* Polynomial L:=Polynomial.mapRingHom (kc7 z)
 let sL:=a7X S
 MvPolynomial.eval₂Hom base ![sL,sL.derivative,hasse2 sL] P
theorem mjr(P Q:dZ1)(z:K)(S:Polynomial K):
  kc6 (P+Q) z S=kc6 P z S+kc6 Q z S:=
 map_add _ P Q
theorem mjs(P Q:dZ1)(z:K)(S:Polynomial K):
  kc6 (P*Q) z S=kc6 P z S*kc6 Q z S:=
 map_mul _ P Q
theorem mjq(f:Polynomial ftJ)(z:K)(S:Polynomial K):
  kc6 (MvPolynomial.C f) z S=f.map (kc7 z):=by
 simp[kc6]
theorem mjp(f:Polynomial L)(x r:L)(hval:f.eval x=r):
  (Polynomial.X-Polynomial.C x)^3 ∣
   f-Polynomial.C r-(Polynomial.X-Polynomial.C x)*f.derivative +
    (Polynomial.X-Polynomial.C x)^2*hasse2 f:=by
 let g:=f-Polynomial.C r-(Polynomial.X-Polynomial.C x)*f.derivative +
  (Polynomial.X-Polynomial.C x)^2*hasse2 f
 change (Polynomial.X-Polynomial.C x)^3∣g
 have hderiv:Polynomial.taylorAlgHom x f.derivative=(Polynomial.taylorAlgHom x f).derivative:=by
  ext n
  change (Polynomial.taylor x f.derivative).coeff n=(Polynomial.taylor x f).derivative.coeff n
  rw[Polynomial.taylor_coeff,Polynomial.coeff_derivative,Polynomial.taylor_coeff]
  have h1:Polynomial.hasseDeriv n f.derivative =
    ((n+1:ℕ):L)•Polynomial.hasseDeriv (n+1) f:=by
   ext k
   rw[Polynomial.hasseDeriv_coeff,AddMonoidAlgebra.coeff_smul_apply,Polynomial.hasseDeriv_coeff,
    Polynomial.coeff_derivative,smul_eq_mul]
   have hch:(k+n).choose n*(k+n+1)=(n+1)*(k+(n+1)).choose (n+1):=by
    have h:=Nat.choose_mul (n:=k+n+1) (k:=n+1) (s:=1) (by omega)
    simp only[Nat.choose_one_right,Nat.add_sub_cancel] at h
    have hadd:k+(n+1)=k+n+1:=by omega
    rw[hadd]
    linarith
   have hchL:(((k+n).choose n:L)*((k+n+1:ℕ):L)) =
     (((n+1:ℕ):L)*((k+(n+1)).choose (n+1):L)):=by
    rw[←Nat.cast_mul, ←Nat.cast_mul,hch]
   have hidx:k+(n+1)=k+n+1:=by omega
   rw[hidx] at hchL ⊢
   push_cast at hchL ⊢
   linear_combination hchL*f.coeff (k+n+1)
  rw[h1,Polynomial.eval_smul,smul_eq_mul]
  push_cast;ring
 have hh2:Polynomial.taylorAlgHom x (hasse2 f)=hasse2 (Polynomial.taylorAlgHom x f):=by
  ext n
  change (Polynomial.taylor x (hasse2 f)).coeff n=(hasse2 (Polynomial.taylor x f)).coeff n
  rw[Polynomial.taylor_coeff,hasse2,hasse2,Polynomial.hasseDeriv_coeff,Polynomial.taylor_coeff]
  have hcomp:Polynomial.hasseDeriv n (Polynomial.hasseDeriv 2 f) =
    (((n+2).choose 2:ℕ):L)•Polynomial.hasseDeriv (n+2) f:=by
   ext k
   simp only[Polynomial.hasseDeriv_coeff,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
   have hch:(k+n).choose n*(k+n+2).choose 2 =
     (n+2).choose 2*(k+(n+2)).choose (n+2):=by
    have hmul:=Nat.choose_mul (n:=k+n+2) (k:=n+2) (s:=2) (by omega)
    have hsub:k+n+2-2=k+n:=by omega
    have hsub2:n+2-2=n:=by omega
    rw[hsub,hsub2] at hmul
    have hadd:k+(n+2)=k+n+2:=by omega
    rw[hadd]
    linarith
   have hchL:(((k+n).choose n:L)*((k+n+2).choose 2:L)) =
     (((n+2).choose 2:L)*((k+(n+2)).choose (n+2):L)):=by
    rw[←Nat.cast_mul, ←Nat.cast_mul,hch]
   have hadd:k+n+2=k+(n+2):=by omega
   rw[hadd] at hchL ⊢
   linear_combination hchL*f.coeff (k+(n+2))
  rw[hcomp,Polynomial.eval_smul,smul_eq_mul]
 have hshift:Polynomial.taylorAlgHom x g =
   Polynomial.taylorAlgHom x f-Polynomial.C r -
    Polynomial.X*(Polynomial.taylorAlgHom x f).derivative +
    Polynomial.X^2*hasse2 (Polynomial.taylorAlgHom x f):=by
  simp only[g,map_add,map_sub,map_mul,map_pow,hderiv,hh2]
  have hC:Polynomial.taylorAlgHom x (Polynomial.C r)=Polynomial.C r:=Polynomial.taylor_C x r
  have hCx:Polynomial.taylorAlgHom x (Polynomial.C x)=Polynomial.C x:=Polynomial.taylor_C x x
  have hX:Polynomial.taylorAlgHom x Polynomial.X=Polynomial.X+Polynomial.C x:=Polynomial.taylor_X x
  rw[hC,hCx,hX,add_sub_cancel_right]
 have hX3:Polynomial.X^3∣Polynomial.taylorAlgHom x g:=by
  rw[Polynomial.X_pow_dvd_iff]
  intro d hd
  rw[hshift]
  let t:=Polynomial.taylorAlgHom x f
  have ht0:t.coeff 0=r:=by
   change (Polynomial.taylor x f).coeff 0=r
   rw[Polynomial.taylor_coeff_zero,hval]
  have hd_cases:d=0∨d=1∨d=2:=by omega
  rcases hd_cases with rfl | rfl | rfl
  · simp only[Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_zero,
     Polynomial.coeff_X_mul_zero]
    have hsq:(Polynomial.X^2*hasse2 t).coeff 0=0:=by
     rw[Polynomial.coeff_X_pow_mul'];simp
    change t.coeff 0-r-0+(Polynomial.X^2*hasse2 t).coeff 0=0
    rw[ht0,hsq];ring
  · simp only[Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C,
     Polynomial.coeff_X_mul,Polynomial.coeff_derivative]
    have hsq:(Polynomial.X^2*hasse2 t).coeff 1=0:=by
     rw[Polynomial.coeff_X_pow_mul']
     simp
    change t.coeff 1-0-(t.coeff (0+1)*((0:ℕ)+1:L))+(Polynomial.X^2*hasse2 t).coeff 1=0
    rw[hsq]
    simp
  · simp only[Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C,
     Polynomial.coeff_X_mul,Polynomial.coeff_derivative]
    have hsq:(Polynomial.X^2*hasse2 t).coeff 2=(hasse2 t).coeff 0:=by
     simpa using Polynomial.coeff_X_pow_mul (hasse2 t) 2 0
    change t.coeff 2-0-(t.coeff (1+1)*((1:ℕ)+1:L))+(Polynomial.X^2*hasse2 t).coeff 2=0
    rw[hsq,hasse2,Polynomial.hasseDeriv_coeff]
    norm_num
    ring
 obtain⟨q,hq⟩:=hX3
 refine⟨Polynomial.taylorAlgHom (-x) q, ?_⟩
 have hback:=congrArg (Polynomial.taylorAlgHom (-x)) hq
 have hcancel:Polynomial.taylorAlgHom (-x) (Polynomial.taylorAlgHom x g)=g:=by
  change Polynomial.taylor (-x) (Polynomial.taylor x g)=g
  rw[Polynomial.taylor_taylor,neg_add_cancel,Polynomial.taylor_zero]
 rw[hcancel,map_mul,map_pow] at hback
 have hXneg:Polynomial.taylorAlgHom (-x) Polynomial.X=Polynomial.X-Polynomial.C x:=by
  change Polynomial.taylor (-x) Polynomial.X=_
  rw[Polynomial.taylor_X,map_neg,sub_eq_add_neg]
 rw[hXneg] at hback
 exact hback
def mjv(f:ftJ →ₗ[L] ftJ)(p:Polynomial ftJ):Polynomial ftJ:=
 ∑a∈p.support,Polynomial.monomial a (f (p.coeff a))
theorem mjm(f:ftJ →ₗ[L] ftJ)(p:Polynomial ftJ)(a:ℕ):
  (mjv f p).coeff a=f (p.coeff a):=by
 unfold mjv
 rw[Polynomial.finsetSum_coeff]
 by_cases ha:a∈p.support
 · rw[Finset.sum_eq_single a]
   · simp
   · intro b _ hne;simp[Polynomial.coeff_monomial,hne]
   · intro h;exact(h ha).elim
 · rw[Finset.sum_eq_zero]
   · rw[Polynomial.notMem_support_iff.mp ha,map_zero]
   · intro b hb;simp[Polynomial.coeff_monomial,show b≠a from fun h=>ha (h ▸ hb)]
def mju(f:ftJ →ₗ[L] ftJ):Polynomial ftJ →ₗ[L] Polynomial ftJ where
 toFun:=mjv f
 map_add' p q:=by
  apply Polynomial.ext;intro a
  rw[Polynomial.coeff_add,mjm,mjm,mjm,
   Polynomial.coeff_add,map_add]
 map_smul' c p:=by
  apply Polynomial.ext;intro a
  simp only[RingHom.id_apply,AddMonoidAlgebra.coeff_smul_apply,mjm,map_smul]
theorem mjl(f:ftJ →ₗ[L] ftJ)(p:Polynomial ftJ)(a:ℕ):
  (mju f p).coeff a=f (p.coeff a):=mjm f p a
def mjx(f:Polynomial ftJ →ₗ[L] Polynomial ftJ)(P:dZ1):dZ1:=
 ∑e∈P.support,MvPolynomial.monomial e (f (P.coeff e))
theorem mjo(f:Polynomial ftJ →ₗ[L] Polynomial ftJ)
  (P:dZ1)(e:Fin 3 →₀ ℕ):
  (mjx f P).coeff e=f (P.coeff e):=by
 unfold mjx
 rw[MvPolynomial.coeff_sum]
 by_cases he:e∈P.support
 · rw[Finset.sum_eq_single e]
   · simp
   · intro d _ hne;simp[MvPolynomial.coeff_monomial,hne]
   · intro h;exact(h he).elim
 · rw[Finset.sum_eq_zero]
   · rw[MvPolynomial.notMem_support_iff.mp he,map_zero]
   · intro d hd;simp[MvPolynomial.coeff_monomial,show d≠e from fun h=>he (h ▸ hd)]
def mjw(f:Polynomial ftJ →ₗ[L] Polynomial ftJ):dZ1 →ₗ[L] dZ1 where
 toFun:=mjx f
 map_add' P Q:=by
  apply MvPolynomial.ext;intro e
  rw[MvPolynomial.coeff_add,mjo,mjo,
   mjo,MvPolynomial.coeff_add,map_add]
 map_smul' c P:=by
  apply MvPolynomial.ext;intro e
  simp only[RingHom.id_apply,MvPolynomial.coeff_smul,mjo,map_smul]
theorem mjn(f:Polynomial ftJ →ₗ[L] Polynomial ftJ)
  (P:dZ1)(e:Fin 3 →₀ ℕ):
  (mjw f P).coeff e=f (P.coeff e):=mjo f P e
def kgc(i:Fin 2)(r:ℕ):dZ1 →ₗ[L] dZ1:=
 mjw (mju (kbD.kfS (R:=L) i r))
theorem kco(i:Fin 2)(r:ℕ)(P:dZ1)(e:Fin 3 →₀ ℕ)(a:ℕ)
  (u:Fin 2 →₀ ℕ):
  ftM (kgc i r P) e a u =
   ((kbD.kfS (R:=L) i r ((P.coeff e).coeff a))).coeff u:=by
 simp only[ftM,kgc,mjn,mjl]
theorem kfT(i:Fin 2)(r:ℕ)(P:ftJ)(u:Fin 2 →₀ ℕ):
  (kbD.kfS (R:=L) i r P).coeff u =
   ((u i+r).choose r:L)*P.coeff (u+Finsupp.single i r):=by
 rw[kbD.kfS]
 change ((kbD.translation i P).coeff r).coeff u=_
 rw[P.as_sum,map_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
 have hterm:∀v∈P.support,
   ((kbD.translation i (MvPolynomial.monomial v (P.coeff v))).coeff r).coeff u =
    if v=u+Finsupp.single i r then ((u i+r).choose r:L)*P.coeff v else 0:=by
  intro v _
  have htr:kbD.translation i (MvPolynomial.monomial v (P.coeff v)) =
    Polynomial.C (MvPolynomial.monomial (v-Finsupp.single i (v i)) (P.coeff v)) *
     (Polynomial.C (MvPolynomial.X i)+Polynomial.X)^(v i):=by
   rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro j;simp),
    Fin.prod_univ_two]
   have hC:kbD.translation i (MvPolynomial.C (P.coeff v)) =
     Polynomial.C (MvPolynomial.C (P.coeff v)):=by
    simp[kbD.translation]
   fin_cases i
   · have hsub:MvPolynomial.monomial (v-Finsupp.single (0:Fin 2) (v 0)) (P.coeff v) =
       MvPolynomial.C (P.coeff v)*MvPolynomial.X 1^(v 1):=by
      rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by intro j;simp),Fin.prod_univ_two]
      simp
     change kbD.translation (0:Fin 2) (MvPolynomial.C (P.coeff v)) *
       kbD.translation (0:Fin 2) (MvPolynomial.X 0^v 0*MvPolynomial.X 1^v 1) =
      Polynomial.C (MvPolynomial.monomial (v-Finsupp.single (0:Fin 2) (v 0)) (P.coeff v)) *
       (Polynomial.C (MvPolynomial.X 0)+Polynomial.X)^v 0
     rw[hsub,map_mul,map_pow,map_pow,map_mul,map_pow]
     simp only[kbD.translation,MvPolynomial.aeval_C,MvPolynomial.aeval_X,ite_true]
     have h10:((1:Fin 2)=0)=False:=by decide
     simp only[h10,ite_false,add_zero]
     have halg:algebraMap L (Polynomial ftJ) (P.coeff v) =
       Polynomial.C (MvPolynomial.C (P.coeff v)):=rfl
     rw[halg];ring
   · have hsub:MvPolynomial.monomial (v-Finsupp.single (1:Fin 2) (v 1)) (P.coeff v) =
       MvPolynomial.C (P.coeff v)*MvPolynomial.X 0^(v 0):=by
      rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by intro j;simp),Fin.prod_univ_two]
      simp
     change kbD.translation (1:Fin 2) (MvPolynomial.C (P.coeff v)) *
       kbD.translation (1:Fin 2) (MvPolynomial.X 0^v 0*MvPolynomial.X 1^v 1) =
      Polynomial.C (MvPolynomial.monomial (v-Finsupp.single (1:Fin 2) (v 1)) (P.coeff v)) *
       (Polynomial.C (MvPolynomial.X 1)+Polynomial.X)^v 1
     rw[hsub,map_mul,map_pow,map_pow,map_mul,map_pow]
     simp only[kbD.translation,MvPolynomial.aeval_C,MvPolynomial.aeval_X,ite_true]
     have h01:((0:Fin 2)=1)=False:=by decide
     simp only[h01,ite_false,add_zero]
     have halg:algebraMap L (Polynomial ftJ) (P.coeff v) =
       Polynomial.C (MvPolynomial.C (P.coeff v)):=rfl
     rw[halg];ring
  rw[htr,Polynomial.coeff_C_mul]
  rw[add_comm (Polynomial.C (MvPolynomial.X i)),add_pow,Polynomial.finsetSum_coeff]
  have hbin:(∑m∈Finset.range (v i+1),
    (Polynomial.X^m*Polynomial.C (MvPolynomial.X i)^(v i-m) *
     (((v i).choose m:ℕ):Polynomial ftJ)).coeff r) =
    if r≤v i then MvPolynomial.X i^(v i-r)*((v i).choose r:ftJ) else 0:=by
   split_ifs with hle
   · rw[Finset.sum_eq_single r]
     · rw[←map_pow Polynomial.C, ←Polynomial.C_eq_natCast,mul_assoc, ←map_mul Polynomial.C,
        Polynomial.coeff_X_pow_mul']
       rw[if_pos le_rfl,Nat.sub_self,Polynomial.coeff_C_zero]
     · intro m _ hne
       rw[←map_pow Polynomial.C, ←Polynomial.C_eq_natCast,mul_assoc, ←map_mul Polynomial.C,
        Polynomial.coeff_X_pow_mul']
       split_ifs with hmr
       · have h0:r-m≠0:=by omega
         rw[Polynomial.coeff_C,if_neg h0]
       · rfl
     · intro h;exact(h (Finset.mem_range.mpr (by omega))).elim
   · apply Finset.sum_eq_zero
     intro m hm
     have hlt:m<r:=by
      have:=Finset.mem_range.mp hm;omega
     rw[←map_pow Polynomial.C, ←Polynomial.C_eq_natCast,mul_assoc, ←map_mul Polynomial.C,
      Polynomial.coeff_X_pow_mul']
     have h0:r-m≠0:=by omega
     split_ifs
     · rw[Polynomial.coeff_C,if_neg h0]
     · rfl
  rw[hbin]
  split_ifs with hle hv hv
  · subst hv
    have hvi:(u+Finsupp.single i r) i=u i+r:=by simp
    rw[hvi,Nat.add_sub_cancel, ←mul_assoc]
    have hmon:MvPolynomial.monomial (u+Finsupp.single i r-Finsupp.single i (u i+r))
       (P.coeff (u+Finsupp.single i r))*MvPolynomial.X i^u i =
      MvPolynomial.monomial u (P.coeff (u+Finsupp.single i r)):=by
     rw[MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,mul_one]
     apply congrArg (fun d=>MvPolynomial.monomial d (P.coeff (u+Finsupp.single i r)))
     ext j
     fin_cases i<;>fin_cases j<;>simp<;>omega
    rw[hmon, ←MvPolynomial.C_eq_natCast,mul_comm _ (MvPolynomial.C _),
     MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial]
    simp
  · rw[←mul_assoc,MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,
     mul_one, ←MvPolynomial.C_eq_natCast,mul_comm _ (MvPolynomial.C _),
     MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial]
    have hne:v-Finsupp.single i (v i)+Finsupp.single i (v i-r)≠u:=by
     intro heq
     apply hv
     ext j
     have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f j) heq
     fin_cases i<;>fin_cases j<;>dsimp at hle hj ⊢<;>simp at hj ⊢<;>omega
    rw[if_neg hne,mul_zero]
  · subst hv
    exfalso;apply hle;simp
  · simp
 rw[Finset.sum_congr rfl hterm]
 by_cases hmem:u+Finsupp.single i r∈P.support
 · rw[Finset.sum_ite_eq' P.support (u+Finsupp.single i r)]
   simp[hmem]
 · rw[Finset.sum_ite_eq' P.support (u+Finsupp.single i r)]
   have hz:P.coeff (u+Finsupp.single i r)=0:=MvPolynomial.notMem_support_iff.mp hmem
   simp[hmem,hz]
theorem kb1(x rL:L)(i:Fin 2)(r:ℕ)(Q:dZ1):
  ftL x rL (kgc i r Q)=kgc i r (ftL x rL Q):=by
 induction Q using MvPolynomial.induction_on' with
 | add P₁ P₂ h₁ h₂=>simp only[map_add,h₁,h₂]
 | monomial e f=>
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂=>simp only[map_add (MvPolynomial.monomial e),map_add,h₁,h₂]
  | monomial a c=>
   have hfac (s:ftJ):MvPolynomial.monomial e (Polynomial.monomial a s) =
     MvPolynomial.C (Polynomial.C s)*MvPolynomial.monomial e (Polynomial.monomial a (1:ftJ)):=by
    rw[MvPolynomial.C_mul_monomial,Polynomial.C_mul_monomial,mul_one]
   have hsh_mon (s:ftJ):
     kgc i r (MvPolynomial.monomial e (Polynomial.monomial a s)) =
      MvPolynomial.monomial e (Polynomial.monomial a (kbD.kfS i r s)):=by
    apply MvPolynomial.ext;intro e'
    apply Polynomial.ext;intro a'
    rw[kgc,mjn,mjl,
     MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
    split_ifs
    · simp only[Polynomial.coeff_monomial,Finsupp.single_apply];split_ifs<;>simp
    · simp
   have hsh_mul_L (s:ftJ) (M:dZ1)
     (hM:∀e' a', ∃c':L,(M.coeff e').coeff a'=MvPolynomial.C c'):
     kgc i r (MvPolynomial.C (Polynomial.C s)*M) =
      MvPolynomial.C (Polynomial.C (kbD.kfS i r s))*M:=by
    apply MvPolynomial.ext;intro e'
    apply Polynomial.ext;intro a'
    rw[kgc,mjn,mjl,MvPolynomial.coeff_C_mul,
     MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]
    obtain⟨c',hc'⟩:=hM e' a'
    rw[hc',mul_comm s, ←MvPolynomial.smul_eq_C_mul,map_smul,MvPolynomial.smul_eq_C_mul,mul_comm]
   have hat_C (s:ftJ):
     ftL x rL (MvPolynomial.C (Polynomial.C s))=MvPolynomial.C (Polynomial.C s):=by
    simp[ftL]
   let M:=ftL x rL (MvPolynomial.monomial e (Polynomial.monomial a (1:ftJ)))
   have hM_const:∀e' a', ∃c':L,(M.coeff e').coeff a'=MvPolynomial.C c':=by
    let emb:MvPolynomial (Fin 3) (Polynomial L) →+* dZ1:=
     MvPolynomial.map (Polynomial.mapRingHom MvPolynomial.C)
    have hM_mem:∃M0:MvPolynomial (Fin 3) (Polynomial L),emb M0=M:=by
     let baseL:Polynomial L →ₐ[L] Polynomial L:=
      Polynomial.eval₂AlgHom (Algebra.ofId L (Polynomial L)) (Polynomial.X+Polynomial.C x)
       (fun _=>Commute.all _ _)
     let evL:MvPolynomial (Fin 3) (Polynomial L) →ₐ[Polynomial L] MvPolynomial (Fin 3) (Polynomial L):=
      MvPolynomial.aeval
       ![MvPolynomial.C (Polynomial.C rL)+MvPolynomial.X 0 +
         MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
         MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2,
        MvPolynomial.X 1,MvPolynomial.X 2]
     let atL:=(evL.restrictScalars L).comp (MvPolynomial.mapAlgHom (R:=L) baseL)
     refine⟨atL (MvPolynomial.monomial e (Polynomial.monomial a (1:L))), ?_⟩
     have hcomm:emb.comp atL.toRingHom=(ftL x rL).toRingHom.comp emb:=by
      apply MvPolynomial.ringHom_ext
      · intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂=>simp only[map_add,h₁,h₂]
        | monomial k b=>
         simp[emb,atL,ftL,baseL,evL,Polynomial.eval₂_monomial]
      · intro j;fin_cases j<;>simp[emb,atL,ftL,evL]
     have h1:=RingHom.congr_fun hcomm (MvPolynomial.monomial e (Polynomial.monomial a (1:L)))
     simpa[emb,M] using h1
    obtain⟨M0,hM0⟩:=hM_mem
    intro e' a'
    refine⟨(M0.coeff e').coeff a', ?_⟩
    rw[←hM0]
    simp[emb,MvPolynomial.coeff_map,Polynomial.coeff_map]
   rw[hsh_mon,hfac (kbD.kfS i r c),hfac c,map_mul,map_mul,hat_C,hat_C,
    hsh_mul_L c M hM_const]
end
end dZX.dZY
namespace dRo.dTh
set_option autoImplicit false
open Polynomial MvPolynomial
open K1 (K)
open a6C (L a7X)
open dZX.dZY (hasse2)
abbrev bb9:ℕ:=2130706433
def mji(d t u a:ℕ):Set (Fin 4 →₀ ℕ):=
 {m | m 0+m 1+m 2≤d∧m 1+m 2≤t∧m 2≤u∧m 3≤a}
def mjj(d t u:ℕ):Set (Fin 3 →₀ ℕ):=
 {m | m 0+m 1+m 2≤d∧m 1+m 2≤t∧m 2≤u}
theorem mjz(d t u a:ℕ):(mji d t u a).Finite:=by
 refine(Finsupp.finite_of_degree_le (d+a)).subset ?_
 intro m hm
 rw[Set.mem_ofPred_eq,Finsupp.degree_eq_sum,Fin.sum_univ_four]
 exact Nat.add_le_add hm.1 hm.2.2.2
instance mjt (d t u a:ℕ):Finite (mji d t u a):=
 (mjz d t u a).to_subtype
theorem mjy(d t u:ℕ):(mjj d t u).Finite:=by
 refine(Finsupp.finite_of_degree_le d).subset ?_
 intro m hm
 rw[Set.mem_ofPred_eq,Finsupp.degree_eq_sum,Fin.sum_univ_three]
 exact hm.1
noncomputable section
abbrev dVZ:=FractionRing (Polynomial L)
abbrev bdH:=MvPolynomial (Fin 4) dVZ
abbrev gdz:=FractionRing (Polynomial dVZ)
abbrev Poly3Z:=MvPolynomial (Fin 3) gdz
def toPoly3Z:bdH →+* Poly3Z:=
 MvPolynomial.eval₂Hom
  (MvPolynomial.C.comp ((algebraMap (Polynomial dVZ) gdz).comp Polynomial.C))
  ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2,
   MvPolynomial.C (algebraMap (Polynomial dVZ) gdz Polynomial.X)]
end
end dRo.dTh
