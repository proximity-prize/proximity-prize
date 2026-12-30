import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import CompPoly.ToMathlib.Polynomial.BivariateMultiplicity
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Perfect
import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
import ProximityPrize.SubmissionBinaryLower.GroupOfP64C7Residual
import ProximityPrize.SubmissionBinaryLower.GroupOfP64Light
set_option Elab.async false
set_option linter.all false
section _Merged_GroupOfScalarSecant6407
section
namespace ProximityPrize.SubmissionBinaryLower
section
noncomputable def triEval {F:Type*} [Field F](Q:Polynomial (Polynomial (Polynomial F)))(z:F)(P:Polynomial F):
  Polynomial F:=
 Polynomial.eval P
  (Polynomial.map (Polynomial.mapRingHom (Polynomial.evalRingHom z)) Q)
end
section
open Polynomial
section DerivX
variable {A:Type*} [CommRing A]
noncomputable def dXPoly (f:Polynomial (Polynomial A)):Polynomial (Polynomial A):=
 ∑ j∈f.support,Polynomial.monomial j (Polynomial.derivative (f.coeff j))
@[simp] theorem coeff_dXPoly (f:Polynomial (Polynomial A))(j:ℕ):
  (dXPoly f).coeff j=Polynomial.derivative (f.coeff j):=by
 classical
 simp only[dXPoly,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
 by_cases hj:j∈f.support
 .rw[Finset.sum_eq_single j]
  .simp
  .intro b _ hb
   simp[hb]
  .intro h
   exact absurd hj h
 .rw[Finset.sum_eq_zero]
  .rw[Polynomial.notMem_support_iff.mp hj,Polynomial.derivative_zero]
  .intro b hb
   have:b≠j:=fun h=> hj (h ▸ hb)
   simp[this]
end DerivX
section Twist
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
noncomputable def sqrtF:F →+* F:=((frobeniusEquiv F 2).symm:F ≃+* F).toRingHom
@[simp] theorem sqrtF_sq (x:F):sqrtF x^2=x:=by
 have h:=frobenius_apply_frobeniusEquiv_symm F 2 x;rw[frobenius_def] at h;exact h
lemma uAmT:Function.Injective (sqrtF:F->F):=
 (frobeniusEquiv F 2).symm.injective
noncomputable def mapYCoeffs {A:Type*} [CommRing A](g:A→A)(f:Polynomial A):Polynomial A:=
 ∑ j∈f.support,Polynomial.monomial j (g (f.coeff j))
lemma uBeD {A:Type*} [CommRing A](g:A→A)(c:g 0=0)(f:Polynomial A)(j:ℕ):(mapYCoeffs g f).coeff j=g (f.coeff j):=by
 classical
 simp only[mapYCoeffs,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
 by_cases a:j∈f.support
 .rw[Finset.sum_eq_single j]
  .simp
  .intro b _ hb
   simp[hb]
  .intro h
   exact absurd a h
 .rw[Finset.sum_eq_zero]
  .rw[Polynomial.notMem_support_iff.mp a,c]
  .intro b hb
   have:b≠j:=fun h=> a (h ▸ hb)
   simp[this]
noncomputable def frobLift:
  Polynomial (Polynomial (Polynomial F)) →+* Polynomial (Polynomial (Polynomial F)):=
 (Polynomial.expand (Polynomial (Polynomial F)) 2).toRingHom.comp
  ((Polynomial.mapRingHom (Polynomial.expand (Polynomial F) 2).toRingHom).comp
   (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (frobenius F 2)))))
noncomputable def twistPoly (R:Polynomial (Polynomial (Polynomial F))):
  Polynomial (Polynomial (Polynomial F)):=
 (mapYCoeffs (Polynomial.contract 2) (Polynomial.contract 2 R)).map
  (Polynomial.mapRingHom (Polynomial.mapRingHom sqrtF))
lemma uAFJ (A:Polynomial (Polynomial (Polynomial F))):
  frobLift A=Polynomial.expand (Polynomial (Polynomial F)) 2
   ((A.map (Polynomial.mapRingHom (Polynomial.mapRingHom (frobenius F 2)))).map
    (Polynomial.expand (Polynomial F) 2).toRingHom):=by
 simp only[frobLift,RingHom.comp_apply,Polynomial.coe_mapRingHom]
 rfl
lemma uATd (R:Polynomial (Polynomial (Polynomial F)))(f:R.derivative=0)(e:dXPoly R=0):
  frobLift (twistPoly R)=R:=by
 have d:(frobenius F 2).comp (sqrtF:F →+* F)=RingHom.id F:=by
  ext x;exact frobenius_apply_frobeniusEquiv_symm F 2 x
 have h2:(Polynomial.mapRingHom (frobenius F 2)).comp
   (Polynomial.mapRingHom (sqrtF:F →+* F))=RingHom.id _:=by
  rw[Polynomial.mapRingHom_comp,d,Polynomial.mapRingHom_id]
 have b:(Polynomial.mapRingHom (Polynomial.mapRingHom (frobenius F 2))).comp
   (Polynomial.mapRingHom (Polynomial.mapRingHom (sqrtF:F →+* F))) =
   RingHom.id _:=by
  rw[Polynomial.mapRingHom_comp,h2,Polynomial.mapRingHom_id]
 have c:(mapYCoeffs (Polynomial.contract 2) (Polynomial.contract 2 R)).map
   (Polynomial.expand (Polynomial F) 2).toRingHom=Polynomial.contract 2 R:=by
  refine Polynomial.ext_iff.2 fun j=> ?_
  rw[Polynomial.coeff_map,uBeD _ (by ext n;rw[Polynomial.coeff_contract (by norm_num)];simp)]
  have g:Polynomial.derivative ((Polynomial.contract 2 R).coeff j)=0:=by
   rw[Polynomial.coeff_contract (by norm_num)]
   rw[<- coeff_dXPoly,e,Polynomial.coeff_zero]
  exact Polynomial.expand_contract 2 g (by norm_num)
 have a:((mapYCoeffs (Polynomial.contract 2) (Polynomial.contract 2 R)).map
   (Polynomial.mapRingHom (Polynomial.mapRingHom (sqrtF:F →+* F)))).map
    (Polynomial.mapRingHom (Polynomial.mapRingHom (frobenius F 2))) =
   mapYCoeffs (Polynomial.contract 2) (Polynomial.contract 2 R):=by
  rw[Polynomial.map_map,b,Polynomial.map_id]
 rw[uAFJ];unfold twistPoly;rw[a,c];exact Polynomial.expand_contract 2 f (by norm_num)
lemma uCA1 (B:Polynomial (Polynomial F))(Q:Polynomial F):
  (B.map (frobenius (Polynomial F) 2)).eval (Q^2)=(B.eval Q)^2:=by
 calc
  (B.map (frobenius (Polynomial F) 2)).eval (Q^2) =
    B.eval₂ ((frobenius (Polynomial F) 2).comp (RingHom.id _))
     (frobenius (Polynomial F) 2 Q):=by
    rw[Polynomial.eval_map,frobenius_def]
    rfl
  _=frobenius (Polynomial F) 2 (B.eval₂ (RingHom.id _) Q):=
    (Polynomial.hom_eval₂ B (RingHom.id _) (frobenius (Polynomial F) 2) Q).symm
  _=(B.eval Q)^2:=by
    rw[frobenius_def]
    rfl
lemma uAm2 (A:Polynomial (Polynomial (Polynomial F)))(t:F)(P:Polynomial F):
  triEval (frobLift A) (t^2) P=(triEval A t P)^2:=by
 have a:((Polynomial.mapRingHom (Polynomial.evalRingHom (t^2))).comp
   (Polynomial.expand (Polynomial F) 2).toRingHom).comp
    (Polynomial.mapRingHom (Polynomial.mapRingHom (frobenius F 2))) =
   (frobenius (Polynomial F) 2).comp
    (Polynomial.mapRingHom (Polynomial.evalRingHom t)):=by
  apply Polynomial.ringHom_ext
  .intro b
   simp only[RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_C,
    AlgHom.toRingHom_eq_coe,RingHom.coe_coe,Polynomial.expand_C,
    Polynomial.coe_evalRingHom,frobenius_def,<- Polynomial.C_pow]
   congr 1;have h:=Polynomial.hom_eval₂ b (RingHom.id F) (frobenius F 2) t;rw[Polynomial.eval_map];simp only[frobenius_def] at h;rw[show (frobenius F 2).comp (RingHom.id F)=frobenius F 2 from rfl] at h;rw[show Polynomial.eval t b=Polynomial.eval₂ (RingHom.id F) t b from rfl,h]
  .simp[frobenius_def]
 unfold triEval
 rw[uAFJ,Polynomial.map_expand,Polynomial.expand_eval,Polynomial.map_map,
  Polynomial.map_map,a,<- Polynomial.map_map]
 exact uCA1 _ P
lemma uAGc (A:Polynomial (Polynomial (Polynomial F))):
  (frobLift A).natDegree=A.natDegree*2:=by
 rw[uAFJ,Polynomial.natDegree_expand];congr 1;rw[Polynomial.natDegree_map_eq_of_injective,Polynomial.natDegree_map_eq_of_injective]
 .exact Polynomial.map_injective _ (Polynomial.map_injective _ (frobenius_inj F 2))
 .exact Polynomial.expand_injective (by norm_num)
lemma uBd7 (A:Polynomial (Polynomial (Polynomial F)))(j a:ℕ):
  ((frobLift A).coeff (j*2)).coeff (a*2) =
   ((A.coeff j).coeff a).map (frobenius F 2):=by
 rw[uAFJ,Polynomial.coeff_expand_mul (by norm_num),Polynomial.coeff_map,
  Polynomial.coeff_map]
 simp only[AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
 rw[Polynomial.coeff_expand_mul (by norm_num),Polynomial.coe_mapRingHom,
  Polynomial.coeff_map]
 rfl
lemma uA0L (A:Polynomial (Polynomial (Polynomial F)))(h:IsUnit (frobLift A)):IsUnit A:=by
 have h0:A.natDegree=0:=by
  have:=Polynomial.natDegree_eq_zero_of_isUnit h;rw[uAGc] at this;omega
 rw[Polynomial.eq_C_of_natDegree_eq_zero h0] at h ⊢;rw[Polynomial.isUnit_C]
 set a₀:=A.coeff 0
 have h1:IsUnit ((a₀.map (Polynomial.mapRingHom (frobenius F 2))).map
   (Polynomial.expand F 2).toRingHom |> fun x=> Polynomial.expand (Polynomial F) 2
    (a₀.map (Polynomial.mapRingHom (frobenius F 2)))):=by
  simpa [uAFJ] using h
 have a:IsUnit (Polynomial.expand (Polynomial F) 2
   (a₀.map (Polynomial.mapRingHom (frobenius F 2)))):=h1
 have c:=Polynomial.natDegree_eq_zero_of_isUnit a
 rw[Polynomial.natDegree_expand,Polynomial.natDegree_map_eq_of_injective
  (Polynomial.map_injective _ (frobenius_inj F 2))] at c
 have d:a₀.natDegree=0:=by omega
 rw[Polynomial.eq_C_of_natDegree_eq_zero d] at a ⊢;rw[Polynomial.isUnit_C]
 set b₀:=a₀.coeff 0
 have h2:IsUnit (b₀.map (frobenius F 2)):=by
  simpa [Polynomial.isUnit_C] using a
 have b:=Polynomial.natDegree_eq_zero_of_isUnit h2;rw[Polynomial.natDegree_map_eq_of_injective (frobenius_inj F 2)] at b;rw[Polynomial.eq_C_of_natDegree_eq_zero b] at h2 ⊢;rw[Polynomial.isUnit_C];rw[Polynomial.map_C,Polynomial.isUnit_C] at h2;rw[isUnit_iff_ne_zero] at h2 ⊢;intro e;apply h2;rw[e,map_zero]
lemma uAha (R:Polynomial (Polynomial (Polynomial F)))(c:Irreducible R)(f:R.derivative=0)(e:dXPoly R=0):
  Irreducible (twistPoly R):=by
 have d:=uATd R f e;refine ⟨?_,?_⟩
 .intro g
  apply c.not_isUnit;rw[<- d];exact g.map frobLift
 .intro a b hab
  have h:=c.isUnit_or_isUnit (show R=frobLift a*frobLift b by
   rw[<- d,hab,map_mul])
  rcases h with h | h
  .exact Or.inl (uA0L a h)
  .exact Or.inr (uA0L b h)
end Twist
end
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAnn
open Polynomial ubi ubw
set_option maxHeartbeats 1000000
variable {K:Type*} [Field K] [CharP K 2]
lemma uAuP (F:ContactPoly K)(a:F.natDegree<=1)(P:K[X]):
  evalContact F P=(F.coeff 0).eval P+(F.coeff 1).eval P*P.derivative:=by
 have e:F=C (F.coeff 0)+C (F.coeff 1)*(Polynomial.X:ContactPoly K):=by
  ext i;rcases i with _|(_|i)
  .simp[coeff_mul_X]
  .simp[coeff_mul_X]
  .rw[coeff_eq_zero_of_natDegree_lt (by omega:F.natDegree < i+2)]
   simp[coeff_mul_X]
 conv=> lhs;rw[e]
 simp[evalContact]
end uAnn
end SubmissionBinaryLower
end ProximityPrize
end
end _Merged_GroupOfScalarSecant6407
namespace ProximityPrize.SubmissionBinaryLower.uAY7
lemma uBGQ (a b c d:ℤ)(N:ℕ):
  6 * ∑ j∈Finset.range N,(a-b*j)*(c-d*j) =
   6*a*c*N-3*(a*d+b*c)*N*(N-1)+b*d*(N-1)*N*(2*N-1):=by
 induction N with
 | zero=> simp
 | succ N ih=>
   rw[Finset.sum_range_succ,mul_add,ih]
   push_cast
   ring
end ProximityPrize.SubmissionBinaryLower.uAY7
section
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAY2
open uwY
lemma uBGN (s q e:ℕ)(f:q*s<=e):
  6*((conditions s q e).card:ℤ) =
   3*s*(s+1)*(e+1)-q*s*(s-1)*(s+1):=by
 rw[uBXS,Nat.cast_sum]
 have d: ∀ b∈Finset.range s,
   (((s-b)*(e+1-q*b):ℕ):ℤ) =
    ((s:ℤ)-1*b)*((e:ℤ)+1-q*b):=by
  intro b hb;have a:b<=s:=Nat.le_of_lt (Finset.mem_range.mp hb);have c:q*b<=e+1:=(Nat.mul_le_mul_left q a).trans (by omega)
  rw[Nat.cast_mul,Nat.cast_sub a,Nat.cast_sub c]
  push_cast
  ring
 rw[Finset.sum_congr rfl d,uAY7.uBGQ];ring
def u40 (s q d μ e:ℕ):ℤ:=
 6*μ*s*e+3*((d:ℤ)-q*μ)*s^2 +
  6*μ*s+3*d*s+3*d*μ^2+3*q*s*μ^2
lemma uA90 (s q d μ e:ℕ)(b:μ<=s)(h:q*s+d<=e):
  6*((conditions s q e).card:ℤ) -
   6*((conditions (s-μ) q (e-d)).card:ℤ)<=u40 s q d μ e:=by
 have c:d<=e:=by omega
 have a:q*(s-μ)<=e-d:=by
  have g:=Nat.mul_le_mul_left q (Nat.sub_le s μ);omega
 rw[uBGN s q e (by omega),uBGN (s-μ) q (e-d) a]
 rw[Nat.cast_sub b,Nat.cast_sub c]
 have hm:(0:ℤ)<=(μ:ℤ)*(μ-1):=by
  cases μ with
  | zero=> norm_num
  | succ μ=>
    rw[Nat.cast_succ,add_sub_cancel_right];positivity
 have i:(0:ℤ)<=(μ:ℤ)*(μ-1)*(3*(e+1)+q*(μ+1)):=
  mul_nonneg hm (by positivity)
 have f:(0:ℤ)<=6*(d:ℤ)*s*μ+3*d*μ +
   (μ:ℤ)*(μ-1)*(3*(e+1)+q*(μ+1)):=by positivity
 apply le_of_sub_nonneg
 convert f using 1<;>unfold u40<;>ring
end uAY2
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoH
open Polynomial ufW ucV ukO uwY ut7
 u9i uAY2
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma uAd7 (R:Tri)(hR:R≠0)(D W q e h d:ℕ)(w:WtLE 0 q 1 d R)(m:d<=e)(x:ι->F)(y:ι->F[X])(o: ∀ i,(y i).natDegree<=q)(s:ι->ℕ)(v:(∑ i,(conditions (s i) q e).card)<(auxiliary D W q e h).card +
   ∑ i,(conditions (s i-lineOrd R (x i) (y i)) q (e-d)).card):
  ∃ (H:Tri)(G:ι->Tri),H≠0 /\
   ucT.Weighted.ubm H D<=W/\H.natDegree<h /\
   WtLE 0 q 1 e H/\∀ i,OrdGE (H+R*G i) (x i) (y i) (s i):=by
 classical
 let C:ι->Finset (ℕ × ℕ × ℕ):=fun i=>
  conditions (s i-lineOrd R (x i) (y i)) q (e-d)
 let T:ι->Finset (ℕ × ℕ × ℕ):=fun i=> conditions (s i) q e
 have k: ∀ i,WtLE 0 q 1 d (lineShift R (x i) (y i)):=
  fun i=> uw4 R (x i) (y i) q d w (o i)
 have t: ∀ i (c:C i->F),
   extr3 (T i) (lineShift R (x i) (y i)*comb3 (C i) c)=0→c=0:=by
  intro i c hc
  apply uBfo (lineShift R (x i) (y i))
   ((u4k R (x i) (y i)).not.mpr hR) (s i) q d (e-d)
   (k i) (C i) (T i) ?_ ?_ ?_ c hc
  .rintro ⟨a,b,l⟩ hp
   exact ((uAGV _ q (e-d) a b l).mp hp).1
  .rintro ⟨a,b,l⟩ hp
   exact ((uAGV _ q (e-d) a b l).mp hp).2
  .intro a b l hab hbl
   apply (uAGV (s i) q e a b l).mpr;exact ⟨hab,by simpa [Nat.add_sub_of_le m] using hbl⟩
 obtain ⟨c,g,hc,hg⟩:=uCBf R (auxiliary D W q e h) C T x y v t;let H:=comb3 (auxiliary D W q e h) c;let f:ι->Tri:=fun i=> comb3 (C i) (g i)
 let G:ι->Tri:=fun i=> shiftHom (-(Polynomial.C (x i))) (-(y i)) (f i)
 have n:H≠0:=by
  intro hz;apply hc;apply uAbB (auxiliary D W q e h);simpa [H] using hz
 have j:=uAZr D W q e h n (u6f (auxiliary D W q e h) c);refine ⟨H,G,n,j.1,j.2.1,j.2.2,?_⟩;intro i
 have r:WtLE 0 q 1 (e-d) (f i):=by
  apply uAnU (u6f (C i) (g i));rintro ⟨a,b,l⟩ hp;simpa using ((uAGV _ q (e-d) a b l).mp hp).2
 have aa:WtLE 0 q 1 e (lineShift R (x i) (y i)*f i):=by
  simpa [Nat.add_sub_of_le m] using (k i).mul r
 have hh:=uCc9 (lineShift H (x i) (y i)+lineShift R (x i) (y i)*f i)
  (s i) q e (weight_add (uw4 H (x i) (y i) q e j.2.2 (o i)) aa) (hg i)
 have p:lineShift (G i) (x i) (y i)=f i:=
  uAlo (Polynomial.C (x i)) (y i) (f i)
 have z:lineShift (H+R*G i) (x i) (y i) =
   lineShift H (x i) (y i)+lineShift R (x i) (y i)*f i:=by
  rw[show lineShift (H+R*G i) (x i) (y i) =
   lineShift H (x i) (y i)+lineShift (R*G i) (x i) (y i) from
   (shiftHom (Polynomial.C (x i)) (y i)).map_add H (R*G i)]
  rw[uA3A,p]
 intro a b hab;rw[z];exact hh a b hab
end uAoH
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace upF
open Polynomial ufW ucV ukO uAY3 uwY
 ut7 uAoH BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.ubm
lemma uwg (R:Tri)(q e:ℕ)(b:WtLE 0 q 1 e R)(j a:ℕ):
  ((R.coeff j).coeff a).natDegree<=e:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr;intro l hl
 by_contra hn
 have h:=b a j l hn;omega
lemma uBAE (R:Tri)(P:F[X])(z:F)(D w:ℕ)(f:wd R D<=w)(e:P.natDegree<=D)(a:derivativeAlong R P z≠0)(ω:ι ↪ F)(y:ι->F[X])(A:Finset ι)(μ:ι->ℕ)(d: ∀ i∈A,OrdGE R (ω i) (y i) (μ i))(b: ∀ i∈A,P.eval (ω i)=(y i).eval z):
  0<=(w:ℤ)-D - ∑ i∈A,((μ i-1:ℕ):ℤ):=by
 classical
 have h:=(uAtB R P z D w f e).resolve_left a
 have c: ∀ i∈A,μ i-1<=(derivativeAlong R P z).rootMultiplicity (ω i):=by
  intro i hi
  apply uAF2 (Polynomial.derivative R) (ω i) z (y i) P (μ i-1)
  .exact uCcs R (ω i) (y i) (μ i) (d i hi)
  .exact b i hi
  .exact a
 have g: ∑ i∈A,(μ i-1)<=(derivativeAlong R P z).natDegree:=by
  calc
   _ <= ∑ i∈A,(derivativeAlong R P z).rootMultiplicity (ω i):=Finset.sum_le_sum c
   _<=_:=uiw.uzU _ ω A
 have j: ∑ i∈A,((μ i-1:ℕ):ℤ)<=(derivativeAlong R P z).natDegree:=by
  exact_mod_cast g
 omega
variable [Fintype ι]
lemma uAeo (R:Tri)(b:Irreducible R)(D w W q e d m:ℕ)(j:wd R D<=w)(a:WtLE 0 q 1 d R)(k:d<=e)(ω:ι ↪ F)(y:ι->F[X])(t: ∀ i,(y i).natDegree<=q)(s:ι->ℕ)(h:(∑ i,(conditions (s i) q e).card)<(auxiliary D W q e R.natDegree).card +
   ∑ i,(conditions (s i-lineOrd R (ω i) (y i)) q (e-d)).card)(S:Finset F)(P:F->F[X])(A:F->Finset ι)(r:F->ℕ)(n: ∀ z∈S,(P z).natDegree<=D)(c: ∀ z∈S,triEval R z (P z)=0)(f: ∀ z∈S,derivativeAlong R (P z) z≠0)(p: ∀ z∈S,r z<=m+1)(l: ∀ z∈S,∀ i∈A z,1<=lineOrd R (ω i) (y i))(g: ∀ z∈S,∀ i∈A z,(P z).eval (ω i)=(y i).eval z)(o: ∀ z∈S,∀ ρ < r z,
   2*(ρ:ℤ)*((w:ℤ)-D - ∑ i∈A z,((lineOrd R (ω i) (y i)-1:ℕ):ℤ)) <
    (∑ i∈A z,(s i:ℤ))-W):
  ∑ z∈S,r z<=(R.natDegree-1)*d+R.natDegree*e:=by
 obtain ⟨H,G,hH,hHw,hHdeg,hHyz,hflat⟩:=
  uAd7 R b.ne_zero D W q e R.natDegree d a k ω y t s h
 have hc:=uAoK.uAmZ R H b hH hHdeg D w W d e m j hHw
  (uwg R q d a) (uwg H q e hHyz)
  ω y (fun i=> lineOrd R (ω i) (y i)) s G S P A r n c f p l
  (fun _ _ i _=> uAGv R (ω i) (y i))
  (fun _ _ i _=> hflat i) g o
 exact hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_right d (by omega)) _)
end upF
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoR
open Polynomial ufW ucV ukO uAQ2 uAQ3
 upF uwY u9l uAY6 BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.ubm
lemma uAmZ (R H:Tri)(aa:Irreducible R)(hH:H≠0)(p:H.natDegree<R.natDegree)(D w W d e m s:ℕ)(ac:wd R D<=w)(ab:wd H D<=W)(t: ∀ j a,((R.coeff j).coeff a).natDegree<=d)(q: ∀ j a,((H.coeff j).coeff a).natDegree<=e)(ω:ι ↪ F)(y:ι->F[X])(μ:ι->ℕ)(i:ι)(x:Residual R H (ω i) (y i) s)(S:Finset F)(P:F->F[X])(A:F->Finset ι)(r:F->ℕ)(hP: ∀ z∈S,(P z).natDegree<=D)(f: ∀ z∈S,triEval R z (P z)=0)(h: ∀ z∈S,derivativeAlong R (P z) z≠0)(o: ∀ z∈S,r z<=m+1)(ad: ∀ z∈S,∀ j∈A z,1<=μ j)(v: ∀ z∈S,∀ j∈A z,OrdGE R (ω j) (y j) (μ j))(k: ∀ z∈S,∀ j∈A z,(P z).eval (ω j)=(y j).eval z)(l: ∀ z∈S,(P z).eval (ω i)≠(y i).eval z)(hb: ∀ z∈S,∀ ρ < r z,
   2*(ρ:ℤ)*((w:ℤ)-D - ∑ j∈A z,((μ j-1:ℕ):ℤ))<(s:ℤ)-W):
  ∑ z∈S,r z<=H.natDegree*d+R.natDegree*e:=by
 classical
 apply uBOo R H aa hH p d e t q S P r m f h o;intro z hz ρ hρ;have n:ρ<=m:=by have:=o z hz;omega
 have hi:i ∉ A z:=fun hi=> l z hz (k z hz i hi)
 let c:ι->ℕ:=fun j=> if j=i then s else 2*ρ*(μ j-1)
 apply uAr0 R H (P z) z D w W m ρ ac ab (hP z hz)
  ω (insert i (A z)) c
 .intro j hj
  rcases Finset.mem_insert.mp hj with he | hj
  .subst j
   simp only[c,if_true]
   exact uDiT R H (ω i) z (P z) (y i) s m ρ x (l z hz)
    (f z hz) n
  .have g:j≠i:=fun he=> hi (he ▸ hj)
   simp only[c,if_neg g]
   simpa only [zero_add] using uBPE R H (ω j) z (P z) (y j) (μ j) 0 m ρ
    (ad z hz j hj) n (v z hz j hj) (fun a b hab=> by omega)
    (k z hz j hj) (f z hz) (h z hz)
 .rw[Finset.sum_insert hi]
  have he: ∑ j∈A z,(c j:ℤ) =
    ∑ j∈A z,(2*(ρ:ℤ)*((μ j-1:ℕ):ℤ)):=by
   apply Finset.sum_congr rfl;intro j hj;have g:j≠i:=fun he=> hi (he ▸ hj)
   simp[c,g]
  rw[he,<- Finset.mul_sum];simp only[c,if_true];have hh:=hb z hz ρ hρ;nlinarith
end uAoR
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower
namespace urO
open uwY uAY2
lemma uCbB (s q d μ e:ℕ)(c:q*s+d<=e):
  6*((conditions s q e).card:ℤ) -
   6*((conditions (s-μ) q (e-d)).card:ℤ)<=u40 s q d μ e:=by
 by_cases g:μ<=s
 .exact uA90 s q d μ e g c
 have a:s<=μ:=by omega
 have b:=uA90 s q d s e le_rfl c
 have f:(conditions (s-μ) q (e-d)).card=0:=by
  simp[conditions,box,Nat.sub_eq_zero_of_le a]
 have hz:(conditions (s-s) q (e-d)).card=0:=by simp[conditions,box]
 rw[f,Nat.cast_zero,mul_zero,sub_zero];rw[hz,Nat.cast_zero,mul_zero,sub_zero] at b;apply b.trans;apply le_of_sub_nonneg
 have h:(0:ℤ)<=((μ:ℤ)-s) *
   (6*s*e+3*d*(μ+s)+3*q*s*μ+6*s):=
  mul_nonneg (sub_nonneg.mpr (by exact_mod_cast a)) (by positivity)
 convert h using 1<;>unfold u40<;>ring
def quadraticCost (q d E σ μ:ℕ):ℤ:=
 6*μ*σ*E+3*((d:ℤ)-q*μ)*σ^2
def linearCost (q d σ μ:ℕ):ℕ:=
 6*μ*σ+3*d*σ+3*q*σ*μ^2
def constantCost (d μ:ℕ):ℕ:=3*d*μ^2
lemma uCbA (T q d E σ μ:ℕ):
  u40 (T*σ) q d μ (T*E) =
   (T:ℤ)^2*quadraticCost q d E σ μ+T*linearCost q d σ μ+constantCost d μ:=by
 unfold u40 quadraticCost linearCost constantCost
 push_cast
 ring
lemma uAuZ (A:ℤ)(L B C T₀:ℕ)(f:A<L):
  ∃ T:ℕ,T₀<=T/\0<T /\
   (T:ℤ)^2*A+T*B+C<(T:ℤ)^2*L:=by
 let T:=T₀+B+C+1
 have d:(0:ℤ)<T:=by dsimp[T];positivity
 have c:(B:ℤ)+C<T:=by dsimp[T];push_cast;omega
 have g:(C:ℤ)<=T*C:=by
  have b:(1:ℤ)<=T:=by omega
  simpa using mul_le_mul_of_nonneg_right b (Nat.cast_nonneg C)
 have e:(T:ℤ)*B+C<T^2:=by
  have h:=mul_lt_mul_of_pos_left c d
  nlinarith
 have a:A+1<=(L:ℤ):=by omega
 refine ⟨T,by dsimp[T];omega,by dsimp[T];omega,?_⟩
 calc
  (T:ℤ)^2*A+T*B+C<T^2*A+T^2:=by linarith
  _=T^2*(A+1):=by ring
  _<=T^2*L:=mul_le_mul_of_nonneg_left a (sq_nonneg _)
lemma uAd8 {ι:Type*} [Fintype ι](D q d h U E T₀:ℕ)(σ μ:ι->ℕ)(n:0<U)(a:0<E)(m: ∀ i,q*σ i<E)(c:(∑ i,quadraticCost q d E (σ i) (μ i))<6*(h:ℤ)*U*E):
  ∃ T:ℕ,T₀<=T/\0<T/\d<=T*E /\
   (∑ i,(conditions (T*σ i) q (T*E)).card) <
    (auxiliary D (T*U) q (T*E) h).card +
     ∑ i,(conditions (T*σ i-μ i) q (T*E-d)).card:=by
 classical
 let A:ℤ:=∑ i,quadraticCost q d E (σ i) (μ i)
 let L:ℕ:=6*h*U*E
 let B:ℕ:=∑ i,linearCost q d (σ i) (μ i)
 let C:ℕ:=∑ i,constantCost d (μ i)
 let K:ℕ:=6*h*h*(D*E+q*U)
 have g:A<(L:ℤ):=by simpa [A,L] using c
 obtain ⟨T,hT,hTpos,hgap⟩:=uAuZ A L (B+K) C
  (T₀+h*D+q*h+d+1) g
 have k:h*D<=T*U:=by
  have b:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt n)
  omega
 have j:q*h<=T*E:=by
  have b:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt a)
  omega
 have l:d<=T*E:=by
  have b:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt a)
  omega
 have he: ∀ i,q*(T*σ i)+d<=T*E:=by
  intro i
  calc
   q*(T*σ i)+d<=q*(T*σ i)+T:=Nat.add_le_add_left (by omega) _
   _=T*(q*σ i+1):=by ring
   _<=T*E:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt (m i))
 have f:(∑ i,u40 (T*σ i) q d (μ i) (T*E)) =
   (T:ℤ)^2*A+T*B+C:=by
  simp only[uCbA,Finset.sum_add_distrib,<- Finset.mul_sum,A,B,C,
   Nat.cast_sum]
 have e:6*(h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ) =
   (T:ℤ)^2*L-T*K+6*q*(h:ℤ)^3*D:=by
  rw[Nat.cast_sub k,Nat.cast_sub j]
  dsimp[L,K]
  push_cast
  ring
 have p:(∑ i,u40 (T*σ i) q d (μ i) (T*E)) <
   6*(h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ):=by
  rw[f,e]
  have r:(0:ℤ)<=6*q*(h:ℤ)^3*D:=by positivity
  push_cast at hgap
  nlinarith
 refine ⟨T,by omega,hTpos,l,?_⟩
 have hn:=Finset.sum_le_sum fun i (_:i∈(Finset.univ:Finset ι))=>
  uCbB (T*σ i) q d (μ i) (T*E) (he i)
 simp only[Finset.sum_sub_distrib,<- Finset.mul_sum] at hn
 have hl:(h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ) <=
   (auxiliary D (T*U) q (T*E) h).card:=by
  exact_mod_cast uAph D (T*U) q (T*E) h
 have o:(∑ i,((conditions (T*σ i) q (T*E)).card:ℤ)) <
   (auxiliary D (T*U) q (T*E) h).card +
    ∑ i,((conditions (T*σ i-μ i) q (T*E-d)).card:ℤ):=by
  linarith
 exact_mod_cast o
end urO
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace umQ
open Polynomial ufW ucV ukO upF urO
 BCHKSSubstitutionVanish
lemma uBFb (n b:ℤ)(C T a ρ:ℕ)(m:0<=n)(j:0<b)(h:0<C)(i:0<T)(f:2*(a:ℤ)*n<=C*b)(e:ρ<T*a):
  2*(ρ:ℤ)*n<T*C*b:=by
 by_cases d:n=0
 .rw[d,mul_zero]
  positivity
 have g:0<n:=by omega
 have c:(ρ:ℤ)<T*a:=by exact_mod_cast e
 have l:=mul_lt_mul_of_pos_right c (show 0<2*n by positivity)
 have k:=mul_le_mul_of_nonneg_left f (Nat.cast_nonneg T);nlinarith
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.ubm
noncomputable def normalDefect (R:Tri)(ω:ι ↪ F)(y:ι->F[X])(A:Finset ι)(w D:ℕ):ℤ:=
 (w:ℤ)-D - ∑ i∈A,((lineOrd R (ω i) (y i)-1:ℕ):ℤ)
def bias (σ:ι->ℕ)(A:Finset ι)(U:ℕ):ℤ:=(∑ i∈A,(σ i:ℤ))-U
lemma uAQD (R:Tri)(t:Irreducible R)(D w q d U E C:ℕ)(g:wd R D<=w)(s:WtLE 0 q 1 d R)(ω:ι ↪ F)(y:ι->F[X])(hy: ∀ i,(y i).natDegree<=q)(σ:ι->ℕ)(hU:0<U)(hE:0<E)(b:0<C)(ab: ∀ i,q*σ i<E)(p:(∑ i,quadraticCost q d E (σ i) (lineOrd R (ω i) (y i))) <
   6*(R.natDegree:ℤ)*U*E)(S:Finset F)(P:F->F[X])(A:F->Finset ι)(a:F->ℕ)(h: ∀ z∈S,(P z).natDegree<=D)(n: ∀ z∈S,triEval R z (P z)=0)(e: ∀ z∈S,derivativeAlong R (P z) z≠0)(aa: ∀ z∈S,∀ i∈A z,1<=lineOrd R (ω i) (y i))(f: ∀ z∈S,∀ i∈A z,(P z).eval (ω i)=(y i).eval z)(hb: ∀ z∈S,0<bias σ (A z) U)(o: ∀ z∈S,2*(a z:ℤ)*normalDefect R ω y (A z) w D <=
   C*bias σ (A z) U):
  ∑ z∈S,a z<=R.natDegree*C*E:=by
 classical
 let μ:ι->ℕ:=fun i=> lineOrd R (ω i) (y i)
 have x: ∀ i,q*(C*σ i)<C*E:=by
  intro i;simpa [Nat.mul_left_comm] using Nat.mul_lt_mul_of_pos_left (ab i) b
 have k:(∑ i,quadraticCost q d (C*E) (C*σ i) (μ i)) <
   6*(R.natDegree:ℤ)*(C*U)*(C*E):=by
  have c: ∀ i,quadraticCost q d (C*E) (C*σ i) (μ i) =
    (C:ℤ)^2*quadraticCost q d E (σ i) (μ i):=by
   intro i;unfold quadraticCost
   push_cast
   ring
  rw[Finset.sum_congr rfl (fun i _=> c i),<- Finset.mul_sum]
  have j:=mul_lt_mul_of_pos_left p (show 0<(C:ℤ)^2 by positivity)
  convert j using 1<;>push_cast<;>ring
 let B:=(R.natDegree-1)*d
 obtain ⟨T,hTB,hT,hde,hdim⟩:=uAd8 D q d R.natDegree
  (C*U) (C*E) (B+1) (fun i=> C*σ i) μ
  (Nat.mul_pos b hU) (Nat.mul_pos b hE) x k
 let m:=T * ∑ z∈S,a z
 have hN: ∀ z∈S,0<=normalDefect R ω y (A z) w D:=by
  intro z hz
  exact uBAE R (P z) z D w g (h z hz) (e z hz) ω y (A z) μ
   (fun i _=> uAGv R (ω i) (y i)) (f z hz)
 have hc:=uAeo R t D w (T*(C*U)) q (T*(C*E)) d m
  g s hde ω y hy (fun i=> T*(C*σ i)) hdim S P A (fun z=> T*a z)
  h n e (fun z hz=> ?_) aa f (fun z hz ρ hρ=> ?_)
 .rw[<- Finset.mul_sum] at hc
  change T*(∑ z∈S,a z)<=B+R.natDegree*(T*(C*E)) at hc;rw[show R.natDegree*(T*(C*E))=T*(R.natDegree*C*E) by ring] at hc
  by_contra hn
  have r:R.natDegree*C*E+1 <= ∑ z∈S,a z:=by omega
  have v:=Nat.mul_le_mul_left T r;rw[Nat.mul_add,Nat.mul_one] at v;omega
 .have l:a z <= ∑ z∈S,a z:=Finset.single_le_sum (fun _ _=> Nat.zero_le _) hz
  have j:=Nat.mul_le_mul_left T l;dsimp[m];omega
 .have c:(∑ i∈A z,((T*(C*σ i):ℕ):ℤ))-(T*(C*U):ℕ) =
    (T:ℤ)*C*bias σ (A z) U:=by
   unfold bias;simp only[Nat.cast_mul,<- Finset.mul_sum];ring
  rw[c]
  exact uBFb (normalDefect R ω y (A z) w D) (bias σ (A z) U)
   C T (a z) ρ (hN z hz) (hb z hz) b hT (o z hz) hρ
end umQ
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoO
open uwY
end uAoO
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uBSM
open Polynomial ufW ucV ukO upF umQ
 uAoO BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.ubm
end uBSM
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoQ
open Polynomial ucV u9l
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma uCBn (R:Tri)(a:Irreducible R)(f:1<=R.natDegree)(x:F)(y:F[X]):
  ∃ (ν:ℕ)(R'':Polynomial (Polynomial F)),ν<=R.natDegree /\
   (lineShift R x y).map (Polynomial.constantCoeff (R:=Polynomial F)) =
    Polynomial.X^ν*R''/\R''.coeff 0≠0:=by
 let Q:=(lineShift R x y).map (Polynomial.constantCoeff (R:=Polynomial F))
 have c:Q=(evalXAt R x).comp (Polynomial.X+Polynomial.C y):=by
  refine Polynomial.ext_iff.2 fun b=> ?_
  simpa [Q,Polynomial.coeff_zero_eq_eval_zero] using uAF9 R x y b
 have d:Q≠0:=by
  rw[c];exact comp_X_add_C_ne_zero_iff.mpr (uAd3 a f x)
 have e:Polynomial.X^Q.natTrailingDegree∣Q:=
  Polynomial.X_pow_dvd_iff.mpr (fun _ hj=> Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj)
 obtain ⟨R'',hR''⟩:=e;refine ⟨Q.natTrailingDegree,R'',?_,hR'',?_⟩
 .exact Q.natTrailingDegree_le_natDegree.trans
   (Polynomial.natDegree_map_le.trans (uAUj R x y))
 .have g:=Polynomial.coeff_natTrailingDegree_ne_zero.mpr d
  have he:=congrArg (fun G:Polynomial (Polynomial F)=> G.coeff Q.natTrailingDegree) hR''
  simp only[Polynomial.coeff_X_pow_mul',le_refl,if_true,Nat.sub_self] at he;rwa [<- he]
end uAoQ
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u9m
def positiveParameter (h q d μ:ℕ):ℕ:=2*h*d/(h-μ)+2*q*h+1
lemma uC8X (h q d μ:ℕ)(a:μ<h):
  2*h*d<(h-μ)*positiveParameter h q d μ:=by
 have b:=Nat.lt_mul_div_succ (2*h*d) (Nat.sub_pos_of_lt a);exact b.trans_le (Nat.mul_le_mul_left _ (by unfold positiveParameter;omega))
lemma uBB5 (h q d μ:ℕ):q*(2*h)<positiveParameter h q d μ:=by
 calc
  q*(2*h)=2*q*h:=by ring
  _<=2*h*d/(h-μ)+2*q*h:=Nat.le_add_left _ _
  _<positiveParameter h q d μ:=Nat.lt_succ_self _
lemma uBB4 (h q d μ:ℕ)(c:0<h)(a:μ<h):
  urO.quadraticCost q d (positiveParameter h q d μ) (2*h) μ <
   6*(h:ℤ)*(h+μ)*positiveParameter h q d μ:=by
 have he:2*(h:ℤ)*d<((h:ℤ)-μ)*positiveParameter h q d μ:=by
  have b:=uC8X h q d μ a
  zify [a.le] at b
  exact b
 have e:=mul_lt_mul_of_pos_left he (show 0<6*(h:ℤ) by positivity)
 unfold urO.quadraticCost
 push_cast
 have f:(0:ℤ)<=12*h^2*q*μ:=by positivity
 nlinarith
lemma uC8Y (h q d μ:ℕ)(a:q*h<=d)(b:1<=d):
  (h-μ)*positiveParameter h q d μ<=5*h*d:=by
 have he:=Nat.mul_div_le (2*h*d) (h-μ);have c:h-μ<=h:=Nat.sub_le _ _;have f:=Nat.mul_le_mul c a;have e:=Nat.mul_le_mul_left h b;unfold positiveParameter;nlinarith
end u9m
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoP
open Polynomial ufW ucV ukO umQ
 u9m BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.ubm
lemma uCXA (R:Tri)(e:Irreducible R)(hh:1<=R.natDegree)(D w q d C:ℕ)(hd:1<=d)(s:q*R.natDegree<=d)(hC:0<C)(r:wd R D<=w)(o:WtLE 0 q 1 d R)(ω:ι ↪ F)(y:ι->F[X])(hy: ∀ j,(y j).natDegree<=q)(i:ι)(S:Finset F)(P:F->F[X])(A:F->Finset ι)(τ:F->ℕ)(hP: ∀ z∈S,(P z).natDegree<=D)(g: ∀ z∈S,triEval R z (P z)=0)(k: ∀ z∈S,derivativeAlong R (P z) z≠0)(v: ∀ z∈S,∀ j∈A z,1<=lineOrd R (ω j) (y j))(l: ∀ z∈S,∀ j∈A z,(P z).eval (ω j)=(y j).eval z)(hi: ∀ z∈S,i∈A z)(aa: ∀ z∈S,2*(τ z:ℤ)*normalDefect R ω y (A z) w D<=C):
  ∑ z∈S,τ z*(R.natDegree-lineOrd R (ω i) (y i))^2 <=
   5*C*R.natDegree^2*d:=by
 classical
 let h:=R.natDegree
 let μ:=lineOrd R (ω i) (y i)
 change ∑ z∈S,τ z*(h-μ)^2<=5*C*h^2*d
 have p:μ<=h:=uy0 e hh (ω i) (y i)
 by_cases m:μ=h
 .simp[m]
 have b:μ<h:=by omega
 let σ:ι->ℕ:=fun j=> if j=i then 2*h else 0
 let U:=h+μ
 let E:=positiveParameter h q d μ
 have x: ∀ j,q*σ j<E:=by
  intro j
  by_cases a:j=i
  .simpa [σ,a] using uBB5 h q d μ
  .simp only[σ,if_neg a,Nat.mul_zero]
   exact Nat.succ_pos _
 have n:(∑ j,urO.quadraticCost q d E (σ j) (lineOrd R (ω j) (y j))) <
   6*(h:ℤ)*U*E:=by
  have he:(∑ j,urO.quadraticCost q d E (σ j) (lineOrd R (ω j) (y j))) =
    urO.quadraticCost q d E (2*h) μ:=by
   have c: ∀ j,urO.quadraticCost q d E (σ j) (lineOrd R (ω j) (y j)) =
     if j=i then urO.quadraticCost q d E (2*h) μ else 0:=by
    intro j
    by_cases a:j=i<;>simp[σ,a,μ,urO.quadraticCost]
   simp_rw[c]
   simp
  rw[he]
  exact uBB4 h q d μ (by omega) b
 have f: ∀ z∈S,bias σ (A z) U=(h-μ:ℕ):=by
  intro z hz
  have hs: ∑ j∈A z,σ j=2*h:=by simp[σ,hi z hz]
  have t: ∑ j∈A z,(σ j:ℤ)=2*h:=by exact_mod_cast hs
  unfold bias
  rw[t,Nat.cast_sub p]
  dsimp[U]
  push_cast
  ring
 have hc:=umQ.uAQD R e D w q d U E (C*(h-μ)) r o
  ω y hy σ (by dsimp[U,h];omega) (by exact Nat.succ_pos _)
  (Nat.mul_pos hC (Nat.sub_pos_of_lt b)) x n S P A
  (fun z=> τ z*(h-μ)^2) hP g k v l (fun z hz=> ?_) (fun z hz=> ?_)
 .have hn:=uC8Y h q d μ s hd
  apply hc.trans
  calc
   h*(C*(h-μ))*E=(C*h)*((h-μ)*E):=by ring
   _<=(C*h)*(5*h*d):=Nat.mul_le_mul_left _ hn
   _=_:=by ring
 .rw[f z hz]
  exact_mod_cast Nat.sub_pos_of_lt b
 .rw[f z hz]
  have c:=mul_le_mul_of_nonneg_right (aa z hz)
   (show 0<=((h-μ:ℕ):ℤ)^2 by positivity)
  push_cast
  nlinarith only[c]
end uAoP
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uoM
open Polynomial ufW ucV ukO umQ
 uAoP BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.ubm
noncomputable def mass (h:ℕ)(μ:ι->ℕ)(A:Finset ι):ℕ:=by
 classical
 exact ∑ i,if i∈A then (h-μ i)^2 else μ i^2
lemma uBB3 (R:Tri)(g:Irreducible R)(p:1<=R.natDegree)(D w q d:ℕ)(o:1<=d)(l:q*R.natDegree<=d)(h:wd R D<=w)(f:WtLE 0 q 1 d R)(ω:ι ↪ F)(y:ι->F[X])(t: ∀ j,(y j).natDegree<=q)(z:F)(P:F[X])(A:Finset ι)(n:P.natDegree<=D)(b:triEval R z P=0)(c:derivativeAlong R P z≠0)(m: ∀ j∈A,1<=lineOrd R (ω j) (y j))(e: ∀ j∈A,P.eval (ω j)=(y j).eval z)(i:ι)(r:i∈A)(a:lineOrd R (ω i) (y i)<R.natDegree):
  0<normalDefect R ω y A w D:=by
 classical
 by_contra hn
 have k:normalDefect R ω y A w D<=0:=le_of_not_gt hn;let M:=5*R.natDegree^2*d+1
 have hc:=uCXA R g p D w q d 1 o l (by norm_num) h f ω y t i
  ({z}:Finset F) (fun _=> P) (fun _=> A) (fun _=> M)
  (fun _ _=> n) (fun v hv=> by simpa [Finset.mem_singleton.mp hv] using b)
  (fun v hv=> by simpa [Finset.mem_singleton.mp hv] using c) (fun _ _=> m)
  (fun v hv=> by simpa [Finset.mem_singleton.mp hv] using e)
  (fun _ _=> r) (fun _ _=> ?_)
 .simp only[Finset.sum_singleton,mul_one] at hc
  have s:1<=(R.natDegree-lineOrd R (ω i) (y i))^2:=by
   have x:=Nat.sub_pos_of_lt a;nlinarith
  have hm:=Nat.mul_le_mul_left M s;dsimp[M] at hc hm;nlinarith
 .have hm:=mul_nonpos_of_nonneg_of_nonpos (show 0<=2*(M:ℤ) by positivity) k
  omega
end uoM
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u6A
open uoM
variable {ι:Type*} [Fintype ι]
lemma uA8o (h:ℕ)(μ:ι->ℕ)(A:Finset ι)(b: ∀ i,μ i<=h):
  (mass h μ A:ℤ)=(h:ℤ)^2*A.card-2*h*(∑ i∈A,(μ i:ℤ)) +
   ∑ i,(μ i:ℤ)^2:=by
 classical
 have c: ∀ i,((if i∈A then (h-μ i)^2 else μ i^2:ℕ):ℤ) =
   (if i∈A then (h:ℤ)^2-2*h*μ i else 0)+(μ i:ℤ)^2:=by
  intro i
  by_cases a:i∈A
  .simp only[if_pos a,Nat.cast_pow,Nat.cast_sub (b i)]
   ring
  .simp[a]
 simp only[mass,Nat.cast_sum,c,Finset.sum_add_distrib,Finset.sum_ite_mem,
  Finset.univ_inter,Finset.sum_const_zero,add_zero,Finset.sum_sub_distrib,
  Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum]
 ring
lemma uASz (μ:ι->ℕ)(A:Finset ι)(w D:ℕ)(a: ∀ i∈A,1<=μ i):
  (w:ℤ)-D - ∑ i∈A,((μ i-1:ℕ):ℤ) =
   (w:ℤ)-D-(∑ i∈A,(μ i:ℤ))+A.card:=by
 have he:(∑ i∈A,((μ i-1:ℕ):ℤ))=(∑ i∈A,(μ i:ℤ))-A.card:=by
  calc
   _ = ∑ i∈A,((μ i:ℤ)-1):=Finset.sum_congr rfl (fun i hi=> by
     simp[Nat.cast_sub (a i hi)])
   _=_:=by simp[Finset.sum_sub_distrib]
 rw[he]
 ring
end u6A
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uBSN
open Polynomial ufW ucV ukO umQ
 uoM BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.ubm
end uBSN
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u9k
open urO
def parameter (h q Q β:ℕ):ℕ:=8*h*Q/β+4*q*h+1
lemma uCeu (h q Q β:ℕ):0<parameter h q Q β:=by exact Nat.succ_pos _
lemma uCev (h q Q β:ℕ):q*(4*h)<parameter h q Q β:=by
 calc
  q*(4*h)=4*q*h:=by ring
  _<=8*h*Q/β+4*q*h:=Nat.le_add_left _ _
  _<parameter h q Q β:=Nat.lt_succ_self _
lemma uCet (h q Q β:ℕ)(a:0<β):8*h*Q<β*parameter h q Q β:=by
 have b:=Nat.mod_lt (8*h*Q) a
 calc
  8*h*Q=β*(8*h*Q/β)+(8*h*Q) % β:=(Nat.div_add_mod _ _).symm
  _<β*(8*h*Q/β)+β:=Nat.add_lt_add_left b _
  _=β*(8*h*Q/β+1):=by ring
  _<=β*parameter h q Q β:=Nat.mul_le_mul_left β (by unfold parameter;omega)
lemma uCSH {ι:Type*} [Fintype ι](h q d Q β:ℕ)(μ:ι->ℕ)(g:0<h)(b:0<β)(c:(Q:ℤ) = ∑ i,((d:ℤ)-q*μ i)):
  (∑ i,quadraticCost q d (parameter h q Q β) (4*h) (μ i)) <
   6*(h:ℤ)*(4*(∑ i,μ i)+β)*parameter h q Q β:=by
 let E:=parameter h q Q β
 have a: ∀ i,quadraticCost q d E (4*h) (μ i) =
   24*(h:ℤ)*E*μ i+48*(h:ℤ)^2*((d:ℤ)-q*μ i):=by
  intro i;unfold quadraticCost
  push_cast
  ring
 change (∑ i,quadraticCost q d E (4*h) (μ i))<_
 rw[Finset.sum_congr rfl (fun i _=> a i),Finset.sum_add_distrib,
  <- Finset.mul_sum,<- Finset.mul_sum,<- c]
 have e:8*(h:ℤ)*Q<β*E:=by exact_mod_cast uCet h q Q β b
 have f:=mul_lt_mul_of_pos_left e (show 0<6*(h:ℤ) by positivity)
 push_cast
 nlinarith
end u9k
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uADT
open Polynomial ufW ucV ukO umQ u9k
 BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.ubm
lemma uAV3 (R:Tri)(b:R≠0)(q d:ℕ)(e:WtLE 0 q 1 d R):
  q*R.natDegree<=d:=by
 have c:R.coeff R.natDegree≠0:=by simpa using Polynomial.leadingCoeff_ne_zero.mpr b
 obtain ⟨a,ha⟩:=Polynomial.nonempty_support_iff.mpr c;obtain ⟨l,hl⟩:=Polynomial.nonempty_support_iff.mpr (Polynomial.mem_support_iff.mp ha);have h:=e a R.natDegree l (Polynomial.mem_support_iff.mp hl);omega
end uADT
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower
namespace urq
open Polynomial ufW ucV unf ut7 upF
 BCHKSSubstitutionVanish
variable {F ι:Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma uCSl (R:Tri)(x:F)(y:F[X])(q d:ℕ)(a:WtLE 0 q 1 d R)(b:y.natDegree<=q):(lineEval R x y).natDegree<=d:=by
 rw[uA26];exact uwg _ q d (uw4 R x y q d a b) 0 0
lemma uAaH (R:Tri)(j:R≠0)(q d n:ℕ)(l:WtLE 0 q 1 d R)(k:Fintype.card ι<=n)(ω:ι ↪ F)(y:ι->F[X])(m: ∀ i,(y i).natDegree<=q)(S:Finset F)(P:F->F[X])(A:F->Finset ι)(b: ∀ z∈S,triEval R z (P z)=0)(e: ∀ z∈S,∀ i∈A z,(P z).eval (ω i)=(y i).eval z):
  (S.filter fun z=> ¬ A z ⊆ lam ω y R).card<=n*d:=by
 classical
 have g:=uDg1 ω y R j d
  (fun i=> uCSl R (ω i) (y i) q d l (m i)) S P A b e
 have f:(S.filter fun z=> ¬ A z ⊆ lam ω y R).card <=
   ∑ z∈S,(A z \ lam ω y R).card:=by
  rw[Finset.card_filter];apply Finset.sum_le_sum;intro z _
  by_cases a:A z ⊆ lam ω y R
  .simp[a]
  .have h:(A z \ lam ω y R).Nonempty:=Finset.sdiff_nonempty.mpr a
   simpa [a] using (Finset.card_pos.mpr h:0<(A z \ lam ω y R).card)
 have c:(Finset.univ \ lam ω y R).card<=n:=(Finset.card_le_univ _).trans k;exact f.trans (g.trans (Nat.mul_le_mul_right d c))
end urq
namespace uAoI
variable {ι:Type*} [Fintype ι]
end uAoI
namespace urp
open Polynomial ufW ukO upF uoN
 BCHKSSubstitutionVanish
variable {F:Type} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma uBlH (R:Tri)(q d:ℕ)(c:WtLE 0 q 1 d R):
  WtLE 0 q 1 d (Polynomial.derivative R):=by
 intro a b l hn
 have e:c3 (Polynomial.derivative R) a b l=c3 R a (b+1) l*((b:F)+1):=by
  unfold c3;rw[Polynomial.coeff_derivative]
  rw[show ((b:Polynomial (Polynomial F))+1) =
   Polynomial.C (Polynomial.C ((b:F)+1)) by simp]
  rw[Polynomial.coeff_mul_C,Polynomial.coeff_mul_C]
 rw[e] at hn;have h:=c a (b+1) l (left_ne_zero_of_mul hn);nlinarith
lemma uBlC (R:Tri)(w:ℕ)(a: ∀ j,(R.coeff j).natDegree<=w)(j:ℕ):
  ((Polynomial.derivative R).coeff j).natDegree<=w:=by
 rw[Polynomial.coeff_derivative]
 calc
  (R.coeff (j+1)*((j:Polynomial (Polynomial F))+1)).natDegree <=
    (R.coeff (j+1)).natDegree+((j:Polynomial (Polynomial F))+1).natDegree:=
   Polynomial.natDegree_mul_le
  _<=w+0:=by
   apply Nat.add_le_add (a (j+1))
   rw[show ((j:Polynomial (Polynomial F))+1) =
    Polynomial.C ((j:Polynomial F)+1) by simp]
   simp
  _=w:=by omega
variable [Fintype F] [DecidableEq F]
lemma uAaF (R:Tri)(g:Irreducible R)(l:0<R.natDegree)(h:Polynomial.derivative R≠0)(D w q d:ℕ)(i:ucT.Weighted.ubm R D<=w)(a:WtLE 0 q 1 d R)(k:2*R.natDegree*w<Fintype.card F)(S:Finset F)(P:F->F[X])(c: ∀ z∈S,triEval R z (P z)=0):
  (S.filter fun z=> derivativeAlong R (P z) z=0).card<=2*R.natDegree*d:=by
 have f:(Polynomial.derivative R).natDegree<R.natDegree:=
  Polynomial.natDegree_derivative_lt (by omega)
 have e: ¬ R∣Polynomial.derivative R:=by
  intro hd
  have m:=Polynomial.natDegree_le_of_dvd hd h
  omega
 have b: ∀ j,(R.coeff j).natDegree<=w:=
  fun j=> (u32 R D j).trans i
 have hc:=uASO R (Polynomial.derivative R) g l e d d w
  (uwg R q d a)
  (uwg _ q d (uBlH R q d a))
  b (uBlC R w b) ?_
  (S.filter fun z=> derivativeAlong R (P z) z=0) P (fun z hz=> ?_)
 .calc
   _<=(Polynomial.derivative R).natDegree*d+R.natDegree*d:=hc
   _<=R.natDegree*d+R.natDegree*d:=
    Nat.add_le_add_right (Nat.mul_le_mul_right d (Nat.le_of_lt f)) _
   _=_:=by ring
 .calc
   ((Polynomial.derivative R).natDegree+R.natDegree)*w<=(2*R.natDegree)*w:=
    Nat.mul_le_mul_right w (by omega)
   _<_:=k
 .obtain ⟨hz,hzero⟩:=Finset.mem_filter.mp hz
  exact ⟨c z hz,hzero⟩
end urp
namespace urs
open Polynomial ufW ucV unf ukO
 urq urp BCHKSSubstitutionVanish
variable {F ι:Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.ubm
noncomputable def fullLines (R:Tri)(ω:ι ↪ F)(y:ι->F[X]):Finset ι:=
 Finset.univ.filter fun i=> lineOrd R (ω i) (y i)=R.natDegree
end urs
namespace uBSL
open Polynomial ufW ucV unf uiw ukO
 uAoI urq urp BCHKSSubstitutionVanish
variable {F ι:Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
end uBSL
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower
namespace urr
open Polynomial ufW ucV uiw
section CoefficientMap
variable {A B:Type*} [CommRing A] [CommRing B]
lemma uBQH (f:A →+* B)(a:Function.Injective f)(R:Polynomial (Polynomial A))(D:ℕ):
  ucT.Weighted.ubm (R.map (Polynomial.mapRingHom f)) D =
   ucT.Weighted.ubm R D:=by
 unfold ucT.Weighted.ubm;rw[Polynomial.support_map_of_injective R (Polynomial.map_injective _ a)];apply Finset.sup_congr rfl;intro j _
 rw[Polynomial.coeff_map,Polynomial.coe_mapRingHom,
  Polynomial.natDegree_map_eq_of_injective a]
lemma tord_map (f:A →+* B)(g:Function.Injective f)(R:Polynomial (Polynomial A))(d:R≠0):
  tord (R.map (Polynomial.mapRingHom f))=tord R:=by
 have e:R.map (Polynomial.mapRingHom f)≠0:=
  (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ g)).mpr d
 apply le_antisymm
 .apply (u7c d).mpr
  intro a b hab;have c:=(u7c e).mp le_rfl a b hab;simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom] at c;apply g;simpa using c
 .apply (u7c e).mpr
  intro a b hab;have c:=(u7c d).mp le_rfl a b hab;simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom,c,map_zero]
lemma shift_map (f:A →+* B)(R:Polynomial (Polynomial A))(x y:A):
  (Polynomial.Bivariate.shift R x y).map (Polynomial.mapRingHom f) =
   Polynomial.Bivariate.shift (R.map (Polynomial.mapRingHom f)) (f x) (f y):=by
 have a: ∀ p:Polynomial A,(p.comp (Polynomial.X+Polynomial.C x)).map f =
   (p.map f).comp (Polynomial.X+Polynomial.C (f x)):=by
  intro p
  rw[Polynomial.map_comp]
  simp
 induction R using Polynomial.induction_on' with
 | add R S hR hS=>
   simpa [Polynomial.Bivariate.shift] using congrArg₂ (· + ·) hR hS
 | monomial j p=>
   simp[Polynomial.Bivariate.shift,Polynomial.monomial_comp,a]
end CoefficientMap
section Frobenius
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def paramSquare:Tri →+* Tri:=
 Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.expand F 2).toRingHom)
lemma uAjX (R:Tri):paramSquare (frobLift R)=R^2:=by
 have a:paramSquare.comp frobLift=frobenius Tri 2:=by
  ext c<;>simp[paramSquare,frobLift,frobenius_def]
 simpa [frobenius_def] using RingHom.congr_fun a R
lemma uCHB {R:Tri}(a:R≠0):frobLift R≠0:=by
 intro b;have h:=uAjX R;rw[b,map_zero] at h;exact pow_ne_zero 2 a h.symm
lemma uAmJ (R:Tri)(a:R≠0)(D:ℕ):
  ucT.Weighted.ubm (frobLift R) D =
   2*ucT.Weighted.ubm R D:=by
 have b:Function.Injective ((Polynomial.expand F 2).toRingHom:F[X]->F[X]):=
  Polynomial.expand_injective (by norm_num)
 rw[<- uBQH (Polynomial.expand F 2).toRingHom b (frobLift R) D];change ucT.Weighted.ubm (paramSquare (frobLift R)) D=_;rw[uAjX,uAnY R a D 2]
lemma uAjY (R:Tri)(q d:ℕ)(e:WtLE 0 q 1 d (frobLift R)):WtLE 0 (2*q) 1 d R:=by
 intro a b l hn
 have c:c3 (frobLift R) (a*2) (b*2) l≠0:=by
  unfold c3;rw[uBd7,Polynomial.coeff_map];exact fun hz=> hn (by simpa [c3] using hz)
 have h:=e (a*2) (b*2) l c;nlinarith
lemma uAUg (R:Tri)(b:R≠0)(x:F)(y:F[X]):
  lineOrd (frobLift R) x y=2*lineOrd R x (Polynomial.expand F 2 y):=by
 let f:F[X] →+* F[X]:=(Polynomial.expand F 2).toRingHom;have d:Function.Injective f:=Polynomial.expand_injective (by norm_num)
 have c:(lineShift (frobLift R) x y).map (Polynomial.mapRingHom f) =
   lineShift (R^2) x (Polynomial.expand F 2 y):=by
  change (Polynomial.Bivariate.shift (frobLift R) (Polynomial.C x) y).map
   (Polynomial.mapRingHom f)=_
  rw[shift_map];have e:f (Polynomial.C x)=Polynomial.C x:=by simp[f]
  rw[e];change lineShift (paramSquare (frobLift R)) x (Polynomial.expand F 2 y)=_;rw[uAjX]
 have a:=tord_map f d (lineShift (frobLift R) x y)
  ((u4k _ x y).not.mpr (uCHB b))
 rw[c] at a;change lineOrd (R^2) x (Polynomial.expand F 2 y)=lineOrd (frobLift R) x y at a;rw[uAF7 b] at a;exact a.symm
end Frobenius
end urr
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAQ1
open Polynomial ufW ucV ukO upF uADT
 urr
variable {F ι:Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [PerfectRing F 2]
 [Fintype ι] [DecidableEq ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.ubm
local notation "ev" => BCHKSSubstitutionVanish.triEval
lemma uAnb (R:Tri)(c:R≠0)(q d:ℕ)(e:0<q)(b:WtLE 0 q 1 d R):ucT.YZ.uiM R 1<=2*d:=by
 have h:=uAV3 R c q d b
 have i:R.natDegree<=d:=by
  have k:=Nat.mul_le_mul_right R.natDegree (Nat.succ_le_of_lt e);nlinarith
 unfold ucT.YZ.uiM;apply Finset.sup_le;intro j hj;have g:j<=R.natDegree:=Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)
 have f:Polynomial.Bivariate.degreeX (R.coeff j)<=d:=by
  unfold Polynomial.Bivariate.degreeX;apply Finset.sup_le;intro a _;exact uwg R q d b j a
 omega
end uAQ1
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoL
open Polynomial ufW ucV ukO urr urs
variable {F ι:Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [PerfectRing F 2]
 [Fintype ι] [DecidableEq ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.ubm
local notation "ev" => BCHKSSubstitutionVanish.triEval
lemma uAv1 (R:Tri)(a:R≠0)(ω:ι ↪ F)(y:ι->F[X]):
  fullLines (frobLift R) ω y=fullLines R ω (fun i=> Polynomial.expand F 2 (y i)):=by
 ext i
 simp only[fullLines,Finset.mem_filter,Finset.mem_univ,true_and,
  uAGc,uAUg R a]
 omega
