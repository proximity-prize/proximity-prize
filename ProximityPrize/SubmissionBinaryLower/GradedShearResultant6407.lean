import Mathlib.Data.Finsupp.Basic
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalNativeResultant6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedTailInterpolation6407
set_option linter.all false



set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407SeedResidue
open Polynomial
open scoped BigOperators
set_option maxHeartbeats 800000
variable {K:Type*} [Field K]
def residue (m r:ℕ) (p:K[X]):K[X]:=
 AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n=> n % m=r))
@[simp] theorem coeff_residue (m r:ℕ) (p:K[X]) (j:ℕ):
  (residue m r p).coeff j=if j%m=r then p.coeff j else 0:=by
 rw[residue,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
@[simp] theorem residue_add (m r:ℕ) (p q:K[X]):
  residue m r (p+q)=residue m r p+residue m r q:=by
 ext j
 simp only[coeff_residue,coeff_add]
 split_ifs<;>simp
end ProximityPrize.SubmissionBinaryLower.B6407SeedResidue
section
namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
section
open Polynomial B6401ContactKerD B6401QuotInterp
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
local notation "PP" R => Polynomial (Polynomial R)
variable {K:Type*} [Field K] [CharP K 2]
end
section
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end
end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
section
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6407SeedResidue P64LineOrder
open scoped BigOperators
set_option maxHeartbeats 1000000
variable {K:Type*} [Field K] [CharP K 2]
local notation (priority := high) "X" => Polynomial.X
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401ContactKerD B6401QuotInterp
open B6407SeedResidue BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 800000
variable {K:Type*} [Field K]
local notation (priority := high) "X" => Polynomial.X
local notation "F" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
end
section
open Polynomial B6401ContactKerD B6401ResLineOrd B6407SeedResidue P64LineOrder BCHKSSubstitutionVanish
set_option maxHeartbeats 1000000
variable {K:Type*} [Field K] [CharP K 2]
local notation (priority := high) "X" => Polynomial.X
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402PrimarySystem
open B6407Table4Common B6407SeedResidue P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end
end ProximityPrize.SubmissionBinaryLower.B6407QuarticResidue
namespace ProximityPrize.SubmissionBinaryLower.B6407LabelAlphabet
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402MixedDegree B6402HardFactor
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6407LabelFibre B6407GradedTailInterpolation
open B6402FibreSlice
open scoped BigOperators Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def exceptions {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=2∧exceptional f i
noncomputable def forced {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=3
noncomputable def charge {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 (exceptions f).card+3*(forced f).card
end ProximityPrize.SubmissionBinaryLower.B6407LabelAlphabet
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeHighFitLabels
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6407GradedTailSource B6407GradedTailInterpolation
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
abbrev threshold:ℕ:=1483005
private abbrev m:ℕ:=3412
private abbrev W:ℕ:=5060013059
private abbrev J:ℕ:=4825
private abbrev T (q:ℕ):ℕ:=11033417*q
private theorem sum6_int (n:ℕ) (A B C D:ℤ):
  6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem sum6 (n A B C D:ℕ) (hB: ∀ j< n,B*j≤ A) (hD: ∀ j< n,D*j≤ C):
  6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 have eq:((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j):=by
  rw[Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have jn:=Finset.mem_range.mp hj
  rw[Nat.cast_mul,Nat.cast_sub (hB j jn),Nat.cast_sub (hD j jn),Nat.cast_mul,Nat.cast_mul]
 rw[eq,sum6_int]
private theorem budget (q:ℕ) (hq:q=1∨q=2):
  Fintype.card (OrdRows (fun _:I=> m) q (T q))<
   Fintype.card (Columns 1048575 q W (T q) J):=by
 rw[ord_row_count,column_count]
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index]
 have calc_q (r:ℕ) (hr:r=1∨r=2):
   2097152*(∑ j∈Finset.range m,(m-j)*(T r-r*j+1))<
   ∑ j∈Finset.range (J+1),(W-1048575*j+1)*(T r-r*j+1):=by
  have qe (j:ℕ) (h:j≤ J):r*j≤ T r:=by
   unfold T
   rw[mul_comm 11033417]
   apply Nat.mul_le_mul_left
   exact h.trans (by decide)
  have early (j:ℕ) (h:j< m):r*j≤ T r:=
   qe j (h.le.trans (by decide))
  have w (j:ℕ) (h:j< J+1):1048575*j≤ W:=by
   unfold J W at *
   omega
  have hc:=sum6 (J+1) (W+1) 1048575 (T r+1) r
   (fun j hj=> (w j hj).trans (Nat.le_succ _))
   (fun j hj=> (qe j (by omega)).trans (Nat.le_succ _))
  have ho:=sum6 m m 1 (T r+1) r
   (by intro j hj;simpa using hj.le)
   (fun j hj=> (early j hj).trans (Nat.le_succ _))
  have cols (j:ℕ) (hj:j∈Finset.range (J+1)):
    (W+1-1048575*j)*(T r+1-r*j)=(W-1048575*j+1)*(T r-r*j+1):=by
   have h:=Finset.mem_range.mp hj
   have hh:=w j h
   have qq:=qe j (by omega)
   rw[show W+1-1048575*j=W-1048575*j+1 by omega,
     show T r+1-r*j=T r-r*j+1 by omega]
  have orders (j:ℕ) (hj:j∈Finset.range m):
    (m-1*j)*(T r+1-r*j)=(m-j)*(T r-r*j+1):=by
   have e:=early j (Finset.mem_range.mp hj)
   rw[one_mul,show T r+1-r*j=T r-r*j+1 by omega]
  rw[Finset.sum_congr rfl cols] at hc
  rw[Finset.sum_congr rfl orders] at ho
  apply (Int.ofNat_lt).mp
  rw[Nat.cast_mul]
  generalize (↑(∑ j∈Finset.range (J+1),(W-1048575*j+1)*(T r-r*j+1)):ℤ)=v at hc ⊢
  generalize (↑(∑ j∈Finset.range m,(m-j)*(T r-r*j+1)):ℤ)=u at ho ⊢
  rcases hr with h|h<;>rw[h] at hc ho<;>norm_num[m,W,J,T] at hc ho ⊢<;>omega
 exact calc_q q hq
private theorem price (q:ℕ) (hq:q=1∨q=2):
  max ((T q:ℕ):ℚ) (B6407HybridP64.arklibBoundPowQ q J (T q))≤
   ((q*546000000000000000:ℕ):ℚ):=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem card_le {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (pd: ∀ z∈S,(P z).natDegree≤ wY) (pa: ∀ z∈S,threshold≤(Az z).card)
  (fits: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  S.card≤ q*546000000000000000:=by
 classical
 have qpos:1≤ q:=by omega
 have qw:q*J≤ T q:=by unfold T J;omega
 have fee:Fintype.card (OrdRows (fun _:I=> m) q (T q))+
   (∅ :Finset I).card*(∑ l:Fin 0,(0-l.val))*(2*(T q+1)+0*(J+1)) <
   Fintype.card (Columns wY q W (T q) J):=by
  rw[show wY=1048575 from rfl]
  simpa only [Finset.card_empty,zero_mul,add_zero] using budget q hq
 let y:=linePow u₀ u₁ q
 obtain ⟨G,Gn,Gd,Gz,Gspace,_,Gord,Gjets⟩:=
  interpolate (w:=wY) (q:=q) (W:=W) (T:=T q) (d:=J) (s:=0) (H:=0)
   BinaryIRSProfile.domain y (B6407HybridP64.linePow_natDegree_le _ _ _)
   (fun _=> m) (∅ :Finset I) (fun _=> 1)
   (by simp) (by simp) (by decide) qw (by decide) (by simp) fee
 have roots (z:K) (hz:z∈S):BCHKSSubstitutionVanish.triEval G z (P z)=0:=by
  refine B6407GradedTailRoot.capture BinaryIRSProfile.domain y G z (P z) m 0 W
   (Az z) ∅ ∅ (by simp) (fun _=> 1) ?_ ?_ (by simp) (by simp)
    (Gspace z (P z) (pd z hz)) ?_
  ·intro i hi
   rw[show (y i).eval z=u₀ i+z^q*u₁ i from eval_linePow ..]
   exact fits z hz i hi
  ·simpa only [ite_self,Nat.mul_zero,Nat.add_zero] using Gord
  ·simp only[zero_mul,add_zero]
   exact (by decide:W< m*threshold).trans_le (Nat.mul_le_mul_left _ (pa z hz))
 have cap:=B6407HybridP64.card_le_of_biPoly_pow u₀ u₁ q qpos G J (T q) Gn Gd Gz
  S P Az pd roots (fun z hz=> (by decide:A≤ threshold).trans (pa z hz)) fits bad
 exact (Nat.cast_le (α:=ℚ)).mp (cap.trans (price q hq))
end ProximityPrize.SubmissionBinaryLower.B6407NativeHighFitLabels
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GateOrdinary
open B6407GradedTailSource B6407GradedTailInterpolation
open scoped BigOperators
set_option maxHeartbeats 2300000
set_option maxRecDepth 5600
end ProximityPrize.SubmissionBinaryLower.B6407GateOrdinary
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407SmallGateOrdinary
open B6407GradedTailSource
open scoped BigOperators
set_option maxHeartbeats 1500000
end ProximityPrize.SubmissionBinaryLower.B6407SmallGateOrdinary
end
end
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open Polynomial B6407HomogeneousShear B6401ResLineOrd
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)
variable {R F:Type*} [CommRing R] [IsDomain R]
 [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]
private noncomputable abbrev loc:R→+*F:=algebraMap R F
noncomputable def changedOrdinate (r:F) (P:PP R):PP F:=
 Polynomial.Bivariate.swap (shift r (baseChange P))
private theorem swap_coefficient {R:Type*} [CommRing R] (P:Polynomial (Polynomial R)) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=> simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
theorem changedOrdinate_cap (r:F) (P:PP R) (J:ℕ):
  (changedOrdinate r P).natDegree≤ J↔∀ k,((shift r (baseChange (F:=F) P)).coeff k).natDegree≤ J:=by
 change (Polynomial.Bivariate.swap (shift r (baseChange (F:=F) P))).natDegree≤ J↔_
 constructor
 ·intro wt k
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw[←swap_coefficient,coeff_eq_zero_of_natDegree_lt (wt.trans_lt hj),coeff_zero]
 ·intro wt
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply Polynomial.ext
  intro k
  rw[swap_coefficient,coeff_eq_zero_of_natDegree_lt ((wt k).trans_lt hj),coeff_zero]
private theorem loc_injective:Function.Injective (loc (F:=F) (R:=R)):=IsFractionRing.injective _ _
theorem baseCoeff (P:PP R) (j:ℕ):(baseChange (F:=F) P).coeff j=(P.coeff j).map loc:=by
 simp[baseChange,coeff_map]
theorem baseChange_slope (P:PP R):(baseChange (F:=F) P).natDegree=P.natDegree:=
 natDegree_map_eq_of_injective (Polynomial.map_injective _ loc_injective) _
theorem native_resultant_cap (r:F) (P G:PP R) (s J:ℕ)
  (lin:P.natDegree=1) (slG:G.natDegree≤ s)
  (capF:(changedOrdinate r P).natDegree≤4) (capG:(changedOrdinate r G).natDegree≤ J):
  (resultant P G 1 s).natDegree≤ J+4*s:=by
 let f:=shift r (baseChange (F:=F) P)
 let g:=shift r (baseChange (F:=F) G)
 have fD:=(changedOrdinate_cap r P 4).mp capF
 have gD:=(changedOrdinate_cap r G J).mp capG
 have bound:(resultant f g 1 s).natDegree≤ J+4*s:=by
  rw[resultant_deg1_char2]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have z:j≤ s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have a:=natDegree_pow_le_of_le j (fD 0)
  have b:=natDegree_pow_le_of_le (s-j) (fD 1)
  have c:=natDegree_mul_le (p:=g.coeff j) (q:=f.coeff 0^j)
  have d:=gD j
  change (f.coeff 0^j).natDegree≤_ at a
  change (f.coeff 1^(s-j)).natDegree≤_ at b
  change (g.coeff j).natDegree≤_ at d
  exact natDegree_mul_le.trans (by omega)
 have e:resultant f g 1 s=(resultant P G 1 s).map loc:=by
  change resultant (taylor (C r*X) (baseChange (F:=F) P)) (taylor (C r*X) (baseChange (F:=F) G)) 1 s=_
  rw[B6407ShearOrdinate.slope_resultant_translation _ _ _ _ _
   ((baseChange_slope (F:=F) P).trans lin) ((baseChange_slope (F:=F) G).le.trans slG)]
  exact resultant_map_map _ _ _ _ _
 rwa [e,natDegree_map_eq_of_injective loc_injective] at bound
