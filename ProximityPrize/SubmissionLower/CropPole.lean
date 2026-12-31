import ProximityPrize.SubmissionLower.LegacyPart178
import ProximityPrize.SubmissionLower.SummitChart7101
import ProximityPrize.SubmissionLower.PluckerMobius
import ProximityPrize.SubmissionLower.LiftOrder
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDonor71 -/
/-! Improve the Pluecker loss in the rank estimate by translating the
threshold in the dual bound. The displacement can be chosen after computing
the ordinary table. No new table of polynomial sums is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
noncomputable section
namespace Koala7054.Columns.Offset
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable{D w q k j:ℕ}
def due(D w q k j:ℕ)(i:ℕ×ℕ):ℤ:=
  ((q:ℤ)-((k-(w-j):ℕ):ℤ))*(saving D w q k i:ℤ) +
   ((k-(w-j)-q:ℕ):ℤ)*(activeCol D w k i:ℤ)
lemma front(j:ℕ){i:ℕ×ℕ}(hq:q≤D)(hi:i∈layer q w):
  ∑k∈range (w+(D+w)),((q:ℤ)-((k-(w-j):ℕ):ℤ))*(saving D w q k i:ℤ) =
   (q:ℤ)*q-((∑k∈range (w+(D+w)-depth i),((k-(w-j):ℕ):ℤ)) -
    ∑k∈range (w+(D+w)-depth i-q),((k-(w-j):ℕ):ℤ)):=by
 have hi':depth i≤w:=(layer_mem.mp hi).2.2
 have he:
   ((range (w+(D+w))).filter (fun k=>k+depth i<w+(D+w)∧w+(D+w)≤k+depth i+q)) =
    Ico (w+(D+w)-depth i-q) (w+(D+w)-depth i):=by
  ext k
  simp only[Finset.mem_filter,Finset.mem_range,Finset.mem_Ico];omega
 simp only[saving,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero,
  ←Finset.sum_filter,he]
 rw[Finset.sum_sub_distrib,sum_const,Finset.sum_Ico_eq_sub _ (by omega)]
 rw[Nat.card_Ico,show w+(D+w)-depth i-(w+(D+w)-depth i-q)=q by omega]
 simp
lemma back(j:ℕ)(i:ℕ×ℕ):
  (∑k∈range (w+(D+w)),((k-(w-j)-q:ℕ):ℤ)*(activeCol D w k i:ℤ)) ≤
   ∑k∈range (w+(D+w)-depth i),((k-(w-j+q):ℕ):ℤ):=by
 have he:(range (w+(D+w))).filter (fun k=>k+depth i<w+(D+w)) =
   range (w+(D+w)-depth i):=by
  ext k
  simp only[mem_filter,mem_range];omega
 rw[←he,sum_filter]
 refine sum_le_sum fun k _=> ?_
 unfold activeCol
 rw[Nat.sub_sub]
 by_cases h:k+depth i<w+(D+w)
 · rw[ite_eq_left h]
   split
   · simp
   simp
 simp only[h,and_false,ite_false,Nat.cast_zero,mul_zero,le_refl]

def correction(D w j q r:ℕ):ℤ:=
 j*((2:ℤ)*(2*q+r-D-w)+1-j)

lemma payment{i:ℕ×ℕ}(hj:j≤w)(hq:q≤D)(hi:i∈layer q w):
  2*(∑k∈range (w+(D+w)),due D w q k j i) ≤
   price D w q (depth i)-correction D w j q (depth i):=by
 have hr:depth i≤w:=(layer_mem.mp hi).2.2
 unfold due price correction
 rw[Finset.sum_add_distrib,front j hq hi]
 refine(mul_le_mul_of_nonneg_left (add_le_add_right (back (D:=D) (w:=w) (q:=q) j i) _)
  (by decide:(0:ℤ)≤2)).trans_eq ?_
 rw[mul_add,mul_sub,mul_sub,tail_sum,tail_sum,tail_sum]
 have h1:((w+(D+w)-depth i-(w-j):ℕ):ℤ)=(D:ℤ)+w-depth i+j:=by omega
 have h2:((w+(D+w)-depth i-q-(w-j):ℕ):ℤ)=(D:ℤ)+w-depth i-q+j:=by omega
 have h3:((w+(D+w)-depth i-(w-j+q):ℕ):ℤ)=(D:ℤ)+w-depth i-q+j:=by omega
 rw[h1,h2,h3]
 ring

lemma total(D w j:ℕ):
  (∑q∈range (D+1), ∑i∈layer q w,correction D w j q (depth i)) =
  (j:ℤ)*(4*triDegreeSum D w w (w/2)+2*triIndexSum D w w (w/2) +
   (1-(j:ℤ)-2*D-2*w)*triCount D w w (w/2)):=by
 simp only[triDegreeSum,triCount,triIndexSum,Nat.cast_sum,Nat.cast_mul,
  ←layer_depth,←layer_card,Finset.mul_sum,←Finset.sum_add_distrib]
 refine sum_congr rfl fun q _=> ?_
 rw[show(fun i=>correction D w j q (depth i)) =
  (fun i=>(j:ℤ)*(4*q+1-j-2*D-2*w)+2*j*depth i) from
   funext fun i=>by unfold correction;ring]
 rw[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,←Finset.mul_sum]
 ring

variable{H a b:ℕ}
-- A lower sum for a power on the decreasing part of the support.
lemma dropSum(N d n m C:ℕ)(hd:N≤d*n)(hm:0< m)
  (step:∀x:ℕ,(x:ℤ)^m-((x-d:ℕ):ℤ)^m≤(C:ℤ)*x^(m-1)):
  (N:ℤ)^m≤C*∑i∈range n,((N-d*i:ℕ):ℤ)^(m-1):=by
 let f (i:ℕ):=((N-d*i:ℕ):ℤ)^m
 have h:(N:ℤ)^m= ∑i∈range n,(f i-f (i+1)):=by
  rw[sum_range_sub']
  simp[f,Nat.sub_eq_zero_of_le hd,hm.ne']
 rw[h,Finset.mul_sum]
 refine Finset.sum_le_sum fun i _=> ?_
 unfold f
 rw[Nat.mul_succ,←Nat.sub_sub]
 exact step _

lemma sumSq(n u:ℕ)(h:n≤u):
  (n:ℤ)^3≤3*∑q∈range u,((n-q:ℕ):ℤ)^2:=by
 simpa using dropSum n 1 u 3 3 (by omega) Dp (by
  intro x
  rcases x with _|x
  · norm_num
  simp only[Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.reduceSub,Nat.cast_ofNat]
  nlinarith [Int.natCast_nonneg x])
lemma sumCube(n u:ℕ)(h:n≤2*u):
  (n:ℤ)^4≤8*∑q∈range u,((n-2*q:ℕ):ℤ)^3:=by
 simpa using dropSum n 2 u 4 8 h Dp (by
  intro x
  by_cases hx:x<2
  · interval_cases x<;>norm_num
  obtain⟨y,rfl⟩:=Nat.exists_eq_add_of_le (le_of_not_gt hx)
  rw[Nat.add_sub_cancel_left]
  push_cast
  nlinarith [Int.natCast_nonneg y,sq_nonneg (y:ℤ)])
lemma sumFourth(n u:ℕ)(h:n≤3*u):
  (n:ℤ)^5≤15*∑q∈range u,((n-3*q:ℕ):ℤ)^4:=by
 simpa using dropSum n 3 u 5 15 h Dp (by
  intro x
  by_cases hx:x<3
  · interval_cases x<;>norm_num
  obtain⟨y,rfl⟩:=Nat.exists_eq_add_of_le (le_of_not_gt hx)
  rw[Nat.add_sub_cancel_left]
  push_cast
  nlinarith [Int.natCast_nonneg y,sq_nonneg (y:ℤ),show 0≤(y:ℤ)^3 from by positivity])

def extra(H q:ℕ)(i:ℕ×ℕ):ℤ:=((H-depth i-q:ℕ):ℤ)^2

lemma stripReverse(w:ℕ)(f:ℕ→ℕ→ℤ):
  (∑a∈range (w+1), ∑b∈range (radius w a+1),f a b) =
   ∑b∈range (w/2+1), ∑a∈Ico b (w-b+1),f a b:=by
 have h₁ (a:ℕ):range (radius w a+1) =
   (range (w/2+1)).filter (fun b=>b≤a∧b≤w-a):=by
  ext b
  simp only[mem_range,mem_filter,radius]
  omega
 simp only[h₁,sum_filter]
 rw[Finset.sum_comm]
 refine Finset.sum_congr rfl fun b hb=> ?_
 rw[←sum_filter]
 have he:(range (w+1)).filter (fun a=>b≤a∧b≤w-a)=Ico b (w-b+1):=by
  ext a
  simp only[mem_range,mem_filter,mem_Ico]
  omega
 rw[he]

lemma tapered(hD:H≤D)(hW:2*H≤3*w):
  (H:ℤ)^5≤360*∑q∈range (D+1), ∑i∈layer q w,extra H q i:=by
 rw[strip_sum,stripReverse,show(360:ℤ)=15*(8*3) by decide,mul_assoc]
 refine(sumFourth H (w/2+1) (by omega)).trans (mul_le_mul_of_nonneg_left ?_ Dp)
 rw[Finset.mul_sum]
 refine Finset.sum_le_sum fun b hb=> ?_
 rw[mem_range] at hb
 rw[sum_Ico_eq_sum_range,mul_assoc]
 refine(sumCube (H-3*b) (w-b+1-b) (by omega)).trans (mul_le_mul_of_nonneg_left ?_ Dp)
 rw[Finset.mul_sum]
 refine Finset.sum_le_sum fun r _=> ?_
 rw[sum_Ico_eq_sum_range]
 refine(sumSq (H-3*b-2*r) (D+1-(b+r)) (by omega)).trans_eq ?_
 congr 1
 refine Finset.sum_congr rfl fun q _=> ?_
 unfold extra depth
 dsimp
 rw[show H-3*b-2*r-q=H-(b+r+b)-(b+r+q) by omega]
/-- Whenever the translated threshold exceeds D, using D instead removes
the excess payment on every active column which is not a saving. -/
def rebate(D w q k j:ℕ)(i:ℕ×ℕ):ℤ:=
 if k+depth i+q<w+(D+w) then ((k-(w-j)-D:ℕ):ℤ) else 0

lemma ceilingDual(hw:w≤D)(k j:ℕ):
  (gradeG D w w (w/2) (D+w) 0 k:ℤ) ≤
   ∑q∈range (D+1), ∑i∈layer q w,(due D w q k j i-rebate D w q k j i):=by
 have h:=Int.ofNat_le.mpr (grade_dual D w w (w/2) (D+w) 0 k (min D (k-(w-j))))
 rw[gradeU,gradeNum] at h
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sum] at h
 apply le_trans (le_sub_iff_add_le.mpr h)
 rw[Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
 apply Finset.sum_le_sum
 intro q hq
 rw[mem_range] at hq
 rw[residual (Nat.le_of_lt_succ hq),cols,Nat.cast_sum,Nat.cast_sum]
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
 refine Finset.sum_le_sum fun i _=> ?_
 unfold due rebate saving activeCol
 split_ifs<;>simp only[Nat.cast_zero,Nat.cast_one,mul_zero,mul_one]<;>omega

lemma clippedPay(hj:j≤w)(q:ℕ)(i:ℕ×ℕ):
  extra (w+j-1) q i≤2 * ∑k∈range (w+(D+w)),rebate D w q k j i:=by
 have he:(range (w+(D+w))).filter (fun k=>k+depth i+q<w+(D+w)) =
   range (w+(D+w)-depth i-q):=by
  ext k
  simp only[mem_filter,mem_range]
  omega
 unfold rebate extra
 simp only[show ∀a:ℕ,a-(w-j)-D=a-(w-j+D) from fun _=>by omega]
 rw[←Finset.sum_filter,he,tail_sum]
 rw[show w+(D+w)-depth i-q-(w-j+D)=w+j-depth i-q by omega]
 by_cases hh:w+j≤depth i+q
 · rw[show w+j-1-depth i-q=0 by omega,show w+j-depth i-q=0 by omega]
   norm_num
 rw[show w+j-depth i-q=w+j-1-depth i-q+1 by omega]
 push_cast
 nlinarith [Int.natCast_nonneg (w+j-1-depth i-q)]

lemma trimmed(hw:w≤D)(hj:2*j≤w)(hd:w+j≤D):
  720*(pluckerG D w w (w/2) (D+w) 0:ℤ) +
   360*j*(2*(table D w).degree+(table D w).income +
    (1-(j:ℤ)-2*D-2*w)*(table D w).count)+((w+j-1:ℕ):ℤ)^5≤30*(table D w).loss:=by
 have hb:2*(pluckerG D w w (w/2) (D+w) 0:ℤ) ≤
   ∑q∈range (D+1), ∑i∈layer q w,
    (price D w q (depth i)-correction D w j q (depth i)-extra (w+j-1) q i):=by
  unfold pluckerG
  rw[Nat.cast_sum]
  have ht:=Finset.sum_le_sum (s:=range (w+(D+w))) (fun k _=>ceilingDual hw k j)
  refine(mul_le_mul_of_nonneg_left ht (by decide:(0:ℤ)≤2)).trans ?_
  rw[Finset.sum_comm,Finset.mul_sum]
  refine sum_le_sum fun q hq=> ?_
  rw[Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi=> ?_
  rw[Finset.sum_sub_distrib,mul_sub]
  exact sub_le_sub (payment (by omega) (Nat.le_of_lt_succ (mem_range.mp hq)) hi) (clippedPay (by omega) q i)
 simp only[Finset.sum_sub_distrib] at hb
 rw[total] at hb
 rw[table_count,table_degree hw,table_income]
 have hprice:12*(∑q∈range (D+1), ∑i∈layer q w,price D w q (depth i)) =
   (table D w).loss:=by
  rw[strip_sum,Finset.mul_sum]
  simp only[table,tally_eq]
  exact Finset.sum_congr rfl fun a ha=>price_column ((Nat.le_of_lt_succ (mem_range.mp ha)).trans hw) w
 have htrim:=tapered (D:=D) (w:=w) (H:=w+j-1) (by omega) (by omega)
 linarith only[hb,hprice,htrim]

end Koala7054.Columns.Offset
end

section
set_option maxHeartbeats 3450000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
 polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
 residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
 hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2
 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
 triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
/- Dimension form of the two-pole estimate, adapted from the 70.59
two_donor argument. All coefficients of every section of the layer
contribute. No positivity assumption on the lower bound is required. -/
def balance(h S T k D w t u g f A B:ℕ):ℤ:=
 ((A+1:ℤ)*(B+1:ℤ) *
    (((S:ℤ)*T)*triCount D w t u-(k:ℤ)*triDegreeSum D w t u +
    triIndexSum D w t u-(Fintype.card I:ℤ)*triRank S D w t u) +
   (B+1:ℤ)*(h:ℤ)*((A+1:ℤ)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g) +
   (A+1:ℤ)*(h:ℤ)*((B+1:ℤ)*pluckerU D w t u (D+w) f-pluckerG D w t u (D+w) f))
def impose{h:ℕ}{Dpole:PoleData h}(Crt:CRTLift Dpole)
  (word:I→ L)(S D w g f:ℕ):=
 physical2 word S⊓singleBlockPoleSliceSpace Crt 0 (D+w) g ⊓
  singleBlockPoleSliceSpace Crt 1 (D+w) f
set_option maxSynthPendingDepth 16 in
theorem physical_rank
  {h:ℕ}(hlo:0<h)(hhi:h<K1.p)(Dpole:PoleData h)(Crt:CRTLift Dpole)
  (word:I→ L)(S T k D w t u g f A B:ℕ):
  balance h S T k D w t u g f A B ≤
   (Module.finrank L ↥(TriWeightedAmbient D w t u A B k (S*T+2*h*(D+w)) ⊓
     impose Crt word S D w g f):ℤ):=by
 let Amb:=TriWeightedAmbient D w t u A B k (S*T+2*h*(D+w))
 have⟨hfin_Amb,hdim_Amb⟩:=triWeightedAmbient_finite_and_finrank D w t u A B k (S*T+2*h*(D+w))
 have:Module.Finite L Amb:=hfin_Amb
 let U1:Submodule L Source2:=Amb⊓physical2 word S
 have hcodim1:=triPhysical_codim_le (S:=S) (triWeightedAmbient_le_rect D w t u A B k (S*T+2*h*(D+w))) word
 have:Module.Finite L U1:=Module.Finite.of_injective (Submodule.inclusion inf_le_left)
  (Submodule.inclusion_injective inf_le_left)
 have hU1_le:U1≤TriRectAmbient D w t u A B:=
  inf_le_left.trans (triWeightedAmbient_le_rect D w t u A B k (S*T+2*h*(D+w)))
 have hcodim2:=singleBlockPole_codim_le hlo hhi Dpole Crt 0 (D+w) D w t u g A B hU1_le
 simp only[↓reduceIte] at hcodim2
 let U2:Submodule L Source2:=U1⊓singleBlockPoleSliceSpace Crt 0 (D+w) g
 have:Module.Finite L U2:=Module.Finite.of_injective (Submodule.inclusion inf_le_left)
  (Submodule.inclusion_injective inf_le_left)
 have hU2_le:U2≤TriRectAmbient D w t u A B:=inf_le_left.trans hU1_le
 have hcodim3:=singleBlockPole_codim_le hlo hhi Dpole Crt 1 (D+w) D w t u f A B hU2_le
 simp only[Fin.one_eq_zero_iff,Nat.reduceEqDiff, ↓reduceIte] at hcodim3
 let U3:Submodule L Source2:=U2⊓singleBlockPoleSliceSpace Crt 1 (D+w) f
 have hsub (A g:ℕ):(((A+1)*(D+w)*triCount D w t u-((A+1)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g):ℕ):ℤ) ≤
    ((A+1:ℤ)*(D+w)*triCount D w t u -
     ((A+1:ℤ)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g)):=by
  set P0:=(A+1)*pluckerU D w t u (D+w) g
  set G0:=pluckerG D w t u (D+w) g
  set M0:=(A+1)*(D+w)*triCount D w t u
  have hbd:P0-G0≤M0:=by
   have h1:=simple_pole_kernel_finrank_ge L 0 A (D+w) D w t u g 0 1 0 one_ne_zero
   have⟨hfin_s,hdim_s⟩:=singleSeedSlice_finite_and_finrank L 0 A (D+w) D w t u
   have:=hfin_s
   exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
  change ((M0-(P0-G0):ℕ):ℤ)≤_
  have hP0:(P0:ℤ)=(A+1:ℤ)*pluckerU D w t u (D+w) g:=by simp[P0]
  have hM0:(M0:ℤ)=(A+1:ℤ)*(D+w)*triCount D w t u:=by simp[M0]
  rw[←hP0, ←hM0];omega
 have hc1:(Module.finrank L Amb:ℤ) ≤
   (Fintype.card I:ℤ)*(((A+1:ℤ)*(B+1:ℤ))*triRank S D w t u)+(Module.finrank L U1:ℤ):=by
  exact_mod_cast hcodim1
 have hc2:(Module.finrank L U1:ℤ) ≤
   ((B+1:ℤ)*(h:ℤ))*(((A+1)*(D+w)*triCount D w t u -
    ((A+1)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g):ℕ):ℤ) +
   (Module.finrank L U2:ℤ):=by
  exact_mod_cast hcodim2
 have hc3:(Module.finrank L U2:ℤ) ≤
   ((A+1:ℤ)*(h:ℤ))*(((B+1)*(D+w)*triCount D w t u -
    ((B+1)*pluckerU D w t u (D+w) f-pluckerG D w t u (D+w) f):ℕ):ℤ) +
   (Module.finrank L U3:ℤ):=by
  exact_mod_cast hcodim3
 have h2:((B+1:ℤ)*(h:ℤ))*(((A+1)*(D+w)*triCount D w t u -
    ((A+1)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g):ℕ):ℤ) ≤
   ((B+1:ℤ)*(h:ℤ))*((A+1:ℤ)*(D+w)*triCount D w t u -
    ((A+1:ℤ)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g)):=
  mul_le_mul_of_nonneg_left (hsub A g) (by positivity)
 have h3:((A+1:ℤ)*(h:ℤ))*(((B+1)*(D+w)*triCount D w t u -
    ((B+1)*pluckerU D w t u (D+w) f-pluckerG D w t u (D+w) f):ℕ):ℤ) ≤
   ((A+1:ℤ)*(h:ℤ))*((B+1:ℤ)*(D+w)*triCount D w t u -
    ((B+1:ℤ)*pluckerU D w t u (D+w) f-pluckerG D w t u (D+w) f)):=
  mul_le_mul_of_nonneg_left (hsub B f) (by positivity)
 have hdim_Amb':((A+1:ℤ)*(B+1:ℤ)) *
   (((S:ℤ)*T+2*(h:ℤ)*(D+w))*triCount D w t u -
    (k:ℤ)*triDegreeSum D w t u+triIndexSum D w t u)≤(Module.finrank L Amb:ℤ):=by
  push_cast at hdim_Amb
  exact hdim_Amb
 unfold balance impose
 rw[←inf_assoc,←inf_assoc]
 change _≤(Module.finrank L U3:ℤ)
 linarith
end
end Atlas71.Physical
end

/- AtlasTally71 -/
section
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
namespace Atlas71.Physical
open Koala7054.Columns
open Koala7000.TriNodeRank Koala7000.Plucker


/-- Verify a sum on a consecutive range by its scaled first difference.
The factor 60 clears all denominators of the antiderivatives used below. -/
private theorem extendCols(f:ℕ→ℤ)(m n:ℕ)(p:ℕ→ℤ)
  (a b:ℤ)(ha:tally f m=a)
  (hd:∀k:ℕ,k<n→60*f (m+k)=p (k+1)-p k)
  (hb:60*b=60*a+(p n-p 0)):tally f (m+n)=b:=by
 suffices he:60*tally f (m+n)=60*tally f m+(p n-p 0) by
  rw[ha, ←hb] at he
  omega
 clear hb
 induction n with
 | zero=>simp
 | succ n ih=>
  have h₀:=ih (fun k hk=>hd k (Nat.lt_succ_of_lt hk))
  rw[Nat.add_succ,tally,mul_add,h₀,hd n (Nat.lt_succ_self _)]
  ring

/-- Pair consecutive columns in the middle range where the two clipped
lengths agree. This removes a division by two from the summand. -/
private theorem extendPairs(f:ℕ→ℤ)(m n:ℕ)(p:ℕ→ℤ)
  (a b:ℤ)(ha:tally f m=a)
  (hd:∀k:ℕ,k<n →
   60*(f (m+2*k)+f (m+2*k+1))=p (k+1)-p k)
  (hb:60*b=60*a+(p n-p 0)):tally f (m+2*n)=b:=by
 suffices he:60*tally f (m+2*n)=60*tally f m+(p n-p 0) by
  rw[ha, ←hb] at he
  omega
 clear hb
 induction n with
 | zero=>simp
 | succ n ih=>
  have h₀:=ih (fun k hk=>hd k (Nat.lt_succ_of_lt hk))
  rw[show m+2*n.succ=m+2*n+1+1 by omega,tally,tally,add_assoc,
   mul_add,h₀,hd n (Nat.lt_succ_self _)]
  ring

private theorem tableParts{a b c d x y z v:ℤ}
  (ha:a=x)(hb:b=y)(hc:c=z)(hd:d=v):
  Table.mk a b c d=Table.mk x y z v:=by rw[ha,hb,hc,hd]

private theorem sumAtoms0:tally (fun a=>(atoms 88021 28892 a:ℤ)) 14447=8181321537424:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)) 0 14447
  (fun i=>let x:=(i:ℤ); -20*x^3+2640660*x^2+2640680*x)
  0 8181321537424 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤88021+1:=by omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr0]
 push_cast [Nat.cast_sub ht]
 ring

private theorem sumAtoms1:tally (fun a=>(atoms 88021 28892 a:ℤ)) 28893=15356474362984:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)) 14447 14446
  (fun i=>let x:=(i:ℤ);20*x^3-2640660*x^2+63774507640*x)
  8181321537424 15356474362984 sumAtoms0 ?_ Dp
 intro k hk
 have ht:(14447+k)≤88021+1:=by omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[atoms,hr0]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

private theorem sumDegree0:tally (fun a=>(atoms 88021 28892 a:ℤ)*(88021+a)) 14447=797709452572228056:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)*(88021+a)) 0 14447
  (fun i=>let x:=(i:ℤ); -15*x^4+30*x^3+232433533875*x^2+232433533830*x)
  0 797709452572228056 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤88021+1:=by omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr0]
 push_cast [Nat.cast_sub ht]
 ring

private theorem sumDegree1:tally (fun a=>(atoms 88021 28892 a:ℤ)*(88021+a)) 28893=1566271477098913416:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)*(88021+a)) 14447 14446
  (fun i=>let x:=(i:ℤ);15*x^4+288910*x^3-238694574735*x^2+6534814362041810*x)
  797709452572228056 1566271477098913416 sumDegree0 ?_ Dp
 intro k hk
 have ht:(14447+k)≤88021+1:=by omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[atoms,hr0]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

private theorem sumIncome0:tally (fun a=>(atoms 88021 28892 a:ℤ)*(2*a+radius 28892 a)) 14447=232744048579890456:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)*(2*a+radius 28892 a)) 0 14447
  (fun i=>let x:=(i:ℤ); -45*x^4+5281350*x^3+45*x^2-5281350*x)
  0 232744048579890456 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤88021+1:=by omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr0]
 push_cast [Nat.cast_sub ht]
 ring

private theorem sumIncome1:tally (fun a=>(atoms 88021 28892 a:ℤ)*(2*a+radius 28892 a)) 28893=577046461684038576:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)*(2*a+radius 28892 a)) 14447 14446
  (fun i=>let x:=(i:ℤ);15*x^4-893670*x^3-82554989595*x^2+2763891499796250*x)
  232744048579890456 577046461684038576 sumIncome0 ?_ Dp
 intro k hk
 have ht:(14447+k)≤88021+1:=by omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[atoms,hr0]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

private theorem sumSpread0:tally (spread 88021 28892) 14447=212999931019363424629056:=by
 refine extendCols (spread 88021 28892) 0 14447
  (fun i=>let x:=(i:ℤ); -960*x^5+142192560*x^4-5111618309520*x^3+108288489331276800*x^2+108293601091779840*x)
  0 212999931019363424629056 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤88021+1:=by omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[spread,atoms,hr0]
 push_cast [Nat.cast_sub ht]
 ring

private theorem sumSpread1:tally (spread 88021 28892) 28893=369979375806035561475168:=by
 refine extendCols (spread 88021 28892) 14447 14446
  (fun i=>let x:=(i:ℤ);384*x^5-47611920*x^4+1759252833360*x^3-70781476543231200*x^2+1434186357441465245376*x)
  212999931019363424629056 369979375806035561475168 sumSpread0 ?_ Dp
 intro k hk
 have ht:(14447+k)≤88021+1:=by omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[spread,atoms,hr0]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

private theorem sumNodes0:tally (columnRank 64489 88021 28892) 1787=70189296964590696:=by
 refine extendCols (columnRank 64489 88021 28892) 0 1787
  (fun i=>let x:=(i:ℤ);240*x^4-54261000*x^3+1414188674040*x^2+1414242935280*x)
  0 70189296964590696 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (0+k)+1)
   (((((64489:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius
  omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem sumNodes1:tally (columnRank 64489 88021 28892) 5359=542239784940182508:=by
 refine extendPairs (columnRank 64489 88021 28892) 1787 1786
  (fun i=>let x:=(i:ℤ);10320*x^4-420359520*x^3+4511575617240*x^2+9082753332827880*x)
  70189296964590696 542239784940182508 sumNodes0 ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (1787+2*k)+1)
   (((((64489:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1787+2*k):ℕ)+radius 28892 (1787+2*k)-1)+1).toNat/2)=1786-k:=by
  unfold radius
  omega
 have hr0:radius 28892 (1787+2*k)=(1787+2*k):=by unfold radius;omega
 have hc1:min (radius 28892 (1787+2*k+1)+1)
   (((((64489:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1787+2*k+1):ℕ)+radius 28892 (1787+2*k+1)-1)+1).toNat/2)=1786-k:=by
  unfold radius
  omega
 have hr1:radius 28892 (1787+2*k+1)=(1787+2*k+1):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hc1,hr0,hr1]
 simp only[quadratic]
 have hp:k≤1786:=by omega
 push_cast [Nat.cast_sub hp]
 ring

private theorem sumNodes2:tally (columnRank 64489 88021 28892) 14447=2538789929922654828:=by
 refine extendCols (columnRank 64489 88021 28892) 5359 9088
  (fun i=>let x:=(i:ℤ);630*x^4-43329060*x^3+614200369050*x^2+10705344623157780*x)
  542239784940182508 2538789929922654828 sumNodes1 ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (5359+k)+1)
   (((((64489:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5359+k):ℕ)+radius 28892 (5359+k)-1)+1).toNat/2)=0:=by
  unfold radius
  omega
 have hr0:radius 28892 (5359+k)=(5359+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem sumNodes3:tally (columnRank 64489 88021 28892) 28893=3397423000253420628:=by
 refine extendCols (columnRank 64489 88021 28892) 14447 14446
  (fun i=>let x:=(i:ℤ); -810*x^4+51632460*x^3-1231522610310*x^2+13023702267897060*x)
  2538789929922654828 3397423000253420628 sumNodes2 ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (14447+k)+1)
   (((((64489:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2)=0:=by
  unfold radius
  omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub hw]
 ring

theorem counts:table 88021 28892 =
  ⟨15356474362984,1566271477098913416,577046461684038576,369979375806035561475168⟩:=
 tableParts sumAtoms1 sumDegree1 sumIncome1 sumSpread1
theorem grid:nodeFee 88021 28892 64489=3397423000253420628:=
 sumNodes3
end Atlas71.Physical
end

/- AtlasNumbers71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Koala7054.Columns
open Koala7000.TriNodeRank Koala7000.Plucker
open Koala6971.Order2 (Source2)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
def horizon(h:ℕ):=64489*178363+2*h*(88021+28892)
def mass(h:ℕ):ℤ:=724816462687828749361721463600*h -227114823872080298862985939200000
def denominator:ℕ:=92266459805817903513600000
theorem count:(triCount 88021 28892 28892 (28892/2):ℤ)=15356474362984:=by
 rw[←table_count,counts]
theorem degree:(triDegreeSum 88021 28892 28892 (28892/2):ℤ)=783135738549456708:=by
 have h:=table_degree (D:=88021) (w:=28892) Dp
 rw[counts] at h
 dsimp only at h
 omega
theorem income:(triIndexSum 88021 28892 28892 (28892/2):ℤ)=288523230842019288:=by
 have h:=table_income 88021 28892
 rw[counts] at h
 dsimp only at h
 omega
theorem rank:(triRank 64489 88021 28892 28892 (28892/2):ℤ)=283118583354451719:=by
 have h:=table_rank (D:=88021) (w:=28892) (S:=64489) Dp Dp
 rw[grid] at h
 omega
theorem loss:(pluckerG 88021 28892 28892 (28892/2) (88021+28892) 0:ℤ)≤15246162770275635472367:=by
 have h:=Offset.trimmed (D:=88021) (w:=28892) (j:=4427) Dp Dp Dp
 rw[counts] at h
 dsimp only at h
 omega
theorem budget(h:ℕ):
  mass h≤balance h 64489 178363 (131071+h) 88021 28892 28892 (28892/2) 0 0 3611999 277199:=by
 have hc:Fintype.card I=262144:=Fintype.card_fin _
 unfold balance mass
 rw[units,count,degree,income,rank,hc]
 push_cast
 linarith only[mul_le_mul_of_nonneg_left loss (Int.natCast_nonneg h)]
def allowed{h:ℕ}{Dpole:PoleData h}(Crt:CRTLift Dpole)
  (word:I→ L):Submodule L Source2:=
 impose Crt word 64489 88021 28892 0 0
def layer(U:Submodule L Source2)(h i:ℕ):Submodule L Source2:=
 TriWeightedAmbient 88021 28892 28892 (28892/2) 3611999 277199 (131071+h) (horizon h-i)⊓U
theorem layer_rank{h:ℕ}(lo:1014≤h)(hi:h≤5433)
  {Dpole:PoleData h}(Crt:CRTLift Dpole)(word:I→ L):
  mass h≤(Module.finrank L (layer (allowed Crt word) h 0):ℤ):=by
 exact(budget h).trans (physical_rank (by omega) (by change h<2130706433;omega)
  Dpole Crt word 64489 178363 _ 88021 28892 28892 (28892/2) 0 0 3611999 277199)
theorem small_height{h:ℕ}(hi:h≤5433):horizon h<6*K1.p:=by
 unfold horizon
 change _<6*2130706433
 omega
theorem level880{h N:ℕ}(lo:1014≤h)(hn:mass h≤N):
  (12333000:ℕ)*denominator*(3*h*88024)≤100000000*6*N:=by
 unfold mass at hn
 unfold denominator
 omega
theorem level1080{h N:ℕ}(lo:1515≤h)(hn:mass h≤N):
  (14154000:ℕ)*denominator*(3*h*88024)≤100000000*6*N:=by
 unfold mass at hn
 unfold denominator
 omega
end Atlas71.Physical
end
end
end
section
-- Local contact construction adapted from LegacyPart165, for unions of nested supports.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop
noncomputable section
open Classical
open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14 (L)
open K1_14_1 (SeedPoly nodeL)
open Koala6971.Order2 (Source2 JetPolys2 grade2 jetOrder2 coeffAt2 atPhysical2 physical2)
open scoped Polynomial BigOperators
open Koala7000.TriNodeRank
private def jetMon(e₀ e₁ e₂:ℕ):Fin 3 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![e₀,e₁,e₂]
@[simp] private lemma jetMon_zero (e₀ e₁ e₂:ℕ):jetMon e₀ e₁ e₂ 0=e₀:=rfl
@[simp] private lemma jetMon_one (e₀ e₁ e₂:ℕ):jetMon e₀ e₁ e₂ 1=e₁:=rfl
@[simp] private lemma jetMon_two (e₀ e₁ e₂:ℕ):jetMon e₀ e₁ e₂ 2=e₂:=rfl
private lemma coeff_seedSliceLocal_raw(s:Fin 2 →₀ ℕ)(H:Source2)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((∑d∈H.support,MvPolynomial.monomial d
   (∑b∈(H.coeff d).support,Polynomial.monomial b (((H.coeff d).coeff b).coeff s))).coeff e).coeff a =
   coeffAt2 H e a s:=by
 rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 simp_rw [MvPolynomial.coeff_monomial]
 by_cases he:e∈H.support
 · rw[Finset.sum_eq_single e]
   · rw[if_pos rfl,Polynomial.finsetSum_coeff]
     simp_rw [Polynomial.coeff_monomial]
     by_cases ha:a∈(H.coeff e).support
     · rw[Finset.sum_eq_single a]
       · simp[coeffAt2]
       · intro b _ hba;simp[hba]
       · intro h';exact absurd ha h'
     · rw[Finset.sum_eq_zero]
       · simp[coeffAt2,Polynomial.notMem_support_iff.mp ha]
       · intro b hb;have hba:b≠a:=fun h=>ha (h ▸ hb);simp[hba]
   · intro d _ hde;simp[hde]
   · intro h';exact absurd he h'
 · rw[Finset.sum_eq_zero]
   · simp[coeffAt2,MvPolynomial.notMem_support_iff.mp he]
   · intro d hd;have hde:d≠e:=fun h=>he (h ▸ hd);simp[hde]
private def seedSliceLocal(s:Fin 2 →₀ ℕ):Source2 →ₗ[L] LocalJet L where
 toFun P:= ∑e∈P.support,MvPolynomial.monomial e
  (∑a∈(P.coeff e).support,Polynomial.monomial a (((P.coeff e).coeff a).coeff s))
 map_add' P Q:=by
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  rw[MvPolynomial.coeff_add,Polynomial.coeff_add,coeff_seedSliceLocal_raw,
   coeff_seedSliceLocal_raw,coeff_seedSliceLocal_raw,Koala6971.Order2.coeffAt2_add]
 map_smul' c P:=by
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  change ((∑d∈(c•P).support,MvPolynomial.monomial d
    (∑b∈((c•P).coeff d).support,Polynomial.monomial b ((((c•P).coeff d).coeff b).coeff s))).coeff e).coeff a =
   ((c • ∑d∈P.support,MvPolynomial.monomial d
    (∑b∈(P.coeff d).support,Polynomial.monomial b (((P.coeff d).coeff b).coeff s))).coeff e).coeff a
  rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,coeff_seedSliceLocal_raw,
   coeff_seedSliceLocal_raw,Koala6971.Order2.coeffAt2_smul,smul_eq_mul]
private lemma coeff_seedSliceLocal(s:Fin 2 →₀ ℕ)(P:Source2)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((seedSliceLocal s P).coeff e).coeff a=coeffAt2 P e a s:=
 coeff_seedSliceLocal_raw s P e a
private def scaleR3{F:Type*} [Field F]:LocalJet F →ₐ[Polynomial F] LocalJet F:=
 MvPolynomial.aeval ![MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2]
private lemma coeff_scaleR3{F: Type*} [Field F](P: LocalJet F)(e: Fin 3 →₀ ℕ)(a: ℕ):
    ((scaleR3 P).coeff e).coeff a =
      if 3 * e 0≤ a then (P.coeff e).coeff (a - 3 * e 0) else 0:= by
  classical
  have hmon (d: Fin 3 →₀ ℕ) (p: Polynomial F):
      scaleR3 (MvPolynomial.monomial d p) =
        MvPolynomial.monomial d (Polynomial.X ^ (3 * d 0) * p):= by
    rw[MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j;simp),
      Fin.prod_univ_three]
    simp only[scaleR3, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_pow, map_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, MvPolynomial.algebraMap_eq, mul_pow, ←pow_mul]
    calc MvPolynomial.C p *
            ((MvPolynomial.C Polynomial.X ^ (3 * d 0) * MvPolynomial.X 0 ^ d 0) *
              MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2)
        = MvPolynomial.C (Polynomial.X ^ (3 * d 0) * p) *
            (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2):= by
          rw[map_mul MvPolynomial.C, map_pow MvPolynomial.C];ring
      _= MvPolynomial.monomial d (Polynomial.X ^ (3 * d 0) * p):= by
          rw[MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one, mul_one]
          apply congrArg (fun m=>MvPolynomial.monomial m _)
          ext j;fin_cases j<;>simp
  conv_lhs=>rw[P.as_sum, map_sum, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  simp_rw [hmon, MvPolynomial.coeff_monomial]
  by_cases he: e∈ P.support
  · rw[Finset.sum_eq_single e]
    · rw[if_pos rfl, Polynomial.coeff_X_pow_mul']
    · intro d _ hde;simp[hde]
    · intro h';exact absurd he h'
  · rw[Finset.sum_eq_zero]
    · rw[MvPolynomial.notMem_support_iff.mp he, Polynomial.coeff_zero]
      split_ifs<;>rfl
    · intro d hd;have hde: d≠ e:= fun h=>he (h ▸ hd);simp[hde]
private lemma scaleR3_atPhysical_eq_localShear(s:Fin 2 →₀ ℕ)(x r:L)(P:Source2):
  scaleR3 (seedSliceLocal s (atPhysical2 x r P)) =
   localShear L (localCenter x r (seedSliceLocal s P)):=by
 let scaleR3L:LocalJet L →ₗ[L] LocalJet L:=(scaleR3.restrictScalars L).toLinearMap
 let shearL:LocalJet L →ₗ[L] LocalJet L:=((localShear L).restrictScalars L).toLinearMap
 change scaleR3L (seedSliceLocal s (atPhysical2 x r P)) =
  shearL (localCenter x r (seedSliceLocal s P))

 let inc:LocalJet L →+* Source2:=
  MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R:=L)))
 let atPhysLoc:LocalJet L →ₐ[L] LocalJet L:=
  let base:Polynomial L →ₐ[L] Polynomial L:=Polynomial.aeval (Polynomial.X+Polynomial.C x)
  let ev:LocalJet L →ₐ[Polynomial L] LocalJet L:=
   MvPolynomial.aeval
    ![MvPolynomial.C (Polynomial.C r)+MvPolynomial.X 0 +
      MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
      MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2,
     MvPolynomial.X 1,
     MvPolynomial.X 2]
  (ev.restrictScalars L).comp (MvPolynomial.mapAlgHom (R:=L) base)
 have hcomm_hom:(atPhysical2 x r).toRingHom.comp inc=inc.comp atPhysLoc.toRingHom:=by
  apply MvPolynomial.ringHom_ext
  · intro p
    have hatC:∀q:Polynomial SeedPoly,atPhysical2 x r (MvPolynomial.C q) =
      MvPolynomial.C (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
       (Polynomial.X (R:=SeedPoly)+Polynomial.C (MvPolynomial.C x))
       (fun _=>Commute.all _ _) q):=fun q=>by
     simp only[atPhysical2,AlgHom.coe_comp,Function.comp_apply,MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_C,AlgHom.coe_restrictScalars',MvPolynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one,MvPolynomial.smul_eq_C_mul,mul_one]
     rfl
    have hlocC:atPhysLoc (MvPolynomial.C p) =
      MvPolynomial.C (Polynomial.aeval (Polynomial.X+Polynomial.C x) p):=by
     simp only[atPhysLoc,AlgHom.coe_comp,Function.comp_apply,MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_C,AlgHom.coe_restrictScalars',AlgHom.coe_toRingHom,MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
    simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
    rw[show inc (MvPolynomial.C p)=MvPolynomial.C (p.map (MvPolynomial.C (R:=L))) from by
     simp only[inc,MvPolynomial.map_C,Polynomial.coe_mapRingHom]]
    rw[hatC,hlocC]
    dsimp only[inc]
    rw[MvPolynomial.map_C,Polynomial.coe_mapRingHom]
    apply congrArg MvPolynomial.C
    clear hlocC hatC
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂=>
     simp only[Polynomial.map_add,map_add]
     rw[h₁,h₂]
    | monomial k c=>
     rw[Polynomial.map_monomial,Polynomial.eval₂AlgHom_apply,
      Polynomial.eval₂_monomial,Polynomial.aeval_monomial,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
     simp only[IsScalarTower.toAlgHom_apply,Polynomial.algebraMap_eq,Algebra.smul_def,
      map_mul,Polynomial.map_C]
     rfl
  · intro j
    fin_cases j
    · have hL:atPhysical2 x r (MvPolynomial.X 0) =
        MvPolynomial.C (Polynomial.C (MvPolynomial.C r))+MvPolynomial.X 0 +
         MvPolynomial.C (Polynomial.X (R:=SeedPoly))*MvPolynomial.X 1 -
         MvPolynomial.C ((Polynomial.X (R:=SeedPoly))^2)*MvPolynomial.X 2:=by
       simp[atPhysical2]
      have hR:atPhysLoc (MvPolynomial.X 0) =
        MvPolynomial.C (Polynomial.C r)+MvPolynomial.X 0 +
         MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
         MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:=by
       simp[atPhysLoc]
      simp only[Fin.zero_eta,Fin.isValue,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
       AlgHom.coe_toRingHom]
      rw[show inc (MvPolynomial.X 0)=MvPolynomial.X 0 from by simp only[inc,MvPolynomial.map_X],
       hL,hR]
      simp only[inc,map_sub,map_add,map_mul,map_pow,MvPolynomial.map_C,MvPolynomial.map_X,
       Polynomial.coe_mapRingHom,Polynomial.map_C,Polynomial.map_X]
    · have hL:atPhysical2 x r (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[atPhysical2]
      have hR:atPhysLoc (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[atPhysLoc]
      simp only[Fin.mk_one,Fin.isValue,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
       AlgHom.coe_toRingHom]
      rw[show inc (MvPolynomial.X 1)=MvPolynomial.X 1 from by simp only[inc,MvPolynomial.map_X],
       hL,hR];simp only[inc,MvPolynomial.map_X]
    · have hL:atPhysical2 x r (MvPolynomial.X 2)=MvPolynomial.X 2:=by simp[atPhysical2]
      have hR:atPhysLoc (MvPolynomial.X 2)=MvPolynomial.X 2:=by simp[atPhysLoc]
      change atPhysical2 x r (inc (MvPolynomial.X 2))=inc (atPhysLoc (MvPolynomial.X 2))
      rw[show inc (MvPolynomial.X 2)=MvPolynomial.X 2 from by simp only[inc,MvPolynomial.map_X],
       hL,hR];simp only[inc,MvPolynomial.map_X]
 have heq_loc:scaleR3.toRingHom.comp atPhysLoc.toRingHom =
   (localShear L).toRingHom.comp (localCenter x r).toRingHom:=by
  apply MvPolynomial.ringHom_ext
  · intro p
    simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
     scaleR3,atPhysLoc,localShear,localCenter,AlgHom.coe_comp,Function.comp_apply,
     MvPolynomial.mapAlgHom_apply,MvPolynomial.map_C,AlgHom.coe_restrictScalars',
     MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
  · intro j
    fin_cases j
    · change scaleR3 (atPhysLoc (MvPolynomial.X 0))=localShear L (localCenter x r (MvPolynomial.X 0))
      simp only[scaleR3,atPhysLoc,localShear,localCenter,AlgHom.coe_comp,Function.comp_apply,
       MvPolynomial.mapAlgHom_apply,MvPolynomial.map_X,AlgHom.coe_restrictScalars',
       MvPolynomial.aeval_X,Matrix.cons_val_zero,map_sub,map_add,map_mul,map_pow,
       MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq,Matrix.cons_val_one,Matrix.head_cons,
       Matrix.cons_val_two,Matrix.tail_cons]
      ring
    · change scaleR3 (atPhysLoc (MvPolynomial.X 1))=localShear L (localCenter x r (MvPolynomial.X 1))
      simp only[scaleR3,atPhysLoc,localShear,localCenter,AlgHom.coe_comp,Function.comp_apply,
       MvPolynomial.mapAlgHom_apply,MvPolynomial.map_X,AlgHom.coe_restrictScalars',
       MvPolynomial.aeval_X,Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.head_cons]
    · change scaleR3 (atPhysLoc (MvPolynomial.X 2))=localShear L (localCenter x r (MvPolynomial.X 2))
      simp only[scaleR3,atPhysLoc,localShear,localCenter,AlgHom.coe_comp,Function.comp_apply,
       MvPolynomial.mapAlgHom_apply,MvPolynomial.map_X,AlgHom.coe_restrictScalars',
       MvPolynomial.aeval_X,Matrix.cons_val_two,Matrix.cons_val_one,Matrix.cons_val_zero,
       Matrix.head_cons,Matrix.tail_cons]
 have hcomm_slice (u:Fin 2 →₀ ℕ) (c:L) (Q:LocalJet L):
   seedSliceLocal s (MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u c))*inc Q) =
    if u=s then c•Q else 0:=by
  apply MvPolynomial.ext;intro d;apply Polynomial.ext;intro b
  rw[coeff_seedSliceLocal,coeffAt2,MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul]
  dsimp only[inc]
  rw[MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coeff_map,
   mul_comm,MvPolynomial.C_mul',MvPolynomial.coeff_smul,smul_eq_mul,
   MvPolynomial.coeff_monomial]
  split_ifs with hus
  · simp[MvPolynomial.coeff_smul,Polynomial.coeff_smul,mul_comm]
  · simp[hus]
 induction P using MvPolynomial.induction_on' with
 | add P₁ P₂ h₁ h₂=>simp only[map_add,h₁,h₂]
 | monomial e f=>
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂=>simp only[map_add (MvPolynomial.monomial e),map_add,h₁,h₂]
  | monomial a p=>
   induction p using MvPolynomial.induction_on' with
   | add p₁ p₂ h₁ h₂=>
    simp only[map_add (Polynomial.monomial a),map_add (MvPolynomial.monomial e),map_add,h₁,h₂]
   | monomial u c=>
    let Q0:LocalJet L:=MvPolynomial.monomial e (Polynomial.monomial a (1:L))
    have hsrc:MvPolynomial.monomial e (Polynomial.monomial a (MvPolynomial.monomial u c)) =
      MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u c))*inc Q0:=by
     apply MvPolynomial.ext;intro d;apply Polynomial.ext;intro b
     rw[MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul]
     dsimp only[inc]
     rw[MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coeff_map,
      MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
     split_ifs with hde
     · rw[Polynomial.coeff_monomial,Polynomial.coeff_monomial,Finsupp.single_apply,
        Finsupp.single_apply]
       split_ifs with hba<;>simp
     · simp
    have hfix:atPhysical2 x r (MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u c))) =
      MvPolynomial.C (Polynomial.C (MvPolynomial.monomial u c)):=by
     simp only[atPhysical2,AlgHom.coe_comp,Function.comp_apply,MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_C,AlgHom.coe_restrictScalars',AlgHom.coe_toRingHom,MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq,Polynomial.eval₂AlgHom_apply,Polynomial.eval₂_C]
     rfl
    have hcommQ:atPhysical2 x r (inc Q0)=inc (atPhysLoc Q0):=
     RingHom.congr_fun hcomm_hom Q0
    rw[hsrc,map_mul,hfix,hcommQ,hcomm_slice,hcomm_slice]
    split_ifs with hus
    · simp only[map_smul]
      exact congrArg (c • ·) (RingHom.congr_fun heq_loc Q0)
    · simp only[map_zero]
private lemma localCenter_preserves_tri{F:Type*} [Field F]{D w t u:ℕ}(x r:F)
  {P:LocalJet F}(hP:∀e a, ¬ TriSupport D w t u e→(P.coeff e).coeff a=0):
  ∀e a, ¬ TriSupport D w t u e→((localCenter x r P).coeff e).coeff a=0:=by
 classical

 have hmon (d:Fin 3 →₀ ℕ) (p:Polynomial F) (hd:TriSupport D w t u d):
   ∀e a, ¬ TriSupport D w t u e →
    ((localCenter x r (MvPolynomial.monomial d p)).coeff e).coeff a=0:=by
  intro e a hne
  have hexp:localCenter x r (MvPolynomial.monomial d p) =
    MvPolynomial.C (Polynomial.aeval (Polynomial.X+Polynomial.C x) p) *
     (MvPolynomial.X 0+MvPolynomial.C (Polynomial.C r))^d 0 *
     MvPolynomial.X 1^d 1*MvPolynomial.X 2^d 2:=by
   rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro j;simp),
    Fin.prod_univ_three]
   simp only[localCenter,AlgHom.coe_comp,Function.comp_apply,MvPolynomial.mapAlgHom_apply,
    MvPolynomial.map_C,MvPolynomial.map_X,
    AlgHom.coe_restrictScalars',AlgHom.coe_toRingHom,MvPolynomial.aeval_C,MvPolynomial.aeval_X,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons,MvPolynomial.algebraMap_eq,map_mul,map_pow]
   ring
  rw[hexp,add_pow,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,MvPolynomial.coeff_sum,
   Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero;intro k hk
  rw[Finset.mem_range] at hk
  have hm:MvPolynomial.C (Polynomial.aeval (Polynomial.X+Polynomial.C x) p) *
    (MvPolynomial.X 0^k*MvPolynomial.C (Polynomial.C r)^(d 0-k)*((d 0).choose k:LocalJet F)) *
    MvPolynomial.X 1^d 1*MvPolynomial.X 2^d 2 =
    MvPolynomial.monomial (jetMon k (d 1) (d 2))
     (Polynomial.aeval (Polynomial.X+Polynomial.C x) p *
      Polynomial.C r^(d 0-k)*((d 0).choose k:Polynomial F)):=by
   have hrearr:MvPolynomial.C (Polynomial.aeval (Polynomial.X+Polynomial.C x) p) *
     (MvPolynomial.X 0^k*MvPolynomial.C (Polynomial.C r)^(d 0-k)*((d 0).choose k:LocalJet F)) *
     MvPolynomial.X 1^d 1*MvPolynomial.X 2^d 2 =
     MvPolynomial.C (Polynomial.aeval (Polynomial.X+Polynomial.C x) p *
      Polynomial.C r^(d 0-k)*((d 0).choose k:Polynomial F)) *
     (MvPolynomial.X 0^k*MvPolynomial.X 1^d 1*MvPolynomial.X 2^d 2):=by
    simp only[map_mul,map_pow,map_natCast];ring
   rw[hrearr,MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial,MvPolynomial.C_mul_monomial,mul_one,mul_one,mul_one]
   apply congrArg (fun m=>MvPolynomial.monomial m _)
   ext s;fin_cases s<;>simp
  rw[hm,MvPolynomial.coeff_monomial]
  split_ifs with hje
  · exfalso;subst hje;apply hne
    unfold TriSupport at hd ⊢;simp only[jetMon_zero,jetMon_one,jetMon_two]
    omega
  · simp
 intro e a hne
 rw[P.as_sum,map_sum,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 apply Finset.sum_eq_zero;intro d hd
 have hdtri:TriSupport D w t u d:=by
  by_contra hnot
  have hp0:P.coeff d=0:=Polynomial.ext fun b=>hP d b hnot
  exact MvPolynomial.mem_support_iff.mp hd hp0
 exact hmon d (P.coeff d) hdtri e a hne
private lemma localShear_localTrunc_eq{F:Type*} [Field F](S:ℕ)(P:LocalJet F):
  localTrunc F S (localShear F P)=localTrunc F S (localShear F (localTrunc F S P)):=by

 have hhi:∀Q:LocalJet F,(∀e a,a<S→(Q.coeff e).coeff a=0) →
   localTrunc F S (localShear F Q)=0:=by
  intro Q hQ
  have hmon (d:Fin 3 →₀ ℕ) (a:ℕ) (ha:S≤a):
    localTrunc F S (localShear F (MvPolynomial.monomial d (Polynomial.monomial a (1:F))))=0:=by
   have hfactor:MvPolynomial.monomial d (Polynomial.monomial a (1:F)) =
     MvPolynomial.C (Polynomial.monomial a (1:F))*MvPolynomial.monomial d 1:=by
    rw[MvPolynomial.C_mul_monomial,mul_one]
   have hC:localShear F (MvPolynomial.C (Polynomial.monomial a (1:F))) =
     MvPolynomial.C (Polynomial.monomial a (1:F)):=by
    simp[localShear]
   rw[hfactor,map_mul,hC]
   apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro b
   rw[coeff_localTrunc]
   split_ifs with hb
   · rw[MvPolynomial.coeff_C_mul,Polynomial.monomial_one_right_eq_X_pow,
      Polynomial.coeff_X_pow_mul',if_neg (by omega)]
     simp
   · simp
  let shearF:LocalJet F →ₗ[F] LocalJet F:=((localShear F).restrictScalars F).toLinearMap
  change localTrunc F S (shearF Q)=0
  have hQsum:Q= ∑d∈Q.support, ∑a∈(Q.coeff d).support,
    ((Q.coeff d).coeff a)•MvPolynomial.monomial d (Polynomial.monomial a (1:F)):=by
   apply MvPolynomial.ext;intro d
   rw[MvPolynomial.coeff_sum]
   by_cases hd:d∈Q.support
   · rw[Finset.sum_eq_single d]
     · apply Polynomial.ext;intro a
       rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
       by_cases ha:a∈(Q.coeff d).support
       · rw[Finset.sum_eq_single a]
         · simp[MvPolynomial.coeff_monomial]
         · intro b _ hba
           simp[MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,hba]
         · intro h';exact absurd ha h'
       · rw[Finset.sum_eq_zero]
         · exact Polynomial.notMem_support_iff.mp ha
         · intro b hb;have hba:b≠a:=fun h=>ha (h ▸ hb)
           simp[MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,hba]
     · intro d' _ hd'
       rw[MvPolynomial.coeff_sum]
       exact Finset.sum_eq_zero fun b _=>by simp[MvPolynomial.coeff_monomial,hd']
     · intro h';exact absurd hd h'
   · rw[Finset.sum_eq_zero]
     · exact MvPolynomial.notMem_support_iff.mp hd
     · intro d' hd';have hde:d'≠d:=fun h=>hd (h ▸ hd')
       rw[MvPolynomial.coeff_sum]
       exact Finset.sum_eq_zero fun b _=>by simp[MvPolynomial.coeff_monomial,hde]
  rw[hQsum,map_sum,map_sum]
  apply Finset.sum_eq_zero;intro d _
  rw[map_sum,map_sum]
  apply Finset.sum_eq_zero;intro a ha
  have hge:S≤a:=by
   by_contra hlt;push Not at hlt
   exact Polynomial.mem_support_iff.mp ha (hQ d a hlt)
  rw[map_smul,map_smul,show localTrunc F S (shearF (MvPolynomial.monomial d (Polynomial.monomial a 1)))=0 from hmon d a hge,smul_zero]
 have hdiff:=hhi (P-localTrunc F S P) (fun e a ha=>by
  rw[MvPolynomial.coeff_sub,Polynomial.coeff_sub,coeff_localTrunc,if_pos ha,sub_self])
 rw[map_sub,map_sub,sub_eq_zero] at hdiff
 exact hdiff

/-- The local image of one triangular support. -/
def box(S D w t u:ℕ):Submodule L (LocalJet L):=
 LinearMap.range (localOrdContact L S D w t u)
set_option maxSynthPendingDepth 16 in
theorem box_finite(S D w t u:ℕ):Module.Finite L (box S D w t u):=by
  have hfin_loc:Module.Finite L (LocalTri L S D w t u):=by
   let idxSet:=((Finset.range (D+1)) ×ˢ ((Finset.range (D+1)) ×ˢ
    ((Finset.range (D+1)) ×ˢ (Finset.range S)))).image fun p=>
    MvPolynomial.monomial (jetMon p.1 p.2.1 p.2.2.1) (Polynomial.monomial p.2.2.2 (1:L))
   have hle:LocalTri L S D w t u≤Submodule.span L (idxSet:Set (LocalJet L)):=by
    intro P hP
    have hPsum:P= ∑e∈P.support, ∑a∈(P.coeff e).support,
      ((P.coeff e).coeff a)•MvPolynomial.monomial e (Polynomial.monomial a (1:L)):=by
     apply MvPolynomial.ext;intro e
     rw[MvPolynomial.coeff_sum]
     by_cases he:e∈P.support
     · rw[Finset.sum_eq_single e]
       · apply Polynomial.ext;intro a
         rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
         by_cases ha:a∈(P.coeff e).support
         · rw[Finset.sum_eq_single a]
           · simp[MvPolynomial.coeff_monomial]
           · intro b _ hba
             simp[MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,hba]
           · intro h';exact absurd ha h'
         · rw[Finset.sum_eq_zero]
           · exact Polynomial.notMem_support_iff.mp ha
           · intro b hb;have hba:b≠a:=fun h=>ha (h ▸ hb)
             simp[MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,hba]
       · intro d _ hde
         rw[MvPolynomial.coeff_sum]
         exact Finset.sum_eq_zero fun b _=>by simp[MvPolynomial.coeff_monomial,hde]
       · intro h';exact absurd he h'
     · rw[Finset.sum_eq_zero]
       · exact MvPolynomial.notMem_support_iff.mp he
       · intro d hd;have hde:d≠e:=fun h=>he (h ▸ hd)
         rw[MvPolynomial.coeff_sum]
         exact Finset.sum_eq_zero fun b _=>by simp[MvPolynomial.coeff_monomial,hde]
    rw[hPsum]
    refine Submodule.sum_mem _ fun e _=>Submodule.sum_mem _ fun a ha=>
     Submodule.smul_mem _ _ ?_
    have hc:TriSupport D w t u e∧a<S:=by
     by_contra hnot;exact Polynomial.mem_support_iff.mp ha (hP e a hnot)
    refine Submodule.subset_span (Finset.mem_image.mpr ⟨(e 0,e 1,e 2,a), ?_, ?_⟩)
    · simp only[Finset.mem_product,Finset.mem_range];unfold TriSupport at hc;omega
    · apply congrArg (fun d=>MvPolynomial.monomial d _);ext s;fin_cases s<;>simp
   haveI:Module.Finite L (Submodule.span L (idxSet:Set (LocalJet L))):=
    Module.Finite.span_of_finite L (Finset.finite_toSet _)
   exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact LinearMap.finiteDimensional_range (localOrdContact L S D w t u)

/-- Support can be covered one monomial at a time by possibly different boxes. -/
private lemma in_image{S w u:ℕ}{ImType:Submodule L (LocalJet L)}
  (x r:L)(P:LocalJet L)
  (hP:∀e a,(P.coeff e).coeff a≠0 →
   ∃d t',TriSupport d w t' u e∧box S d w t' u≤ImType):
  localTrunc L S (localShear L (localTrunc L S (localCenter x r P)))∈ImType:=by
 rw[P.as_sum,map_sum,map_sum,map_sum,map_sum]
 refine Submodule.sum_mem _ fun e he=> ?_
 obtain⟨a,ha⟩:∃a,(P.coeff e).coeff a≠0:=by
  by_contra! hn
  apply MvPolynomial.mem_support_iff.mp he
  ext a
  simp[hn]
 obtain⟨d,t,he',hin⟩:=hP e a ha
 let Q:=MvPolynomial.monomial e (P.coeff e)
 have hQ:∀e' a', ¬ TriSupport d w t u e'→(Q.coeff e').coeff a'=0:=by
  intro e' a' hn
  have hne:e≠e':=fun eq=>hn (eq ▸ he')
  simp[Q,MvPolynomial.coeff_monomial,hne]
 have hmem:localTrunc L S (localCenter x r Q)∈LocalTri L S d w t u:=by
  intro e' a' hn
  rw[coeff_localTrunc]
  split_ifs with hlt
  · exact localCenter_preserves_tri x r hQ e' a' (fun ht=>hn ⟨ht,hlt⟩)
  · rfl
 exact hin (show _∈LinearMap.range (localOrdContact L S d w t u) from
  ⟨⟨localTrunc L S (localCenter x r Q),hmem⟩,rfl⟩)

set_option maxSynthPendingDepth 16 in
theorem cover_codim_le{D w t u A₀ A₁ S:ℕ}{U:Submodule L Source2}
  [Module.Finite L U](hU:U≤TriRectAmbient D w t u A₀ A₁)(word:I→ L)
  (ImType:Submodule L (LocalJet L))[Module.Finite L ImType]
  (hcover:∀P∈U, ∀e a s,coeffAt2 P e a s≠0 →
   ∃d t',TriSupport d w t' u e∧box S d w t' u≤ImType):
  Module.finrank L U ≤
   Fintype.card I*((A₀+1)*(A₁+1)*Module.finrank L ImType) +
    Module.finrank L (U⊓physical2 word S:Submodule L Source2):=by
 classical
 let RectSet:Finset (Fin 2 →₀ ℕ):=
  ((Finset.range (A₀+1)) ×ˢ (Finset.range (A₁+1))).map
   ⟨fun p=>Finsupp.equivFunOnFinite.symm ![p.1,p.2],by
    intro p₁ p₂ h
    have h0:=congrArg (fun f:Fin 2 →₀ ℕ=>f 0) h
    have h1:=congrArg (fun f:Fin 2 →₀ ℕ=>f 1) h
    ext<;>simpa using (by first | exact h0 | exact h1)⟩
 have hRect_card:RectSet.card=(A₀+1)*(A₁+1):=by
  simp[RectSet]
 have hRect_mem (s:Fin 2 →₀ ℕ):s∈RectSet↔RectParam A₀ A₁ s:=by
  simp only[RectSet,Finset.mem_map,Finset.mem_product,Finset.mem_range,
   Function.Embedding.coeFn_mk,RectParam]
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩;simp;omega
  · rintro ⟨h0,h1⟩;refine⟨(s 0,s 1),⟨by omega,by omega⟩, ?_⟩
    ext j;fin_cases j<;>simp

 let φ_single (i:I) (s:RectSet):U →ₗ[L] ImType:=
  { toFun:=fun P=>
     let Qloc:LocalJet L:=localTrunc L S (localCenter (nodeL i) (word i) (seedSliceLocal s.1 P.1))
     ⟨localTrunc L S (localShear L Qloc),in_image (w:=w) (u:=u)
      (nodeL i) (word i) (seedSliceLocal s.1 P.1)
      (fun e a hn=>hcover P.1 P.2 e a s.1 (by rwa[←coeff_seedSliceLocal]))⟩
    map_add':=fun P Q=>by
     apply Subtype.ext
     change localTrunc L S (localShear L (localTrunc L S (localCenter (nodeL i) (word i)
       (seedSliceLocal s.1 (P.1+Q.1))))) =
      localTrunc L S (localShear L (localTrunc L S (localCenter (nodeL i) (word i)
       (seedSliceLocal s.1 P.1)))) +
      localTrunc L S (localShear L (localTrunc L S (localCenter (nodeL i) (word i)
       (seedSliceLocal s.1 Q.1))))
     simp only[map_add]
    map_smul':=fun c P=>by
     apply Subtype.ext
     let shearL:LocalJet L →ₗ[L] LocalJet L:=((localShear L).restrictScalars L).toLinearMap
     change localTrunc L S (shearL (localTrunc L S (localCenter (nodeL i) (word i)
       (seedSliceLocal s.1 (c•P.1))))) =
      c•localTrunc L S (shearL (localTrunc L S (localCenter (nodeL i) (word i)
       (seedSliceLocal s.1 P.1))))
     simp only[map_smul] }
 let Φ:U →ₗ[L] (I→RectSet→ImType):=
  LinearMap.pi fun i=>LinearMap.pi fun s=>φ_single i s
 have hker_le:Module.finrank L (LinearMap.ker Φ) ≤
   Module.finrank L (U⊓physical2 word S:Submodule L Source2):=by
  let incl:LinearMap.ker Φ →ₗ[L] (U⊓physical2 word S:Submodule L Source2):=
   { toFun:=fun x=>⟨x.1.1,x.1.2,by
      intro i e a s hlt
      by_cases hs:RectParam A₀ A₁ s
      · have hzero:=congrFun (congrFun (LinearMap.mem_ker.mp x.2) i) ⟨s,(hRect_mem s).mpr hs⟩
        have hval:localTrunc L S (localShear L (localCenter (nodeL i) (word i)
          (seedSliceLocal s x.1.1)))=0:=by
         have h1:=congrArg Subtype.val hzero
         change localTrunc L S (localShear L (localTrunc L S (localCenter (nodeL i) (word i)
          (seedSliceLocal s x.1.1))))=0 at h1
         rwa[←localShear_localTrunc_eq] at h1
        rw[←scaleR3_atPhysical_eq_localShear] at hval
        have hc:=congrArg (fun H:LocalJet L=>(H.coeff e).coeff (a+3*e 0)) hval
        rw[coeff_localTrunc,if_pos hlt,coeff_scaleR3,if_pos (by omega),
         Nat.add_sub_cancel,coeff_seedSliceLocal] at hc
        simpa using hc
      · have hslice0:seedSliceLocal s x.1.1=0:=by
         apply MvPolynomial.ext;intro d;apply Polynomial.ext;intro b
         rw[coeff_seedSliceLocal]
         simpa using hU x.1.2 d b s (fun hc=>hs hc.2)
        have hsc:=scaleR3_atPhysical_eq_localShear s (nodeL i) (word i) x.1.1
        rw[hslice0,map_zero,map_zero] at hsc
        have hc:=congrArg (fun H:LocalJet L=>(H.coeff e).coeff (a+3*e 0)) hsc
        rw[coeff_scaleR3,if_pos (by omega),Nat.add_sub_cancel,coeff_seedSliceLocal] at hc
        simpa using hc⟩
     map_add':=fun x y=>rfl
     map_smul':=fun c x=>rfl }
  have hinj:Function.Injective incl:=fun x y h=>by
   apply Subtype.ext;apply Subtype.ext
   exact congrArg (fun z:(U⊓physical2 word S:Submodule L Source2)=>(z:Source2)) h
  haveI:Module.Finite L (U⊓physical2 word S:Submodule L Source2):=
   Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  exact LinearMap.finrank_le_finrank_of_injective hinj
 have htarget:Module.finrank L (I→RectSet→ImType) =
   Fintype.card I*((A₀+1)*(A₁+1)*Module.finrank L ImType):=by
  rw[Module.finrank_pi_fintype]
  simp only[Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
   smul_eq_mul,hRect_card]
 have hnull:=Φ.finrank_range_add_finrank_ker
 have hrange_le:Module.finrank L (LinearMap.range Φ) ≤
   Fintype.card I*((A₀+1)*(A₁+1)*Module.finrank L ImType):=
  (LinearMap.range Φ).finrank_le.trans_eq htarget
 omega
end
end Atlas71.Crop
end
namespace Atlas71.Crop
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
set_option synthInstance.maxHeartbeats 180000
open Finset Koala7000.TriNodeRank
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
private def width(w a:ℕ):=min a (min (w-a) (w/2))
private def entry(S q w t a i:ℕ):ℤ:=
 let r:=width w a
 (((S:ℤ)-q+w-2*a+r-2*i-max 0 ((w:ℤ)-t-r+i)).toNat:ℤ)

private theorem layer_as_sum(S q w t:ℕ)(ht:t≤w)(hq:w≤q):
  (triLayerRank S q w t (w/2):ℤ) =
   ∑a∈range (t+1), ∑i∈range (width w a+1),entry S q w t a i:=by
 simp only[triLayerRank,min_eq_right (ht.trans hq),min_eq_left ht,Nat.cast_sum,width,entry]

/-- When the derivative degree cap t drops by one, at least this many
independent local conditions disappear from grade q. -/
theorem layer_drop(S q w t:ℕ)(ht:t≤w)(hq:w≤q)(ht':w<2*t)
  (hs:2*S+3*w≤4*t+2*q):
  ((w:ℤ)-t+1)*(S-(q:ℤ)+t) ≤
   3*((triLayerRank S q w t (w/2):ℤ)-triLayerRank S q w (t-1) (w/2)):=by
 classical
 let v:=w-t
 let m:=(S+t+2-q)/3
 let rect:=range (v+1) ×ˢ range m
 let allRows:Finset (Σ _a:ℕ,ℕ):=(range t).sigma fun a=>range (width w a+1)
 let inj:ℕ×ℕ→(Σ _a:ℕ,ℕ):=fun z=>⟨z.1+z.2,z.2⟩
 let diff (a i:ℕ):=entry S q w t a i-entry S q w (t-1) a i
 have hwidth (j i:ℕ) (h:(j,i)∈rect):
   width w (j+i)=j+i∧j+i<t∧3*i+q<S+t∧j+t≤w:=by
  simp only[rect,mem_product,mem_range,v,m] at h
  unfold width
  omega
 have hcnt:(∑_z∈rect,(1:ℤ))≤ ∑z∈allRows,diff z.1 z.2:=by
  refine Finset.sum_le_sum_of_injOn inj ?_ ?_ ?_ ?_
  · rintro ⟨j,i⟩ _ ⟨j',i'⟩ _ he
    have ha:=congrArg Sigma.fst he
    have hb:=congrArg (fun z:Σ _a:ℕ,ℕ=>z.2) he
    change j+i=j'+i' at ha
    change i=i' at hb
    exact Prod.ext (by omega) hb
  · intro z hz
    obtain⟨⟨j,i⟩,h,rfl⟩:=mem_image.mp hz
    obtain⟨hw,ha,_⟩:=hwidth j i h
    simp only[inj,allRows,mem_sigma,mem_range,hw]
    omega
  · rintro ⟨j,i⟩ h
    obtain⟨hw,ha,hi,hj⟩:=hwidth j i h
    simp only[inj,diff,entry,hw]
    omega
  · rintro ⟨a,i⟩ _ _
    simp only[diff,entry]
    omega
 have hsum: ∑z∈allRows,diff z.1 z.2 =
   (∑a∈range t, ∑i∈range (width w a+1),entry S q w t a i) -
   ∑a∈range t, ∑i∈range (width w a+1),entry S q w (t-1) a i:=by
  simp only[allRows,sum_sigma,diff,sum_sub_distrib]
 rw[hsum] at hcnt
 simp only[rect,sum_const,nsmul_eq_mul,mul_one,card_product,card_range,
  Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hcnt
 have hcnt':((w:ℤ)-t+1)*(S-(q:ℤ)+t) ≤
   3*(((v:ℤ)+1)*m):=by
  have hm:(S:ℤ)-q+t≤3*m:=by unfold m;omega
  have hv:(w:ℤ)-t+1=v+(1:ℤ):=by unfold v;omega
  rw[hv]
  linarith only[mul_le_mul_of_nonneg_left hm (show 0≤(v:ℤ)+1 by omega)]
 have htail:0≤ ∑i∈range (width w t+1),entry S q w t t i:=
  sum_nonneg fun _ _=>by unfold entry;positivity
 rw[layer_as_sum _ _ _ _ ht hq,layer_as_sum _ _ _ _ (by omega) hq,
   show t-1+1=t by omega,sum_range_succ]
 linarith only[hcnt',hcnt,htail]

/-- Loss from grades d+1 through d+m inclusive, bounding the difference
between the t and t-1 triangular images. -/
theorem rank_drop(S d m w t:ℕ)(ht:t≤w)(hq:w≤d)(ht':w<2*t)
  (hs:2*S+3*w≤4*t+2*d):
  ((w:ℤ)-t+1)*m*(2*(S+(t:ℤ))-(2*(d:ℤ)+m+1)) ≤
  6*((triRank S (d+m) w t (w/2):ℤ)-triRank S (d+m) w (t-1) (w/2) -
     triRank S d w t (w/2)+triRank S d w (t-1) (w/2)):=by
 induction m with
 | zero=>simp
 | succ m ih=>
  have h:=layer_drop S (d+m+1) w t ht (by omega) ht' (by omega)
  have hrec (t':ℕ):triRank S (d+(m+1)) w t' (w/2) =
    triRank S (d+m) w t' (w/2)+triLayerRank S (d+m+1) w t' (w/2):=by
   unfold triRank
   rw[show d+(m+1)=d+m+1 by omega,sum_range_succ]
  rw[hrec t,hrec (t-1)]
  push_cast at h ⊢
  linarith only[ih,h]

end
section
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
section
noncomputable section
open K1_14 (L)
open Koala7000.TriNodeRank

/-- Accumulate a linear cost over the removed corner of the support. -/
def fee(P:ℕ)(c r:ℤ):ℕ→ℤ
 | 0=>0
 | n+1=>fee P c r n+((P:ℤ)-n)*(2*(n+(1:ℤ)))*(c+r*(n+(1:ℤ)))

theorem fee_total(P:ℕ)(c r:ℤ):
  6*fee P c r P=(P:ℤ)*(P+1)*(P+2)*(2*c+(P+1)*r):=by
 have gen (n:ℕ):6*fee P c r n =
   6*((P:ℤ)+1)*c*n*(n+1)+2*((P+1)*r-c)*n*(n+1)*(2*n+1)-3*r*n^2*(n+1)^2:=by
  induction n with
  | zero=>simp[fee]
  | succ n ih=>
   rw[fee,mul_add,ih]
   push_cast
   ring
 rw[gen]
 ring

def keep(D w P n:ℕ)(e:Fin 3 →₀ ℕ):Prop:=
 ∀j:ℕ,0<j→j≤n→e 1+e 2=w-P+j→e 0+e 1+e 2≤D-2*j

/-- The image is covered by triangular images with decreasing degree limits. -/
def cover(S D w P:ℕ):ℕ→ Submodule L (LocalJet L)
 | 0=>box S D w (w-P) (w/2)
 | n+1=>box S (D-2*(n+1)) w (w-P+n+1) (w/2)⊔cover S D w P n

theorem cover_finite(S D w P n:ℕ):Module.Finite L (cover S D w P n):=by
 induction n with
 | zero=>exact box_finite _ _ _ _ _
 | succ n ih=>
  rw[cover]
  have:=box_finite S (D-2*(n+1)) w (w-P+n+1) (w/2)
  infer_instance

theorem cover_support(S D w P n:ℕ)(e:Fin 3 →₀ ℕ)
  (he:TriSupport D w (w-P+n) (w/2) e)(hk:keep D w P n e):
  ∃d t',TriSupport d w t' (w/2) e∧box S d w t' (w/2)≤cover S D w P n:=by
 induction n with
 | zero=>exact⟨D,w-P,he,le_rfl⟩
 | succ n ih=>
  rw[cover]
  by_cases h:e 1+e 2=w-P+n+1
  · have hdeg:=hk (n+1) (by omega) le_rfl (by omega)
    refine⟨D-2*(n+1),w-P+n+1,?_,le_sup_left⟩
    unfold TriSupport at he ⊢
    omega
  · obtain⟨d,t,hd,hin⟩:=ih (by unfold TriSupport at he ⊢;omega)
     (fun j hj hjn=>hk j hj (by omega))
    exact⟨d,t,hd,hin.trans le_sup_right⟩

private theorem box_le{S d d' w t t' u:ℕ}(hd:d≤d')(ht:t≤t'):
  box S d w t u≤box S d' w t' u:=by
 rintro _ ⟨⟨Q,hQ⟩,rfl⟩
 have hQ':Q∈LocalTri L S d' w t' u:=by
  intro e a hnot
  apply hQ e a
  rintro ⟨⟨hg,ha,hu,hw⟩,hS⟩
  exact hnot ⟨⟨hg.trans hd,ha.trans ht,hu,hw⟩,hS⟩
 exact⟨⟨Q,hQ'⟩,rfl⟩

private theorem head_le(S D w P n:ℕ):
  box S (D-2*n) w (w-P+n) (w/2)≤cover S D w P n:=by
 cases n with
 | zero=>simp only[cover,Nat.mul_zero,Nat.sub_zero,Nat.add_zero,le_refl]
 | succ n=>
  rw[cover]
  exact le_sup_left

private theorem box_rank(S D w t u:ℕ):
  Module.finrank L (box S D w t u)=triRank S D w t u:=
 triOrdContact_finrank_eq L S D w t u

private theorem cover_step(S D w P n:ℕ):
  Module.finrank L (cover S D w P (n+1)) +
   triRank S (D-2*(n+1)) w (w-P+n) (w/2) ≤
  triRank S (D-2*(n+1)) w (w-P+n+1) (w/2)+Module.finrank L (cover S D w P n):=by
 let U:=box S (D-2*(n+1)) w (w-P+n+1) (w/2)
 let V:=cover S D w P n
 have hu:Module.Finite L U:=box_finite _ _ _ _ _
 have hv:Module.Finite L V:=cover_finite _ _ _ _ _
 have hint:box S (D-2*(n+1)) w (w-P+n) (w/2)≤U⊓V:=
  le_inf (box_le le_rfl (by omega))
   ((box_le (show D-2*(n+1)≤D-2*n by omega) le_rfl).trans (head_le S D w P n))
 have h:=Submodule.finrank_mono hint
 rw[box_rank] at h
 have he:=Submodule.finrank_sup_add_finrank_inf_eq U V
 rw[←box_rank S (D-2*(n+1)) w (w-P+n+1) (w/2)]
 change Module.finrank L (U⊔V:Submodule L (LocalJet L))+_≤Module.finrank L U+Module.finrank L V
 rw[←he]
 exact Nat.add_le_add_left h _

def locBase(S D w P:ℕ):ℤ:=2*((S:ℤ)+w-P-D)-1

theorem cover_bound(S D w P n:ℕ)(hw:2*P≤w)(hd:w+2*P≤D)
  (hs:2*S+8*P≤w+2*D)(hn:n≤P):
  6*(Module.finrank L (cover S D w P n):ℤ)+fee P (locBase S D w P) 4 n ≤
   6*(triRank S D w (w-P+n) (w/2):ℤ):=by
 induction n with
 | zero=>simp[cover,box_rank,fee]
 | succ n ih=>
  have hprev:=ih (by omega)
  let d:=D-2*(n+1)
  let t:=w-P+n+1
  have hdrop:=rank_drop S d (2*(n+1)) w t (by unfold t;omega)
   (by unfold d;omega) (by unfold t;omega) (by unfold d t;omega)
  rw[show d+2*(n+1)=D by unfold d;omega,show t-1=w-P+n by unfold t;omega] at hdrop
  have hstep:(Module.finrank L (cover S D w P (n+1)):ℤ) +
    triRank S d w (w-P+n) (w/2) ≤
    triRank S d w t (w/2)+(Module.finrank L (cover S D w P n):ℤ):=by
   exact_mod_cast cover_step S D w P n
  have ht:(t:ℤ)=w-(P:ℤ)+n+1:=by unfold t;omega
  have hdeg:(d:ℤ)=D-2*(n+(1:ℤ)):=by unfold d;omega
  rw[ht,hdeg] at hdrop
  rw[fee]
  change _≤6*(triRank S D w t (w/2):ℤ)
  unfold locBase at hprev ⊢
  push_cast at hdrop
  linarith only[hdrop,hstep,hprev]

end
end
section
noncomputable section
open K1_14 (L)
open Koala6971.Order2 (Source2 coeffAt2 coeffAt2_add coeffAt2_smul grade2 jetOrder2)
open Koala7000.TriNodeRank Koala7000.Plucker
open scoped Classical

def floorDeg(w P shift:ℕ)(U:Submodule L Source2):Prop:=
 ∀F∈U, ∀e∈F.support,w-P≤e 1+e 2→shift≤(F.coeff e).natDegree

private def factors(A B:ℕ):ℤ:=((A:ℤ)+1)*(B+1)
private def cost(A B w t k W q shift:ℕ):ℤ:=
 factors A B*((w:ℤ)-t+1)*((W:ℤ)+w-shift-q*(k:ℤ))

/-- Delete the slice of grade q and derivative degree t. Only coordinates
at or above the degree floor have to be recorded. -/
private theorem remove_grade(D A B w P t k W q shift:ℕ)
  (hq:q≤D)(ht:t≤w)(hP:w-P≤t)(hW:D*k+shift≤W+w)
  (U:Submodule L Source2)[Module.Finite L U]
  (hU:U≤TriWeightedAmbient D w w (w/2) A B k W)
  (hmin:floorDeg w P shift U):
  ∃V:Submodule L Source2,V≤U ∧
  (Module.finrank L U:ℤ)≤Module.finrank L V+cost A B w t k W q shift ∧
  ∀F∈V, ∀e∈F.support,e 1+e 2=t→ grade2 e≠q:=by
 let card:=W+w-shift-q*k
 let J:=Fin (A+1)×Fin (B+1)×Fin (w-t+1)×Fin card
 let exp (r:ℕ):Fin 3 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![q-t,t-r,r]
 let seed (i j:ℕ):Fin 2 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![i,j]
 let Φ:U →ₗ[L] (J→ L):=
  { toFun:=fun F x=>coeffAt2 F.1 (exp x.2.2.1) (shift+x.2.2.2) (seed x.1 x.2.1)
    map_add':=fun F G=>by
     funext x
     exact coeffAt2_add _ _ _ _ _
    map_smul':=fun c F=>by
     funext x
     exact coeffAt2_smul _ _ _ _ _ }
 let embed:LinearMap.ker Φ →ₗ[L] Source2:=U.subtype.comp (LinearMap.ker Φ).subtype
 have hinj:Function.Injective embed:=by
  intro x y h
  exact Subtype.ext (Subtype.ext h)
 refine⟨LinearMap.range embed, ?_, ?_, ?_⟩
 · rintro F ⟨x,rfl⟩
   exact x.1.2
 · have hnull:=Φ.finrank_range_add_finrank_ker
   have hrange:=(LinearMap.range Φ).finrank_le
   have heq:(Module.finrank L (J→ L):ℤ)=cost A B w t k W q shift:=by
    have hcard:(card:ℤ)=(W:ℤ)+w-shift-q*(k:ℤ):=by
     have hqk:=Nat.mul_le_mul_right k hq
     unfold card
     rw[Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
     push_cast
     ring
    simp only[Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul,
     Module.finrank_self,mul_one,J,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
     Nat.cast_add,Nat.cast_one,Nat.cast_sub ht,hcard,cost,factors]
    ring
   rw[LinearMap.finrank_range_of_inj hinj, ←heq]
   omega
 · rintro F ⟨x,rfl⟩ e he ht' hq'
   let F:=x.1.1
   have hF:F∈U:=x.1.2
   change e∈F.support at he
   let a:=(F.coeff e).natDegree
   have ha:shift≤a:=hmin F hF e he (ht' ▸ hP)
   have hlead:(F.coeff e).coeff a≠0:=
    Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)
   obtain⟨s,hs⟩:=MvPolynomial.support_nonempty.mpr hlead
   have hne:coeffAt2 F e a s≠0:=MvPolynomial.mem_support_iff.mp hs
   have hel:triWeightedEligible D w w (w/2) A B k W e a s:=by
    by_contra hn
    exact hne (hU hF e a s hn)
   obtain⟨⟨_,_,_,hww⟩,⟨h0,h1⟩,hdeg⟩:=hel
   rw[hq'] at hdeg
   unfold jetOrder2 at hdeg
   let j:J:=(⟨s 0,by omega⟩,⟨s 1,by omega⟩,⟨e 2,by omega⟩,⟨a-shift,by unfold card;omega⟩)
   have h0':=congrFun (LinearMap.mem_ker.mp x.2) j
   change coeffAt2 F (exp (e 2)) (shift+(a-shift)) (seed (s 0) (s 1))=0 at h0'
   have heq:exp (e 2)=e:=by
    unfold grade2 at hq'
    ext i
    fin_cases i<;>simp[exp]<;>omega
   have heq':seed (s 0) (s 1)=s:=by
    ext i
    fin_cases i<;>simp[seed]
   rw[heq,heq',Nat.add_sub_of_le ha] at h0'
   exact hne h0'

private theorem remove_strip(D A B w P t k W d m shift:ℕ)
  (hd:d+m≤D)(ht:t≤w)(hP:w-P≤t)(hW:D*k+shift≤W+w)
  (U:Submodule L Source2)[Module.Finite L U]
  (hU:U≤TriWeightedAmbient D w w (w/2) A B k W)
  (hmin:floorDeg w P shift U):
  ∃V:Submodule L Source2,V≤U ∧
  2*(Module.finrank L U:ℤ)≤2*Module.finrank L V +
   factors A B*((w:ℤ)-t+1)*m*(2*((W:ℤ)+w-shift)-k*(2*(d:ℤ)+m+1)) ∧
  ∀F∈V, ∀e∈F.support,e 1+e 2=t→ grade2 e≤d+m→ grade2 e≤d:=by
 induction m with
 | zero=>exact⟨U,le_rfl,by simp,fun _ _ _ _ _ h=>h⟩
 | succ m ih=>
  obtain⟨V,hV,hstep,hkeep⟩:=ih (by omega)
  have:Module.Finite L V:=Module.Finite.of_injective (Submodule.inclusion hV)
   (Submodule.inclusion_injective hV)
  obtain⟨V',hV',hstep',hkeep'⟩:=remove_grade D A B w P t k W (d+m+1) shift
   (by omega) ht hP hW V (hV.trans hU) (fun F hF=>hmin F (hV hF))
  refine⟨V',hV'.trans hV,?_,?_⟩
  · unfold cost at hstep'
    push_cast at hstep' ⊢
    linarith only[hstep,hstep']
  · intro F hF e he htop hdeg
    have hne:=hkeep' F hF e he htop
    exact hkeep F (hV' hF) e he htop (by omega)

def ambBase(D w k W shift:ℕ):ℤ:=2*((W:ℤ)+w-shift)-k*(2*(D:ℤ)+1)

theorem remove_corner(D A B w P k W n shift:ℕ)
  (hd:2*P≤D)(hw:P≤w)(hn:n≤P)(hW:D*k+shift≤W+w)
  (U:Submodule L Source2)[Module.Finite L U]
  (hU:U≤TriWeightedAmbient D w w (w/2) A B k W)
  (hmin:floorDeg w P shift U):
  ∃V:Submodule L Source2,V≤U ∧
  2*(Module.finrank L U:ℤ)≤2*Module.finrank L V +
   ((A:ℤ)+1)*(B+1)*fee P (ambBase D w k W shift) (2*k) n ∧
  ∀F∈V, ∀e∈F.support,keep D w P n e:=by
 induction n with
 | zero=>exact⟨U,le_rfl,by simp[fee],fun _ _ _ _ _ _ _=>by omega⟩
 | succ n ih=>
  obtain⟨V,hV,hstep,hkeep⟩:=ih (by omega)
  have:Module.Finite L V:=Module.Finite.of_injective (Submodule.inclusion hV)
   (Submodule.inclusion_injective hV)
  let t:=w-P+n+1
  let d:=D-2*(n+1)
  obtain⟨V',hV',hstep',hkeep'⟩:=remove_strip D A B w P t k W d (2*(n+1)) shift
   (by unfold d;omega) (by unfold t;omega) (by unfold t;omega) hW V (hV.trans hU)
   (fun F hF=>hmin F (hV hF))
  refine⟨V',hV'.trans hV,?_,?_⟩
  · have ht:(t:ℤ)=w-(P:ℤ)+n+1:=by unfold t;omega
    have hdeg:(d:ℤ)=D-2*(n+(1:ℤ)):=by unfold d;omega
    rw[ht,hdeg] at hstep'
    unfold factors at hstep'
    rw[fee]
    unfold ambBase at hstep ⊢
    push_cast at hstep'
    linarith only[hstep,hstep']
  · intro F hF e he j hj hjn ht
    by_cases h:j≤n
    · exact hkeep F (hV' hF) e he j hj h ht
    have hj':j=n+1:=by omega
    subst j
    have hdeg:grade2 e≤D:=by
     have hlead:=Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)
     obtain⟨s,hs⟩:=MvPolynomial.support_nonempty.mpr hlead
     have hel:triWeightedEligible D w w (w/2) A B k W e (F.coeff e).natDegree s:=by
      by_contra hnot
      exact MvPolynomial.mem_support_iff.mp hs (hU (hV (hV' hF)) e _ s hnot)
     exact hel.1.1
    exact hkeep' F hF e he ht (by unfold d;omega)

end
end
end
end Atlas71.Crop
section
-- Two-pole accounting adapted from SkyMass with physical contact imposed last.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop
noncomputable section
open K1 (I)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Koala6971.Order2 (Source2 physical2 coeffAt2)
open Koala7000.TriNodeRank Koala7000.Plucker
open Atlas71.Physical (balance impose)
open scoped Classical

/-- Thirty-six times the gain per seed monomial. -/
def rebate(S D w P k W shift:ℕ):ℤ:=
 (P:ℤ)*(P+1)*(P+2) *
  ((Fintype.card I:ℤ)*(2*locBase S D w P+(P+1)*4) -
   3*(2*ambBase D w k W shift+(P+1)*(2*k)))

theorem contact_bound(S D w P k W shift A B:ℕ)(word:I→ L)
  (hw:2*P≤w)(hd:w+2*P≤D)
  (hs:2*S+8*P≤w+2*D)(hW:D*k+shift≤W+w)
  (U:Submodule L Source2)[Module.Finite L U]
  (hU:U≤TriWeightedAmbient D w w (w/2) A B k W)
  (hmin:floorDeg w P shift U):
  36*(Module.finrank L U:ℤ)+((A:ℤ)+1)*(B+1)*rebate S D w P k W shift ≤
   36*((Fintype.card I:ℤ)*((A+1:ℤ)*(B+1)*triRank S D w w (w/2)) +
     (Module.finrank L (U⊓physical2 word S:Submodule L Source2):ℤ)):=by
 obtain⟨V,hV,hcost,hkeep⟩:=remove_corner D A B w P k W P shift (by omega) (by omega)
  le_rfl hW U hU hmin
 have:Module.Finite L V:=Module.Finite.of_injective (Submodule.inclusion hV)
  (Submodule.inclusion_injective hV)
 have:Module.Finite L (cover S D w P P):=cover_finite _ _ _ _ _
 have hrect:=(hV.trans hU).trans (triWeightedAmbient_le_rect D w w (w/2) A B k W)
 have hcontact:=cover_codim_le (S:=S) hrect word (cover S D w P P) (by
  intro F hF e a s hne
  have he:e∈F.support:=by
   by_contra hn
   exact hne (by simp[coeffAt2,MvPolynomial.notMem_support_iff.mp hn])
  have ht:TriSupport D w w (w/2) e:=by
   by_contra hn
   exact hne (hrect hF e a s (fun h=>hn h.1))
  exact cover_support S D w P P e (by rwa[Nat.sub_add_cancel (by omega)]) (hkeep F hF e he))
 have hmon:Module.finrank L (V⊓physical2 word S:Submodule L Source2) ≤
   Module.finrank L (U⊓physical2 word S:Submodule L Source2):=
  Submodule.finrank_mono (inf_le_inf_right _ hV)
 have hcod:(Module.finrank L V:ℤ) ≤
   (Fintype.card I:ℤ)*((A+1:ℤ)*(B+1)*Module.finrank L (cover S D w P P)) +
    (Module.finrank L (U⊓physical2 word S:Submodule L Source2):ℤ):=by
  exact_mod_cast hcontact.trans (Nat.add_le_add_left hmon _)
 have hrank:=cover_bound S D w P P hw hd hs le_rfl
 rw[Nat.sub_add_cancel (show P≤w by omega)] at hrank
 have hloc:=mul_le_mul_of_nonneg_left hrank
  (show 0≤(Fintype.card I:ℤ)*((A+1:ℤ)*(B+1)) by positivity)
 have hsum:=congrArg (fun x:ℤ=>(Fintype.card I:ℤ)*((A+1:ℤ)*(B+1))*x)
  (fee_total P (locBase S D w P) 4)
 have hsum':=congrArg (fun x:ℤ=>((A+1:ℤ)*(B+1))*x)
  (fee_total P (ambBase D w k W shift) (2*k))
 unfold rebate
 linarith only[hcost,hcod,hloc,hsum,hsum']

def bothPoles{h:ℕ}{Dpole:PoleData h}(Crt:CRTLift Dpole)(D w g f A B k W:ℕ):=
 TriWeightedAmbient D w w (w/2) A B k W⊓singleBlockPoleSliceSpace Crt 0 (D+w) g ⊓
  singleBlockPoleSliceSpace Crt 1 (D+w) f

theorem physical_rank_up
  {h:ℕ}(hlo:0<h)(hhi:h<K1.p)(Dpole:PoleData h)(Crt:CRTLift Dpole)
  (word:I→ L)(S T k D w g f A B P shift:ℕ)
  (hw:2*P≤w)(hd:w+2*P≤D)(hs:2*S+8*P≤w+2*D)
  (hW:D*k+shift≤S*T+2*h*(D+w)+w)
  (hmin:floorDeg w P shift (bothPoles Crt D w g f A B k (S*T+2*h*(D+w)))):
  36*balance h S T k D w w (w/2) g f A B +
   ((A:ℤ)+1)*(B+1)*rebate S D w P k (S*T+2*h*(D+w)) shift ≤
   36*(Module.finrank L ↥(TriWeightedAmbient D w w (w/2) A B k (S*T+2*h*(D+w)) ⊓
     impose Crt word S D w g f):ℤ):=by
 let t:=w
 let u:=w/2
 let Amb:=TriWeightedAmbient D w t u A B k (S*T+2*h*(D+w))
 have⟨hfin_Amb,hdim_Amb⟩:=triWeightedAmbient_finite_and_finrank D w t u A B k (S*T+2*h*(D+w))
 have:Module.Finite L Amb:=hfin_Amb
 let U1:Submodule L Source2:=Amb
 have hU1_le:U1≤TriRectAmbient D w t u A B:=
  triWeightedAmbient_le_rect D w t u A B k (S*T+2*h*(D+w))
 have hcodim2:=singleBlockPole_codim_le hlo hhi Dpole Crt 0 (D+w) D w t u g A B hU1_le
 simp only[↓reduceIte] at hcodim2
 let U2:Submodule L Source2:=U1⊓singleBlockPoleSliceSpace Crt 0 (D+w) g
 have:Module.Finite L U2:=Module.Finite.of_injective (Submodule.inclusion inf_le_left)
  (Submodule.inclusion_injective inf_le_left)
 have hU2_le:U2≤TriRectAmbient D w t u A B:=inf_le_left.trans hU1_le
 have hcodim3:=singleBlockPole_codim_le hlo hhi Dpole Crt 1 (D+w) D w t u f A B hU2_le
 simp only[Fin.one_eq_zero_iff,Nat.reduceEqDiff, ↓reduceIte] at hcodim3
 let U3:Submodule L Source2:=U2⊓singleBlockPoleSliceSpace Crt 1 (D+w) f
 have hsub (A g:ℕ):(((A+1)*(D+w)*triCount D w t u-((A+1)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g):ℕ):ℤ) ≤
    ((A+1:ℤ)*(D+w)*triCount D w t u -
     ((A+1:ℤ)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g)):=by
  set P0:=(A+1)*pluckerU D w t u (D+w) g
  set G0:=pluckerG D w t u (D+w) g
  set M0:=(A+1)*(D+w)*triCount D w t u
  have hbd:P0-G0≤M0:=by
   have h1:=simple_pole_kernel_finrank_ge L 0 A (D+w) D w t u g 0 1 0 one_ne_zero
   have⟨hfin_s,hdim_s⟩:=singleSeedSlice_finite_and_finrank L 0 A (D+w) D w t u
   have:=hfin_s
   exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
  change ((M0-(P0-G0):ℕ):ℤ)≤_
  have hP0:(P0:ℤ)=(A+1:ℤ)*pluckerU D w t u (D+w) g:=by simp[P0]
  have hM0:(M0:ℤ)=(A+1:ℤ)*(D+w)*triCount D w t u:=by simp[M0]
  rw[←hP0, ←hM0];omega
 have hc2:(Module.finrank L U1:ℤ) ≤
   ((B+1:ℤ)*(h:ℤ))*(((A+1)*(D+w)*triCount D w t u -
    ((A+1)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g):ℕ):ℤ) +
   (Module.finrank L U2:ℤ):=by
  exact_mod_cast hcodim2
 have hc3:(Module.finrank L U2:ℤ) ≤
   ((A+1:ℤ)*(h:ℤ))*(((B+1)*(D+w)*triCount D w t u -
    ((B+1)*pluckerU D w t u (D+w) f-pluckerG D w t u (D+w) f):ℕ):ℤ) +
   (Module.finrank L U3:ℤ):=by
  exact_mod_cast hcodim3
 have h2:((B+1:ℤ)*(h:ℤ))*(((A+1)*(D+w)*triCount D w t u -
    ((A+1)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g):ℕ):ℤ) ≤
   ((B+1:ℤ)*(h:ℤ))*((A+1:ℤ)*(D+w)*triCount D w t u -
    ((A+1:ℤ)*pluckerU D w t u (D+w) g-pluckerG D w t u (D+w) g)):=
  mul_le_mul_of_nonneg_left (hsub A g) (by positivity)
 have h3:((A+1:ℤ)*(h:ℤ))*(((B+1)*(D+w)*triCount D w t u -
    ((B+1)*pluckerU D w t u (D+w) f-pluckerG D w t u (D+w) f):ℕ):ℤ) ≤
   ((A+1:ℤ)*(h:ℤ))*((B+1:ℤ)*(D+w)*triCount D w t u -
    ((B+1:ℤ)*pluckerU D w t u (D+w) f-pluckerG D w t u (D+w) f)):=
  mul_le_mul_of_nonneg_left (hsub B f) (by positivity)
 have hdim_Amb':((A+1:ℤ)*(B+1:ℤ)) *
   (((S:ℤ)*T+2*(h:ℤ)*(D+w))*triCount D w t u -
    (k:ℤ)*triDegreeSum D w t u+triIndexSum D w t u)≤(Module.finrank L Amb:ℤ):=by
  push_cast at hdim_Amb
  exact hdim_Amb
 have hU3:U3≤Amb:=inf_le_left.trans inf_le_left
 have:Module.Finite L U3:=Module.Finite.of_injective (Submodule.inclusion hU3)
  (Submodule.inclusion_injective hU3)
 have hcod:=contact_bound S D w P k (S*T+2*h*(D+w)) shift A B word hw hd hs hW U3 hU3 hmin
 have heq:
   (TriWeightedAmbient D w w (w/2) A B k (S*T+2*h*(D+w))⊓impose Crt word S D w g f) =
    U3⊓physical2 word S:=by
  ext F
  constructor
  · intro hp
    exact⟨⟨⟨hp.1,hp.2.1.2⟩,hp.2.2⟩,hp.2.1.1⟩
  · intro hp
    exact⟨hp.1.1.1,⟨⟨hp.2,hp.1.1.2⟩,hp.1.2⟩⟩
 rw[heq]
 unfold balance
 dsimp only[U1,t,u] at hc2 hc3 h2 h3 hdim_Amb'
 linarith only[hcod,hc2,hc3,h2,h3,hdim_Amb']

end
end Atlas71.Crop
end
namespace Atlas71.Crop.Pole
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
noncomputable section
open MvPolynomial

variable{R K:Type*} [CommRing R][Field K]

/-- Numerators of the inverse triangular substitution at the scaled variables. -/
def nums(H A B G D E:R):Fin 3→J R:=
 let z₀:J R:=MvPolynomial.X 0-C G
 let z₁:J R:=MvPolynomial.X 1-C A*z₀-C H*C D
 let z₂:J R:=MvPolynomial.X 2-C A*z₁-C B*C H*z₀-C H^2*C E
 ![z₀,z₁,z₂]

def back(φ:R →+* K)(b:K)(z:Fin 3→J R):J R →+* J K:=
 eval₂Hom (C.comp φ) (fun j=>C b^(j.val+1)*MvPolynomial.map φ (z j))

theorem back_monomial(φ:R →+* K)(b:K)(z:Fin 3→J R)(e:Exp)(a:R):
  back φ b z (monomial e a)=C b^wt e *
   MvPolynomial.map φ (C a*z 0^e 0*z 1^e 1*z 2^e 2):=by
 rw[mon_eq]
 simp only[back,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X',RingHom.comp_apply,
  MvPolynomial.map_C,wt,pow_add,pow_mul]
 norm_num
 ring

theorem integral(φ:R →+* K)(H:R)(b:K)(hb:φ H*b=1)
  (z:Fin 3→J R){Q:J R}{L:ℕ}(hQ:small Q L)(hd:C (H^L)∣Q):
  ∃U:J R,MvPolynomial.map φ U=back φ b z Q:=by
 classical
 have hc:(C b:J K)*C (φ H)=1:=by rw[mul_comm, ←map_mul,hb,map_one]
 have hterm (e:Exp) (he:e∈Q.support):
   ∃T:J R,MvPolynomial.map φ T=back φ b z (monomial e (Q.coeff e)):=by
  obtain⟨V,hV⟩:=hd
  have hcoeff:Q.coeff e=H^L*V.coeff e:=by rw[hV,coeff_C_mul]
  let B:=C (V.coeff e)*z 0^e 0*z 1^e 1*z 2^e 2
  refine⟨C (H^(L-wt e))*B,?_⟩
  have hsplit:(C (φ H):J K)^L =
    C (φ H)^wt e*C (φ H)^(L-wt e):=by
   rw[←pow_add,Nat.add_sub_of_le (hQ _ he)]
  have hpow:(C b:J K)^wt e*C (φ H)^wt e=1:=
   by rw[←mul_pow,hc,one_pow]
  have hmul:=congrArg (fun x=>x*(C (φ H)^(L-wt e)*MvPolynomial.map φ B)) hpow
  rw[back_monomial,hcoeff]
  simp only[B,map_mul,map_pow,MvPolynomial.map_C] at hmul ⊢
  rw[hsplit]
  linear_combination -hmul
 choose! T hT using hterm
 refine⟨∑e∈Q.support,T e,?_⟩
 rw[map_sum,Finset.sum_congr rfl hT, ←map_sum, ←Q.as_sum]

private theorem calc0{a b:R}(h:a*b=1)(x g:R):a*(b*(x-g))+g=x:=by
 linear_combination (x-g)*h
private theorem calc1{a b:R}(h:a*b=1)(x z d t:R):
  a*(b^2*(x-t*z-a*d))+t*(b*z)+d=b*x:=by
 linear_combination (b*(x-t*z-a*d)-d)*h
private theorem calc2{a b:R}(h:a*b=1)(x z y e t u:R):
  a*(b^3*(x-t*y-u*a*z-a^2*e))+t*(b^2*y)+u*(b*z)+e=b^2*x:=by
 linear_combination (b^2*(x-t*y-u*a*z-a^2*e)-u*b*z-(1+a*b)*e)*h

theorem back_fwd_x(φ:R →+* K)(H A B G D E:R)(b:K)(hb:φ H*b=1)
  (i:Fin 3):
  back φ b (nums H A B G D E) (fwd H A B G D E (MvPolynomial.X i))=C b^i.val*MvPolynomial.X i:=by
 have hc:(C (φ H):J K)*C b=1:=by rw[←map_mul,hb,map_one]
 fin_cases i <;>
  simp only[fwd,eval₂Hom_X',transform,Matrix.cons_val_zero,Matrix.cons_val_one,
   Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,back,map_add,map_mul,
   eval₂Hom_C,RingHom.comp_apply,nums,map_sub,MvPolynomial.map_X,MvPolynomial.map_C,
   map_pow]<;>norm_num
 · exact calc0 hc _ _
 · exact calc1 hc _ _ _ _
 · exact calc2 hc _ _ _ _ _ _

theorem back_fwd_coeff(φ:R →+* K)(H A B G D E:R)(b:K)(hb:φ H*b=1)
  (P:J R)(e:Exp):
  (back φ b (nums H A B G D E) (fwd H A B G D E P)).coeff e =
   b^idx e*φ (P.coeff e):=by
 classical
 have hm (m:Exp) (a:R):
   back φ b (nums H A B G D E) (fwd H A B G D E (monomial m a)) =
   monomial m (b^idx m*φ a):=by
  have hC:back φ b (nums H A B G D E) (fwd H A B G D E (C a))=C (φ a):=by
   simp only[fwd,back,eval₂Hom_C,RingHom.comp_apply]
  rw[mon_eq,mon_eq]
  simp only[map_mul,map_pow,back_fwd_x φ H A B G D E b hb,hC,idx,pow_add,pow_mul]
  norm_num
  ring
 conv_lhs=>rw[P.as_sum,map_sum,map_sum,coeff_sum]
 simp_rw [hm,coeff_monomial]
 by_cases he:e∈P.support
 · simp[he]
 · simp[he,notMem_support_iff.mp he]

theorem div_of_fwd[IsDomain R](H A B G D E:R)(hH:H≠0)
  {P:J R}{L:ℕ}(hP:small P L)(hd:C (H^L)∣fwd H A B G D E P)
  (e:Exp):H^idx e∣P.coeff e:=by
 let φ:=algebraMap R (FractionRing R)
 have hinj:Function.Injective φ:=IsFractionRing.injective R (FractionRing R)
 let b:=(φ H)⁻¹
 have hb:φ H*b=1:=mul_inv_cancel₀ ((map_ne_zero_iff φ hinj).mpr hH)
 obtain⟨Q,hQ⟩:=integral φ H b hb (nums H A B G D E) (fwd_small _ _ _ _ _ _ hP) hd
 refine⟨Q.coeff e,hinj ?_⟩
 have h:=congrArg (fun T:J (FractionRing R)=>T.coeff e) hQ
 change (MvPolynomial.map φ Q).coeff e=_ at h
 rw[coeff_map,back_fwd_coeff _ _ _ _ _ _ _ _ hb] at h
 rw[map_mul,map_pow,h,←mul_assoc,←mul_pow,hb,one_pow,one_mul]

end
end Atlas71.Crop.Pole
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop.Pole
noncomputable section
open K1_14 (L)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift)
open Koala6971.Order2 (Source2 RawSource2 hasse2 coeffAt2)
open Koala7000.TriNodeRank Koala7000.Plucker
open scoped Classical

def embed:=Polynomial.mapRingHom (algebraMap SeedPoly SeedField)
def liftBlock(H:Polynomial L):=H.map (algebraMap L SeedField)

theorem forward_eq(H:Polynomial L)(G:Polynomial SeedField):
  (forward2Gen H G).toRingHom =
   (fwd (liftBlock H) (liftBlock H).derivative (hasse2 (liftBlock H))
    G G.derivative (hasse2 G)).comp (MvPolynomial.map embed):=by
 apply MvPolynomial.ringHom_ext
 · intro p
   change forward2Gen H G (MvPolynomial.C p)=_
   rw[RingHom.comp_apply,MvPolynomial.map_C,fwd,MvPolynomial.eval₂Hom_C]
   change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p)=_
   rw[MvPolynomial.eval₂Hom_C]
   rfl
 · intro i
   change forward2Gen H G (MvPolynomial.X i)=_
   rw[RingHom.comp_apply,MvPolynomial.map_X,fwd,MvPolynomial.eval₂Hom_X']
   change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X i)=_
   rw[MvPolynomial.eval₂Hom_X']
   rfl


theorem pole_one{h:ℕ}{Dpole:PoleData h}(Crt:CRTLift Dpole)
  (i:Fin 2)(n g:ℕ){F:Source2}(hF:small (MvPolynomial.map embed F) n)
  (hp:F∈singleBlockPoleSliceSpace Crt i n g)(e:Exp):
  liftBlock (Dpole.block i)^idx e∣embed (F.coeff e):=by
 have h:=(mem_singleBlockPoleSpace_of_sliceSpace Crt i n g hp) 0 (Nat.zero_le _)
 rw[Koala7054.Contact.hasse_id] at h
 let G:=singleLift i Crt
 let H:=liftBlock (Dpole.block i)
 change (MvPolynomial.C (H^n):RawSource2) ∣
  (forward2Gen (Dpole.block i) G).toRingHom F at h
 rw[forward_eq,RingHom.comp_apply] at h
 have hh:H≠0:=((Dpole.monic i).map (algebraMap L SeedField)).ne_zero
 have hd:=div_of_fwd H H.derivative (hasse2 H) G G.derivative (hasse2 G) hh hF h e
 rw[MvPolynomial.coeff_map] at hd
 exact hd


end
end Atlas71.Crop.Pole
