import ProximityPrize.SubmissionBinaryLower.HomogeneousShearCoordinates6407
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.HasseDeriv
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
open Polynomial B6401ContactKerD B6401QuotInterp B6407ScaledShearPullback
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
def legal (w W s J t d:ℕ) (e:Diagonal w W s J t d):Prop:=
 grade e.val=d-cut J d∧tax w t J d≤ W∧cut J d≤ s
abbrev ShearSlots (w W s J t:ℕ):=
 Σ d:Fin (W+1),{e:Diagonal w W s J t d.val // legal w W s J t d.val e}
noncomputable instance (w W s J t:ℕ):Fintype (ShearSlots w W s J t):=inferInstance
end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
end
section
/-! One map imposes all added equations on all order-two fibres. The columns
at exceptional fibres are indexed separately for each local ordinate degree. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402JointMissSystem
open Polynomial B6401ContactKerD B6401QuotInterp
open B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem
open B6402ExceptionalSupport B6402ExceptionalInterpolation
set_option maxHeartbeats 1800000
variable {K Reg Bad V:Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
variable {w W s q T:ℕ}
abbrev Targets (Reg Bad:Type*) (s m b J T H:ℕ):=
 (Reg × B6402RegularSystem.Tests m s b J (T+s*H)) ⊕
  (Σ _i:Bad,Σ a:Fin b, ↥(testBox s J T H a.val))
variable (F:ContactPoly (Polynomial K)) (rx:Reg→K) (ry:Reg→K[X])
variable (bx:Bad→K) (byv:Bad→K[X]) (bf:Bad→(Fibre K)[X]) (a L:Bad→Fibre K)
variable (m b J H:ℕ) (d:Bad→ℕ)
end ProximityPrize.SubmissionBinaryLower.B6402JointMissSystem
end
section
/-! A single nonmultiple meets all primary and all missed-site equations.
All output width counts are cardinalities of the actual coefficient spaces. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402MissedInterpolation
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402CombinedInterpolation B6402ExceptionalSystem B6402ExceptionalSupport
open B6402ExceptionalInterpolation B6402ExceptionalFibres B6402LocalInput B6402JointMissSystem
open scoped BigOperators
set_option maxHeartbeats 2200000
variable {K I R B:Type*} [Field K] [CharP K 2] [Fintype I] [Fintype R] [Fintype B]
variable {w W WF s q T H:ℕ}
end ProximityPrize.SubmissionBinaryLower.B6402MissedInterpolation
end
section
/-! Closed local grade sums for the normal-form basis, including the j≥2 tail. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402LocalMoments
open B6401ContactKerD B6401QuotInterp B6402FilteredJets
open scoped BigOperators
set_option maxHeartbeats 1600000
def tri (n:ℕ):=(Finset.range n).biUnion fun a=> (Finset.range (n-a)).image fun b=> (a,b)
private theorem even_sum (n:ℕ):(∑ i∈Finset.range n,2*i)=n*(n-1):=by
 rw [←Finset.mul_sum,mul_comm,Finset.sum_range_id_mul_two]
private theorem cubic (n:ℕ):
  3*(∑ a∈Finset.range n, ∑ b∈Finset.range (n-a),2*b)+n=n^3:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw [Finset.sum_range_succ']
  simp only [Nat.add_sub_add_right,Nat.sub_zero,even_sum (n+1),Nat.add_sub_cancel]
  nlinarith only [ih]
theorem tri_sum (n j:ℕ):
  (∑ p∈tri n,(j+2*p.2))=j*(n*(n+1)/2)+(n^3-n)/3:=by
 rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,show (tri n).card=n*(n+1)/2 from card_tri n,mul_comm _ j]
 congr 1
 unfold tri
 rw [Finset.sum_biUnion]
 ·trans ∑ a∈Finset.range n, ∑ b∈Finset.range (n-a),2*b
  ·apply Finset.sum_congr rfl;intro a _
   rw [Finset.sum_image (by intro x _ y _ h;exact (Prod.mk.inj h).2)]
  ·have hc:=cubic n;omega
 ·intro a _ b _ h
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  rintro u huv hv
  obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp huv
  obtain ⟨r,_,e⟩:=Finset.mem_image.mp hv
  exact h (Prod.mk.inj e).1.symm
def basic (q n:ℕ):=q*(n*(n+1)/2)+(n^3-n)/3
def high (q n k:ℕ):=n*(k*(q+2)+k*(k-1)/2)+k*(n*(n-1))
theorem high_sum (q n endJ:ℕ):
  (∑ j∈Finset.Ico 2 endJ,∑ b∈Finset.range n,(q+j+2*b))=high q n (endJ-2):=by
 rw [Finset.sum_Ico_eq_sum_range]
 simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,even_sum]
 simp [high,Finset.sum_const,smul_eq_mul,←Finset.mul_sum,Finset.sum_range_id]
 <;> ring_nf
 rw [← Finset.mul_sum,Finset.sum_range_id]
def localMoment (m s:ℕ):=
 ∑ q∈Finset.range (min (s+1) m),
  let n:=m-q
  basic q n+(if q+1≤ s then basic (q+1) n else 0) +
   (if q+2≤ s then high q n (s-q+1-2) else 0)
/-- Decompose the local basis into the two triangular parts and rectangular higher-slope parts. -/
theorem local_moment (m s:ℕ):(∑ i:LocalBasisIdx m s,localWeight i.1)=localMoment m s:=by
 rw [Finset.sum_coe_sort]
 unfold localBasisFinset localMoment
 rw [Finset.sum_biUnion]
 ·apply Finset.sum_congr rfl
  intro q hq
  have hq_lt:q < min (s+1) m:=Finset.mem_range.mp hq
  let mq:=m - q
  let tri:=(Finset.range mq).biUnion fun a=> (Finset.range (mq - a)).image fun b=> (a,b)
  let S0:=tri.image fun ab=> (q,0,ab.1,ab.2)
  let S1:=if q+1≤s then tri.image fun ab=> (q,1,ab.1,ab.2) else ∅
  let S2:=if q+2≤s then
    (Finset.Ico 2 (s - q+1)).biUnion fun j=> (Finset.range mq).image fun b=> (q,j,0,b)
   else ∅
  have hd01:Disjoint S0 S1:=by
   rw [Finset.disjoint_left];intro x hx0 hx1
   simp only [S0,Finset.mem_image] at hx0;rcases hx0 with ⟨_,_,rfl⟩
   dsimp [S1] at hx1;split_ifs at hx1 with h
   ·simp only [Finset.mem_image] at hx1;rcases hx1 with ⟨_,_,h'⟩;simp at h'
   ·simp at hx1
  have hd012:Disjoint (S0 ∪ S1) S2:=by
   rw [Finset.disjoint_left];intro x hx01 hx2
   dsimp [S2] at hx2;split_ifs at hx2 with h
   ·simp only [Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image] at hx2
    rcases hx2 with ⟨j,hj,_,_,rfl⟩
    rcases Finset.mem_union.mp hx01 with hx0 | hx1
    ·simp only [S0,Finset.mem_image] at hx0;rcases hx0 with ⟨_,_,h'⟩
     have:j=0:=(Prod.mk.inj (Prod.mk.inj h').2).1.symm;omega
    ·dsimp [S1] at hx1;split_ifs at hx1 with h1
     ·simp only [Finset.mem_image] at hx1;rcases hx1 with ⟨_,_,h'⟩
      have:j=1:=(Prod.mk.inj (Prod.mk.inj h').2).1.symm;omega
     ·simp at hx1
   ·simp at hx2
  change (∑ x∈S0 ∪ S1 ∪ S2,localWeight x)=_
  rw [Finset.sum_union hd012,Finset.sum_union hd01]
  have small (j:ℕ):(∑ e∈tri.image (fun ab=> (q,j,ab.1,ab.2)),localWeight e)=basic (q+j) mq:=by
   rw [Finset.sum_image]
   ·exact tri_sum mq (q+j)
   ·intro a _ b _ e
    exact Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).1
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).2
  have hc0:(∑ e∈S0,localWeight e)=basic q mq:=by simpa [S0] using small 0
  have hc1:(∑ e∈S1,localWeight e)=if q+1≤ s then basic (q+1) mq else 0:=by
   dsimp [S1];split_ifs <;> simp [small]
  have hc2:(∑ e∈S2,localWeight e)=if q+2≤ s then high q mq (s-q+1-2) else 0:=by
   dsimp [S2];split_ifs with hk
   ·rw [Finset.sum_biUnion]
    ·trans ∑ j∈Finset.Ico 2 (s-q+1),∑ b∈Finset.range mq,(q+j+2*b)
     ·apply Finset.sum_congr rfl;intro j _
      rw [Finset.sum_image (by intro a _ b _ h;exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2)]
      rfl
     ·exact high_sum _ _ _
    ·intro j1 _ j2 _ hne
     dsimp only [Function.onFun]
     rw [Finset.disjoint_left];intro x hx1 hx2
     simp only [Finset.mem_image] at hx1 hx2
     rcases hx1 with ⟨_,_,rfl⟩;rcases hx2 with ⟨_,_,h'⟩
     exact hne (Prod.mk.inj (Prod.mk.inj h').2).1.symm
   ·simp
  rw [hc0,hc1,hc2]
 ·intro q1 _ q2 _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left];intro x hx1 hx2
  have hq1:x.1=q1:=by
   rcases Finset.mem_union.mp hx1 with h01 | h2
   ·rcases Finset.mem_union.mp h01 with h0 | h1
    ·simp only [Finset.mem_image] at h0;rcases h0 with ⟨_,_,rfl⟩;rfl
    ·split_ifs at h1 <;> [skip;simp at h1]
     simp only [Finset.mem_image] at h1;rcases h1 with ⟨_,_,rfl⟩;rfl
   ·split_ifs at h2 <;> [skip;simp at h2]
    simp only [Finset.mem_biUnion,Finset.mem_image] at h2;rcases h2 with ⟨_,_,_,_,rfl⟩;rfl
  have hq2:x.1=q2:=by
   rcases Finset.mem_union.mp hx2 with h01 | h2
   ·rcases Finset.mem_union.mp h01 with h0 | h1
    ·simp only [Finset.mem_image] at h0;rcases h0 with ⟨_,_,rfl⟩;rfl
    ·split_ifs at h1 <;> [skip;simp at h1]
     simp only [Finset.mem_image] at h1;rcases h1 with ⟨_,_,rfl⟩;rfl
   ·split_ifs at h2 <;> [skip;simp at h2]
    simp only [Finset.mem_biUnion,Finset.mem_image] at h2;rcases h2 with ⟨_,_,_,_,rfl⟩;rfl
  exact hne (hq1.symm.trans hq2)
end ProximityPrize.SubmissionBinaryLower.B6402LocalMoments
end
section
section
/-! Convert the actual extra row and column dimensions into the two
charges used in the Table 4 inequalities. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402InterpolationPrice
open B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6402PrimarySystem B6402QuotientSpace
open B6402ExceptionalSystem B6402JointMissSystem B6402RegularSystem B6402QuotientDimension
open scoped BigOperators
set_option maxHeartbeats 1500000
def regularCost (J s m b:ℕ):=b*(J+s-2*m+1)+b*(b-1)
end ProximityPrize.SubmissionBinaryLower.B6402InterpolationPrice
end
section
/-! Exact graded dimensions and a sufficient scalar budget for the
combined regular and exceptional interpolation map. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402DimensionBudget
open B6401ContactKerD B6401QuotInterp B6402QuotientSpace B6402PrimarySystem B6402Moments
open B6402JointMissSystem B6402LocalMoments B6402InterpolationPrice
open scoped BigOperators
set_option maxHeartbeats 1800000
def gMoment (w W s:ℕ):=yWeightSumClosed w W s+globalSlope w W s
noncomputable section
def fmSumTo (f:ℕ→ℕ) (n:ℕ):ℕ:=
 Nat.rec 0 (fun k acc=> Nat.add acc (f k)) n
theorem fmSum_eq (f:ℕ→ℕ) (n:ℕ): ∑ k∈Finset.range n,f k=fmSumTo f n:=by
 induction n with
 | zero=> rfl
 | succ n ih=> rw [Finset.sum_range_succ,ih];rfl
theorem fm_cond_ite (a b x y:ℕ):
  (if a≤b then x else y)=cond (Nat.ble a b) x y:=by
 by_cases h:a≤b
 ·simp only [h,ite_true,Nat.ble_eq_true_of_le h];rfl
 ·simp only [h,ite_false]
  have:Nat.ble a b=false:=by
   cases e:Nat.ble a b
   ·rfl
   ·exact absurd (Nat.le_of_ble_eq_true e) h
  rw [this];rfl
-- varsKerDExact
def fmE1 (wY W k r:ℕ):ℕ:=
 cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY)) W)
  (Nat.sub
   (Nat.mul (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)) 1)
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) 2) 1))
   (Nat.div (Nat.mul (Nat.mul wY (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)))
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)) 1)) 2))
  0
def fmE (wY W s:ℕ):ℕ:=
 fmSumTo (fun k=>
  Nat.add (cond (Nat.ble k s) (fmE1 wY W k 0) 0)
      (cond (Nat.ble (Nat.add k 1) s) (fmE1 wY W k 1) 0)) (Nat.add s 1)
theorem fmE_eq (wY W s:ℕ):varsKerDExact wY W s=fmE wY W s:=by
 unfold varsKerDExact fmE
 rw [fmSum_eq]
 congr 1;funext k
 simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
 simp only [fm_cond_ite,fmE1]
 rfl
theorem fm_cond_ite_and (a b c d x:ℕ):
  (if a≤b∧c≤d then x else 0)=cond (Nat.ble a b) (cond (Nat.ble c d) x 0) 0:=by
 rw [← fm_cond_ite, ← fm_cond_ite]
 by_cases h1:a≤b <;> by_cases h2:c≤d <;> simp [h1,h2]
theorem fm_min (a b:ℕ):min a b=cond (Nat.ble a b) a b:=by
 rw [← fm_cond_ite];by_cases h:a≤b <;> simp [h] <;> omega
-- yWeightSumClosed
def fmYB (wY rem r:ℕ):ℕ:=
 Nat.add (Nat.mul r (Nat.sub (Nat.mul (Nat.add (Nat.div rem (Nat.mul 2 wY)) 1) (Nat.add (Nat.div rem 2) 1))
   (Nat.div (Nat.mul (Nat.mul wY (Nat.div rem (Nat.mul 2 wY))) (Nat.add (Nat.div rem (Nat.mul 2 wY)) 1)) 2)))
  (Nat.sub (Nat.mul (Nat.mul (Nat.div rem (Nat.mul 2 wY)) (Nat.add (Nat.div rem (Nat.mul 2 wY)) 1)) (Nat.add (Nat.div rem 2) 1))
   (Nat.div (Nat.mul (Nat.mul (Nat.mul wY (Nat.div rem (Nat.mul 2 wY))) (Nat.add (Nat.div rem (Nat.mul 2 wY)) 1))
    (Nat.add (Nat.mul 2 (Nat.div rem (Nat.mul 2 wY))) 1)) 3))
def fmY1 (wY W k r:ℕ):ℕ:=
 cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY)) W)
  (fmYB wY (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) r) 0
def fmY (wY W s:ℕ):ℕ:=
 fmSumTo (fun k=>
  Nat.add (cond (Nat.ble k s) (fmY1 wY W k 0) 0)
      (cond (Nat.ble (Nat.add k 1) s) (fmY1 wY W k 1) 0)) (Nat.add s 1)
theorem fmY_eq (wY W s:ℕ):yWeightSumClosed wY W s=fmY wY W s:=by
 unfold yWeightSumClosed fmY
 rw [fmSum_eq]
 congr 1;funext k
 simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
 simp only [fm_cond_ite,fmY1,fmYB,yWeightSumBlock]
 rfl
-- globalSlope
def fmS1 (w W k r:ℕ):ℕ:=
 cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w)) W)
  (Nat.mul k (Nat.sub (Nat.mul (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)) 1)
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) 2) 1))
   (Nat.div (Nat.mul (Nat.mul w (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)))
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)) 1)) 2))) 0
def fmS (w W s:ℕ):ℕ:=
 fmSumTo (fun k=>
  Nat.add (cond (Nat.ble k s) (fmS1 w W k 0) 0)
      (cond (Nat.ble (Nat.add k 1) s) (fmS1 w W k 1) 0)) (Nat.add s 1)
theorem fmS_eq (w W s:ℕ):globalSlope w W s=fmS w W s:=by
 unfold B6402Moments.globalSlope fmS
 rw [fmSum_eq]
 congr 1;funext k
 simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
 simp only [fm_cond_ite_and,fm_cond_ite,fmS1]
 rfl
def fmG (w W s:ℕ):ℕ:=Nat.add (fmY w W s) (fmS w W s)
theorem fmG_eq (w W s:ℕ):gMoment w W s=fmG w W s:=by
 unfold gMoment fmG
 rw [fmY_eq,fmS_eq];rfl
-- rankKerD
def fmR (m s:ℕ):ℕ:=
 fmSumTo (fun q=>
  Nat.add (Nat.add (Nat.div (Nat.mul (Nat.sub m q) (Nat.add (Nat.sub m q) 1)) 2)
   (cond (Nat.ble (Nat.add q 1) s) (Nat.div (Nat.mul (Nat.sub m q) (Nat.add (Nat.sub m q) 1)) 2) 0))
   (cond (Nat.ble (Nat.add q 2) s) (Nat.mul (Nat.sub (Nat.sub s 1) q) (Nat.sub m q)) 0))
  (cond (Nat.ble (Nat.add s 1) m) (Nat.add s 1) m)
theorem fmR_eq (m s:ℕ):rankKerD m s=fmR m s:=by
 unfold rankKerD fmR
 rw [fm_min,fmSum_eq]
 simp only [fm_cond_ite]
 rfl
-- localMoment
def fmBasic (q n:ℕ):ℕ:=
 Nat.add (Nat.mul q (Nat.div (Nat.mul n (Nat.add n 1)) 2)) (Nat.div (Nat.sub (Nat.mul (Nat.mul n n) n) n) 3)
def fmHigh (q n k:ℕ):ℕ:=
 Nat.add (Nat.mul n (Nat.add (Nat.mul k (Nat.add q 2)) (Nat.div (Nat.mul k (Nat.sub k 1)) 2)))
  (Nat.mul k (Nat.mul n (Nat.sub n 1)))
def fmL (m s:ℕ):ℕ:=
 fmSumTo (fun q=>
  Nat.add (Nat.add (fmBasic q (Nat.sub m q))
   (cond (Nat.ble (Nat.add q 1) s) (fmBasic (Nat.add q 1) (Nat.sub m q)) 0))
   (cond (Nat.ble (Nat.add q 2) s) (fmHigh q (Nat.sub m q) (Nat.sub (Nat.add (Nat.sub s q) 1) 2)) 0))
  (cond (Nat.ble (Nat.add s 1) m) (Nat.add s 1) m)
theorem fmL_eq (m s:ℕ):localMoment m s=fmL m s:=by
 unfold localMoment fmL
 rw [fm_min,fmSum_eq]
 simp only [fm_cond_ite,basic,high,fmBasic,fmHigh,pow_succ,pow_zero,one_mul]
 rfl
theorem fm_bridgeRL (m s A B:ℕ) (hA:fmR m s=A) (hB:fmL m s=B):
  rankKerD m s=A∧localMoment m s=B:=by
 rw [fmR_eq,fmL_eq];exact ⟨hA,hB⟩
-- varsKerDUpperQ at a natural-number argument, scaled by 8 * wY
end
def sourceSize (w W s q T:ℕ):ℤ:=
 (varsKerDExact w W s:ℤ)*(T+1)-(q:ℤ)*gMoment w W s
def localSize (m s q T:ℕ):ℤ:=
 (rankKerD m s:ℤ)*(T+1)-(q:ℤ)*localMoment m s
theorem sourceSize_eq (w W s q T:ℕ) (hw:1< w) (cap:q*(W/(w-1))≤ T+1):
  (Fintype.card (Slots w W s q T):ℤ)=sourceSize w W s q T:=by
 have h:=global_dim w W s q T hw cap
 rw [global_moment _ _ _ (by omega)] at h
 have he:=congrArg (fun n:ℕ=> (n:ℤ)) h
 push_cast at he
 unfold sourceSize gMoment
 push_cast
 linarith only [he]
theorem localSize_eq (m s q T:ℕ) (cap:q*(s+2*m)≤ T+1):
  (Fintype.card (Seeds m s q T):ℤ)=localSize m s q T:=by
 have h:=local_dim m s q T cap
 rw [local_moment] at h
 have he:=congrArg (fun n:ℕ=> (n:ℤ)) h
 push_cast at he
 unfold localSize
 linarith only [he]
end ProximityPrize.SubmissionBinaryLower.B6402DimensionBudget
end
section
/-! Replace individual local orders by the four Table 4 bins and their
total order above three, including the seed-degree terms in the local cost. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402ProfileCosts
open B6401ContactKerD B6401QuotInterp B6402FilteredJets B6402Moments
open B6402LocalMoments B6402DimensionBudget
open scoped BigOperators
set_option maxHeartbeats 1800000
end ProximityPrize.SubmissionBinaryLower.B6402ProfileCosts
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6402OrderProfile
open B6402ProfileCosts
open scoped BigOperators
set_option maxHeartbeats 1500000
variable {I:Type*} [Fintype I]
noncomputable def count (k:I→ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> min (k i) 3=j).card
def primaryOrder (m b k:ℕ):=if k=2 then m else m-b
end ProximityPrize.SubmissionBinaryLower.B6402OrderProfile
end
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
open Polynomial B6401ContactKerD B6401QuotInterp
open B6402MixedDegree B6402SeedCoordinates B6402QuotientSpace B6402PrimarySystem
open B6407HomogeneousShear
open scoped BigOperators Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
section Map
variable {A B:Type*} [CommRing A] [CommRing B]
noncomputable def mapCPoly (f:A→+*B):ContactPoly A→+*ContactPoly B:=
 mapRingHom (mapRingHom (mapRingHom f))
theorem mapCPoly_contact (f:A→+*B) (P:ContactPoly A):
  mapCPoly f (contactDeriv P)=contactDeriv (mapCPoly f P):=by
 apply Polynomial.ext
 intro k
 apply Polynomial.ext
 intro j
 apply Polynomial.ext
 intro i
 simp only [mapCPoly,coe_mapRingHom,coeff_map,coeff_contactDeriv,coeff_add,coeff_dXBi,coeff_derivative,
  map_add,map_mul,map_natCast,map_one]
 cases k with
 | zero=> simp
 | succ k=>
  simp [coeff_derivative]
  rw [←coeff_map,Polynomial.map_mul]
  congr 2
  simp
end Map
section Seed
variable {K:Type} [Field K] [CharP K 2]
noncomputable abbrev constLift:ContactPoly K→+*ContactPoly (Polynomial K):=mapCPoly Polynomial.C
end Seed
end ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 1700000
variable {K:Type} [Field K] [CharP K 2]
variable {w W s:ℕ}
end ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
end
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
open Polynomial B6401ContactKerD B6401QuotInterp
open B6402PrimarySystem B6402FibreSlice B6407HomogeneousShear B6407ScaledShearPullback
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {L:Type} [Field L] [CharP L 2] {E:Type*} [Fintype E]
def ordinates (ι:K→+*L) (u:I→ K) (v:E→ L):I⊕E→ L:=
 Sum.elim (fun i=> ι (u i)) v
def orderKinds:I⊕E→ℕ:=Sum.elim (fun _=> 2) (fun _=> 1)
def fibrePowers:I⊕E→ℕ:=Sum.elim (fun _=> 4) (fun _=> 2)
end ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
open Polynomial B6401ContactKerD B6401QuotInterp B6402PrimarySystem B6402FibreSlice
open B6407MixedRegular
open scoped BigOperators Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {K L:Type} [Field K] [Field L] [CharP K 2] [CharP L 2]
end ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
end
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401QuotInterp B6401KerDOrders
open scoped BigOperators Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
section Finite
variable {K:Type*} [Field K] [CharP K 2]
def OrdinaryOrder (P:BiPoly K) (m:ℕ):Prop:=
 ∀ i j,i+j< m→(P.coeff j).coeff i=0
noncomputable def blow:BiPoly K→+*BiPoly K:=
 compRingHom (C (X:K[X])*X)
theorem blow_coeff (P:BiPoly K) (j:ℕ):((blow P).coeff j)=(X:K[X])^j*P.coeff j:=by
 change (P.comp (C (X:K[X])*X)).coeff j=_
 rw [comp_C_mul_X_coeff,mul_comm]
theorem blow_divisible (P:BiPoly K) (m:ℕ) (order:OrdinaryOrder P m):
  C (X:K[X])^m∣blow P:=by
 rw [←map_pow,C_dvd_iff_dvd_coeff]
 intro j
 rw [blow_coeff]
 by_cases enough:m≤ j
 ·exact dvd_mul_of_dvd_left (pow_dvd_pow _ enough) _
 ·have small:X^(m-j)∣P.coeff j:=X_pow_dvd_iff.mpr
   (fun i hi=> order i j (by omega))
  rw [show m=j+(m-j) by omega,pow_add]
  exact mul_dvd_mul dvd_rfl small
noncomputable def corrected (f h:BiPoly K):BiPoly K:=
 C (X:K[X])*f+X*h
/-- On the spatial fibre the correction has the nonzero term of degree five. -/
theorem corrected_exact_five (f h:BiPoly K) (a:K) (ne:a≠0)
  (regular:h.map (evalRingHom 0)=monomial 4 a)
  (order:OrdinaryOrder (corrected f h) 5):
  OrdinaryOrder (corrected f h) 5 ∧ ¬OrdinaryOrder (corrected f h) 6:=by
 refine ⟨order,?_⟩
 intro fail
 have fibre:(corrected f h).map (evalRingHom 0)=monomial 5 a:=by
  unfold corrected
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,regular]
  simp only [coe_evalRingHom,eval_X,C_0,zero_mul,zero_add]
  rw [mul_comm,monomial_mul_X]
 have c:=congrArg (fun p:K[X]=> p.coeff 5) fibre
 simp only [coeff_map,coe_evalRingHom,coeff_monomial_same] at c
 rw [←coeff_zero_eq_eval_zero,fail 0 5 (by decide)] at c
 exact ne c.symm
private theorem taylor_remainder (P:K[X]) (x:K):
  X^2∣taylor x P-C (P.eval x)+X*(taylor x P).derivative:=by
 rw [X_pow_dvd_iff]
 intro j below
 rcases (show j=0∨j=1 by omega) with rfl|rfl
 ·simp [coeff_add,coeff_sub,coeff_X_mul,taylor_coeff_zero]
 ·rw [coeff_add,coeff_sub]
  have e:(X*(taylor x P).derivative).coeff 1=(taylor x P).coeff 1:=by
   rw [mul_comm,show (1:ℕ)=0+1 by decide,coeff_mul_X,coeff_derivative]
   simp
  rw [e]
  simp [CharTwo.add_self_eq_zero]
/-- Evaluation along the Taylor graph after substitution of the first
coefficient. The input ordinate y is the actual fit value. -/
theorem shifted_eval (P:K[X]) (p:BiPoly K) (x y:K):
  (shiftBi x y p).eval (taylor x P-C y)=taylor x (p.eval P):=by
 unfold shiftBi
 rw [eval_comp,eval_add,eval_C,eval_X]
 have e:C y+(taylor x P-C y)=taylor x P:=by ring
 rw [e]
 simp only [taylor_apply]
 have eq:=Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=p) P
 simpa only [coe_compRingHom,add_comm] using eq
theorem chart_witness {f h:BiPoly K} (P:K[X]) (x y:K)
  (fit:P.eval x=y) (root:f.eval P=h.eval P*P.derivative)
  (ho:OrdinaryOrder (shiftBi x y h) 3)
  (ko:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5):
  ∃ Q V W:BiPoly K,
   blow (shiftBi x y h)=C (X:K[X])^3*V ∧
   blow (corrected (shiftBi x y f) (shiftBi x y h))=C (X:K[X])^5*W ∧
   ∃ U:K[X],Q=C U∧X*U=taylor x P-C y ∧
    (∀ j,(X^j∣V.eval U∧X^j∣W.eval U)↔X^(j+3)∣taylor x (h.eval P)):=by
 have first:(taylor x P-C y).eval 0=0:=by simp [taylor_eval,fit]
 obtain ⟨U,u⟩:=X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using first)
 obtain ⟨V,v⟩:=blow_divisible _ 3 ho
 obtain ⟨W,k⟩:=blow_divisible _ 5 ko
 have s1:=congrArg (fun p:BiPoly K=> p.eval U) v
 have s2:=congrArg (fun p:BiPoly K=> p.eval U) k
 have e:(C (X:K[X])*X:BiPoly K).eval U=taylor x P-C y:=by
  rw [eval_mul,eval_C,eval_X]
  exact u.symm
 simp only [blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,shifted_eval] at s1
 simp only [blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C] at s2
 have s2':X*taylor x (f.eval P)+(taylor x P-C y)*taylor x (h.eval P)=X^5*W.eval U:=by
  unfold corrected at s2
  simpa only [eval_add,eval_mul,eval_C,eval_X,shifted_eval] using s2
 rw [root,taylor_mul,taylor_derivative] at s2'
 have rem:X^2∣taylor x P-C y+X*(taylor x P).derivative:=by
  rw [←fit]
  exact taylor_remainder P x
 obtain ⟨D,d⟩:=rem
 have wv:W.eval U=V.eval U*D:=by
  have e0:X^5*W.eval U=X^5*(V.eval U*D):=by
   rw [←s2']
   calc
    _=taylor x (h.eval P)*(taylor x P-C y+X*(taylor x P).derivative):=by ring
    _=_:=by rw [s1,d];ring
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) e0
 refine ⟨C U,V,W,v,k,U,rfl,u.symm,?_⟩
 intro j
 constructor
 ·rintro ⟨hV,_⟩
  rw [s1,show j+3=3+j by omega,pow_add]
  exact mul_dvd_mul dvd_rfl hV
 ·intro z
  have h:X^j∣V.eval U:=by
   rw [s1,show j+3=3+j by omega,pow_add] at z
   exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp z
  exact ⟨h,by rw [wv];exact dvd_mul_of_dvd_left h _⟩
end Finite
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end
