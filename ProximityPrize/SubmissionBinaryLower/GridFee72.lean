import ProximityPrize.SubmissionBinaryLower.BandPrice70
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Band70
open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates
open B6402FilteredJets B6402ProductJets B6402PrimarySystem B6402QuotientSpace
open B6402LocalSupport B6402ExceptionalSupport B6402ExceptionalSystem P64Found
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
open scoped Classical
def gapGrid72 (j k:ℕ):ℤ:=(newN 5179 j k:ℤ)-newN 5174 j k
theorem gap_sumGrid72 (j h:ℕ) (he:j+h≤912):
    2*(∑k∈Finset.range h,gapGrid72 j k)≤5*h+1:=by
  have e:∑k∈Finset.range h,gapGrid72 j k =
      2*h+(newN 5179 j 0:ℤ)-newN 5179 j h:=by
    induction h with
    | zero=>simp
    | succ h ih=>
      rw[Finset.sum_range_succ,ih (by omega)]
      unfold gapGrid72 newN
      omega
  rw[e]
  unfold newN
  omega

theorem sharedGrid72 (q T H j k:ℕ) (he:j+k≤912) (hH:H≤42*q):
    block q T j k (newN 5179 j k)-block q (T-H) j k (newN 5174 j k) -
    (block q T j k (oldN 2582 j k)-block q (T-H) j k (oldN 2580 j k)) ≤
      (gapGrid72 j k-2)*(T+1)+170000*q:=by
  have hu:=block_upper q T H j k (newN 5174 j k) (newN 5179 j k) (by unfold newN;omega)
  have hl:=block_lower q T H j k (oldN 2580 j k) (oldN 2582 j k)
    (by unfold oldN;omega) (by unfold oldN;omega)
  have diff:(oldN 2582 j k:ℤ)-oldN 2580 j k=2:=by unfold oldN;omega
  have feeGrid72:(newN 5174 j k:ℤ)*H≤110000*q:=by
    have he:=Nat.mul_le_mul (show newN 5174 j k≤2600 by unfold newN;omega) hH
    exact_mod_cast (show newN 5174 j k *H≤110000*q by omega)
  rw [diff] at hl
  unfold gapGrid72
  linarith only [hu,hl,feeGrid72]
end
end ProximityPrize.SubmissionBinaryLower.Band70

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.Band70
open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates
open B6402FilteredJets B6402ProductJets B6402PrimarySystem B6402QuotientSpace
open B6402LocalSupport B6402ExceptionalSupport B6402ExceptionalSystem P64Found
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
open scoped Classical
def feeGrid72 (q T H j h:ℕ) (A B:ℕ→ℕ→ℕ) :ℤ :=
  line q T j A (h+1)-line q (T-H) j B h

theorem fee_boundGrid72 (q T H j h:ℕ) (he:j+h=912) (hH:H≤42*q):
    2*(feeGrid72 q T H j h (newN 5179) (newN 5174)-feeGrid72 q T H j h (oldN 2582) (oldN 2580))≤
    (3*(h:ℤ)-891)*(T+1)+(340000*(h:ℤ)+155000000)*q := by
  have hu:=block_upper q T H j h 0 (newN 5179 j h) (by omega)
  have hl:=block_lower q T H j h 0 (oldN 2582 j h) (by omega) (by unfold oldN;omega)
  have n1:(newN 5179 j h:ℤ)=2134:=by unfold newN;omega
  have n2:(oldN 2582 j h:ℤ)=2582-h:=by unfold oldN;omega
  have z:block q (T-H) j h 0=0:=by simp [block]
  rw[n1,z] at hu
  rw[n2,z] at hl
  push_cast at hu hl
  have sum:line q T j (newN 5179) h-line q (T-H) j (newN 5174) h-
      (line q T j (oldN 2582) h-line q (T-H) j (oldN 2580) h) ≤
      ((∑k∈Finset.range h,gapGrid72 j k)-2*h)*(T+1)+170000*h*q:=by
    have l:=Finset.sum_le_sum (s:=Finset.range h)
      (fun k hk=>sharedGrid72 q T H j k (by have:=Finset.mem_range.mp hk;omega) hH)
    simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul] at l
    unfold line
    linarith only[l]
  have g:=mul_le_mul_of_nonneg_right (gap_sumGrid72 j h he.le) (show (0:ℤ)≤T+1 by positivity)
  have step (N:ℕ→ℕ→ℕ):line q T j N (h+1)=line q T j N h+block q T j h (N j h):=
    Finset.sum_range_succ _ _
  unfold feeGrid72
  rw[step,step]
  linarith only[hu,hl,sum,g,show (0:ℤ)≤T by positivity,show (0:ℤ)≤q by positivity,show (0:ℤ)≤(h:ℤ)*q by positivity]

theorem fee_sumGrid72 (q T H r s:ℕ) (hs:r<s) (A B:ℕ→ℕ→ℕ) :
    count s r q T A-count (s-1) r q (T-H) B =
      ∑h∈Finset.range (s-r), feeGrid72 q T H (s-h) h A B:=by
  unfold count feeGrid72
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [show s-r=s-1-r+1 by omega, Finset.sum_range_succ']
  have hz:line q (T-H) (s-0) B 0=0:=by simp [line]
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro h _
  rw [show s-1-h=s-(h+1) by omega]

theorem pay_eachGrid72 (q T H:ℕ) (hH:H≤42*q) :
    count 912 14 q T (newN 5179)-count 911 14 q (T-H) (newN 5174) -
    (count 912 14 q T (oldN 2582)-count 911 14 q (T-H) (oldN 2580)) ≤
    (204071:ℤ)*(T+1)+200000000000*q:=by
  have sumBound (n:ℕ) (hn:n≤898):
      4*∑h∈Finset.range n, (feeGrid72 q T H (912-h) h (newN 5179) (newN 5174)-
        feeGrid72 q T H (912-h) h (oldN 2582) (oldN 2580)) ≤
      (3*(n:ℤ)*(n-1)-1782*n)*(T+1)+(340000*(n:ℤ)*(n-1)+310000000*n)*q:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw[Finset.sum_range_succ]
      push_cast
      linarith only[ih (by omega),fee_boundGrid72 q T H (912-n) n (by omega) hH]
  have h:=sumBound 898 le_rfl
  rw [Finset.sum_sub_distrib] at h
  rw [fee_sumGrid72 q T H 14 912 (by decide),fee_sumGrid72 q T H 14 912 (by decide)]
  change 4*((∑h∈Finset.range (912-14),_)-(∑h∈Finset.range (912-14),_)) ≤ _ at h
  push_cast at h
  linarith only[h,show (0:ℤ)≤q by positivity,show (0:ℤ)≤T by positivity]
end
end ProximityPrize.SubmissionBinaryLower.Band70

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.Band70
open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates
open B6402FilteredJets B6402ProductJets B6402PrimarySystem B6402QuotientSpace
open B6402LocalSupport B6402ExceptionalSupport B6402ExceptionalSystem P64Found
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
open scoped Classical
theorem thin_chargeGrid72 (q T H:ℕ) (hH:H≤42*q) :
    (Fintype.card (Pick (pad 5179) 2582 912 14 5179 q T):ℤ)-
      Fintype.card (Pick (pad 5179-2) 2580 911 14 5174 q (T-H)) ≤
    (Fintype.card (Seeds 2582 912 q T):ℤ)-Fintype.card (Seeds 2580 911 q (T-H))+
     ((204071:ℤ)*(T+1)+200000000000*q):=by
  rw[split_new _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
     split_new _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
     split_old 2582 912 14 q T (by decide),split_old 2580 911 14 q (T-H) (by decide)]
  push_cast
  rw [high_count,high_count,high_count,high_count]
  linarith only[pay_eachGrid72 q T H hH]
end
end ProximityPrize.SubmissionBinaryLower.Band70
