/- Private Binary 64.70 development; Apache-2.0. Generic lemmas adapted from Proximity Prize Contributors (public #913 commit 4456876687b36f168dbb89ba3944d5de01f152f1), earlier #910 sources, and private 64.69 work. Preserves upstream attribution. -/
import ProximityPrize.SubmissionBinaryLower.BinaryQuadSharp6470
import ProximityPrize.SubmissionBinaryLower.BinaryQuadModel6470
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadGeneric6470
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402DimensionBudget B6402Moments B6402LocalMoments B6402SeedCoordinates B6402MixedDegree
open B6402FilteredJets (localWeight)
open BinaryQuadSharp6470
open scoped BigOperators
set_option maxHeartbeats 2000000
def qlb (W d m s:ℕ) (c:ℚ):ℚ:=
 ((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-c*wY))/((N:ℚ)*m*m)
theorem qlb_ge_secant (W d m s:ℕ) (hm:0< m) {lo hi c:ℚ}
 (hlo:lo≤ c) (hhi:c≤ hi) (hlt:lo< hi):
 let t:=(c-lo)/(hi-lo)
 (1-t)*qlb W d m s lo+t*qlb W d m s hi≤qlb W d m s c:=by
 intro t
 unfold qlb
 let D:ℚ:=(N:ℚ)*m*m
 have npos:(0:ℚ)< N:=by decide
 have mpos:(0:ℚ)< m:=by exact_mod_cast hm
 have dpos:0< D:=by dsimp[D];positivity
 have hden:0< hi-lo:=sub_pos.mpr hlt
 have ht0:0≤ t:=div_nonneg (sub_nonneg.mpr hlo) hden.le
 have ht1:t≤1:=(div_le_one hden).mpr (sub_le_sub_right hhi lo)
 have hx:c=(1-t)*lo+t*hi:=by dsimp[t];field_simp[hden.ne'];ring
 have hW:((W:ℚ)-c*wY)=(1-t)*((W:ℚ)-lo*wY)+t*((W:ℚ)-hi*wY):=by
  rw[hx]
  ring
 have hconv:=upperSafe_convex wY W (s-d) ((W:ℚ)-lo*wY) ((W:ℚ)-hi*wY) t ht0 ht1
 rw[←hW] at hconv
 change (1-t)*(((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-lo*wY))/D)+
  t*(((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-hi*wY))/D)≤_
 rw[show ∀ v l r:ℚ,(1-t)*((v-l)/D)+t*((v-r)/D)=(v-((1-t)*l+t*r))/D from
  fun _ _ _=> by ring]
 exact div_le_div_of_nonneg_right (sub_le_sub_left hconv _) dpos.le
theorem qlb_le_exact (W d m s WF:ℕ) (hm:0<m) (hW:WF≤W)
 {c:ℚ} (hc:c*wY≤WF):qlb W d m s c ≤
 ((varsKerDExact wY W s:ℚ)-varsKerDExact wY (W-WF) (s-d))/((N:ℚ)*m*m):=by
 have sub_le:((W-WF:ℕ):ℚ)≤(W:ℚ)-c*wY:=by rw[Nat.cast_sub hW];linarith only[hc]
 have hup:=upper_sound wY W (W-WF) (s-d) ((W:ℚ)-c*wY) (by decide) (Nat.sub_le _ _) sub_le
 exact div_le_div_of_nonneg_right (sub_le_sub_left (hup.trans (le_max_right (1:ℚ) _)) _) (by positivity)
theorem global_cost (W s:ℕ):
  gMoment wY W s≤ varsKerDExact wY W s*(W/(wY-1)):=by
 unfold gMoment
 rw[←global_moment _ _ _ (by decide)]
 calc
  (∑ e:KerDIdx wY W s,grade e.1) ≤ ∑ _e:KerDIdx wY W s,W/(wY-1):=
  Finset.sum_le_sum fun e _=> global_grade_le _ _ _ (by decide) e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_kerDIdx _ _ _ (by decide),Nat.cast_id]
theorem local_cost (m s:ℕ):localMoment m s≤ rankKerD m s*(s+2*m):=by
 rw[←local_moment]
 calc
  (∑ e:LocalBasisIdx m s,localWeight e.1) ≤ ∑ _e:LocalBasisIdx m s,(s+2*m):=
  Finset.sum_le_sum fun e _=> local_grade_le _ _ e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_localBasisIdx,Nat.cast_id]
def fit (hit:Bool) (a:ℕ):=if hit then a else 0
theorem between {a b c d t:ℚ} (h₀:0≤ t) (h₁:t≤1) (hl:a< c) (hr:b< d):
  (1-t)*a+t*b<(1-t)*c+t*d:=by
 by_cases h:t=0
 ·simpa [h] using hl
 have pos:0< t:=lt_of_le_of_ne h₀ (Ne.symm h)
 have hm:=mul_lt_mul_of_pos_left hr pos
 have he:=mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr h₁)
 linarith
theorem sum_fit_eq {I:Type*} [Fintype I] [DecidableEq I] (S:Finset I) (f:I→ℕ):
  (∑ i,fit (decide (i∈S)) (f i))=∑ i∈S,f i:=by
 rw[show S=Finset.univ.filter (·∈S) by ext i;simp,Finset.sum_filter]
 simp[fit]

end ProximityPrize.SubmissionBinaryLower.BinaryQuadGeneric6470
