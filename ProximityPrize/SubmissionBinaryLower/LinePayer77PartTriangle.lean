import ProximityPrize.SubmissionBinaryLower.LinePayer77PartBox
import ProximityPrize.SubmissionBinaryLower.LevelExclude77PartPrice
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Line77
open Polynomial ug2 ucb udo ubi ucV ucT.Weighted BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
namespace Plan
variable {c : Plan}
def lost (m t:ℕ):=∑ j ∈ Finset.range m,(m-j)*min j (t+1)
theorem lossEq (m t:ℕ) :
 2*(Fintype.card (TriangleT m t)+lost m t)=m*(m+1)*(t+1):=by
 rw [<- qkz]
 simp only [lost,TriangleT,Triangle,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 rw [Fin.sum_univ_eq_sum_range (fun j => (m-j)*(t+1-j)),
  Fin.sum_univ_eq_sum_range (fun j => (m-j)*(t+1)),<- Finset.sum_add_distrib]
 congr 1
 apply Finset.sum_congr rfl
 intro j _
 rw [<- mul_add,show t+1-j+min j (t+1)=t+1 by omega]
theorem triangle {m n t:ℕ} (le:n<=m) (small:n<=t+1) (pos:1<=n) :
 6*(Fintype.card (TriangleT m t):ℚ)+((n:ℚ)-1)*n*(n+1)<=3*(t+1:ℚ)*m*(m+1):=by
 have more:lost n t<=lost m t:=
  le_trans (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right (min j (t+1)) (Nat.sub_le_sub_right le j))
   (Finset.sum_le_sum_of_subset (Finset.range_mono le))
 have raw:6*Fintype.card (TriangleT m t)+(n-1)*n*(n+1)<=3*m*(m+1)*(t+1):=by
  have g:=lossEq n t
  have h:=lossEq m t
  have u:=uk8 n t small
  rw [show 3*m*(m+1)*(t+1)=3*(m*(m+1)*(t+1)) by ring]
  rw [show 3*n*(n+1)*(t+1)=3*(n*(n+1)*(t+1)) by ring] at u
  omega
 have q:=Nat.cast_le (α:=ℚ) |>.mpr raw
 push_cast [pos] at q
 linear_combination q
theorem plain {w:ℕ} (unit:10000<=w/\5 ∣ w) (c:Plan) :
 50000*(6*(Fintype.card (TriangleT (2*(w/5)) c.T):ℚ))<=c.rate*w^2:=by
 have a:5*(2*(w/5))=2*w:=by omega
 have e:((2*(w/5):ℕ):ℚ)=2*(w:ℚ)/5:=by
  have h:=Nat.cast_inj (R:=ℚ) |>.mpr a
  rw [Nat.cast_mul,Nat.cast_mul (m:=2) (n:=w)] at h
  norm_num only [Nat.cast_ofNat] at h
  linear_combination h/5
 have r:50000*((2*(w/5):ℕ):ℚ)*(((2*(w/5):ℕ):ℚ)+1)<=8002*(w:ℚ)^2:=by
  have h:(10000:ℚ)<=w:=by exact_mod_cast unit.1
  rw [e]
  linear_combination 2*mul_le_mul_of_nonneg_right h (Nat.cast_nonneg w)
 have bd:=Nat.cast_le (α:=ℚ) |>.mpr (xs5 (2*(w/5)) c.T)
 push_cast at bd r
 unfold rate
 linear_combination 150000*bd+3*mul_le_mul_of_nonneg_right r (show 0<=(c.T:ℚ)+1 by positivity)
theorem weightEq (h:c.Valid) {w:ℕ} (lo:40500<=w) (div:5 ∣ w) :
 5*c.weight w+2*c.cut=2*w:=by
 have:=h.multiple
 have:=h.cutHi
 unfold weight
 omega
theorem discounted (h:c.Valid) {w v:ℕ} (lo:40500<=v) (hi:v<=100000)
 (div:5 ∣ v) (le:v<=w) (unit:5 ∣ w) :
 50000*(6*(Fintype.card (TriangleT (c.weight w) c.T):ℚ))+c.saving v<=c.rate*w^2:=by
 have vx:=weightEq h lo div
 have wx:=weightEq h (lo.trans le) unit
 have ct:=h.cutHi
 have t:=h.lower
 have tr:=triangle (m:=c.weight w) (n:=c.weight v) (t:=c.T) (by omega) (by omega) (by omega)
 have equality {w:ℕ} (eq:5*c.weight w+2*c.cut=2*w) :
  (c.weight w:ℚ)=2*((w:ℚ)-c.cut)/5:=by
  have p:=Nat.cast_inj (R:=ℚ) |>.mpr eq
  push_cast at p
  linear_combination p/5
 have high:(5000:ℚ)<=c.cut:=by exact_mod_cast h.cutLo
 have pos:0<=2*((w:ℚ)+v)+16000*c.cut-20000:=by
  linear_combination 16000*high+2*(Nat.cast_nonneg (α:=ℚ) w)+2*(Nat.cast_nonneg (α:=ℚ) v)
 have gain:=mul_nonneg (sub_nonneg.mpr (Nat.cast_le (α:=ℚ) |>.mpr le)) pos
 unfold saving tri rate
 rw [equality wx,equality vx] at tr
 rw [equality vx]
 linear_combination 50000*tr+3*mul_nonneg (show 0<=(c.T:ℚ)+1 by positivity) gain
theorem triBound (h:c.Valid) {m:ℕ} (lo:0 < m) (hi:m<=40000) :
 6*(Fintype.card (TriangleT m c.T):ℚ)<=c.tri m:=by
 unfold tri
 exact le_sub_iff_add_le.mpr (triangle le_rfl (hi.trans (h.lower.trans (Nat.le_succ _))) lo)
theorem move (h:c.Valid) {t n m v db dt du ix back j l g boost cut q z ds yy F E l₀ k₀ : ℚ}
 (b:Ledger77.Line t n m v db dt du ix back j l g boost cut q z ds yy F E)
 (large:g<=k₀) (slope:40*g+27*l₀<=40*k₀+27*l)
 (paid:c.buy F n m v j db dt ix l₀ k₀ (1476740-l₀-j) (Ledger77.face t v db dt du ix j l₀ k₀ q z)) :
 c.buy F n m v j db dt ix l g yy E:=
 b.transfer large slope (sub_nonneg.mpr h.lo) h.hi
  (by exact_mod_cast (h.cutHi.trans (by decide:(14000:ℕ)<=40500))) paid
end Plan
end ProximityPrize.SubmissionBinaryLower.Line77
end
