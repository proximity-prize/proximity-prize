import ProximityPrize.SubmissionLower.UltraFractionLocalBase
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators ENat
noncomputable section
open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}
variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}
namespace Tower
open Absolute
variable {r s : Jets5} {v w j₀ d : ℕ} {D : Op} {I : Layer W}
variable {ss tt unit : ℕ}

def rectLayer (hp : W.IsPrime) (t : Fin 5) (a b c : ℕ) : Layer W :=
  push (push (push (start hp) (basic 4) b) (basic 3) a) (basic t) c

lemma rectDiff (i j k : ℕ) (f : Jets5) :
    (basic 4)^[j] ((basic 3)^[i] ((basic t)^[k] f)) = diff t i j k f := by
  change (pderiv 4)^[j] ((pderiv 3)^[i] ((pderiv t)^[k] f)) = _
  rw [((commute5 3 t).iterate_left i).iterate_right k _,
    ((commute5 4 t).iterate_left j).iterate_right k _,
    ((commute5 4 3).iterate_left j).iterate_right i _]
  rfl

lemma rectLayer_iff (hp : W.IsPrime) :
    f ∈ (rectLayer hp t a b c).part n ↔ van t W a b c n f := by
  unfold rectLayer
  constructor
  · intro hf i j k h
    have hx := push_iff.mp (push_iff.mp (push_iff.mp hf k) i) j
    simpa only [rectDiff, start, if_neg (show n-c*k-a*i-b*j ≠ 0 by omega)] using hx
  · intro hf
    apply push_iff.mpr
    intro k
    apply push_iff.mpr
    intro i
    apply push_iff.mpr
    intro j
    by_cases h : n-c*k-a*i-b*j = 0
    · rw [h,(start hp).zero];exact Submodule.mem_top
    simpa only [rectDiff,start,if_neg h] using hf i j k (by omega)

lemma rectLayer_rank (hxy : Axes W x y) (h : Axis W t q)
    (htt : 0 < tt) (hss : tt ≤ ss) :
    PaidScaled hxy.prime (rectLayer hxy.prime t tt tt ss) 3 (6*tt*tt*ss) tt := by
  intro n hn hN
  have he : (rectLayer hxy.prime t tt tt ss).part n = thick t W tt tt ss n := by
    ext z;exact rectLayer_iff hxy.prime
  rw [he]
  exact three_lowerScaled hxy h htt htt (htt.trans_le hss) hN hN (hN.trans (Nat.mul_le_mul_right _ hss))

end Tower
end Rect
end
end Koala7054
