import ProximityPrize.SubmissionBinaryLower.NativeLabelPayments6407
import ProximityPrize.SubmissionBinaryLower.B6407CapSound
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked

open P64Caps.Weighted B6407IntFarkas
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

abbrev base : ℕ := 6850
abbrev slopeCap : ℕ := 4850
abbrev regularDepth : ℕ := 1750
abbrev finiteDepth : ℕ := 92
abbrev ordinateCap : ℕ := 20400
abbrev priceDegree : ℕ := 39800
abbrev priceWeight : ℕ := 42143650315
abbrev priceGap : ℕ := 113742765
abbrev auxSeed (q : ℕ) := 900000000*q
abbrev priceSeed (q : ℕ) := 900514100*q
abbrev priceBudget (q : ℕ) := 5999999000000000000*q

def priceWitness (q : ℕ) : CapWitness :=
  if q=1 then ⟨true,654,10660826602,253,201,433172,6635343516,10660987367,0,0⟩ else ⟨true,654,10660826602,253,201,433172,6635343516,21321974734,0,0⟩

theorem priced_check (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance base priceDegree priceWeight priceGap q (priceSeed q)
      (priceBudget q) (priceWitness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem height_budget (q H : ℕ) (height : H≤106*q) :
    auxSeed q+slopeCap*H≤priceSeed q := by
  simp only [auxSeed,slopeCap,priceSeed]
  omega

/-- Spatial weight of the capturing resultant after dividing the regular locator. -/
def sourceWeight (nReg nThree nFinite : ℕ) : ℕ :=
  2*(base*1481948+regularDepth*(nReg+nThree)+finiteDepth*nFinite)-1

theorem cleaned_weight {W WF nReg nThree nFinite : ℕ}
    (wf : WF≤5540540) (three : nThree≤10999) (finite : nFinite≤65399)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)) :
    W≤priceWeight := by
  have raw' := raw.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
    (sourceWeight nReg nThree nFinite))
  have pos : 1≤2*(base*1481948+regularDepth*(nReg+nThree)+finiteDepth*nFinite) := by
    exact (by decide : 1≤2*(base*1481948)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight at raw'
  zify [pos] at raw' three finite ⊢
  norm_num [base,regularDepth,finiteDepth,slopeCap,priceWeight] at raw' ⊢
  linarith only [raw',three,finite]

/-- The agreement term cancels with the interpolation root budget after
removing the regular locator. Only finite-one misses add to the deficit. -/
theorem cleaned_deficit (W WF nReg nThree nFinite fits fitFinite : ℕ)
    (G lineSum charge : ℤ)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574))
    (wf : 1048574≤WF) (finite : nFinite≤65399)
    (gap : G<20972) (rootGap : G=(WF:ℤ)-1048574-charge)
    (order : (2*base:ℤ)*fits+2*regularDepth*nThree+2*finiteDepth*fitFinite+slopeCap*charge≤lineSum) :
    (W:ℤ)-lineSum+2*base*(fits-1481948)≤priceGap := by
  have sp : 1≤2*(base*1481948+regularDepth*(nReg+nThree)+finiteDepth*nFinite) := by
    simp only [base,regularDepth,finiteDepth]
    omega
  unfold sourceWeight at raw
  zify [sp,wf] at raw
  simp only [base,regularDepth,finiteDepth,slopeCap,priceGap] at raw order ⊢
  omega

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked
