import ProximityPrize.SubmissionLower.Tiny7101

/- Deep interpolation at 178460. Cost derivation from Estuary004–006 at
   39db4b51. The new source and multiplicity comparison use the full box. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 99000000
set_option maxRecDepth 75000
namespace Koala73.Pivot7101.Fee
open Finset
def net (h : ℕ) := levels 3300 h * payout 6000 h
def partialSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a => partialSum n a + net (a+n)
theorem net_prefix (n a : ℕ) :
    ∑ h ∈ range (a+n), net h = (∑ h ∈ range a, net h) + partialSum n a := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [← Nat.add_assoc, sum_range_succ, ih, partialSum, Nat.add_assoc]
theorem net180 : ∑ h ∈ range 180, net h = 1024959082671827 := by
  change ∑ h ∈ range (0+180), net h = _
  rw [net_prefix, sum_range_zero, zero_add]
  decide +kernel
theorem net360 : ∑ h ∈ range 360, net h = 1956594948291630 := by
  change ∑ h ∈ range (180+180), net h = _
  rw [net_prefix, net180]
  decide +kernel
theorem net540 : ∑ h ∈ range 540, net h = 2792211654894133 := by
  change ∑ h ∈ range (360+180), net h = _
  rw [net_prefix, net360]
  decide +kernel
theorem net720 : ∑ h ∈ range 720, net h = 3535564756319336 := by
  change ∑ h ∈ range (540+180), net h = _
  rw [net_prefix, net540]
  decide +kernel
theorem net900 : ∑ h ∈ range 900, net h = 4190808179527239 := by
  change ∑ h ∈ range (720+180), net h = _
  rw [net_prefix, net720]
  decide +kernel
theorem net1080 : ∑ h ∈ range 1080, net h = 4762450678997842 := by
  change ∑ h ∈ range (900+180), net h = _
  rw [net_prefix, net900]
  decide +kernel
theorem net1260 : ∑ h ∈ range 1260, net h = 5255312291131145 := by
  change ∑ h ∈ range (1080+180), net h = _
  rw [net_prefix, net1080]
  decide +kernel
theorem net1440 : ∑ h ∈ range 1440, net h = 5674480788647148 := by
  change ∑ h ∈ range (1260+180), net h = _
  rw [net_prefix, net1260]
  decide +kernel
theorem net1620 : ∑ h ∈ range 1620, net h = 6025268134985851 := by
  change ∑ h ∈ range (1440+180), net h = _
  rw [net_prefix, net1440]
  decide +kernel
theorem net1800 : ∑ h ∈ range 1800, net h = 6313166938707254 := by
  change ∑ h ∈ range (1620+180), net h = _
  rw [net_prefix, net1620]
  decide +kernel
theorem net1980 : ∑ h ∈ range 1980, net h = 6543806907891357 := by
  change ∑ h ∈ range (1800+180), net h = _
  rw [net_prefix, net1800]
  decide +kernel
theorem net2160 : ∑ h ∈ range 2160, net h = 6722911304538160 := by
  change ∑ h ∈ range (1980+180), net h = _
  rw [net_prefix, net1980]
  decide +kernel
theorem net2340 : ∑ h ∈ range 2340, net h = 6856253398967663 := by
  change ∑ h ∈ range (2160+180), net h = _
  rw [net_prefix, net2160]
  decide +kernel
theorem net2520 : ∑ h ∈ range 2520, net h = 6949613218596114 := by
  change ∑ h ∈ range (2340+180), net h = _
  rw [net_prefix, net2340]
  decide +kernel
theorem net2700 : ∑ h ∈ range 2700, net h = 7008932405681509 := by
  change ∑ h ∈ range (2520+180), net h = _
  rw [net_prefix, net2520]
  decide +kernel
theorem net2880 : ∑ h ∈ range 2880, net h = 7041241864158404 := by
  change ∑ h ∈ range (2700+180), net h = _
  rw [net_prefix, net2700]
  decide +kernel
theorem net3060 : ∑ h ∈ range 3060, net h = 7054667535194799 := by
  change ∑ h ∈ range (2880+180), net h = _
  rw [net_prefix, net2880]
  decide +kernel
theorem net3240 : ∑ h ∈ range 3240, net h = 7057623694038694 := by
  change ∑ h ∈ range (3060+180), net h = _
  rw [net_prefix, net3060]
  decide +kernel
theorem net3301 : ∑ h ∈ range 3301, net h = 7057673542357460 := by
  change ∑ h ∈ range (3240+61), net h = _
  rw [net_prefix, net3240]
  decide +kernel
theorem initial : levels 3300 0 = 1001429276 := by decide +kernel
end Koala73.Pivot7101.Fee
/- PivotFee71 -/
section
set_option autoImplicit false
namespace Koala73.Pivot7101
theorem bill_exact : bill 3300 6000 = 10971057713470540 := by
  have ht := Fee.total 3300 6000 (by decide)
  have hv := Fee.net3301
  unfold Fee.net at hv
  rw [show 3300+1 = (3301 : ℕ) by decide, hv, Fee.initial] at ht
  have close (v : ℕ) (h : v + 7057673542357460 = 1001429276 * (6000*(6000+1)/2)) :
      v = 10971057713470540 := by omega
  exact close _ ht
end Koala73.Pivot7101
end

noncomputable section
namespace Koala73.Pivot7101.Tail
open Finset
open scoped Classical
theorem total : (Tail.shape 1217).card = 2826840211593 := by
  simp only [Tail.shape,card_sigma,four_cost]
  decide +kernel
theorem reduced : (low 3300 6000 8082).card ≤ 10968230873258947 := by
  have h := bound (W:=3300) (m:=6000) (B:=8082) (n:=1217) (by decide) (by decide) (by decide)
  rw [bill_exact,total] at h
  exact (show ∀ k : ℕ, k + 2826840211593 ≤ 10971057713470540 → k ≤ 10968230873258947 from by intros; omega) _ h
end Koala73.Pivot7101.Tail
end
