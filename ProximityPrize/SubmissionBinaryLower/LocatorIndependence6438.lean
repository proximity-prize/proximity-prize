import ProximityPrize.SubmissionBinaryLower.LocatorBridge6438
set_option Elab.async false
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace ProximityPrize.SubmissionBinaryLower.LocatorData6438
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "ψ" => algebraMap BF64 K
theorem dot34_0 : wd 0xc464723ea6f4e15 * entry coeffs 13 + wd 0x5ad8f0dbad6c85f3 * entry coeffs 14 + wd 0xf27eb65c3ab12d9a * entry coeffs 15 + wd 0x9f9823ff80e7a2d3 * entry coeffs 16 = 1 := by decide +kernel
theorem dot34_1 : wd 0xc464723ea6f4e15 * sqn 10 (entry coeffs 3) + wd 0x5ad8f0dbad6c85f3 * sqn 10 (entry coeffs 4) + wd 0xf27eb65c3ab12d9a * sqn 10 (entry coeffs 5) + wd 0x9f9823ff80e7a2d3 * sqn 10 (entry coeffs 6) = 0 := by decide +kernel
theorem dot34_2 : wd 0xc464723ea6f4e15 * sqn 11 (entry coeffs 2) + wd 0x5ad8f0dbad6c85f3 * sqn 11 (entry coeffs 3) + wd 0xf27eb65c3ab12d9a * sqn 11 (entry coeffs 4) + wd 0x9f9823ff80e7a2d3 * sqn 11 (entry coeffs 5) = 0 := by decide +kernel
theorem dot34_3 : wd 0xc464723ea6f4e15 * sqn 12 (entry coeffs 1) + wd 0x5ad8f0dbad6c85f3 * sqn 12 (entry coeffs 2) + wd 0xf27eb65c3ab12d9a * sqn 12 (entry coeffs 3) + wd 0x9f9823ff80e7a2d3 * sqn 12 (entry coeffs 4) = 0 := by decide +kernel
theorem independent34 (u v w : K)
    (h : ∀ i : ℕ, 3 ≤ i → i ≤ 6 →
      ψ (entry coeffs (i+10)) =
      u * ψ (sqn 10 (entry coeffs i)) + v * ψ (sqn 11 (entry coeffs (i-1))) +
      w * ψ (sqn 12 (entry coeffs (i-2)))) : False := by
  have a0 := congrArg ψ dot34_0
  have a1 := congrArg ψ dot34_1
  have a2 := congrArg ψ dot34_2
  have a3 := congrArg ψ dot34_3
  simp only [map_add,map_mul,map_one,map_zero] at a0 a1 a2 a3
  have z : (1:K) = 0 := by
    linear_combination -a0 + u*a1 + v*a2 + w*a3 + (ψ (wd 0xc464723ea6f4e15)) * (h 3 (by decide) (by decide)) + (ψ (wd 0x5ad8f0dbad6c85f3)) * (h 4 (by decide) (by decide)) + (ψ (wd 0xf27eb65c3ab12d9a)) * (h 5 (by decide) (by decide)) + (ψ (wd 0x9f9823ff80e7a2d3)) * (h 6 (by decide) (by decide))
  exact one_ne_zero z
end ProximityPrize.SubmissionBinaryLower.LocatorData6438
