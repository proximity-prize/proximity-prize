import ProximityPrize.SubmissionLower.Charge7101

/- Adapted from eylonyogev’s 71.00 proof for the 178460 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
/- PivotTailTest71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 35000
noncomputable section
namespace Koala73.Pivot7101.Tail
open Filtration Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Module Slab7101
open scoped Polynomial Classical
variable {F : Type*} [Field F] [Infinite F] {ι : Type*} [Fintype ι] {k : ℕ}
variable {x : ι ↪ F} {y : ι → F} {a : F} {S : Set (Fin (3+1) → F)} {h : Form F 3}
attribute [local irreducible] srcCost low layers
theorem test (hn : Fintype.card ι = 262144) (ha : ∀ i, x i ≠ a)
    (hz : realized x y a 131072 178460 S) (hk : k ≤ 1800)
    (hh : Block k S h) {w q M : ℕ}
    (hw : w ≤ weightedTotalDegree Fin.val h) (hq : q ≤ h.totalDegree)
    (ht : M≤1800) (stop : 3300 < (M+1)*w ∨ 8082 < (M+1)*q) :
    1085741493868304 < k * 6579786808758 + layers Slab7101.U Slab7101.V 3 3300 8082 w q M := by
  have he : srcCost 3 3300 8082 1070760000 131072 ≤
      262144 * 10968230873258947 +
      (178460-131072)*(k * 6579786808758 + layers Slab7101.U Slab7101.V 3 3300 8082 w q M) := by
    apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ reduced) _)
    rw [←mass,←hn,layers_correct Slab7101.valid passes (by decide : 3300<3301),←sum_vol]
    refine Tail.budget (y:=y) ha (fun j => Filtration.volume 3 3300 8082 w q (j+1-k)) ?_ ?_
    · intro j hj L hl
      apply power_rank hh.1 hw (hq.trans (degree_le (Loom.highest _ _)))
      intro p hp
      obtain ⟨hv,hx⟩ := projected ha hz (by omega : 178460≤131072+(178460-131072))
        (by omega : L+1+(178460-131072)*j≤6000*178460) hp
      exact ⟨hv,hh.2 j (by omega) p hv hx⟩
    left
    rw [show k+M+1-k=M+1 by omega]
    simp only [Filtration.volume]; split <;> omega
  rw [size] at he
  omega
end Koala73.Pivot7101.Tail
end
end
/- GlenLimits71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest7101.Glen
open Finset Filtration Geometry Slab7101 MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Slices Slices.Orbit Filtration.Third7101
variable {S T : Points} {k z y M R : ℕ} {h v : Forms} {r : I → K}
attribute [local irreducible] layers rows
theorem ban (hr : Fits r S) (hk : k ≤ 1800) (hh : Block k S v)
    (hm : M ≤ 1800) (hst : 3300 < (M+1)*z ∨ 8082 < (M+1)*y)
    (hl : layers Slab7101.U Slab7101.V 3 3300 8082 z y M = R)
    (hx : k*6579786808758+R ≤ 1085741493868304)
    (hz : z ≤ weightedTotalDegree Fin.val v) (hy : y ≤ v.totalDegree) : False := by
  unfold Fits at hr
  have hn : Fintype.card I = 262144 := IRSProfile.card_index
  have ha := Pivot7101.Tail.test hn pins_away hr hk hh hz hy hm hst
  rw [hl] at ha
  omega
end Koala73.Rest7101.Glen
end
end
