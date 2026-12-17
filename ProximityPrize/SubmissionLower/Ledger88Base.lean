import ProximityPrize.SubmissionLower.Joint97
import ProximityPrize.SubmissionLower.Jet91Tariff
import ProximityPrize.SubmissionLower.Rent89
import ProximityPrize.SubmissionLower.HeadLedger85
import ProximityPrize.SubmissionLower.Solve12Rates
import ProximityPrize.SubmissionLower.Flexible85
import ProximityPrize.SubmissionLower.Slice96

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Solve12
noncomputable section
open Join03
open K1_13 (Shape InBox)
open Part41 (residual clip bank)
open Part41.Slices88 (test88 shrink88)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Proof07 (dot Packing)
open Pass86 (floorV floorL floorX tilted)
open Proof08 (Certified LowCertified pref)

theorem raise_tight91 {r s : Shape} (h:Tight.Packing r s) (u:ℕ) :
    Tight.Packing r (raiseIndex s u):=by
  intro a ha x hx
  have hle:2 * dot s a ≤ 2 * dot (raiseIndex s u) a:=by
    simp only [dot,raiseIndex]
    rw [add_mul]
    omega
  obtain ⟨h₁,h₂⟩:=h ha x hx
  exact ⟨h₁.trans hle,fun y hy hby hjy hiy => (h₂ y hy hby hjy hiy).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hle _))⟩

def splitCharge (b j : ℕ) := price b j - refund97 (b+5*j)

def LeftOver (b j:ℕ):=Part27.combinedBudget-splitCharge b j

inductive Route (b j cap:ℕ):Prop where
  | initial (h:256800000000000000 ≤ cap)
  | panel (hj:3 ≤ j) (fee:Budget88 b j 382 cap)
  | direct95 (hj:3 ≤ j) (a l:ℕ) (r:Shape)
      (cert:Certified (pref a j r.b r.j r.t l) ∧ LowCertified (pref a j r.b r.j r.t l))
      (z:ℕ) (test:Part41.Slices88.test96 ⟨a,j,1⟩ r z=true)
      (bounds:a≤b ∧ Part28.third a j ≤ Part28.third b j ∧ r.b<K1.p ∧ l ≤ cap)

def Settled (b j:ℕ):Prop:=
  splitCharge b j ≤ Part27.combinedBudget ∧ Route b j (LeftOver b j)

theorem wideP (b j:ℕ)
    (h:splitCharge b j ≤ Part27.combinedBudget ∧ 3 ≤ j ∧ Budget88 b j 382 (LeftOver b j)) :
    Settled b j:=⟨h.1,Route.panel h.2.1 h.2.2⟩

end
end Koala6979.Solve12
