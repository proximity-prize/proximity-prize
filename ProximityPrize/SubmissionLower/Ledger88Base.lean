import ProximityPrize.SubmissionLower.Rent89
import ProximityPrize.SubmissionLower.HeadLedger85
import ProximityPrize.SubmissionLower.Solve12Rates
import ProximityPrize.SubmissionLower.Flexible85
import ProximityPrize.SubmissionLower.Delay90Base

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

def LeftOver (b j:ℕ):=Part27.combinedBudget-price b j

inductive Route (b j cap:ℕ):Prop where
  | initial (h:261000000000000000 ≤ cap)
  | panel (hj:3 ≤ j) (fee:Budget88 b j 413 cap)
  | packing (hb:5 ≤ b) (hj:6 ≤ j) (hv:41 ≤ b+5*j)
      (r v:Shape) (pack:Packing r v) (ok:Available85 v)
      (k s z:ℕ) (test:test88 413 14 (shrink88 ⟨b,j,1⟩ r) k s z=true)
      (hp:r.b < K1.p) (ht:r.t < K1.p)
      (fee:dot (raiseIndex v 300) (clip (box85 ⟨b,j,1⟩ 0)) < 1920*300*413*(cap+1))
  | direct (hj:3 ≤ j) (a i l:ℕ) (r:Shape)
      (cert:Certified (pref a i r.b r.j r.t l) ∧ LowCertified (pref a i r.b r.j r.t l))
      (k s z:ℕ) (test:test88 413 14 (shrink88 ⟨b,j,1⟩ r) k s z=true)
      (bounds:a≤b ∧ i≤j ∧ Part28.third a i ≤ Part28.third b j ∧ r.b<K1.p ∧ l ≤ cap)
  | direct90 (hj:3 ≤ j) (a i l:ℕ) (r:Shape)
      (cert:Certified (pref a i r.b r.j r.t l) ∧ LowCertified (pref a i r.b r.j r.t l))
      (z:ℕ) (test:Part41.Slices88.test90 ⟨b,j,1⟩ r z=true)
      (bounds:a≤b ∧ i≤j ∧ Part28.third a i ≤ Part28.third b j ∧ r.b<K1.p ∧ l ≤ cap)
  | exhausted (hj:3 ≤ j) (n:ℕ) (short:Part27.prefixBound b j n < Part27.mass)
      (stop:Proof07.Stop b j n)

def Settled (b j:ℕ):Prop:=
  price b j ≤ Part27.combinedBudget ∧ Route b j (LeftOver b j)

theorem wideP (b j:ℕ)
    (h:price b j ≤ Part27.combinedBudget ∧ 3 ≤ j ∧ Budget88 b j 413 (LeftOver b j)) :
    Settled b j:=⟨h.1,Route.panel h.2.1 h.2.2⟩

end
end Koala6979.Solve12
