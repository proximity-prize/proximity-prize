import ProximityPrize.SubmissionLower.Test963TiltTail7110
import ProximityPrize.SubmissionLower.Test963TiltGain7110
import ProximityPrize.SubmissionLower.Test963Slateord8_13

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open Clipped Bevel Aster71.Contact.Triple Bevel.Tilt.Repair963
open scoped Classical Pointwise

variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {fam : Family} {ρ : K →+* k} {R H : Form k} {D : Polynomial k} {S : Axis k}

local notation "toE" => MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

theorem Trace.tilt12 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hb : H.totalDegree=12)
    (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hp : DoubleCut.topPair H=2) (hsz : D.natDegree≤963)
    (hm : ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0) : False := by
  apply τ.tiltAt g hh (by omega) hu ht hp hsz hm
  intro μ hμ _ hd hL hs
  rw [hb] at hd
  rw [hb,hu] at hL hs ⊢
  let L := altitude (131071+D.natDegree) H
  have low : 1572852 ≤ L := by unfold L; omega
  by_cases high : 1636000 ≤ L
  · refine ⟨_,_,_,_,_,_,_,0,Bevel.Tilt.Repair963.card,?_,by omega,by omega,Nat.zero_le _⟩
    exact cover0 _ _ _ hsz hd high (Nat.lt_succ_of_le hL) (Nat.zero_le _) hs
  have gain := τ.tilt_gain g hh hb hu hsz hμ (le_of_not_ge high)
  by_cases first : L < 1597000
  · by_cases q : 1615500 ≤ (∑ i,(9-μ i)) + L
    · refine ⟨_,_,_,_,_,_,_,1615500,Bevel.Tilt.Repair963.card,?_,by omega,by omega,q⟩
      exact cover1615500 _ _ _ hsz hd low first (Nat.zero_le _) hs
    refine ⟨_,_,_,_,_,_,_,1832000,Bevel.Tilt.Repair963.card,?_,by omega,by omega,?_⟩
    · exact cover1832000 _ _ _ hsz hd low first (Nat.zero_le _) hs
    change 1832000 ≤ (∑ i,(10-μ i)) + L
    omega
  by_cases second : L < 1622000
  · by_cases q : 1622500 ≤ (∑ i,(9-μ i)) + L
    · refine ⟨_,_,_,_,_,_,_,1622500,Bevel.Tilt.Repair963.card,?_,by omega,by omega,q⟩
      exact cover1622500 _ _ _ hsz hd (le_of_not_gt first) second (Nat.zero_le _) hs
    refine ⟨_,_,_,_,_,_,_,1826200,Bevel.Tilt.Repair963.card,?_,by omega,by omega,?_⟩
    · exact cover1826200 _ _ _ hsz hd (le_of_not_gt first) second (Nat.zero_le _) hs
    change 1826200 ≤ (∑ i,(10-μ i)) + L
    omega
  by_cases q : 1635000 ≤ (∑ i,(9-μ i)) + L
  · refine ⟨_,_,_,_,_,_,_,1635000,Bevel.Tilt.Repair963.card,?_,by omega,by omega,q⟩
    exact cover1635000 _ _ _ hsz hd (le_of_not_gt second) (lt_of_not_ge high) (Nat.zero_le _) hs
  refine ⟨_,_,_,_,_,_,_,1816000,Bevel.Tilt.Repair963.card,?_,by omega,by omega,?_⟩
  · exact cover1816000 _ _ _ hsz hd (le_of_not_gt second) (lt_of_not_ge high) (Nat.zero_le _) hs
  change 1816000 ≤ (∑ i,(10-μ i)) + L
  omega

#print axioms Trace.tilt12
end Aster71.Swell
end
