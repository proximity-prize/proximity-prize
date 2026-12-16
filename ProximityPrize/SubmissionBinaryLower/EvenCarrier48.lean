import ProximityPrize.SubmissionBinaryLower.EvenReal48
import ProximityPrize.SubmissionBinaryLower.JMass48
import ProximityPrize.SubmissionBinaryLower.EvenGlobal47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2700000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem threeSource {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (hx : kind.threeCredit=1) :
    n.finalSource=(if 0< n.secondNumerator then 1 else 0) := by
  apply pr.originY1
  cases kind <;> simp [TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hx ⊢

private theorem zero_gap43 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (hg : n.secondNumerator=0) (he : n.finalSource=1) :
    n.secondNumerator-n.firstDirection ≤ 2*n.terminalDenominator+n.finalSource := by
  obtain ⟨wf,hr,src,hw,_,_⟩ := wall1_caseA_bounds pr hg
  have hi : kind.lowAllowance = 0 := by
    have hh : kind.lowAllowance = 0 ∨ kind.lowAllowance=1 := by cases kind <;> decide
    rcases hh with h|h
    · exact h
    exact (by have := src h; omega)
  rw [hi,add_zero] at hw
  exact hw

theorem evenReal48 {kind : TerminalSiteKind} {n : TerminalPointNumbers} {b c P : ℤ}
    (pr : TerminalPointRows kind n)
    (s : AstraLog6430.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
      (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
    (p0 : P=8 ∨ 16≤ P)
    (hg : P ∣ n.secondNumerator)
    (hc : c = n.secondNumerator - P * ((n.secondNumerator/P)%2))
    (hp : P ∣ 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
      (n.secondNumerator-n.firstDirection))) :
    AstraLog6430.EvenReal48 P kind.lowAllowance b kind.threeCredit n.determinantRoot
      (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
      n.leading n.secondNumerator c := by
  have atzero := wall1_caseA_bounds pr
  obtain ⟨_,_,_,_,_,_,_,_,_,src⟩:=wall1_basic pr
  refine ⟨evenSite pr s p0 hg hc hp,pr.second_numerator_nonneg,fun h => (atzero h).2.2.1,fun h => (atzero h).2.2.2.2.1,?_,zero_gap43 pr,?_⟩
  · intro h hv
    have e0:=threeSource pr hv
    rw [h] at e0
    exact ⟨by simpa using e0,(atzero h).2.2.2.2.2 hv⟩
  intro h
  by_cases hv : kind.threeCredit=1
  · have hs:=threeSource pr hv
    rw [ite_eq_left h] at hs
    have ii:=s.iv
    clear * - ii hs; omega
  have h1:= s.vn
  have h2:= s.en
  have h3:= s.iv
  have h4:= s.ii
  have h5:= src h
  clear * - h1 h2 h3 h4 h5 hv; omega

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
