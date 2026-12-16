import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.G48Book16Big
import ProximityPrize.SubmissionBinaryLower.G48Book32Mid
import ProximityPrize.SubmissionBinaryLower.G48Book32Big
import ProximityPrize.SubmissionBinaryLower.G48Book64Mid
import ProximityPrize.SubmissionBinaryLower.G48Book64Big
import ProximityPrize.SubmissionBinaryLower.G48Book128Mid
import ProximityPrize.SubmissionBinaryLower.G48Book128Big
import ProximityPrize.SubmissionBinaryLower.G48Book256One
import ProximityPrize.SubmissionBinaryLower.G48Book256Two
import ProximityPrize.SubmissionBinaryLower.G48Book256Three
import ProximityPrize.SubmissionBinaryLower.G48Book256Four
import ProximityPrize.SubmissionBinaryLower.G48Book256Five
import ProximityPrize.SubmissionBinaryLower.G48Book256Big
import ProximityPrize.SubmissionBinaryLower.G48Book512One
import ProximityPrize.SubmissionBinaryLower.G48Book512Two
import ProximityPrize.SubmissionBinaryLower.G48Book1024One
import ProximityPrize.SubmissionBinaryLower.G48Book512Big

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem rowMove48_of_scores (t : Window) (d : FifthJet.Branch) (k : FifthJet.Trial)
    (db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold : ℤ)
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hx : 4*xT ≤ 8*zDen+degY)
    (hv : V ≤ FifthJet.Price d zDen degY)
    (hi : low ≤ nLow)
    (hzz : 0 ≤ zDen)
    (hs41 : 4*S ≤ 21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (h : Retained43 t d k → 0 ≤ (table t d (selected43 t)).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen
      nThree low nOne joint Sold)
    (skip41 : t≠.h16 → d≠.z → k=.skip → 572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤ 194*degK+600*degU+444*degR+1312*nLow+0*256)
    (range : t.bound H) (hrange : t=.h512 → H=512 ∨ 1024≤ H)
    (minY : 4*zDen+2*H≤ degY)
    (caps : B6444Jet.Caps46 H zDen degY joint)
    (zscore : d=.z → 0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1171*nThree+2597*low-1298*nOne)
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B →
      Valid45 t' gSpec45 P → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S) :
    GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree := by
  have sizes : H=16 ∨ H=32 ∨ H=64 ∨ H=128 ∨ H=256 ∨ H=512 ∨ 1024≤ H := by
    clear * - range hrange
    cases t <;> simp [Window.bound] at range hrange <;> omega
  have high44 : (H=512 ∨ 1024≤ H) →
      (H=512 ∧ degY=1024 ∧ zDen=0 ∧ joint≤1) ∨
      (H=512 ∧ degY=2048 ∧ zDen=0 ∧ joint≤256) ∨
      (H=1024 ∧ degY=2048 ∧ zDen=0 ∧ joint≤1) ∨ 3072≤ degY := by
    clear * - caps minY hzz
    rintro (hh|hh)
    · have := caps.level512 hh
      omega
    by_cases h : H=1024
    · have := caps.level1024 h
      omega
    have := caps.pow (by omega)
    omega
  rcases sizes with hh|hh|hh|hh|hh|hg
  · exact branch16Big hk hc hl hi hs41 all minY hh
  · by_cases dy : degY≤15104
    · have cm := caps.level32 hh dy
      exact branch32Mid hk hc hl hi hs41 all minY hh dy cm
    have dy : 15104≤ degY := le_of_not_ge dy
    exact branch32Big hk hc hl hi hs41 all minY hh dy
  · rcases caps.level64_46 hh with ⟨dy,cm⟩|dy
    · exact branch64Mid hk hc hl hi hs41 all minY hh dy cm
    · exact branch64Big hk hc hl hi hs41 all minY hh dy
  · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
    · exact branch128Mid hk hc hl hi hs41 all minY hh dy cm
    · exact branch128Big hk hc hl hi hs41 all minY hh dy
  · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
    · exact branch256One hk hc hl hi hs41 all minY hh dy zz cm
    · exact branch256Two hk hc hl hi hs41 all minY hh dy zz cm
    · exact branch256Three hk hc hl hi hs41 all minY hh dy zz cm
    · exact branch256Four hk hc hl hi hs41 all minY hh dy cm
    · exact branch256Five hk hc hl hi hs41 all minY hh dy zz cm
    · exact branch256Big hk hc hl hi hs41 all minY hh dy
  · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
    · exact branch512One hk hc hl hi hs41 all minY hh dy zz cm
    · exact branch512Two hk hc hl hi hs41 all minY hh dy zz cm
    · exact branch1024One hk hc hl hi hs41 all minY hh dy zz cm
    · exact branch512Big hk hc hl hi hs41 all minY hg dy

theorem row48_of_scores (t : Window) (d : FifthJet.Branch) (k : FifthJet.Trial)
    (H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold : ℤ)
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hx : 4*xT ≤ 8*zDen+degY)
    (hv : V ≤ FifthJet.Price d zDen degY)
    (hi : low ≤ nLow)
    (hzz : 0 ≤ zDen)
    (hs41 : 4*S ≤ 21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (h : Retained43 t d k → 0 ≤ (table t d (selected43 t)).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen
      nThree low nOne joint Sold)
    (skip41 : t≠.h16 → d≠.z → k=.skip → 572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤ 194*degK+600*degU+444*degR+1312*nLow+0*256)
    (range : t.bound H) (hrange : t=.h512 → H=512 ∨ 1024≤ H)
    (minY : 4*zDen+2*H≤ degY)
    (caps : B6444Jet.Caps46 H zDen degY joint)
    (zscore : d=.z → 0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1171*nThree+2597*low-1298*nOne)
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 →
      Valid45 t' gSpec45 P → 0≤ P.score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S) :
    Grows48 degR zDen degK degU degY nLow nOne nThree := by
  refine rowMove48_of_scores t d k 0 0 H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold
    hk hc hl hx hv hi hzz hs41 h skip41 range hrange minY caps zscore ?_
  intro t' P rg zr nv _ val
  simpa only [mul_zero,sub_zero,add_zero] using all t' P rg zr nv val

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
