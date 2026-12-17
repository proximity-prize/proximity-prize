import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.JMass52
import ProximityPrize.SubmissionBinaryLower.G49Book16Big
import ProximityPrize.SubmissionBinaryLower.G49Book32Mid
import ProximityPrize.SubmissionBinaryLower.G49Book32Big
import ProximityPrize.SubmissionBinaryLower.G49Book64Mid
import ProximityPrize.SubmissionBinaryLower.G49Book64Big
import ProximityPrize.SubmissionBinaryLower.G49Book128Mid
import ProximityPrize.SubmissionBinaryLower.G49Book128Big
import ProximityPrize.SubmissionBinaryLower.G49Book256One
import ProximityPrize.SubmissionBinaryLower.G49Book256Two
import ProximityPrize.SubmissionBinaryLower.G49Book256Three
import ProximityPrize.SubmissionBinaryLower.G49Book256Four
import ProximityPrize.SubmissionBinaryLower.G49Book256Five
import ProximityPrize.SubmissionBinaryLower.G49Book256Big
import ProximityPrize.SubmissionBinaryLower.G49Book512One
import ProximityPrize.SubmissionBinaryLower.G49Book512Two
import ProximityPrize.SubmissionBinaryLower.G49Book1024One
import ProximityPrize.SubmissionBinaryLower.G49Book512Big

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem rowMove49_of_scores (t:Window) (d:FifthJet.Branch) (k:FifthJet.Trial)
    (db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold:ℤ)
    (hk:2*K=degK)
    (hc:4*c≤4*zDen+degY)
    (hl:Λ ≤ -H)
    (hx:4*xT≤8*zDen+degY)
    (hv:V≤FifthJet.Price d zDen degY)
    (hi:low≤nLow)
    (hzz:0≤zDen)
    (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (h:Retained43 t d k→0≤(table t d (selected43 t)).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen
      nThree low nOne joint Sold)
    (skip41:t≠.h16→d≠.z→k=.skip→572*524288-32*zDen+300*degY+1164*nThree+0*nOne≤194*degK+600*degU+444*degR+1312*nLow+0*256)
    (range:t.bound H) (hrange:t=.h512→H=512∨1024≤ H)
    (minY:4*zDen+2*H≤ degY)
    (caps:B6444Jet.Caps52 H zDen degY joint)
    (zscore:d=.z→0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1171*nThree+2597*low-1298*nOne)
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back)
    (guard: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid51 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt-δ) (524288+zDen-degR+db-δ) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*(back+4*δ+8*dt)):
    GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
  have sizes:H=16∨H=32∨H=64∨H=128∨H=256∨H=512∨1024≤ H:=by
    clear * - range hrange
    cases t <;> simp [Window.bound] at range hrange <;> omega
  have high44:(H=512∨1024≤ H) →
      (H=512∧degY=1024∧zDen=0∧joint≤1) ∨
      (H=512∧degY=2048∧zDen=0∧joint≤256) ∨
      (H=1024∧degY=2048∧zDen=0∧joint≤1)∨3072≤ degY:=by
    clear * - caps minY hzz
    rintro (hh|hh)
    · have:=caps.level512 hh
      omega
    by_cases h:H=1024
    · have:=caps.level1024 h
      omega
    have:=caps.pow (by omega)
    omega
  rcases sizes with hh|hh|hh|hh|hh|hg
  · exact branchNet4916Big hk hc hl hi hs41 all hx guard minY hh
  · rcases caps.level32_50 hh with ⟨dy,cm⟩|dy
    · exact branchNet4932Mid hk hc hl hi hs41 all hx guard minY hh dy cm
    · exact branchNet4932Big hk hc hl hi hs41 all hx guard minY hh dy (caps.level32_52 hh dy)
  · rcases caps.level64_50 hh with ⟨dy,cm⟩|dy
    · exact branchNet4964Mid hk hc hl hi hs41 all hx guard minY hh dy cm ((caps.level64_52 hh).1 dy cm)
    · exact branchNet4964Big hk hc hl hi hs41 all hx guard minY hh dy ((caps.level64_52 hh).2 dy)
  · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
    · exact branchNet49128Mid hk hc hl hi hs41 all hx guard minY hh dy cm ((caps.level128_52 hh).1 dy)
    · exact branchNet49128Big hk hc hl hi hs41 all hx guard minY hh dy ((caps.level128_52 hh).2 dy)
  · obtain ⟨p3,p4,p5,p6⟩:=caps.level256_52 hh
    rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
    · exact branchNet49256One hk hc hl hi hs41 all hx guard minY hh dy zz cm
    · exact branchNet49256Two hk hc hl hi hs41 all hx guard minY hh dy zz cm
    · exact branchNet49256Three hk hc hl hi hs41 all hx guard minY hh dy zz (p3 dy)
    · exact branchNet49256Four hk hc hl hi hs41 all hx guard minY hh dy (p4 dy)
    · exact branchNet49256Five hk hc hl hi hs41 all hx guard minY hh dy zz (p5 dy)
    · exact branchNet49256Big hk hc hl hi hs41 all hx guard minY hh dy (p6 dy)
  · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
    · exact branchNet49512One hk hc hl hi hs41 all hx guard minY hh dy zz cm
    · exact branchNet49512Two hk hc hl hi hs41 all hx guard minY hh dy zz cm
    · exact branchNet491024One hk hc hl hi hs41 all hx guard minY hh dy zz cm
    · apply branchNet49512Big hk hc hl hi hs41 all hx guard minY hg dy
      clear * - caps minY hzz hg dy
      rcases hg with hh|hh
      · exact (caps.level512_52 hh dy).imp_right (fun x=>⟨hh,x⟩)
      left
      by_cases h:H=1024
      · have:=caps.level1024 h
        omega
      have:=caps.pow (by omega)
      omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
