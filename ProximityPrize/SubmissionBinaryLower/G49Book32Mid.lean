import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51LocalG
import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.G4832MidK1
import ProximityPrize.SubmissionBinaryLower.G4832MidK3
import ProximityPrize.SubmissionBinaryLower.G4832MidK4
import ProximityPrize.SubmissionBinaryLower.Net4932MidK0
import ProximityPrize.SubmissionBinaryLower.BlockG50128MidU0

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 5200

theorem branchNet4932Mid {db dt bk H dR zD dK dU dY nl no nt K c Λ xT V low jt S:ℤ}
    (caps:B6444Jet.Caps46 H zD dY jt) (hx:4*xT≤8*zD+dY)
    (hk:2*K=dK)
    (hc:4*c≤4*zD+dY)
    (hl:Λ ≤ -H)
    (hi:low≤nl)
    (hs41:4*S≤21*(8*zD+(dY-4*zD))+12*max 0 (8*zD+2*dK-4*dU-4*dR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zD=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db) (524288+zD) dY c Λ xT V zD nt low no jt S+Q*bk)
    (minY:4*zD+2*H≤ dY)
    (hh:H=32) (b1:dY≤15744) (cm:3*jt≤17408+dY):
    GrowsMove49 db dt bk dR zD dK dU dY nl no nt ∧ Charge51 db dt bk dR zD dK dU dY nl no nt:=by
  have p0:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG4532Mid.fee49
  simp only [Weight.score] at p0
  have p1:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG4832MidK1.fee49
  simp only [Weight.score] at p1
  have p2:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG4832MidK3.fee49
  simp only [Weight.score] at p2
  have p3:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG4832MidK4.fee49
  simp only [Weight.score] at p3
  have p4:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validNet4932MidK0
  simp only [Weight.score] at p4
  have p5:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG5032MidU0
  simp only [Weight.score] at p5
  have lv:32≤ H:=by clear * - hh;omega
  have b0:4*zD+64≤ dY:=by linarith only [minY,lv]
  have z1:=all 32 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_1
  have z11:=all 32 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_11
  have z27:=all 32 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_27
  simp only [Weight.score] at z1 z11 z27
  rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:444679378432+273996*zD+346373*dY+1770984*nt+1941420*no≤326100*(dK-4*db-2*dt)+830532*(dU-db-dt)+404928*(dR-db)+3883560*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:88776072704+54288*zD+69223*dY+354192*nt+388284*no≤65364*(dK-4*db-2*dt)+166404*(dU-db-dt)+80976*(dR-db)+600360*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:88776072704+54288*zD+69223*dY+592800*nt+388284*no≤65364*(dK-4*db-2*dt)+166404*(dU-db-dt)+80976*(dR-db)+777288*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:88776072704+54288*zD+69223*dY+356916*nt-116952*no≤65364*(dK-4*db-2*dt)+166404*(dU-db-dt)+80976*(dR-db)+212076*nl:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    have q4:22277084192+13302*zD+17728*dY+89172*nt+70410*no≤15993*(dK-4*db-2*dt)+42141*(dU-db-dt)+19797*(dR-db)+162858*nl+351*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv,cm]
    have q5:66815692256+39765*zD+53257*dY+267429*nt+257499*no≤47946*(dK-4*db-2*dt)+126591*(dU-db-dt)+59307*(dR-db)+446334*nl+1119*bk:=by
      linarith only [hk,hc,hl,hi,p5,hs41,lv,cm]
    refine ⟨.c1m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4) (mod_cast q5),?_⟩
    rcases le_total dY 18752 with small|big
    · refine .c1m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast (show 0≤ -10947181824-59476*db-35076*dt+204*bk+9324*dR-6204*zD+7538*dK+20000*dU-31291*dY+30512*nl-70152*nt+68148*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z1])) (mod_cast (show 0≤ -8850010240-50012*db-29012*dt+7988*dR-3348*zD+6506*dK+16000*dU-25629*dY+31776*nl-10400*no-53556*nt+36616*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z11])) (mod_cast (show 0≤ -6679458176-36704*db-21424*dt+5856*dR-4016*zD+4712*dK+12000*dU-16232*dY+50264*nl-34984*no-42848*nt+39804*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z27])) (mod_cast (caps.level32G hh small))
    · refine .c1m0p1 (mod_cast b1) (mod_cast big)
  · rw [max_eq_right cut] at hs41
    have q0:444679378432-328212*zD+346373*dY+1770984*nt+1941420*no≤476652*(dK-4*db-2*dt)+529428*(dU-db-dt)+103824*(dR-db)+3883560*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:88776072704-66384*zD+69223*dY+354192*nt+388284*no≤95532*(dK-4*db-2*dt)+106068*(dU-db-dt)+20640*(dR-db)+600360*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:88776072704-66384*zD+69223*dY+592800*nt+388284*no≤95532*(dK-4*db-2*dt)+106068*(dU-db-dt)+20640*(dR-db)+777288*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:88776072704-66384*zD+69223*dY+356916*nt-116952*no≤95532*(dK-4*db-2*dt)+106068*(dU-db-dt)+20640*(dR-db)+212076*nl:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    have q4:22277084192-17442*zD+17728*dY+89172*nt+70410*no≤23679*(dK-4*db-2*dt)+26769*(dU-db-dt)+4425*(dR-db)+162858*nl+351*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv,cm]
    have q5:66815692256-52611*zD+53257*dY+267429*nt+257499*no≤71040*(dK-4*db-2*dt)+80403*(dU-db-dt)+13119*(dR-db)+446334*nl+1119*bk:=by
      linarith only [hk,hc,hl,hi,p5,hs41,lv,cm]
    refine ⟨.c1m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4) (mod_cast q5),?_⟩
    rcases le_total dY 18752 with small|big
    · refine .c1m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast cut) (mod_cast (show 0≤ -10947181824-59476*db-35076*dt+204*bk+1980*dR+8484*zD+11210*dK+12656*dU-31291*dY+30512*nl-70152*nt+68148*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z1])) (mod_cast (show 0≤ -8850010240-50012*db-29012*dt+932*dR+10764*zD+10034*dK+8944*dU-25629*dY+31776*nl-10400*no-53556*nt+36616*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z11])) (mod_cast (show 0≤ -6679458176-36704*db-21424*dt+1536*dR+4624*zD+6872*dK+7680*dU-16232*dY+50264*nl-34984*no-42848*nt+39804*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z27])) (mod_cast (caps.level32G hh small))
    · refine .c1m0p1 (mod_cast b1) (mod_cast big)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
