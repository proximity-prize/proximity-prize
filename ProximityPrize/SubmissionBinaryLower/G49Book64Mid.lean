import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51LocalG
import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.G4864MidK3
import ProximityPrize.SubmissionBinaryLower.G4964MidK4
import ProximityPrize.SubmissionBinaryLower.Net4964MidK0
import ProximityPrize.SubmissionBinaryLower.BlockG50128MidU0

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 5200

theorem branchNet4964Mid {db dt bk H dR zD dK dU dY nl no nt K c Λ xT V low jt S:ℤ}
    (caps:B6444Jet.Caps46 H zD dY jt) (hx:4*xT≤8*zD+dY)
    (hk:2*K=dK)
    (hc:4*c≤4*zD+dY)
    (hl:Λ ≤ -H)
    (hi:low≤nl)
    (hs41:4*S≤21*(8*zD+(dY-4*zD))+12*max 0 (8*zD+2*dK-4*dU-4*dR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zD=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db) (524288+zD) dY c Λ xT V zD nt low no jt S+Q*bk)
    (minY:4*zD+2*H≤ dY)
    (hh:H=64) (b1:dY≤8576) (cm:3*jt≤8448+dY):
    GrowsMove49 db dt bk dR zD dK dU dY nl no nt ∧ Charge51 db dt bk dR zD dK dU dY nl no nt:=by
  have p0:=all 64 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG4564Mid.fee49
  simp only [Weight.score] at p0
  have p1:=all 64 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG4864MidK3.fee49
  simp only [Weight.score] at p1
  have p2:=all 64 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG4964MidK4.fee49
  simp only [Weight.score] at p2
  have p3:=all 64 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validNet4964MidK0
  simp only [Weight.score] at p3
  have p4:=all 64 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG5064MidU0
  simp only [Weight.score] at p4
  have p5:=all 64 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG5064MidU1
  simp only [Weight.score] at p5
  have lv:64≤ H:=by clear * - hh;omega
  have b0:4*zD+128≤ dY:=by linarith only [minY,lv]
  have z12:=all 64 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_12
  simp only [Weight.score] at z12
  rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:88454650368+35100*zD+76141*dY+592800*nt+388284*no≤63246*(dK-4*db-2*dt)+170280*(dU-db-dt)+85524*(dR-db)+605136*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:887237406720+309096*zD+753599*dY+3566088*nt+3028992*no≤651090*(dK-4*db-2*dt)+1662192*(dU-db-dt)+836112*(dR-db)+6621144*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:29508008448+11744*zD+25383*dY+119040*nt-30784*no≤21074*(dK-4*db-2*dt)+56688*(dU-db-dt)+28492*(dR-db)+72112*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:44498547072+14088*zD+39107*dY+178344*nt+140544*no≤31458*(dK-4*db-2*dt)+85302*(dU-db-dt)+40746*(dR-db)+325458*nl+702*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    have q4:445113194496+140298*zD+392099*dY+1782924*nt+1585152*no≤313821*(dK-4*db-2*dt)+854376*(dU-db-dt)+406776*(dR-db)+2938572*nl+7422*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv,cm]
    have q5:1467251456+418*zD+1306*dY+5944*nt+4152*no≤1059*(dK-4*db-2*dt)+2884*(dU-db-dt)+1352*(dR-db)+9056*nl+28*bk:=by
      linarith only [hk,hc,hl,hi,p5,hs41,lv,cm]
    refine ⟨.c3m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4) (mod_cast q5),?_⟩
    rcases le_total dY 9344 with small|big
    · refine .c3m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast q0) (mod_cast q1) (mod_cast (show 0≤ -21139416576-118768*db-69760*dt+284*bk+19248*dR-6756*zD+14880*dK+40000*dU-61370*dY+94400*nl-33252*no-92600*nt+90448*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z12])) (mod_cast (caps.level64G hh small))
    · refine .c3m0p1 (mod_cast b1) (mod_cast big)
  · rw [max_eq_right cut] at hs41
    have q0:88454650368-106884*zD+76141*dY+592800*nt+388284*no≤98742*(dK-4*db-2*dt)+99288*(dU-db-dt)+14532*(dR-db)+605136*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:887237406720-1165752*zD+753599*dY+3566088*nt+3028992*no≤1019802*(dK-4*db-2*dt)+924768*(dU-db-dt)+98688*(dR-db)+6621144*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:29508008448-35584*zD+25383*dY+119040*nt-30784*no≤32906*(dK-4*db-2*dt)+33024*(dU-db-dt)+4828*(dR-db)+72112*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:44498547072-61512*zD+39107*dY+178344*nt+140544*no≤50358*(dK-4*db-2*dt)+47502*(dU-db-dt)+2946*(dR-db)+325458*nl+702*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    have q4:445113194496-616710*zD+392099*dY+1782924*nt+1585152*no≤503073*(dK-4*db-2*dt)+475872*(dU-db-dt)+28272*(dR-db)+2938572*nl+7422*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv,cm]
    have q5:1467251456-2126*zD+1306*dY+5944*nt+4152*no≤1695*(dK-4*db-2*dt)+1612*(dU-db-dt)+80*(dR-db)+9056*nl+28*bk:=by
      linarith only [hk,hc,hl,hi,p5,hs41,lv,cm]
    refine ⟨.c3m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4) (mod_cast q5),?_⟩
    rcases le_total dY 9344 with small|big
    · refine .c3m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast (show 0≤ -21139416576-118768*db-69760*dt+284*bk+1536*dR+28668*zD+23736*dK+22288*dU-61370*dY+94400*nl-33252*no-92600*nt+90448*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z12])) (mod_cast (caps.level64G hh small))
    · refine .c3m0p1 (mod_cast b1) (mod_cast big)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
