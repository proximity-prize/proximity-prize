import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51LocalG
import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G48512TwoK1
import ProximityPrize.SubmissionBinaryLower.Net49512TwoK0
import ProximityPrize.SubmissionBinaryLower.BlockG50512BigU0
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 5200
theorem branchNet49512Two {db dt bk H dR zD dK dU dY nl no nt K c Λ xT V low jt S:ℤ}
    (caps:B6444Jet.Caps46 H zD dY jt) (hx:4*xT≤8*zD+dY)
    (hk:2*K=dK)
    (hc:4*c≤4*zD+dY)
    (hl:Λ ≤ -H)
    (hi:low≤nl)
    (hs41:4*S≤21*(8*zD+(dY-4*zD))+12*max 0 (8*zD+2*dK-4*dU-4*dR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zD=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db) (524288+zD) dY c Λ xT V zD nt low no jt S+Q*bk)
    (minY:4*zD+2*H≤ dY)
    (hh:H=512) (b1:dY=2048) (b2:zD=0) (cm:jt≤256):
    GrowsMove49 db dt bk dR zD dK dU dY nl no nt ∧ Charge51 db dt bk dR zD dK dU dY nl no nt:=by
  have p0:=all (-512) _ _ (by decide) (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validG45512Two.fee49
  simp only [Weight.score] at p0
  have p1:=all (-512) _ _ (by decide) (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validG48512TwoK1.fee49
  simp only [Weight.score] at p1
  have p2:=all (-512) _ _ (by decide) (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validNet49512TwoK0
  simp only [Weight.score] at p2
  have p3:=all (-512) _ _ (by decide) (by simpa [Range43] using hh) (fun _=>b2) rfl (by decide) validG50512TwoU0
  simp only [Weight.score] at p3
  have lv:512≤ H:=by clear * - hh;omega
  have b0:4*zD+1024≤ dY:=by linarith only [minY,lv]
  have z6:=all 512 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_6
  have z8:=all 512 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_8
  simp only [Weight.score] at z6 z8
  rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:14725769216+6202*zD+43917*dY+98800*nt+64714*no≤10874*(dK-4*db-2*dt)+27686*(dU-db-dt)+13388*(dR-db)+100828*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:14725769216+6202*zD+43917*dY+59520*nt+25622*no≤10874*(dK-4*db-2*dt)+27686*(dU-db-dt)+13388*(dR-db)+77086*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:2217205760+824*zD+6557*dY+8917*nt+7034*no≤1557*(dK-4*db-2*dt)+4305*(dU-db-dt)+1945*(dR-db)+16286*nl+35*bk:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:29575329792+10892*zD+87397*dY+118864*nt+106536*no≤20688*(dK-4*db-2*dt)+57548*(dU-db-dt)+25876*(dR-db)+195288*nl+500*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    refine ⟨.c14m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3),?_⟩
    refine .c14m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast q0) (mod_cast (show 0≤ -6186919936-34616*db-20608*dt+108*bk+5400*dR-2288*zD+4304*dK+12000*dU-18230*dY+16180*nl-41216*nt+40880*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z6])) (mod_cast (show 0≤ -6147074048-34236*db-20456*dt+128*bk+5324*dR-2212*zD+4228*dK+12000*dU-18078*dY+48696*nl-32228*no-21736*nt+40728*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z8])) (mod_cast cm)
  · rw [max_eq_right cut] at hs41
    have q0:14725769216-17702*zD+43917*dY+98800*nt+64714*no≤16850*(dK-4*db-2*dt)+15734*(dU-db-dt)+1436*(dR-db)+100828*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:14725769216-17702*zD+43917*dY+59520*nt+25622*no≤16850*(dK-4*db-2*dt)+15734*(dU-db-dt)+1436*(dR-db)+77086*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:2217205760-2896*zD+6557*dY+8917*nt+7034*no≤2487*(dK-4*db-2*dt)+2445*(dU-db-dt)+85*(dR-db)+16286*nl+35*bk:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:29575329792-38836*zD+87397*dY+118864*nt+106536*no≤33120*(dK-4*db-2*dt)+32684*(dU-db-dt)+1012*(dR-db)+195288*nl+500*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    refine ⟨.c14m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3),?_⟩
    refine .c14m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast q0) (mod_cast (show 0≤ -6186919936-34616*db-20608*dt+108*bk+216*dR+8080*zD+6896*dK+6816*dU-18230*dY+16180*nl-41216*nt+40880*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z6])) (mod_cast (show 0≤ -6147074048-34236*db-20456*dt+128*bk+140*dR+8156*zD+6820*dK+6816*dU-18078*dY+48696*nl-32228*no-21736*nt+40728*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z8])) (mod_cast cm)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
