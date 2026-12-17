import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51LocalG
import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.G451024One
import ProximityPrize.SubmissionBinaryLower.G481024OneK2
import ProximityPrize.SubmissionBinaryLower.Net491024OneK0
import ProximityPrize.SubmissionBinaryLower.BlockG50512BigU0
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 5200
theorem branchNet491024One {db dt bk H dR zD dK dU dY nl no nt K c Λ xT V low jt S:ℤ}
    (caps:B6444Jet.Caps46 H zD dY jt) (hx:4*xT≤8*zD+dY)
    (hk:2*K=dK)
    (hc:4*c≤4*zD+dY)
    (hl:Λ ≤ -H)
    (hi:low≤nl)
    (hs41:4*S≤21*(8*zD+(dY-4*zD))+12*max 0 (8*zD+2*dK-4*dU-4*dR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zD=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db) (524288+zD) dY c Λ xT V zD nt low no jt S+Q*bk)
    (minY:4*zD+2*H≤ dY)
    (hh:H=1024) (b1:dY=2048) (b2:zD=0) (cm:jt≤1):
    GrowsMove49 db dt bk dR zD dK dU dY nl no nt ∧ Charge51 db dt bk dR zD dK dU dY nl no nt:=by
  have p0:=all 1024 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG451024One.fee49
  simp only [Weight.score] at p0
  have p1:=all 1024 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG481024OneK2.fee49
  simp only [Weight.score] at p1
  have p2:=all 1024 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validNet491024OneK0
  simp only [Weight.score] at p2
  have p3:=all 1024 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG501024OneU0
  simp only [Weight.score] at p3
  have lv:1024≤ H:=by clear * - hh;omega
  have b0:4*zD+2048≤ dY:=by linarith only [minY,lv]
  have z7:=all 0 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_7
  have z9:=all 1024 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_9
  simp only [Weight.score] at z7 z9
  rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:14726491664+5954*zD+43867*dY+98800*nt+64714*no≤10872*(dK-4*db-2*dt)+27674*(dU-db-dt)+13412*(dR-db)+100812*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:14726520166+5954*zD+43867*dY+59520*nt+25622*no≤10872*(dK-4*db-2*dt)+27674*(dU-db-dt)+13412*(dR-db)+77070*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:29562208620+10456*zD+87319*dY+118896*nt+93780*no≤20738*(dK-4*db-2*dt)+57448*(dU-db-dt)+25984*(dR-db)+217152*nl+468*bk:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:29585285888+10412*zD+87297*dY+118864*nt+106568*no≤20654*(dK-4*db-2*dt)+57560*(dU-db-dt)+25924*(dR-db)+195264*nl+500*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    refine ⟨.c15m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3),?_⟩
    refine .c15m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast q0) (mod_cast q1) (mod_cast q3) (mod_cast (show 0≤ -6145282048-34476*db-20564*dt+112*bk+5348*dR-2192*zD+4282*dK+12000*dU-18182*dY+19944*nl-39768*nt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z7])) (mod_cast (show 0≤ -6080266240-33744*db-20252*dt+148*bk+5240*dR-2024*zD+4126*dK+12000*dU-17859*dY+73448*nl-53592*no-33988*nt+26020*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z9])) (mod_cast cm)
  · rw [max_eq_right cut] at hs41
    have q0:14726491664-18238*zD+43867*dY+98800*nt+64714*no≤16920*(dK-4*db-2*dt)+15578*(dU-db-dt)+1316*(dR-db)+100812*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:14726520166-18238*zD+43867*dY+59520*nt+25622*no≤16920*(dK-4*db-2*dt)+15578*(dU-db-dt)+1316*(dR-db)+77070*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:29562208620-39752*zD+87319*dY+118896*nt+93780*no≤33290*(dK-4*db-2*dt)+32344*(dU-db-dt)+880*(dR-db)+217152*nl+468*bk:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:29585285888-39892*zD+87297*dY+118864*nt+106568*no≤33230*(dK-4*db-2*dt)+32408*(dU-db-dt)+772*(dR-db)+195264*nl+500*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    refine ⟨.c15m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3),?_⟩
    refine .c15m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast (show 0≤ -6145282048-34476*db-20564*dt+112*bk+116*dR+8272*zD+6898*dK+6768*dU-18182*dY+19944*nl-39768*nt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z7])) (mod_cast (show 0≤ -6080266240-33744*db-20252*dt+148*bk+8*dR+8440*zD+6742*dK+6768*dU-17859*dY+73448*nl-53592*no-33988*nt+26020*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z9])) (mod_cast cm)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
