import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51LocalG
import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.G45256Three
import ProximityPrize.SubmissionBinaryLower.G48256ThreeK2
import ProximityPrize.SubmissionBinaryLower.G48256ThreeK3
import ProximityPrize.SubmissionBinaryLower.Net49256ThreeK0
import ProximityPrize.SubmissionBinaryLower.BlockG50256FiveU0
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 5200
theorem branchNet49256Three {db dt bk H dR zD dK dU dY nl no nt K c Λ xT V low jt S:ℤ}
    (caps:B6444Jet.Caps46 H zD dY jt) (hx:4*xT≤8*zD+dY)
    (hk:2*K=dK)
    (hc:4*c≤4*zD+dY)
    (hl:Λ ≤ -H)
    (hi:low≤nl)
    (hs41:4*S≤21*(8*zD+(dY-4*zD))+12*max 0 (8*zD+2*dK-4*dU-4*dR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zD=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db) (524288+zD) dY c Λ xT V zD nt low no jt S+Q*bk)
    (minY:4*zD+2*H≤ dY)
    (hh:H=256) (b1:dY=1536) (b2:zD=256) (cm:jt≤480):
    GrowsMove49 db dt bk dR zD dK dU dY nl no nt ∧ Charge51 db dt bk dR zD dK dU dY nl no nt:=by
  have p0:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG45256Three.fee49
  simp only [Weight.score] at p0
  have p1:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG48256ThreeK2.fee49
  simp only [Weight.score] at p1
  have p2:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG48256ThreeK3.fee49
  simp only [Weight.score] at p2
  have p3:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validNet49256ThreeK0
  simp only [Weight.score] at p3
  have p4:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG50256ThreeU0
  simp only [Weight.score] at p4
  have lv:256≤ H:=by clear * - hh;omega
  have b0:4*zD+512≤ dY:=by linarith only [minY,lv]
  have z17:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_17
  simp only [Weight.score] at z17
  rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:7363743968+2942*zD+21917*dY+49400*nt+32357*no≤5416*(dK-4*db-2*dt)+13885*(dU-db-dt)+6778*(dR-db)+50414*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:88410811008+37244*zD+263501*dY+356608*nt+303300*no≤65008*(dK-4*db-2*dt)+166508*(dU-db-dt)+80712*(dR-db)+662508*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:7363743968+2942*zD+21917*dY+29743*nt-9757*no≤5416*(dK-4*db-2*dt)+13885*(dU-db-dt)+6778*(dR-db)+17618*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:14786333952+5540*zD+43726*dY+59448*nt+46882*no≤10359*(dK-4*db-2*dt)+28744*(dU-db-dt)+13038*(dR-db)+108568*nl+234*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    have q4:14802187072+5270*zD+43647*dY+59432*nt+53234*no≤10336*(dK-4*db-2*dt)+28746*(dU-db-dt)+13058*(dR-db)+97674*nl+250*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv,cm]
    refine ⟨.c9m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4),?_⟩
    refine .c9m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast q0) (mod_cast q1) (mod_cast (show 0≤ -6172075008-34480*db-20540*dt+120*bk+5400*dR-2144*zD+4270*dK+12000*dU-18133*dY+24876*nl-6560*no-30144*nt+24800*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z17])) (mod_cast cm)
  · rw [max_eq_right cut] at hs41
    have q0:7363743968-9130*zD+21917*dY+49400*nt+32357*no≤8434*(dK-4*db-2*dt)+7849*(dU-db-dt)+742*(dR-db)+50414*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:88410811008-105988*zD+263501*dY+356608*nt+303300*no≤100816*(dK-4*db-2*dt)+94892*(dU-db-dt)+9096*(dR-db)+662508*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:7363743968-9130*zD+21917*dY+29743*nt-9757*no≤8434*(dK-4*db-2*dt)+7849*(dU-db-dt)+742*(dR-db)+17618*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:14786333952-19180*zD+43726*dY+59448*nt+46882*no≤16539*(dK-4*db-2*dt)+16384*(dU-db-dt)+678*(dR-db)+108568*nl+234*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    have q4:14802187072-19738*zD+43647*dY+59432*nt+53234*no≤16588*(dK-4*db-2*dt)+16242*(dU-db-dt)+554*(dR-db)+97674*nl+250*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv,cm]
    refine ⟨.c9m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4),?_⟩
    refine .c9m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast (show 0≤ -6172075008-34480*db-20540*dt+120*bk+168*dR+8320*zD+6886*dK+6768*dU-18133*dY+24876*nl-6560*no-30144*nt+24800*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z17])) (mod_cast cm)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
