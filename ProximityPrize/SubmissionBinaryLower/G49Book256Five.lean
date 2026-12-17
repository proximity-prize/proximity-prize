import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51LocalG
import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G48256FiveK4
import ProximityPrize.SubmissionBinaryLower.G48256FiveK5
import ProximityPrize.SubmissionBinaryLower.Net49256FiveK0
import ProximityPrize.SubmissionBinaryLower.BlockG50256FiveU0
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 5200
theorem branchNet49256Five {db dt bk H dR zD dK dU dY nl no nt K c Λ xT V low jt S:ℤ}
    (caps:B6444Jet.Caps46 H zD dY jt) (hx:4*xT≤8*zD+dY)
    (hk:2*K=dK)
    (hc:4*c≤4*zD+dY)
    (hl:Λ ≤ -H)
    (hi:low≤nl)
    (hs41:4*S≤21*(8*zD+(dY-4*zD))+12*max 0 (8*zD+2*dK-4*dU-4*dR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zD=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db) (524288+zD) dY c Λ xT V zD nt low no jt S+Q*bk)
    (minY:4*zD+2*H≤ dY)
    (hh:H=256) (b1:dY=2560) (b2:zD=512) (cm:jt≤1600):
    GrowsMove49 db dt bk dR zD dK dU dY nl no nt ∧ Charge51 db dt bk dR zD dK dU dY nl no nt:=by
  have p0:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG45256Five.fee49
  simp only [Weight.score] at p0
  have p1:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG48256FiveK4.fee49
  simp only [Weight.score] at p1
  have p2:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG48256FiveK5.fee49
  simp only [Weight.score] at p2
  have p3:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validNet49256FiveK0
  simp only [Weight.score] at p3
  have p4:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG50256FiveU0
  simp only [Weight.score] at p4
  have lv:256≤ H:=by clear * - hh;omega
  have b0:4*zD+512≤ dY:=by linarith only [minY,lv]
  have z4:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_4
  have z17:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_17
  simp only [Weight.score] at z4 z17
  rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:7328129088+2942*zD+21917*dY+49400*nt+32357*no≤5416*(dK-4*db-2*dt)+13885*(dU-db-dt)+6778*(dR-db)+50414*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:146966644736+62956*zD+439513*dY+594350*nt+505548*no≤108216*(dK-4*db-2*dt)+277586*(dU-db-dt)+134038*(dR-db)+1104032*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:88093952256+36792*zD+263397*dY+356840*nt≤65066*(dK-4*db-2*dt)+166512*(dU-db-dt)+80776*(dR-db)+336696*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:14760231680+5644*zD+43753*dY+59448*nt+46884*no≤10339*(dK-4*db-2*dt)+28724*(dU-db-dt)+13010*(dR-db)+108510*nl+234*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    have q4:29527227392+11212*zD+87483*dY+118892*nt+56584*no≤20624*(dK-4*db-2*dt)+57556*(dU-db-dt)+25976*(dR-db)+179540*nl+496*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv,cm]
    refine ⟨.c11m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4),?_⟩
    refine .c11m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast b2) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast (show 0≤ -16291096576-90428*db-54160*dt+388*bk+14108*dR-5560*zD+11080*dK+32000*dU-47782*dY+53440*nl-488*no-91308*nt+55444*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z4])) (mod_cast (show 0≤ -6172075008-34480*db-20540*dt+120*bk+5400*dR-2144*zD+4270*dK+12000*dU-18133*dY+24876*nl-6560*no-30144*nt+24800*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z17])) (mod_cast (caps.level256G5 hh b1))
  · rw [max_eq_right cut] at hs41
    have q0:7328129088-9130*zD+21917*dY+49400*nt+32357*no≤8434*(dK-4*db-2*dt)+7849*(dU-db-dt)+742*(dR-db)+50414*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:146966644736-175508*zD+439513*dY+594350*nt+505548*no≤167832*(dK-4*db-2*dt)+158354*(dU-db-dt)+14806*(dR-db)+1104032*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:88093952256-106824*zD+263397*dY+356840*nt≤100970*(dK-4*db-2*dt)+94704*(dU-db-dt)+8968*(dR-db)+336696*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:14760231680-19028*zD+43753*dY+59448*nt+46884*no≤16507*(dK-4*db-2*dt)+16388*(dU-db-dt)+674*(dR-db)+108510*nl+234*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    have q4:29527227392-38228*zD+87483*dY+118892*nt+56584*no≤32984*(dK-4*db-2*dt)+32836*(dU-db-dt)+1256*(dR-db)+179540*nl+496*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv,cm]
    refine ⟨.c11m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4),?_⟩
    refine .c11m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast (show 0≤ -16291096576-90428*db-54160*dt+388*bk+236*dR+22184*zD+18016*dK+18128*dU-47782*dY+53440*nl-488*no-91308*nt+55444*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z4])) (mod_cast (show 0≤ -6172075008-34480*db-20540*dt+120*bk+168*dR+8320*zD+6886*dK+6768*dU-18133*dY+24876*nl-6560*no-30144*nt+24800*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z17])) (mod_cast (caps.level256G5 hh b1))
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
