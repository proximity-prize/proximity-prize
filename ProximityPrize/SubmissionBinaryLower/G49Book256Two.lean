import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51LocalG
import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G48256TwoK2
import ProximityPrize.SubmissionBinaryLower.Net49256TwoK0
import ProximityPrize.SubmissionBinaryLower.BlockG50256FiveU0
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 5200
theorem branchNet49256Two {db dt bk H dR zD dK dU dY nl no nt K c Λ xT V low jt S:ℤ}
    (caps:B6444Jet.Caps46 H zD dY jt) (hx:4*xT≤8*zD+dY)
    (hk:2*K=dK)
    (hc:4*c≤4*zD+dY)
    (hl:Λ ≤ -H)
    (hi:low≤nl)
    (hs41:4*S≤21*(8*zD+(dY-4*zD))+12*max 0 (8*zD+2*dK-4*dU-4*dR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zD=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db) (524288+zD) dY c Λ xT V zD nt low no jt S+Q*bk)
    (minY:4*zD+2*H≤ dY)
    (hh:H=256) (b1:dY=1024) (b2:zD=0) (cm:jt≤128):
    GrowsMove49 db dt bk dR zD dK dU dY nl no nt ∧ Charge51 db dt bk dR zD dK dU dY nl no nt:=by
  have p0:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG45256Two.fee49
  simp only [Weight.score] at p0
  have p1:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG48256TwoK2.fee49
  simp only [Weight.score] at p1
  have p2:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validNet49256TwoK0
  simp only [Weight.score] at p2
  have p3:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG50256TwoU0
  simp only [Weight.score] at p3
  have lv:256≤ H:=by clear * - hh;omega
  have b0:4*zD+512≤ dY:=by linarith only [minY,lv]
  have z16:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_16
  simp only [Weight.score] at z16
  rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:7374937216+2942*zD+21917*dY+49400*nt+32357*no≤5416*(dK-4*db-2*dt)+13885*(dU-db-dt)+6778*(dR-db)+50414*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:7374937216+2942*zD+21917*dY+29743*nt-9757*no≤5416*(dK-4*db-2*dt)+13885*(dU-db-dt)+6778*(dR-db)+17618*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:4442477312+1534*zD+13084*dY+17834*nt+14064*no≤3119*(dK-4*db-2*dt)+8600*(dU-db-dt)+3932*(dR-db)+32570*nl+70*bk:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:29658471936+10252*zD+87213*dY+118864*nt+106380*no≤20700*(dK-4*db-2*dt)+57404*(dU-db-dt)+26160*(dR-db)+195340*nl+500*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    refine ⟨.c8m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3),?_⟩
    refine .c8m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast b2) (mod_cast q0) (mod_cast q1) (mod_cast q3) (mod_cast (show 0≤ -3946883072-14464*db-12000*dt+2324*bk+2464*dR-284*zD+12000*dU-10402*dY+120000*nl-120000*no-24000*nt+114388*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z16])) (mod_cast cm)
  · rw [max_eq_right cut] at hs41
    have q0:7374937216-9130*zD+21917*dY+49400*nt+32357*no≤8434*(dK-4*db-2*dt)+7849*(dU-db-dt)+742*(dR-db)+50414*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:7374937216-9130*zD+21917*dY+29743*nt-9757*no≤8434*(dK-4*db-2*dt)+7849*(dU-db-dt)+742*(dR-db)+17618*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:4442477312-6002*zD+13084*dY+17834*nt+14064*no≤5003*(dK-4*db-2*dt)+4832*(dU-db-dt)+164*(dR-db)+32570*nl+70*bk:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:29658471936-40052*zD+87213*dY+118864*nt+106380*no≤33276*(dK-4*db-2*dt)+32252*(dU-db-dt)+1008*(dR-db)+195340*nl+500*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    refine ⟨.c8m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3),?_⟩
    refine .c8m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q3) (mod_cast (show 0≤ -3946883072-14464*db-12000*dt+2324*bk+16*dR+4612*zD+1224*dK+9552*dU-10402*dY+120000*nl-120000*no-24000*nt+114388*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z16])) (mod_cast cm)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
