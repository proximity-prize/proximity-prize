import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51LocalG
import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.G48256FourK2
import ProximityPrize.SubmissionBinaryLower.G48256FourK3
import ProximityPrize.SubmissionBinaryLower.Net49256FourK0
import ProximityPrize.SubmissionBinaryLower.BlockG50256FiveU0
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 5200
theorem branchNet49256Four {db dt bk H dR zD dK dU dY nl no nt K c Λ xT V low jt S:ℤ}
    (caps:B6444Jet.Caps46 H zD dY jt) (hx:4*xT≤8*zD+dY)
    (hk:2*K=dK)
    (hc:4*c≤4*zD+dY)
    (hl:Λ ≤ -H)
    (hi:low≤nl)
    (hs41:4*S≤21*(8*zD+(dY-4*zD))+12*max 0 (8*zD+2*dK-4*dU-4*dR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zD=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db) (524288+zD) dY c Λ xT V zD nt low no jt S+Q*bk)
    (minY:4*zD+2*H≤ dY)
    (hh:H=256) (b1:dY=2048) (cm:jt≤880):
    GrowsMove49 db dt bk dR zD dK dU dY nl no nt ∧ Charge51 db dt bk dR zD dK dU dY nl no nt:=by
  have p0:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG45256Four.fee49
  simp only [Weight.score] at p0
  have p1:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG48256FourK2.fee49
  simp only [Weight.score] at p1
  have p2:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG48256FourK3.fee49
  simp only [Weight.score] at p2
  have p3:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validNet49256FourK0
  simp only [Weight.score] at p3
  have p4:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG50256FourU0
  simp only [Weight.score] at p4
  have lv:256≤ H:=by clear * - hh;omega
  have b0:4*zD+512≤ dY:=by linarith only [minY,lv]
  have z2:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_2
  have z3:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_3
  have z17:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_17
  simp only [Weight.score] at z2 z3 z17
  rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:7351024368+2942*zD+21917*dY+49400*nt+32357*no≤5416*(dK-4*db-2*dt)+13885*(dU-db-dt)+6778*(dR-db)+50414*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:88317324608+37244*zD+263501*dY+356608*nt+303300*no≤65008*(dK-4*db-2*dt)+166508*(dU-db-dt)+80712*(dR-db)+662508*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:7351024368+2942*zD+21917*dY+29743*nt-9757*no≤5416*(dK-4*db-2*dt)+13885*(dU-db-dt)+6778*(dR-db)+17618*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:14771463552+5540*zD+43726*dY+59448*nt+46882*no≤10359*(dK-4*db-2*dt)+28744*(dU-db-dt)+13038*(dR-db)+108568*nl+234*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    have q4:44369574752+16682*zD+131167*dY+178340*nt+84968*no≤30953*(dK-4*db-2*dt)+86312*(dU-db-dt)+39048*(dR-db)+269414*nl+740*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv,cm]
    refine ⟨.c10m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4),?_⟩
    refine .c10m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast (show 0≤ -16471454720-92160*db-54860*dt+292*bk+14440*dR-6012*zD+11430*dK+32000*dU-48509*dY+59468*nl-65740*nt+49920*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z2])) (mod_cast (show 0≤ -6046248960-33544*db-20180*dt+156*bk+5184*dR-2140*zD+4090*dK+12000*dU-17832*dY+25404*nl-25272*nt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z3])) (mod_cast (show 0≤ -6172075008-34480*db-20540*dt+120*bk+5400*dR-2144*zD+4270*dK+12000*dU-18133*dY+24876*nl-6560*no-30144*nt+24800*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z17])) (mod_cast (caps.level256G4 hh b1))
  · rw [max_eq_right cut] at hs41
    have q0:7351024368-9130*zD+21917*dY+49400*nt+32357*no≤8434*(dK-4*db-2*dt)+7849*(dU-db-dt)+742*(dR-db)+50414*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:88317324608-105988*zD+263501*dY+356608*nt+303300*no≤100816*(dK-4*db-2*dt)+94892*(dU-db-dt)+9096*(dR-db)+662508*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:7351024368-9130*zD+21917*dY+29743*nt-9757*no≤8434*(dK-4*db-2*dt)+7849*(dU-db-dt)+742*(dR-db)+17618*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:14771463552-19180*zD+43726*dY+59448*nt+46882*no≤16539*(dK-4*db-2*dt)+16384*(dU-db-dt)+678*(dR-db)+108568*nl+234*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    have q4:44369574752-57526*zD+131167*dY+178340*nt+84968*no≤49505*(dK-4*db-2*dt)+49208*(dU-db-dt)+1944*(dR-db)+269414*nl+740*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv,cm]
    refine ⟨.c10m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4),?_⟩
    refine .c10m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast (show 0≤ -16471454720-92160*db-54860*dt+292*bk+616*dR+21636*zD+18342*dK+18176*dU-48509*dY+59468*nl-65740*nt+49920*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z2])) (mod_cast (show 0≤ -6046248960-33544*db-20180*dt+156*bk+48*dR+8132*zD+6658*dK+6864*dU-17832*dY+25404*nl-25272*nt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z3])) (mod_cast (show 0≤ -6172075008-34480*db-20540*dt+120*bk+168*dR+8320*zD+6886*dK+6768*dU-18133*dY+24876*nl-6560*no-30144*nt+24800*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z17])) (mod_cast (caps.level256G4 hh b1))
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
