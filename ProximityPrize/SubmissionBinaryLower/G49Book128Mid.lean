import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51LocalG
import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.G48128MidK2
import ProximityPrize.SubmissionBinaryLower.G48128MidK5
import ProximityPrize.SubmissionBinaryLower.G49128MidK5
import ProximityPrize.SubmissionBinaryLower.Net49128MidK0
import ProximityPrize.SubmissionBinaryLower.BlockG50128MidU0
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 5200
theorem branchNet49128Mid {db dt bk H dR zD dK dU dY nl no nt K c Λ xT V low jt S:ℤ}
    (caps:B6444Jet.Caps46 H zD dY jt) (hx:4*xT≤8*zD+dY)
    (hk:2*K=dK)
    (hc:4*c≤4*zD+dY)
    (hl:Λ ≤ -H)
    (hi:low≤nl)
    (hs41:4*S≤21*(8*zD+(dY-4*zD))+12*max 0 (8*zD+2*dK-4*dU-4*dR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zD=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db) (524288+zD) dY c Λ xT V zD nt low no jt S+Q*bk)
    (minY:4*zD+2*H≤ dY)
    (hh:H=128) (b1:dY≤4352) (cm:100*jt≤43000+59*dY):
    GrowsMove49 db dt bk dR zD dK dU dY nl no nt ∧ Charge51 db dt bk dR zD dK dU dY nl no nt:=by
  have p0:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG48128MidK2.fee49
  simp only [Weight.score] at p0
  have p1:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG48128MidK5.fee49
  simp only [Weight.score] at p1
  have p2:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG49128MidK5.fee49
  simp only [Weight.score] at p2
  have p3:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validNet49128MidK0
  simp only [Weight.score] at p3
  have p4:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG50128MidU0
  simp only [Weight.score] at p4
  have lv:128≤ H:=by clear * - hh;omega
  have b0:4*zD+256≤ dY:=by linarith only [minY,lv]
  have z13:=all 128 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_13
  have z15:=all 128 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_15
  simp only [Weight.score] at z13 z15
  rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:184155799450+85425*zD+115518*dY+737900*nt+516825*no≤137900*(dK-4*db-2*dt)+342475*(dU-db-dt)+170000*(dR-db)+962625*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:7351002479800+2701400*zD+3133333*dY+49400000*nt+32357000*no≤5444650*(dK-4*db-2*dt)+13813800*(dU-db-dt)+6765900*(dR-db)+64717000*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:73895858951200+30035700*zD+61539831*dY+296596900*nt+88969100*no≤54451200*(dK-4*db-2*dt)+138098100*(dU-db-dt)+67328600*(dR-db)+373634300*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:370535376200+134100*zD+322628*dY+1486200*nt+1172450*no≤261125*(dK-4*db-2*dt)+713600*(dU-db-dt)+327100*(dR-db)+2713900*nl+5850*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    have q4:7417225494400+2685900*zD+6473327*dY+29721100*nt+17941400*no≤5205050*(dK-4*db-2*dt)+14290000*(dU-db-dt)+6531400*(dR-db)+46125100*nl+123400*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv,cm]
    refine ⟨.c5m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4),?_⟩
    rcases le_total dY 6400 with small|big
    · refine .c5m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast (show 0≤ -20827089408-116452*db-69144*dt+368*bk+18164*dR-7620*zD+14572*dK+40000*dU-61118*dY+166144*nl-100052*no-84752*nt+84456*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z13])) (mod_cast (show 0≤ -20418152448-112516*db-67632*dt+596*bk+17252*dR-7224*zD+13816*dK+40000*dU-59702*dY+124708*nl-54924*no-71908*nt+71804*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z15])) (mod_cast (caps.level128G hh small))
    · refine .c5m0p1 (mod_cast b1) (mod_cast big)
  · rw [max_eq_right cut] at hs41
    have q0:184155799450-203175*zD+115518*dY+737900*nt+516825*no≤210050*(dK-4*db-2*dt)+198175*(dU-db-dt)+25700*(dR-db)+962625*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv,cm]
    have q1:7351002479800-9661000*zD+3133333*dY+49400000*nt+32357000*no≤8535250*(dK-4*db-2*dt)+7632600*(dU-db-dt)+584700*(dR-db)+64717000*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv,cm]
    have q2:73895858951200-90197100*zD+61539831*dY+296596900*nt+88969100*no≤84509400*(dK-4*db-2*dt)+77981700*(dU-db-dt)+7212200*(dR-db)+373634300*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv,cm]
    have q3:370535376200-487500*zD+322628*dY+1486200*nt+1172450*no≤416525*(dK-4*db-2*dt)+402800*(dU-db-dt)+16300*(dR-db)+2713900*nl+5850*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv,cm]
    have q4:7417225494400-9755700*zD+6473327*dY+29721100*nt+17941400*no≤8315450*(dK-4*db-2*dt)+8069200*(dU-db-dt)+310600*(dR-db)+46125100*nl+123400*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv,cm]
    refine ⟨.c5m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4),?_⟩
    rcases le_total dY 6400 with small|big
    · refine .c5m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q1) (mod_cast q2) (mod_cast (show 0≤ -20827089408-116452*db-69144*dt+368*bk+788*dR+27132*zD+23260*dK+22624*dU-61118*dY+166144*nl-100052*no-84752*nt+84456*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z13])) (mod_cast (show 0≤ -20418152448-112516*db-67632*dt+596*bk+20*dR+27240*zD+22432*dK+22768*dU-59702*dY+124708*nl-54924*no-71908*nt+71804*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z15])) (mod_cast (caps.level128G hh small))
    · refine .c5m0p1 (mod_cast b1) (mod_cast big)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
