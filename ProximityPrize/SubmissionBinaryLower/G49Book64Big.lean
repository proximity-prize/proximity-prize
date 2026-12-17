import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51LocalG
import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.G4864BigK5
import ProximityPrize.SubmissionBinaryLower.Net4964BigK0
import ProximityPrize.SubmissionBinaryLower.BlockG50128MidU0

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 5200

theorem branchNet4964Big {db dt bk H dR zD dK dU dY nl no nt K c Λ xT V low jt S:ℤ}
    (caps:B6444Jet.Caps46 H zD dY jt) (hx:4*xT≤8*zD+dY)
    (hk:2*K=dK)
    (hc:4*c≤4*zD+dY)
    (hl:Λ ≤ -H)
    (hi:low≤nl)
    (hs41:4*S≤21*(8*zD+(dY-4*zD))+12*max 0 (8*zD+2*dK-4*dU-4*dR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zD=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db) (524288+zD) dY c Λ xT V zD nt low no jt S+Q*bk)
    (minY:4*zD+2*H≤ dY)
    (hh:H=64) (b1:548864+16*zD≤67*dY):
    GrowsMove49 db dt bk dR zD dK dU dY nl no nt ∧ Charge51 db dt bk dR zD dK dU dY nl no nt:=by
  have p0:=all 64 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG4564Big.fee49
  simp only [Weight.score] at p0
  have p1:=all 64 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG4864BigK5.fee49
  simp only [Weight.score] at p1
  have p2:=all 64 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validNet4964BigK0
  simp only [Weight.score] at p2
  have p3:=all 64 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG5064BigU0
  simp only [Weight.score] at p3
  have lv:64≤ H:=by clear * - hh;omega
  have b0:4*zD+128≤ dY:=by linarith only [minY,lv]
  have z28:=all 64 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_28
  have z40:=all 64 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_40
  simp only [Weight.score] at z28 z40
  rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:14454704128+6250*zD+44070*dY+98800*nt+64714*no≤10445*(dK-4*db-2*dt)+28632*(dU-db-dt)+13622*(dR-db)+100916*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv]
    have q1:87076353536+34416*zD+263483*dY+356800*nt+60124*no≤64496*(dK-4*db-2*dt)+167532*(dU-db-dt)+79808*(dR-db)+400892*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv]
    have q2:87369973248+31440*zD+262599*dY+356692*nt+281392*no≤62240*(dK-4*db-2*dt)+171988*(dU-db-dt)+77736*(dR-db)+651196*nl+1400*bk:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv]
    have q3:72835575104+25402*zD+218620*dY+297164*nt+266191*no≤51727*(dK-4*db-2*dt)+143563*(dU-db-dt)+64661*(dR-db)+487891*nl+1246*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv]
    refine ⟨.c4m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3),?_⟩
    rcases le_total dY 9344 with small|big
    · refine .c4m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast q0) (mod_cast q1) (mod_cast (show 0≤ -6283105024-35056*db-20704*dt+128*bk+5648*dR-1968*zD+4352*dK+12000*dU-18202*dY+27840*nl-7984*no-27920*nt+27056*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z28])) (mod_cast (caps.level64G hh small))
    · refine .c4m0p1 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast (show 0≤ -6077583360-34544*db-20596*dt+128*bk+5352*dR-2200*zD+4298*dK+12000*dU-18252*dY+28480*nl-2624*no-26660*nt+4*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z40])) (mod_cast caps.mass_le) (mod_cast big)
  · rw [max_eq_right cut] at hs41
    have q0:14454704128-17174*zD+44070*dY+98800*nt+64714*no≤16301*(dK-4*db-2*dt)+16920*(dU-db-dt)+1910*(dR-db)+100916*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv]
    have q1:87076353536-111696*zD+263483*dY+356800*nt+60124*no≤101024*(dK-4*db-2*dt)+94476*(dU-db-dt)+6752*(dR-db)+400892*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv]
    have q2:87369973248-118512*zD+262599*dY+356692*nt+281392*no≤99728*(dK-4*db-2*dt)+97012*(dU-db-dt)+2760*(dR-db)+651196*nl+1400*bk:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv]
    have q3:72835575104-99734*zD+218620*dY+297164*nt+266191*no≤83011*(dK-4*db-2*dt)+80995*(dU-db-dt)+2093*(dR-db)+487891*nl+1246*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv]
    refine ⟨.c4m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3),?_⟩
    rcases le_total dY 9344 with small|big
    · refine .c4m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast (show 0≤ -6283105024-35056*db-20704*dt+128*bk+368*dR+8592*zD+6992*dK+6720*dU-18202*dY+27840*nl-7984*no-27920*nt+27056*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z28])) (mod_cast (show 0≤ -6077583360-34544*db-20596*dt+128*bk+168*dR+8168*zD+6890*dK+6816*dU-18252*dY+28480*nl-2624*no-26660*nt+4*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z40])) (mod_cast caps.mass_le) (mod_cast (caps.level64G hh small))
    · refine .c4m1p1 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q3) (mod_cast (show 0≤ -6077583360-34544*db-20596*dt+128*bk+168*dR+8168*zD+6890*dK+6816*dU-18252*dY+28480*nl-2624*no-26660*nt+4*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z40])) (mod_cast caps.mass_le) (mod_cast big)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
