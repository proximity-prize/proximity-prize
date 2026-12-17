import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51LocalG
import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.G4832BigK2
import ProximityPrize.SubmissionBinaryLower.G4832BigK4
import ProximityPrize.SubmissionBinaryLower.G4832BigK6
import ProximityPrize.SubmissionBinaryLower.Net4932BigK0
import ProximityPrize.SubmissionBinaryLower.BlockG50128MidU0
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 5200
theorem branchNet4932Big {db dt bk H dR zD dK dU dY nl no nt K c Λ xT V low jt S:ℤ}
    (caps:B6444Jet.Caps46 H zD dY jt) (hx:4*xT≤8*zD+dY)
    (hk:2*K=dK)
    (hc:4*c≤4*zD+dY)
    (hl:Λ ≤ -H)
    (hi:low≤nl)
    (hs41:4*S≤21*(8*zD+(dY-4*zD))+12*max 0 (8*zD+2*dK-4*dU-4*dR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zD=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db) (524288+zD) dY c Λ xT V zD nt low no jt S+Q*bk)
    (minY:4*zD+2*H≤ dY)
    (hh:H=32) (b1:15808≤ dY):
    GrowsMove49 db dt bk dR zD dK dU dY nl no nt ∧ Charge51 db dt bk dR zD dK dU dY nl no nt:=by
  have p0:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG4832BigK2.fee49
  simp only [Weight.score] at p0
  have p1:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG4832BigK4.fee49
  simp only [Weight.score] at p1
  have p2:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG4832BigK6.fee49
  simp only [Weight.score] at p2
  have p3:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validNet4932BigK0
  simp only [Weight.score] at p3
  have p4:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG5032BigU0
  simp only [Weight.score] at p4
  have lv:32≤ H:=by clear * - hh;omega
  have b0:4*zD+64≤ dY:=by linarith only [minY,lv]
  have z10:=all 32 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_10
  have z11:=all 32 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_11
  have z27:=all 32 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_27
  simp only [Weight.score] at z10 z11 z27
  rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:285406598016+134884*zD+885629*dY+1180660*nt+1294280*no≤217402*(dK-4*db-2*dt)+553232*(dU-db-dt)+245788*(dR-db)+1974892*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv]
    have q1:14252294400+6724*zD+44285*dY+98140*nt+64714*no≤10869*(dK-4*db-2*dt)+27724*(dU-db-dt)+12304*(dR-db)+129488*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv]
    have q2:85832468736+31924*zD+263453*dY+356840*nt≤63864*(dK-4*db-2*dt)+168796*(dU-db-dt)+79296*(dR-db)+336576*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv]
    have q3:43036821760+14786*zD+131375*dY+178346*nt+140662*no≤31136*(dK-4*db-2*dt)+85938*(dU-db-dt)+39196*(dR-db)+325544*nl+700*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv]
    have q4:717383135136+246988*zD+2189673*dY+2972346*nt+1418918*no≤518398*(dK-4*db-2*dt)+1433221*(dU-db-dt)+651879*(dR-db)+4492809*nl+12299*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv]
    refine ⟨.c2m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4),?_⟩
    rcases le_total dY 18752 with small|big
    · refine .c2m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast (show 0≤ -11072999040-62512*db-36276*dt+8*bk+9960*dR-4256*zD+8138*dK+20000*dU-32061*dY+26464*nl-4*no-68924*nt+46400*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z10])) (mod_cast (show 0≤ -8850010240-50012*db-29012*dt+7988*dR-3348*zD+6506*dK+16000*dU-25629*dY+31776*nl-10400*no-53556*nt+36616*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z11])) (mod_cast (show 0≤ -6679458176-36704*db-21424*dt+5856*dR-4016*zD+4712*dK+12000*dU-16232*dY+50264*nl-34984*no-42848*nt+39804*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z27])) (mod_cast (caps.level32G hh small))
    · refine .c2m0p1 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4) (mod_cast (show 0≤ -8850010240-50012*db-29012*dt+7988*dR-3348*zD+6506*dK+16000*dU-25629*dY+31776*nl-10400*no-53556*nt+36616*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z11])) (mod_cast caps.mass_le) (mod_cast big)
  · rw [max_eq_right cut] at hs41
    have q0:285406598016-332060*zD+885629*dY+1180660*nt+1294280*no≤334138*(dK-4*db-2*dt)+319760*(dU-db-dt)+12316*(dR-db)+1974892*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv]
    have q1:14252294400-16604*zD+44285*dY+98140*nt+64714*no≤16701*(dK-4*db-2*dt)+16060*(dU-db-dt)+640*(dR-db)+129488*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv]
    have q2:85832468736-116204*zD+263453*dY+356840*nt≤100896*(dK-4*db-2*dt)+94732*(dU-db-dt)+5232*(dR-db)+336576*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv]
    have q3:43036821760-60622*zD+131375*dY+178346*nt+140662*no≤49988*(dK-4*db-2*dt)+48234*(dU-db-dt)+1492*(dR-db)+325544*nl+700*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv]
    have q4:717383135136-1009532*zD+2189673*dY+2972346*nt+1418918*no≤832528*(dK-4*db-2*dt)+804961*(dU-db-dt)+23619*(dR-db)+4492809*nl+12299*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv]
    refine ⟨.c2m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4),?_⟩
    rcases le_total dY 18752 with small|big
    · refine .c2m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast (show 0≤ -11072999040-62512*db-36276*dt+8*bk+1176*dR+13312*zD+12530*dK+11216*dU-32061*dY+26464*nl-4*no-68924*nt+46400*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z10])) (mod_cast (show 0≤ -8850010240-50012*db-29012*dt+932*dR+10764*zD+10034*dK+8944*dU-25629*dY+31776*nl-10400*no-53556*nt+36616*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z11])) (mod_cast (caps.level32G hh small))
    · refine .c2m1p1 (mod_cast b0) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4) (mod_cast big)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
