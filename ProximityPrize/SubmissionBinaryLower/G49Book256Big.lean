import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51LocalG
import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.G45256Big
import ProximityPrize.SubmissionBinaryLower.GZ47256Big
import ProximityPrize.SubmissionBinaryLower.G49256BigK4
import ProximityPrize.SubmissionBinaryLower.Net49256BigK0
import ProximityPrize.SubmissionBinaryLower.BlockG50512BigU0
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 5200
theorem branchNet49256Big {db dt bk H dR zD dK dU dY nl no nt K c Λ xT V low jt S:ℤ}
    (caps:B6444Jet.Caps46 H zD dY jt) (hx:4*xT≤8*zD+dY)
    (hk:2*K=dK)
    (hc:4*c≤4*zD+dY)
    (hl:Λ ≤ -H)
    (hi:low≤nl)
    (hs41:4*S≤21*(8*zD+(dY-4*zD))+12*max 0 (8*zD+2*dK-4*dU-4*dR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zD=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db) (524288+zD) dY c Λ xT V zD nt low no jt S+Q*bk)
    (minY:4*zD+2*H≤ dY)
    (hh:H=256) (b1:3072≤ dY):
    GrowsMove49 db dt bk dR zD dK dU dY nl no nt ∧ Charge51 db dt bk dR zD dK dU dY nl no nt:=by
  have p0:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG45256Big.fee49
  simp only [Weight.score] at p0
  have p1:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validGZ47256Big.fee49
  simp only [Weight.score] at p1
  have p2:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG49256BigK4.fee49
  simp only [Weight.score] at p2
  have p3:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validNet49256BigK0
  simp only [Weight.score] at p3
  have p4:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG50256BigU0
  simp only [Weight.score] at p4
  have lv:256≤ H:=by clear * - hh;omega
  have b0:4*zD+512≤ dY:=by linarith only [minY,lv]
  have z3:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_3
  have z5:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_5
  simp only [Weight.score] at z3 z5
  rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:29323094016+12068*zD+87835*dY+189824*nt+129428*no≤21622*(dK-4*db-2*dt)+55624*(dU-db-dt)+26776*(dR-db)+207256*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv]
    have q1:14695635712+6285*zD+43964*dY+54850*nt+59572*no≤10814*(dK-4*db-2*dt)+27775*(dU-db-dt)+13355*(dR-db)+119137*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv]
    have q2:29302119424+11948*zD+87815*dY+119040*nt-30784*no≤21626*(dK-4*db-2*dt)+55672*(dU-db-dt)+26792*(dR-db)+72200*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv]
    have q3:7375874560+2800*zD+21883*dY+29724*nt+23444*no≤5168*(dK-4*db-2*dt)+14381*(dU-db-dt)+6473*(dR-db)+54273*nl+117*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv]
    have q4:29509791744+11120*zD+87509*dY+118892*nt+56436*no≤20616*(dK-4*db-2*dt)+57636*(dU-db-dt)+25844*(dR-db)+179448*nl+496*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv]
    refine ⟨.c12m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4),?_⟩
    refine .c12m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast (show 0≤ -6046248960-33544*db-20180*dt+156*bk+5184*dR-2140*zD+4090*dK+12000*dU-17832*dY+25404*nl-25272*nt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z3])) (mod_cast (show 0≤ -16198828032-90148*db-54096*dt+384*bk+13956*dR-5868*zD+11048*dK+32000*dU-47841*dY+120616*nl-52552*no-76180*nt+68*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z5])) (mod_cast caps.mass_le)
  · rw [max_eq_right cut] at hs41
    have q0:29323094016-36028*zD+87835*dY+189824*nt+129428*no≤33646*(dK-4*db-2*dt)+31576*(dU-db-dt)+2728*(dR-db)+207256*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv]
    have q1:14695635712-17547*zD+43964*dY+54850*nt+59572*no≤16772*(dK-4*db-2*dt)+15859*(dU-db-dt)+1439*(dR-db)+119137*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv]
    have q2:29302119424-36244*zD+87815*dY+119040*nt-30784*no≤33674*(dK-4*db-2*dt)+31576*(dU-db-dt)+2696*(dR-db)+72200*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv]
    have q3:7375874560-9536*zD+21883*dY+29724*nt+23444*no≤8252*(dK-4*db-2*dt)+8213*(dU-db-dt)+305*(dR-db)+54273*nl+117*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv]
    have q4:29509791744-38320*zD+87509*dY+118892*nt+56436*no≤32976*(dK-4*db-2*dt)+32916*(dU-db-dt)+1124*(dR-db)+179448*nl+496*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv]
    refine ⟨.c12m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4),?_⟩
    refine .c12m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast (show 0≤ -6046248960-33544*db-20180*dt+156*bk+48*dR+8132*zD+6658*dK+6864*dU-17832*dY+25404*nl-25272*nt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z3])) (mod_cast (show 0≤ -16198828032-90148*db-54096*dt+384*bk+276*dR+21492*zD+17888*dK+18320*dU-47841*dY+120616*nl-52552*no-76180*nt+68*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z5])) (mod_cast caps.mass_le)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
