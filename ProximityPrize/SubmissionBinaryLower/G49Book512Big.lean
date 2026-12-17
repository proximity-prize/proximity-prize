import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51LocalG
import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.G45512Big
import ProximityPrize.SubmissionBinaryLower.G48512BigK4
import ProximityPrize.SubmissionBinaryLower.G48512BigK5
import ProximityPrize.SubmissionBinaryLower.Net49512BigK0
import ProximityPrize.SubmissionBinaryLower.BlockG50512BigU0
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 5200
theorem branchNet49512Big {db dt bk H dR zD dK dU dY nl no nt K c Λ xT V low jt S:ℤ}
    (caps:B6444Jet.Caps46 H zD dY jt) (hx:4*xT≤8*zD+dY)
    (hk:2*K=dK)
    (hc:4*c≤4*zD+dY)
    (hl:Λ ≤ -H)
    (hi:low≤nl)
    (hs41:4*S≤21*(8*zD+(dY-4*zD))+12*max 0 (8*zD+2*dK-4*dU-4*dR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zD=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db) (524288+zD) dY c Λ xT V zD nt low no jt S+Q*bk)
    (minY:4*zD+2*H≤ dY)
    (hh:H=512∨1024≤ H) (b1:3072≤ dY):
    GrowsMove49 db dt bk dR zD dK dU dY nl no nt ∧ Charge51 db dt bk dR zD dK dU dY nl no nt:=by
  have p0:=all 0 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG45512Big.fee49
  simp only [Weight.score] at p0
  have p1:=all 0 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG48512BigK4.fee49
  simp only [Weight.score] at p1
  have p2:=all 0 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG48512BigK5.fee49
  simp only [Weight.score] at p2
  have p3:=all 0 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validNet49512BigK0
  simp only [Weight.score] at p3
  have p4:=all 0 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG50512BigU0
  simp only [Weight.score] at p4
  have lv:512≤ H:=by clear * - hh;omega
  have b0:4*zD+1024≤ dY:=by linarith only [minY,lv]
  have z7:=all 0 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_7
  simp only [Weight.score] at z7
  rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:29304926208+11792*zD+87775*dY+197600*nt+129428*no≤21714*(dK-4*db-2*dt)+55496*(dU-db-dt)+26708*(dR-db)+201712*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv]
    have q1:88135000064+35852*zD+263339*dY+356608*nt+303408*no≤65122*(dK-4*db-2*dt)+166224*(dU-db-dt)+80244*(dR-db)+662536*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv]
    have q2:29304926208+11792*zD+87775*dY+118976*nt-39336*no≤21714*(dK-4*db-2*dt)+55496*(dU-db-dt)+26708*(dR-db)+70196*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv]
    have q3:29493737472+10592*zD+87385*dY+118896*nt+93788*no≤20718*(dK-4*db-2*dt)+57432*(dU-db-dt)+25884*(dR-db)+217104*nl+468*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv]
    have q4:29512615936+10540*zD+87363*dY+118892*nt+56456*no≤20650*(dK-4*db-2*dt)+57520*(dU-db-dt)+25832*(dR-db)+179420*nl+496*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv]
    refine ⟨.c16m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4),?_⟩
    refine .c16m0p0 (mod_cast b0) (mod_cast b1) (mod_cast q0) (mod_cast q1) (mod_cast (show 0≤ -6144968704-34476*db-20564*dt+112*bk+5348*dR-2192*zD+4282*dK+12000*dU-18182*dY+19944*nl-39768*nt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z7]))
  · rw [max_eq_right cut] at hs41
    have q0:29304926208-36688*zD+87775*dY+197600*nt+129428*no≤33834*(dK-4*db-2*dt)+31256*(dU-db-dt)+2468*(dR-db)+201712*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv]
    have q1:88135000064-109300*zD+263339*dY+356608*nt+303408*no≤101410*(dK-4*db-2*dt)+93648*(dU-db-dt)+7668*(dR-db)+662536*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv]
    have q2:29304926208-36688*zD+87775*dY+118976*nt-39336*no≤33834*(dK-4*db-2*dt)+31256*(dU-db-dt)+2468*(dR-db)+70196*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv]
    have q3:29493737472-39520*zD+87385*dY+118896*nt+93788*no≤33246*(dK-4*db-2*dt)+32376*(dU-db-dt)+828*(dR-db)+217104*nl+468*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv]
    have q4:29512615936-39668*zD+87363*dY+118892*nt+56456*no≤33202*(dK-4*db-2*dt)+32416*(dU-db-dt)+728*(dR-db)+179420*nl+496*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv]
    refine ⟨.c16m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4),?_⟩
    refine .c16m1p0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast (show 0≤ -6144968704-34476*db-20564*dt+112*bk+116*dR+8272*zD+6898*dK+6768*dU-18182*dY+19944*nl-39768*nt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z7]))
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
