import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51LocalG
import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.G48128BigK2
import ProximityPrize.SubmissionBinaryLower.G48128BigK4
import ProximityPrize.SubmissionBinaryLower.G49128BigK4
import ProximityPrize.SubmissionBinaryLower.Net49128BigK0
import ProximityPrize.SubmissionBinaryLower.BlockG50256FiveU0
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 5200
theorem branchNet49128Big {db dt bk H dR zD dK dU dY nl no nt K c Λ xT V low jt S:ℤ}
    (caps:B6444Jet.Caps46 H zD dY jt) (hx:4*xT≤8*zD+dY)
    (hk:2*K=dK)
    (hc:4*c≤4*zD+dY)
    (hl:Λ ≤ -H)
    (hi:low≤nl)
    (hs41:4*S≤21*(8*zD+(dY-4*zD))+12*max 0 (8*zD+2*dK-4*dU-4*dR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zD=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db) (524288+zD) dY c Λ xT V zD nt low no jt S+Q*bk)
    (minY:4*zD+2*H≤ dY)
    (hh:H=128) (b1:4608≤ dY):
    GrowsMove49 db dt bk dR zD dK dU dY nl no nt ∧ Charge51 db dt bk dR zD dK dU dY nl no nt:=by
  have p0:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG48128BigK2.fee49
  simp only [Weight.score] at p0
  have p1:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG48128BigK4.fee49
  simp only [Weight.score] at p1
  have p2:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG49128BigK4.fee49
  simp only [Weight.score] at p2
  have p3:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validNet49128BigK0
  simp only [Weight.score] at p3
  have p4:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) (by decide) validG50128BigU0
  simp only [Weight.score] at p4
  have lv:128≤ H:=by clear * - hh;omega
  have b0:4*zD+256≤ dY:=by linarith only [minY,lv]
  have z13:=all 128 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_13
  have z14:=all 128 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_14
  have z15:=all 128 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) (by decide) validRate51_15
  simp only [Weight.score] at z13 z14 z15
  rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:43681099008+20738*zD+132556*dY+177098*nt+123260*no≤32969*(dK-4*db-2*dt)+82296*(dU-db-dt)+40278*(dR-db)+229476*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv]
    have q1:290519740928+112520*zD+877601*dY+1976000*nt+1294280*no≤216682*(dK-4*db-2*dt)+554672*(dU-db-dt)+264288*(dR-db)+2588592*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv]
    have q2:292709345792+120072*zD+878445*dY+1186416*nt+350768*no≤216264*(dK-4*db-2*dt)+555492*(dU-db-dt)+266484*(dR-db)+1488600*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv]
    have q3:22031385216+8189*zD+65642*dY+89173*nt+70362*no≤15564*(dK-4*db-2*dt)+42977*(dU-db-dt)+19334*(dR-db)+162799*nl+350*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv]
    have q4:293825217536+108784*zD+875091*dY+1188952*nt+563840*no≤207040*(dK-4*db-2*dt)+573956*(dU-db-dt)+257212*(dR-db)+1793304*nl+4932*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv]
    refine ⟨.c6m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4),?_⟩
    rcases le_total dY 6400 with small|big
    · refine .c6m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast q1) (mod_cast q2) (mod_cast q4) (mod_cast (show 0≤ -20827089408-116452*db-69144*dt+368*bk+18164*dR-7620*zD+14572*dK+40000*dU-61118*dY+166144*nl-100052*no-84752*nt+84456*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z13])) (mod_cast (show 0≤ -12654377984-71412*db-42088*dt+128*bk+11236*dR-4872*zD+9044*dK+24000*dU-37272*dY+64768*nl-24248*no-48740*nt+48540*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z14])) (mod_cast (show 0≤ -20418152448-112516*db-67632*dt+596*bk+17252*dR-7224*zD+13816*dK+40000*dU-59702*dY+124708*nl-54924*no-71908*nt+71804*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z15])) (mod_cast (caps.level128G hh small))
    · refine .c6m0p1 (mod_cast b0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4) (mod_cast big)
  · rw [max_eq_right cut] at hs41
    have q0:43681099008-48190*zD+132556*dY+177098*nt+123260*no≤50201*(dK-4*db-2*dt)+47832*(dU-db-dt)+5814*(dR-db)+229476*nl:=by
      linarith only [hk,hc,hl,hi,p0,hs41,lv]
    have q1:290519740928-379480*zD+877601*dY+1976000*nt+1294280*no≤339682*(dK-4*db-2*dt)+308672*(dU-db-dt)+18288*(dR-db)+2588592*nl:=by
      linarith only [hk,hc,hl,hi,p1,hs41,lv]
    have q2:292709345792-362328*zD+878445*dY+1186416*nt+350768*no≤336864*(dK-4*db-2*dt)+314292*(dU-db-dt)+25284*(dR-db)+1488600*nl:=by
      linarith only [hk,hc,hl,hi,p2,hs41,lv]
    have q3:22031385216-29059*zD+65642*dY+89173*nt+70362*no≤24876*(dK-4*db-2*dt)+24353*(dU-db-dt)+710*(dR-db)+162799*nl+350*bk:=by
      linarith only [hk,hc,hl,hi,p3,hs41,lv]
    have q4:293825217536-388496*zD+875091*dY+1188952*nt+563840*no≤331360*(dK-4*db-2*dt)+325316*(dU-db-dt)+8572*(dR-db)+1793304*nl+4932*bk:=by
      linarith only [hk,hc,hl,hi,p4,hs41,lv]
    refine ⟨.c6m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast q2) (mod_cast q3) (mod_cast q4),?_⟩
    rcases le_total dY 6400 with small|big
    · refine .c6m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast q0) (mod_cast q1) (mod_cast (show 0≤ -20827089408-116452*db-69144*dt+368*bk+788*dR+27132*zD+23260*dK+22624*dU-61118*dY+166144*nl-100052*no-84752*nt+84456*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z13])) (mod_cast (show 0≤ -12654377984-71412*db-42088*dt+128*bk+820*dR+15960*zD+14252*dK+13584*dU-37272*dY+64768*nl-24248*no-48740*nt+48540*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z14])) (mod_cast (show 0≤ -20418152448-112516*db-67632*dt+596*bk+20*dR+27240*zD+22432*dK+22768*dU-59702*dY+124708*nl-54924*no-71908*nt+71804*jt by linarith only [hk,hc,hl,hx,hi,hs41,lv,z15])) (mod_cast (caps.level128G hh small))
    · refine .c6m1p1 (mod_cast b0) (mod_cast cut) (mod_cast q1) (mod_cast q2) (mod_cast q4) (mod_cast big)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
