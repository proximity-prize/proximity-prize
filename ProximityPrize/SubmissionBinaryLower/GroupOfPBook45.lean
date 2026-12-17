import ProximityPrize.SubmissionBinaryLower.G51Charge
import ProximityPrize.SubmissionBinaryLower.G51LocalP
import ProximityPrize.SubmissionBinaryLower.BlockQ50P128Mid
import ProximityPrize.SubmissionBinaryLower.BlockQ50P256Big
import ProximityPrize.SubmissionBinaryLower.BlockQ50P512Big
import ProximityPrize.SubmissionBinaryLower.PE49P16BigR0
import ProximityPrize.SubmissionBinaryLower.PEEnvelope49
import ProximityPrize.SubmissionBinaryLower.BlockPE50P256FourR0
import ProximityPrize.SubmissionBinaryLower.PE49P32BigR0
import ProximityPrize.SubmissionBinaryLower.PE49P32BigR1
import ProximityPrize.SubmissionBinaryLower.PE48P32BigR2
import ProximityPrize.SubmissionBinaryLower.PE49P32BigR3
import ProximityPrize.SubmissionBinaryLower.PE49P128MidR0
import ProximityPrize.SubmissionBinaryLower.PE49P128BigR0
import ProximityPrize.SubmissionBinaryLower.PE48P128BigR0
import ProximityPrize.SubmissionBinaryLower.PE48P128BigR1
import ProximityPrize.SubmissionBinaryLower.PE49P256OneR0
import ProximityPrize.SubmissionBinaryLower.PE49P256ThreeR0
import ProximityPrize.SubmissionBinaryLower.BlockPE50P512BigR0
import ProximityPrize.SubmissionBinaryLower.PE49P256BigR0
import ProximityPrize.SubmissionBinaryLower.PE49P512OneR0
import ProximityPrize.SubmissionBinaryLower.PE49P1024OneR0
import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogArithmetic6430

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 8000

theorem rowP45_of_scores (t:Window) (d:FifthJet.Branch) (k:FifthJet.Trial)
    (H dR zD dK dU dY nl no nt K c Λ xT V low jt S Sold:ℤ)
    (db dt bk:ℤ) (dbn:0≤ db) (dtn:0≤ dt)
    (hk:2*K=dK)
    (hc:4*c≤4*zD+dY)
    (hl:Λ ≤ -H)
    (hx:4*xT≤8*zD+dY)
    (hv:V≤FifthJet.Price d zD dY)
    (hi:low≤nl)
    (hzz:0≤zD)
    (hs41:4*S≤24*(8*zD+(dY-4*zD))+8*max 0 (8*zD+2*dK-4*dU-4*dR))
    (h:Retained43 t d k→0≤(table t d (selected43 t)).score K dU (524288+zD-dR) (524288+zD) dY c Λ xT V zD
      nt low no jt Sold)
    (skip41:t≠.h16→d≠.z→k=.skip→572*524288-32*zD+300*dY+1164*nt+0*no≤194*dK+600*dU+444*dR+1312*nl+0*256)
    (range:t.bound H) (hrange:t=.h512→H=512∨1024≤ H)
    (minY:4*zD+2*H≤ dY)
    (caps:B6444Jet.Caps46 H zD dY jt)
    (zscore:d=.z→0≤411*K+578*dU-145*(524288+zD-dR)-422*(524288+zD)-299*dY+169*c+60*Λ+21*xT-1184*nt+2591*low-1296*no)
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zD=0)→P.V=0 →
      ValidP50 t' pSpec45 P Q→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B→0≤ P.score (K-2*db-dt) (dU-db-dt) (524288+zD-dR+db) (524288+zD) dY c Λ xT V zD nt low no jt S+Q*bk):
    Prows45 dR zD dK dU dY nl no nt ∨
    PERows49 db dt bk dR zD dK dU dY nl no nt ∧ Charge51 db dt bk dR zD dK dU dY nl no nt:=by
  have hH:16≤ H:=by
    clear * - range
    cases t <;> simp only [Window.bound] at range <;> omega
  have hzeta:4*zD+32≤dY:=by linarith only [hH,minY]
  by_cases hh:H=16
  · have p:=all 16 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE49P16BigR0.fee50 (by decide)
    simp only [Weight.score] at p
    rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
    · rw [max_eq_left cut] at hs41
      have am:30761090304+28112*zD+23028*dY+118064*nt+129428*no≤21206*dK+56520*dU+20752*dR+258984*nl:=by linarith only [hk,hc,hl,hx,hi,p,dbn,dtn,hs41,hh]
      exact .inl (.p16m0 (mod_cast hzeta) (mod_cast cut) (mod_cast am))
    · rw [max_eq_right cut] at hs41
      have am:30761090304+16464*zD+23028*dY+118064*nt+129428*no≤24118*dK+50696*dU+14928*dR+258984*nl:=by linarith only [hk,hc,hl,hx,hi,p,dbn,dtn,hs41,hh]
      exact .inl (.p16m1 (mod_cast hzeta) (mod_cast cut) (mod_cast am))
  have h32:32≤ H:=by
    clear * - range hh
    cases t <;> simp only [Window.bound] at range <;> omega
  have sizes:H=32∨H=64∨H=128∨H=256∨H=512∨1024≤ H:=by
    clear * - range h32 hrange
    cases t <;> simp [Window.bound] at range hrange <;> omega
  have high44:(H=512∨1024≤ H) →
      (H=512∧dY=1024∧zD=0∧jt≤1) ∨
      (H=512∧dY=2048∧zD=0∧jt≤256) ∨
      (H=1024∧dY=2048∧zD=0∧jt≤1)∨3072≤ dY:=by
    clear * - caps minY hzz
    rintro (hh|hh)
    · have:=caps.level512 hh
      omega
    by_cases h:H=1024
    · have:=caps.level1024 h
      omega
    have:=caps.pow (by omega)
    omega
  rcases sizes with hh|hh|hh|hh|hg
  · by_cases dy:dY≤15104
    · have cm:=caps.level32 hh dy
      have p0:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE50P32MidR0.fee50 (by decide)
      have pQ:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validQ50P32Mid (by decide)
      simp only [Weight.score] at p0 pQ
      have b0:4*zD+64≤dY:=by linarith only [minY,hh]
      have b1:dY≤15104:=by exact dy
      have z38:=all 32 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_38 (by decide)
      simp only [Weight.score] at z38
      rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have am0:89169374080+75888*zD+66566*dY+473808*nt+230652*no≤67710*(dK-4*db-2*dt)+161712*(dU-db-dt)+56172*(dR-db)+527784*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:45766824960+28968*zD+57960*dY+0*nt+0*no≤19110*(dK-4*db-2*dt)+111312*(dU-db-dt)+0*(dR-db)+744588*nl+16416*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep0m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        rcases le_total dY 18752 with small|big
        · refine .pep0m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -6798995968-35336*db-21708*dt+112*bk+3920*dR-5408*zD+4854*dK+12000*dU-19078*dY+16988*nl-22836*nt+41740*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z38])) (mod_cast caps.mass_le) (mod_cast (caps.level32G hh small))
        · refine .pep0m0p1 (mod_cast b1) (mod_cast big)
      · rw [max_eq_right cut] at hs41
        have am0:89169374080+37488*zD+66566*dY+473808*nt+230652*no≤77310*(dK-4*db-2*dt)+142512*(dU-db-dt)+36972*(dR-db)+527784*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:45766824960+5736*zD+57960*dY+0*nt+0*no≤24918*(dK-4*db-2*dt)+99696*(dU-db-dt)-11616*(dR-db)+744588*nl+16416*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep0m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        rcases le_total dY 18752 with small|big
        · refine .pep0m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -6798995968-35336*db-21708*dt+112*bk+2480*dR-2528*zD+5574*dK+10560*dU-19078*dY+16988*nl-22836*nt+41740*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z38])) (mod_cast caps.mass_le) (mod_cast (caps.level32G hh small))
        · refine .pep0m0p1 (mod_cast b1) (mod_cast big)
    have dy:15104≤ dY:=le_of_not_ge dy
    have p0:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE49P32BigR0.fee50 (by decide)
    have pQ:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validQ50P32Big (by decide)
    have p1:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE49P32BigR1.fee50 (by decide)
    have p2:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE48P32BigR2.fee50 (by decide)
    have p3:=all 32 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE49P32BigR3.fee50 (by decide)
    simp only [Weight.score] at p0 p1 p2 p3 pQ
    have b0:4*zD+64≤dY:=by linarith only [minY,hh]
    have b1:15104≤dY:=by exact dy
    have z38:=all 32 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_38 (by decide)
    simp only [Weight.score] at z38
    rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
    · rw [max_eq_left cut] at hs41
      have am0:85989725824+45276*zD+266716*dY+356704*nt+284632*no≤63570*(dK-4*db-2*dt)+169504*(dU-db-dt)+54072*(dR-db)+654056*nl:=by
        linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
      have am1:28630391424+15488*zD+89020*dY+118996*nt+25532*no≤21300*(dK-4*db-2*dt)+56332*(dU-db-dt)+17724*(dR-db)+138996*nl:=by
        linarith only [hk,hc,hl,hx,hi,p1,dbn,dtn,hs41,hh]
      have am2:286343831552+161824*zD+891917*dY+1180660*nt+1294060*no≤214404*(dK-4*db-2*dt)+559432*(dU-db-dt)+172484*(dR-db)+2282304*nl:=by
        linarith only [hk,hc,hl,hx,hi,p2,dbn,dtn,hs41,hh]
      have am3:284077003648+215284*zD+906363*dY+1976000*nt+1289512*no≤201734*(dK-4*db-2*dt)+584776*(dU-db-dt)+185248*(dR-db)+2579072*nl:=by
        linarith only [hk,hc,hl,hx,hi,p3,dbn,dtn,hs41,hh]
      have amQ:28796065280+14112*zD+88597*dY+116700*nt+0*no≤20348*(dK-4*db-2*dt)+58164*(dU-db-dt)+16928*(dR-db)+138552*nl+852*bk:=by
        linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
      refine .inr ⟨.pep1m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast am3) (mod_cast amQ),?_⟩
      rcases le_total dY 18752 with small|big
      · refine .pep1m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast am1) (mod_cast am3) (mod_cast (show 0≤ -6798995968-35336*db-21708*dt+112*bk+3920*dR-5408*zD+4854*dK+12000*dU-19078*dY+16988*nl-22836*nt+41740*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z38])) (mod_cast (caps.level32G hh small))
      · refine .pep1m0p1 (mod_cast b0) (mod_cast am0) (mod_cast amQ) (mod_cast big)
    · rw [max_eq_right cut] at hs41
      have am0:85989725824+28*zD+266716*dY+356704*nt+284632*no≤74882*(dK-4*db-2*dt)+146880*(dU-db-dt)+31448*(dR-db)+654056*nl:=by
        linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
      have am1:28630391424+576*zD+89020*dY+118996*nt+25532*no≤25028*(dK-4*db-2*dt)+48876*(dU-db-dt)+10268*(dR-db)+138996*nl:=by
        linarith only [hk,hc,hl,hx,hi,p1,dbn,dtn,hs41,hh]
      have am2:286343831552+15392*zD+891917*dY+1180660*nt+1294060*no≤251012*(dK-4*db-2*dt)+486216*(dU-db-dt)+99268*(dR-db)+2282304*nl:=by
        linarith only [hk,hc,hl,hx,hi,p2,dbn,dtn,hs41,hh]
      have am3:284077003648+90868*zD+906363*dY+1976000*nt+1289512*no≤232838*(dK-4*db-2*dt)+522568*(dU-db-dt)+123040*(dR-db)+2579072*nl:=by
        linarith only [hk,hc,hl,hx,hi,p3,dbn,dtn,hs41,hh]
      have amQ:28796065280-1440*zD+88597*dY+116700*nt+0*no≤24236*(dK-4*db-2*dt)+50388*(dU-db-dt)+9152*(dR-db)+138552*nl+852*bk:=by
        linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
      refine .inr ⟨.pep1m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast am3) (mod_cast amQ),?_⟩
      rcases le_total dY 18752 with small|big
      · refine .pep1m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast am3) (mod_cast (show 0≤ -6798995968-35336*db-21708*dt+112*bk+2480*dR-2528*zD+5574*dK+10560*dU-19078*dY+16988*nl-22836*nt+41740*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z38])) (mod_cast (caps.level32G hh small))
      · refine .pep1m1p1 (mod_cast b0) (mod_cast cut) (mod_cast am0) (mod_cast am3) (mod_cast big)
  · by_cases dy:dY≤8320∧3*jt≤8448+dY
    · obtain ⟨dy,cm⟩:=dy
      have p0:=all 64 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE50P64MidR0.fee50 (by decide)
      have pQ:=all 64 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validQ50P64Mid (by decide)
      simp only [Weight.score] at p0 pQ
      have b0:4*zD+128≤dY:=by linarith only [minY,hh]
      have b1:dY≤8320:=by exact dy
      have z39:=all 64 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_39 (by decide)
      simp only [Weight.score] at z39
      rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have am0:889699572480+502020*zD+685597*dY+4631964*nt+2306556*no≤670914*(dK-4*db-2*dt)+1622568*(dU-db-dt)+545244*(dR-db)+5270952*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:45569996544+22452*zD+45384*dY+0*nt+0*no≤19008*(dK-4*db-2*dt)+111516*(dU-db-dt)+0*(dR-db)+485124*nl+10392*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep2m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        rcases le_total dY 9344 with small|big
        · refine .pep2m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -6209704192-31556*db-20256*dt+316*bk+3044*dR-2772*zD+4128*dK+12000*dU-17984*dY+24872*nl-8952*nt+27944*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z39])) (mod_cast (caps.level64G hh small))
        · refine .pep2m0p1 (mod_cast b1) (mod_cast big)
      · rw [max_eq_right cut] at hs41
        have am0:889699572480+40452*zD+685597*dY+4631964*nt+2306556*no≤786306*(dK-4*db-2*dt)+1391784*(dU-db-dt)+314460*(dR-db)+5270952*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:45569996544-2700*zD+45384*dY+0*nt+0*no≤25296*(dK-4*db-2*dt)+98940*(dU-db-dt)-12576*(dR-db)+485124*nl+10392*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep2m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        rcases le_total dY 9344 with small|big
        · refine .pep2m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -6209704192-31556*db-20256*dt+316*bk+1316*dR+684*zD+4992*dK+10272*dU-17984*dY+24872*nl-8952*nt+27944*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z39])) (mod_cast (caps.level64G hh small))
        · refine .pep2m0p1 (mod_cast b1) (mod_cast big)
    have dy:65536+zD≤8*dY:=(caps.level64_46 hh).resolve_left dy
    have p0:=all 64 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE50P64BigR0.fee50 (by decide)
    have pQ:=all 64 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validQ50P64Big (by decide)
    simp only [Weight.score] at p0 pQ
    have b0:4*zD+128≤dY:=by linarith only [minY,hh]
    have b1:65536+zD≤8*dY:=by exact dy
    have z39:=all 64 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_39 (by decide)
    simp only [Weight.score] at z39
    rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
    · rw [max_eq_left cut] at hs41
      have am0:290778016000+155792*zD+888295*dY+1568252*nt+794820*no≤220920*(dK-4*db-2*dt)+546228*(dU-db-dt)+169812*(dR-db)+1782888*nl:=by
        linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
      have amQ:29486242560+13756*zD+88179*dY+0*nt+0*no≤18276*(dK-4*db-2*dt)+62372*(dU-db-dt)+8144*(dR-db)+174560*nl+3020*bk:=by
        linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
      refine .inr ⟨.pep3m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
      rcases le_total dY 9344 with small|big
      · refine .pep3m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -6209704192-31556*db-20256*dt+316*bk+3044*dR-2772*zD+4128*dK+12000*dU-17984*dY+24872*nl-8952*nt+27944*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z39])) (mod_cast (caps.level64G hh small))
      · refine .pep3m0p1 (mod_cast b0) (mod_cast am0) (mod_cast amQ) (mod_cast big)
    · rw [max_eq_right cut] at hs41
      have am0:290778016000+3856*zD+888295*dY+1568252*nt+794820*no≤258904*(dK-4*db-2*dt)+470260*(dU-db-dt)+93844*(dR-db)+1782888*nl:=by
        linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
      have amQ:29486242560-2436*zD+88179*dY+0*nt+0*no≤22324*(dK-4*db-2*dt)+54276*(dU-db-dt)+48*(dR-db)+174560*nl+3020*bk:=by
        linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
      refine .inr ⟨.pep3m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
      rcases le_total dY 9344 with small|big
      · refine .pep3m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -6209704192-31556*db-20256*dt+316*bk+1316*dR+684*zD+4992*dK+10272*dU-17984*dY+24872*nl-8952*nt+27944*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z39])) (mod_cast (caps.level64G hh small))
      · refine .pep3m1p1 (mod_cast b0) (mod_cast cut) (mod_cast am0) (mod_cast amQ) (mod_cast big)
  · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
    · have p0:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE49P128MidR0.fee50 (by decide)
      have pQ:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validQ50P128Mid (by decide)
      have p1:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE50P128MidR1.fee50 (by decide)
      have p2:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE50P128MidR2.fee50 (by decide)
      simp only [Weight.score] at p0 p1 p2 pQ
      have b0:4*zD+256≤dY:=by linarith only [minY,hh]
      have b1:dY≤4352:=by exact dy
      have z25:=all 128 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_25 (by decide)
      simp only [Weight.score] at z25
      rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have am0:295658092316000+155130400*zD+227725036*dY+1539950000*nt+550841600*no≤227492200*(dK-4*db-2*dt)+533022400*(dU-db-dt)+168382000*(dR-db)+1538848400*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have am1:8852481712800+4614800*zD-644160*dY+59280000*nt+64871600*no≤6834400*(dK-4*db-2*dt)+16011600*(dU-db-dt)+5050800*(dR-db)+109862000*nl:=by
          linarith only [hk,hc,hl,hx,hi,p1,dbn,dtn,hs41,hh,cm]
        have am2:29651387382683200+16412477600*zD+22575032328*dY+118066000000*nt+129427999600*no≤22721849000*(dK-4*db-2*dt)+53356342400*(dU-db-dt)+16950950000*(dR-db)+228228040000*nl:=by
          linarith only [hk,hc,hl,hx,hi,p2,dbn,dtn,hs41,hh,cm]
        have amQ:6031121459200+3093200*zD+5868300*dY+11788800*nt+0*no≤3432600*(dK-4*db-2*dt)+12939200*(dU-db-dt)+1408400*(dR-db)+36026800*nl+645200*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep4m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast amQ),?_⟩
        rcases le_total dY 6400 with small|big
        · refine .pep4m0p0 (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast am2) (mod_cast (show 0≤ -4141958656-12976*db-12968*dt+1424*bk-960*dR+736*zD+484*dK+12000*dU-10820*dY+43912*nl-24752*nt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z25]))
        · refine .c5m0p1 (mod_cast b1) (mod_cast big)
      · rw [max_eq_right cut] at hs41
        have am0:295658092316000-946400*zD+227725036*dY+1539950000*nt+550841600*no≤266511400*(dK-4*db-2*dt)+454984000*(dU-db-dt)+90343600*(dR-db)+1538848400*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have am1:8852481712800-76400*zD-644160*dY+59280000*nt+64871600*no≤8007200*(dK-4*db-2*dt)+13666000*(dU-db-dt)+2705200*(dR-db)+109862000*nl:=by
          linarith only [hk,hc,hl,hx,hi,p1,dbn,dtn,hs41,hh,cm]
        have am2:29651387382683200+1085098400*zD+22575032328*dY+118066000000*nt+129427999600*no≤26553693800*(dK-4*db-2*dt)+45692652800*(dU-db-dt)+9287260400*(dR-db)+228228040000*nl:=by
          linarith only [hk,hc,hl,hx,hi,p2,dbn,dtn,hs41,hh,cm]
        have amQ:6031121459200-113200*zD+5868300*dY+11788800*nt+0*no≤4234200*(dK-4*db-2*dt)+11336000*(dU-db-dt)-194800*(dR-db)+36026800*nl+645200*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep4m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast amQ),?_⟩
        rcases le_total dY 6400 with small|big
        · refine .pep4m1p0 (mod_cast b0) (mod_cast cut) (mod_cast am0) (mod_cast am2) (mod_cast (show 0≤ -4141958656-12976*db-12968*dt+1424*bk-2592*dR+4000*zD+1300*dK+10368*dU-10820*dY+43912*nl-24752*nt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z25]))
        · refine .c5m0p1 (mod_cast b1) (mod_cast big)
    · have p0:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE49P128BigR0.fee50 (by decide)
      have pQ:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validQ50P128Big (by decide)
      have p1:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE48P128BigR0.fee50 (by decide)
      have p2:=all 128 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE48P128BigR1.fee50 (by decide)
      simp only [Weight.score] at p0 p1 p2 pQ
      have b0:4*zD+256≤dY:=by linarith only [minY,hh]
      have b1:4608≤dY:=by exact dy
      have z25:=all 128 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_25 (by decide)
      simp only [Weight.score] at z25
      rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have am0:87966045696+47028*zD+266212*dY+355916*nt+83132*no≤67486*(dK-4*db-2*dt)+161672*(dU-db-dt)+50292*(dR-db)+422272*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
        have am1:290779615744+155792*zD+888295*dY+1976000*nt+1291260*no≤220920*(dK-4*db-2*dt)+546228*(dU-db-dt)+169812*(dR-db)+2582464*nl:=by
          linarith only [hk,hc,hl,hx,hi,p1,dbn,dtn,hs41,hh]
        have am2:293346752000+158856*zD+887837*dY+1180660*nt+1257956*no≤225188*(dK-4*db-2*dt)+537756*(dU-db-dt)+166496*(dR-db)+2246088*nl:=by
          linarith only [hk,hc,hl,hx,hi,p2,dbn,dtn,hs41,hh]
        have amQ:15051682304+6876*zD+43942*dY+61980*nt+0*no≤6710*(dK-4*db-2*dt)+36104*(dU-db-dt)+0*(dR-db)+128316*nl+2672*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
        refine .inr ⟨.pep5m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast amQ),?_⟩
        rcases le_total dY 6400 with small|big
        · refine .pep5m0p0 (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast (show 0≤ -4141958656-12976*db-12968*dt+1424*bk-960*dR+736*zD+484*dK+12000*dU-10820*dY+43912*nl-24752*nt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z25]))
        · refine .pep5m0p1 (mod_cast b0) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast (show 0≤ -4141958656-12976*db-12968*dt+1424*bk-960*dR+736*zD+484*dK+12000*dU-10820*dY+43912*nl-24752*nt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z25])) (mod_cast big)
      · rw [max_eq_right cut] at hs41
        have am0:87966045696+1012*zD+266212*dY+355916*nt+83132*no≤78990*(dK-4*db-2*dt)+138664*(dU-db-dt)+27284*(dR-db)+422272*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
        have am1:290779615744+3856*zD+888295*dY+1976000*nt+1291260*no≤258904*(dK-4*db-2*dt)+470260*(dU-db-dt)+93844*(dR-db)+2582464*nl:=by
          linarith only [hk,hc,hl,hx,hi,p1,dbn,dtn,hs41,hh]
        have am2:293346752000+6216*zD+887837*dY+1180660*nt+1257956*no≤263348*(dK-4*db-2*dt)+461436*(dU-db-dt)+90176*(dR-db)+2246088*nl:=by
          linarith only [hk,hc,hl,hx,hi,p2,dbn,dtn,hs41,hh]
        have amQ:15051682304-1444*zD+43942*dY+61980*nt+0*no≤8790*(dK-4*db-2*dt)+31944*(dU-db-dt)-4160*(dR-db)+128316*nl+2672*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
        refine .inr ⟨.pep5m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast amQ),?_⟩
        rcases le_total dY 6400 with small|big
        · refine .pep5m1p0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast (show 0≤ -4141958656-12976*db-12968*dt+1424*bk-2592*dR+4000*zD+1300*dK+10368*dU-10820*dY+43912*nl-24752*nt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z25]))
        · refine .pep5m1p1 (mod_cast b0) (mod_cast cut) (mod_cast am0) (mod_cast am1) (mod_cast am2) (mod_cast (show 0≤ -4141958656-12976*db-12968*dt+1424*bk-2592*dR+4000*zD+1300*dK+10368*dU-10820*dY+43912*nl-24752*nt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z25])) (mod_cast big)
  · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
    · have p0:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE49P256OneR0.fee50 (by decide)
      simp only [Weight.score] at p0
      have b0:4*zD+512≤dY:=by linarith only [minY,hh]
      have b1:dY=512:=by exact dy
      have b2:zD=0:=by exact zz
      have z26:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_26 (by decide)
      simp only [Weight.score] at z26
      rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have am0:296355491732+157372*zD+886032*dY+1511940*nt+697064*no≤227640*(dK-4*db-2*dt)+532964*(dU-db-dt)+168468*(dR-db)+1730832*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep6m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0),?_⟩
        refine .pep6m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -4192375808-12892*db-12888*dt+1284*bk-884*dR+740*zD+444*dK+12000*dU-10704*dY+32824*nl+19864*nt+884*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z26])) (mod_cast cm)
      · rw [max_eq_right cut] at hs41
        have am0:296355491732+1980*zD+886032*dY+1511940*nt+697064*no≤266488*(dK-4*db-2*dt)+455268*(dU-db-dt)+90772*(dR-db)+1730832*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep6m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0),?_⟩
        refine .pep6m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -4192375808-12892*db-12888*dt+1284*bk-2548*dR+4068*zD+1276*dK+10336*dU-10704*dY+32824*nl+19864*nt+884*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z26])) (mod_cast cm)
    · have p0:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE50P256TwoR0.fee50 (by decide)
      have pQ:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validQ50P256Two (by decide)
      simp only [Weight.score] at p0 pQ
      have b0:4*zD+512≤dY:=by linarith only [minY,hh]
      have b1:dY=1024:=by exact dy
      have b2:zD=0:=by exact zz
      have z26:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_26 (by decide)
      simp only [Weight.score] at z26
      rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have am0:29581684736+15660*zD+88598*dY+157936*nt+78400*no≤22790*(dK-4*db-2*dt)+53352*(dU-db-dt)+16844*(dR-db)+177332*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:15190049792+7196*zD+43951*dY+0*nt+0*no≤6582*(dK-4*db-2*dt)+36496*(dU-db-dt)+0*(dR-db)+123772*nl+2572*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep7m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pep7m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -4192375808-12892*db-12888*dt+1284*bk-884*dR+740*zD+444*dK+12000*dU-10704*dY+32824*nl+19864*nt+884*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z26])) (mod_cast cm)
      · rw [max_eq_right cut] at hs41
        have am0:29581684736+108*zD+88598*dY+157936*nt+78400*no≤26678*(dK-4*db-2*dt)+45576*(dU-db-dt)+9068*(dR-db)+177332*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:15190049792-1124*zD+43951*dY+0*nt+0*no≤8662*(dK-4*db-2*dt)+32336*(dU-db-dt)-4160*(dR-db)+123772*nl+2572*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep7m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pep7m1p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -4192375808-12892*db-12888*dt+1284*bk-2548*dR+4068*zD+1276*dK+10336*dU-10704*dY+32824*nl+19864*nt+884*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z26])) (mod_cast cm)
    · have p0:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE49P256ThreeR0.fee50 (by decide)
      simp only [Weight.score] at p0
      have b0:4*zD+512≤dY:=by linarith only [minY,hh]
      have b1:dY=1536:=by exact dy
      have b2:zD=256:=by exact zz
      have z26:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_26 (by decide)
      simp only [Weight.score] at z26
      rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have am0:295615623552+160700*zD+886908*dY+1485268*nt+710080*no≤226084*(dK-4*db-2*dt)+535900*(dU-db-dt)+170732*(dR-db)+1744156*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep8m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0),?_⟩
        refine .pep8m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast am0) (mod_cast (show 0≤ -4192375808-12892*db-12888*dt+1284*bk-884*dR+740*zD+444*dK+12000*dU-10704*dY+32824*nl+19864*nt+884*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z26])) (mod_cast cm)
      · rw [max_eq_right cut] at hs41
        have am0:295615623552+6652*zD+886908*dY+1485268*nt+710080*no≤264596*(dK-4*db-2*dt)+458876*(dU-db-dt)+93708*(dR-db)+1744156*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep8m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0),?_⟩
        refine .pep8m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -4192375808-12892*db-12888*dt+1284*bk-2548*dR+4068*zD+1276*dK+10336*dU-10704*dY+32824*nl+19864*nt+884*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z26])) (mod_cast cm)
    · have p0:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE50P256FourR0.fee50 (by decide)
      have pQ:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validQ50P256Four (by decide)
      simp only [Weight.score] at p0 pQ
      have b0:4*zD+512≤dY:=by linarith only [minY,hh]
      have b1:dY=2048:=by exact dy
      have z26:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_26 (by decide)
      simp only [Weight.score] at z26
      rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have am0:29512953600+16472*zD+88804*dY+157772*nt+76884*no≤22562*(dK-4*db-2*dt)+53712*(dU-db-dt)+17080*(dR-db)+175720*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:15155790720+7780*zD+44113*dY+0*nt+0*no≤6716*(dK-4*db-2*dt)+36228*(dU-db-dt)+0*(dR-db)+121632*nl+2516*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep9m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pep9m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -4192375808-12892*db-12888*dt+1284*bk-884*dR+740*zD+444*dK+12000*dU-10704*dY+32824*nl+19864*nt+884*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z26])) (mod_cast (caps.level256G4 hh b1))
      · rw [max_eq_right cut] at hs41
        have am0:29512953600+1240*zD+88804*dY+157772*nt+76884*no≤26370*(dK-4*db-2*dt)+46096*(dU-db-dt)+9464*(dR-db)+175720*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:15155790720-284*zD+44113*dY+0*nt+0*no≤8732*(dK-4*db-2*dt)+32196*(dU-db-dt)-4032*(dR-db)+121632*nl+2516*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep9m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pep9m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -4192375808-12892*db-12888*dt+1284*bk-2548*dR+4068*zD+1276*dK+10336*dU-10704*dY+32824*nl+19864*nt+884*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z26])) (mod_cast (caps.level256G4 hh b1))
    · have p0:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE50P256FiveR0.fee50 (by decide)
      have pQ:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validQ50P256Five (by decide)
      simp only [Weight.score] at p0 pQ
      have b0:4*zD+512≤dY:=by linarith only [minY,hh]
      have b1:dY=2560:=by exact dy
      have b2:zD=512:=by exact zz
      have z26:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_26 (by decide)
      simp only [Weight.score] at z26
      rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have am0:29441817600+16472*zD+88804*dY+157936*nt+77228*no≤22562*(dK-4*db-2*dt)+53712*(dU-db-dt)+17080*(dR-db)+176064*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:15144426496+7736*zD+44113*dY+0*nt+0*no≤6738*(dK-4*db-2*dt)+36184*(dU-db-dt)+0*(dR-db)+121164*nl+2504*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep10m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pep10m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast am0) (mod_cast (show 0≤ -4192375808-12892*db-12888*dt+1284*bk-884*dR+740*zD+444*dK+12000*dU-10704*dY+32824*nl+19864*nt+884*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z26])) (mod_cast (caps.level256G5 hh b1))
      · rw [max_eq_right cut] at hs41
        have am0:29441817600+1240*zD+88804*dY+157936*nt+77228*no≤26370*(dK-4*db-2*dt)+46096*(dU-db-dt)+9464*(dR-db)+176064*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:15144426496-328*zD+44113*dY+0*nt+0*no≤8754*(dK-4*db-2*dt)+32152*(dU-db-dt)-4032*(dR-db)+121164*nl+2504*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep10m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pep10m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -4192375808-12892*db-12888*dt+1284*bk-2548*dR+4068*zD+1276*dK+10336*dU-10704*dY+32824*nl+19864*nt+884*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z26])) (mod_cast (caps.level256G5 hh b1))
    · have p0:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE49P256BigR0.fee50 (by decide)
      have pQ:=all 256 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validQ50P256Big (by decide)
      simp only [Weight.score] at p0 pQ
      have b0:4*zD+512≤dY:=by linarith only [minY,hh]
      have b1:3072≤dY:=by exact dy
      have z26:=all 256 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_26 (by decide)
      simp only [Weight.score] at z26
      rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have am0:294526789632+163468*zD+888429*dY+1536412*nt+699304*no≤225070*(dK-4*db-2*dt)+538104*(dU-db-dt)+168744*(dR-db)+1757900*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
        have amQ:15144426496+7736*zD+44113*dY+0*nt+0*no≤6738*(dK-4*db-2*dt)+36184*(dU-db-dt)+0*(dR-db)+121164*nl+2504*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
        refine .inr ⟨.pep11m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pep11m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -4192375808-12892*db-12888*dt+1284*bk-884*dR+740*zD+444*dK+12000*dU-10704*dY+32824*nl+19864*nt+884*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z26])) (mod_cast caps.mass_le)
      · rw [max_eq_right cut] at hs41
        have am0:294526789632+11724*zD+888429*dY+1536412*nt+699304*no≤263006*(dK-4*db-2*dt)+462232*(dU-db-dt)+92872*(dR-db)+1757900*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
        have amQ:15144426496-328*zD+44113*dY+0*nt+0*no≤8754*(dK-4*db-2*dt)+32152*(dU-db-dt)-4032*(dR-db)+121164*nl+2504*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
        refine .inr ⟨.pep11m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pep11m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -4192375808-12892*db-12888*dt+1284*bk-2548*dR+4068*zD+1276*dK+10336*dU-10704*dY+32824*nl+19864*nt+884*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z26])) (mod_cast caps.mass_le)
  · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
    · have p0:=all (-512) _ _ (by decide) (by simpa [Range43] using hh) (fun _=> zz) rfl validPE49P512OneR0.fee50 (by decide)
      have pQ:=all (-512) _ _ (by decide) (by simpa [Range43] using hh) (fun _=> zz) rfl validQ50P512One (by decide)
      simp only [Weight.score] at p0 pQ
      have b0:4*zD+1024≤dY:=by linarith only [minY,hh]
      have b1:dY=1024:=by exact dy
      have b2:zD=0:=by exact zz
      have z24:=all 0 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_24 (by decide)
      simp only [Weight.score] at z24
      rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have am0:88744647776+49844*zD+266546*dY+462904*nt+237092*no≤67830*(dK-4*db-2*dt)+160984*(dU-db-dt)+50896*(dR-db)+534148*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:15132622352+7412*zD+44038*dY+0*nt+0*no≤6708*(dK-4*db-2*dt)+36428*(dU-db-dt)+0*(dR-db)+118940*nl+2452*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep12m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pep12m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -4186238976-12956*db-12936*dt+1252*bk-904*dR+928*zD+462*dK+12012*dU-10661*dY+120024*nl-117796*no+53568*nt+13292*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z24])) (mod_cast cm)
      · rw [max_eq_right cut] at hs41
        have am0:88744647776+4340*zD+266546*dY+462904*nt+237092*no≤79206*(dK-4*db-2*dt)+138232*(dU-db-dt)+28144*(dR-db)+534148*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:15132622352-780*zD+44038*dY+0*nt+0*no≤8756*(dK-4*db-2*dt)+32332*(dU-db-dt)-4096*(dR-db)+118940*nl+2452*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep12m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pep12m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -4186238976-12956*db-12936*dt+1252*bk-2600*dR+4320*zD+1310*dK+10316*dU-10661*dY+120024*nl-117796*no+53568*nt+13292*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z24])) (mod_cast cm)
    · have p0:=all (-512) _ _ (by decide) (by simpa [Range43] using hh) (fun _=> zz) rfl validPE50P512TwoR0.fee50 (by decide)
      have pQ:=all (-512) _ _ (by decide) (by simpa [Range43] using hh) (fun _=> zz) rfl validQ50P512Two (by decide)
      simp only [Weight.score] at p0 pQ
      have b0:4*zD+1024≤dY:=by linarith only [minY,hh]
      have b1:dY=2048:=by exact dy
      have b2:zD=0:=by exact zz
      have z24:=all 0 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_24 (by decide)
      simp only [Weight.score] at z24
      rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have am0:29516482560+16584*zD+88848*dY+165628*nt+76884*no≤22622*(dK-4*db-2*dt)+53688*(dU-db-dt)+16964*(dR-db)+175816*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:30380531712+15240*zD+88101*dY+0*nt+0*no≤13260*(dK-4*db-2*dt)+72540*(dU-db-dt)+0*(dR-db)+237256*nl+4900*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep13m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pep13m0p0 (m:=(jt:ℚ)) (mod_cast b1) (mod_cast b2) (mod_cast am0) (mod_cast (show 0≤ -4186238976-12956*db-12936*dt+1252*bk-904*dR+928*zD+462*dK+12012*dU-10661*dY+120024*nl-117796*no+53568*nt+13292*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z24])) (mod_cast cm)
      · rw [max_eq_right cut] at hs41
        have am0:29516482560+1416*zD+88848*dY+165628*nt+76884*no≤26414*(dK-4*db-2*dt)+46104*(dU-db-dt)+9380*(dR-db)+175816*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:30380531712-1080*zD+88101*dY+0*nt+0*no≤17340*(dK-4*db-2*dt)+64380*(dU-db-dt)-8160*(dR-db)+237256*nl+4900*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep13m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pep13m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ) (mod_cast (show 0≤ -4186238976-12956*db-12936*dt+1252*bk-2600*dR+4320*zD+1310*dK+10316*dU-10661*dY+120024*nl-117796*no+53568*nt+13292*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z24])) (mod_cast cm)
    · have p0:=all 1024 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validPE49P1024OneR0.fee50 (by decide)
      have pQ:=all 1024 _ _ (by decide) (by simpa [Range43] using hh) (fun h=> by omega) (by rfl) validQ50P1024One (by decide)
      simp only [Weight.score] at p0 pQ
      have b0:4*zD+2048≤dY:=by linarith only [minY,hh]
      have b1:dY=2048:=by exact dy
      have b2:zD=0:=by exact zz
      have z24:=all 0 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_24 (by decide)
      simp only [Weight.score] at z24
      rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have am0:88599860196+48200*zD+266206*dY+437272*nt+209372*no≤67808*(dK-4*db-2*dt)+160916*(dU-db-dt)+50740*(dR-db)+519668*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:15102894480+7168*zD+43992*dY+0*nt+0*no≤6704*(dK-4*db-2*dt)+36436*(dU-db-dt)+0*(dR-db)+117036*nl+2408*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep14m0 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pep14m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast am0) (mod_cast (show 0≤ -4186562560-12956*db-12936*dt+1252*bk-904*dR+928*zD+462*dK+12012*dU-10661*dY+120024*nl-117796*no+53568*nt+13292*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z24])) (mod_cast cm)
      · rw [max_eq_right cut] at hs41
        have am0:88599860196+2184*zD+266206*dY+437272*nt+209372*no≤79312*(dK-4*db-2*dt)+137908*(dU-db-dt)+27732*(dR-db)+519668*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh,cm]
        have amQ:15102894480-1088*zD+43992*dY+0*nt+0*no≤8768*(dK-4*db-2*dt)+32308*(dU-db-dt)-4128*(dR-db)+117036*nl+2408*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh,cm]
        refine .inr ⟨.pep14m1 (mod_cast b0) (mod_cast b1) (mod_cast b2) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pep14m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -4186562560-12956*db-12936*dt+1252*bk-2600*dR+4320*zD+1310*dK+10316*dU-10661*dY+120024*nl-117796*no+53568*nt+13292*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z24])) (mod_cast cm)
    · have hh:512≤ H:=by clear * - hg;omega
      have p0:=all 0 _ _ (by decide) (by simpa [Range43] using hg) (fun h=> by omega) (by rfl) validPE50P512BigR0.fee50 (by decide)
      have pQ:=all 0 _ _ (by decide) (by simpa [Range43] using hg) (fun h=> by omega) (by rfl) validQ50P512Big (by decide)
      simp only [Weight.score] at p0 pQ
      have b0:4*zD+1024≤dY:=by linarith only [minY,hh]
      have b1:3072≤dY:=by exact dy
      have z24:=all 0 _ _ (by decide) (by norm_num [Range43];omega) (fun h=>by omega) (by rfl) validRate51_24 (by decide)
      simp only [Weight.score] at z24
      rcases le_total (8*zD+2*dK-4*dU-4*dR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have am0:29428590592+15820*zD+88723*dY+154396*nt+76884*no≤22568*(dK-4*db-2*dt)+53732*(dU-db-dt)+16812*(dR-db)+175752*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
        have amQ:15099127808+7160*zD+43991*dY+0*nt+0*no≤6706*(dK-4*db-2*dt)+36248*(dU-db-dt)+0*(dR-db)+117652*nl+2424*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
        refine .inr ⟨.pep15m0 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pep15m0p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -4186238976-12956*db-12936*dt+1252*bk-904*dR+928*zD+462*dK+12012*dU-10661*dY+120024*nl-117796*no+53568*nt+13292*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z24])) (mod_cast caps.mass_le)
      · rw [max_eq_right cut] at hs41
        have am0:29428590592+460*zD+88723*dY+154396*nt+76884*no≤26408*(dK-4*db-2*dt)+46052*(dU-db-dt)+9132*(dR-db)+175752*nl:=by
          linarith only [hk,hc,hl,hx,hi,p0,dbn,dtn,hs41,hh]
        have amQ:15099127808-1096*zD+43991*dY+0*nt+0*no≤8770*(dK-4*db-2*dt)+32120*(dU-db-dt)-4128*(dR-db)+117652*nl+2424*bk:=by
          linarith only [hk,hc,hl,hx,hi,pQ,dbn,dtn,hs41,hh]
        refine .inr ⟨.pep15m1 (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast amQ),?_⟩
        refine .pep15m1p0 (m:=(jt:ℚ)) (mod_cast b0) (mod_cast b1) (mod_cast cut) (mod_cast am0) (mod_cast (show 0≤ -4186238976-12956*db-12936*dt+1252*bk-2600*dR+4320*zD+1310*dK+10316*dU-10661*dY+120024*nl-117796*no+53568*nt+13292*jt by linarith only [hk,hc,hl,hx,hi,hs41,hh,z24])) (mod_cast caps.mass_le)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
