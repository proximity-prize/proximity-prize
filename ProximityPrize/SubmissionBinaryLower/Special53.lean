import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.G49Book
import ProximityPrize.SubmissionBinaryLower.GroupOfPBook45
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 3600000
set_option maxRecDepth 5400
theorem beginG53 (t:Window) (d:FifthJet.Branch) (k:FifthJet.Trial)
  (db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold:ℤ)
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hx:4*xT≤8*zDen+degY)
  (hv:V≤FifthJet.Price d zDen degY)
  (hi:low≤nLow)
  (hzz:0≤zDen)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (h:Retained43 t d k→0≤(table t d (selected43 t)).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen
   nThree low nOne joint Sold)
  (skip41:t≠.h16→d≠.z→k=.skip→572*524288-32*zDen+300*degY+1164*nThree+0*nOne≤194*degK+600*degU+444*degR+1312*nLow+0*256)
  (range:t.bound H) (hrange:t=.h512→H=512∨1024≤ H)
  (minY:4*zDen+2*H≤ degY)
  (caps:B6444Jet.Caps52 H zDen degY joint)
  (zscore:d=.z→0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1171*nThree+2597*low-1298*nOne)
  (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
   Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back)
  (guard: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
   Valid51 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt-δ) (524288+zDen-degR+db-δ) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*(back+4*δ+8*dt)):
  GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree ∧
  (Early53 db dt back δ degR zDen degK degU degY nLow nOne nThree ∨
   (32≤H ∧ Guard53 (min H 2048) db dt back δ degR zDen degK degU degY nLow nOne nThree)):=by
 refine ⟨rowMove49_of_scores t d k db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold
  hk hc hl hx hv hi hzz hs41 h skip41 range hrange minY caps zscore all guard,?_⟩
 by_cases hh:H=16
 ·left
  have paid0:=all 16 ⟨10208,14523,7114,7473,8330,1342,1003,0,0,0,29516,64480,32357,0,387⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4816BigK0.fee49
  simp only [Weight.score] at paid0
  have level:16≤ H:=by clear * - hh;omega
  have b0:4*zDen+32≤ degY:=by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  ·rw [max_eq_left cut] at hs41
   have q0:30591220416+20472*zDen+23851*degY+118064*nThree+129428*nOne≤20416*(degK-4*db-2*dt)+58092*(degU-db-dt)+28456*(degR-db)+257920*nLow:=by
    linarith only [hk,hc,hl,hi,paid0,hs41,level]
   exact ⟨by exact_mod_cast b0,.inl ⟨by exact_mod_cast cut,by exact_mod_cast q0⟩⟩
  ·rw [max_eq_right cut] at hs41
   have q0:30591220416-16680*zDen+23851*degY+118064*nThree+129428*nOne≤29704*(degK-4*db-2*dt)+39516*(degU-db-dt)+9880*(degR-db)+257920*nLow:=by
    linarith only [hk,hc,hl,hi,paid0,hs41,level]
   exact ⟨by exact_mod_cast b0,.inr ⟨by exact_mod_cast cut,by exact_mod_cast q0⟩⟩
 have h32:32≤ H:=by
  clear * - range hh
  cases t <;> simp only [Window.bound] at range <;> omega
 right
 refine ⟨h32,?_,?_,?_⟩
 ·intro hp
  have hh:H=32:=by clear * - hp;omega
  have paidS:=guard 32 ⟨342977477,488534454,202262233,258914472,831511727,5259253,25844542,1253704,0,0,999999998,1000000512,38514443,0,16863924⟩ 4472571 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row2
  simp only [Weight.score] at paidS
  have level:32≤ H:=by clear * - hh;omega
  constructor
  ·intro cutQ
   have cut:8*zDen+2*degK-4*degU-4*degR≤0:=by exact_mod_cast cutQ
   rw [max_eq_left cut] at hs41
   have fee:967160957345536+397070560*zDen+2965391547*degY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne≤685954954*degK+1954137816*degU+809048932*degR+4000002048*nLow+17890284*back:=by
    linarith only [hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
  ·intro cutQ
   have cut:0≤8*zDen+2*degK-4*degU-4*degR:=by exact_mod_cast cutQ
   rw [max_eq_right cut] at hs41
   have fee:967160957345536-1221866144*zDen+2965391547*degY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne≤1090689130*degK+1144669464*degU-419420*degR+4000002048*nLow+17890284*back:=by
    linarith only [hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
 ·intro hp
  have hh:H=64:=by clear * - hp;omega
  have paidS:=guard 64 ⟨282280080,404855930,169839572,217559213,687135806,10298078,21354053,1497627,0,0,826391150,1000000512,277251146,0,14183361⟩ 3758745 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row4
  simp only [Weight.score] at paidS
  have level:64≤ H:=by clear * - hh;omega
  constructor
  ·intro cutQ
   have cut:8*zDen+2*degK-4*degU-4*degR≤0:=by exact_mod_cast cutQ
   rw [max_eq_left cut] at hs41
   have fee:406219801698944+152509744*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne≤282280080*degK+809711860*degU+339679144*degR+2000001024*nLow+7517490*back:=by
    linarith only [hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
  ·intro cutQ
   have cut:0≤8*zDen+2*degK-4*degU-4*degR:=by exact_mod_cast cutQ
   rw [max_eq_right cut] at hs41
   have fee:406219801698944-528291584*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne≤452480412*degK+469311196*degU-721520*degR+2000001024*nLow+7517490*back:=by
    linarith only [hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
 ·intro hp
  have hh:H=128:=by clear * - hp;omega
  have paidS:=guard 128 ⟨284149130,403619219,167467967,223408676,687768145,11064048,23211629,2001171,0,0,827153274,1000000512,280932892,0,13839864⟩ 3766907 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row6
  simp only [Weight.score] at paidS
  have level:128≤ H:=by clear * - hh;omega
  constructor
  ·intro cutQ
   have cut:8*zDen+2*degK-4*degU-4*degR≤0:=by exact_mod_cast cutQ
   rw [max_eq_left cut] at hs41
   have fee:819739617974784+340692436*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne≤568298260*degK+1614476876*degU+669871868*degR+4000002048*nLow+15067628*back:=by
    linarith only [hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
  ·intro cutQ
   have cut:0≤8*zDen+2*degK-4*degU-4*degR:=by exact_mod_cast cutQ
   rw [max_eq_right cut] at hs41
   have fee:819739617974784-987934508*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne≤900454996*degK+950163404*degU+5558396*degR+4000002048*nLow+15067628*back:=by
    linarith only [hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
theorem beginP53 (t:Window) (d:FifthJet.Branch) (k:FifthJet.Trial)
  (H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold:ℤ)
  (db dt back:ℤ) (dbn:0≤ db) (dtn:0≤ dt)
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hx:4*xT≤8*zDen+degY)
  (hv:V≤FifthJet.Price d zDen degY)
  (hi:low≤nLow)
  (hzz:0≤zDen)
  (hs41:4*S≤24*(8*zDen+(degY-4*zDen))+8*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (h:Retained43 t d k→0≤(table t d (selected43 t)).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen
   nThree low nOne joint Sold)
  (skip41:t≠.h16→d≠.z→k=.skip→572*524288-32*zDen+300*degY+1164*nThree+0*nOne≤194*degK+600*degU+444*degR+1312*nLow+0*256)
  (range:t.bound H) (hrange:t=.h512→H=512∨1024≤ H)
  (minY:4*zDen+2*H≤ degY)
  (caps:B6444Jet.Caps46 H zDen degY joint)
  (zscore:d=.z→0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1184*nThree+2591*low-1296*nOne)
  (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0 →
   ValidP50 t' pSpec45 P Q→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back):
  Prows45 degR zDen degK degU degY nLow nOne nThree ∨
  (PERows49 db dt back degR zDen degK degU degY nLow nOne nThree ∧ 32≤H):=by
 have hH:16≤ H:=by
  clear * - range
  cases t <;> simp only [Window.bound] at range <;> omega
 have hzeta:4*zDen+32≤degY:=by linarith only [hH,minY]
 by_cases hh:H=16
 ·have paid:=all 16 ⟨10603,14130,5188,9480,7667,3272,1012,0,0,0,29516,64746,32357,0,182⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49P16BigR0.fee50 (by decide)
  simp only [Weight.score] at paid
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  ·rw [max_eq_left cut] at hs41
   have am:30761090304+28112*zDen+23028*degY+118064*nThree+129428*nOne≤21206*degK+56520*degU+20752*degR+258984*nLow:=by linarith only [hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
   exact .inl (.p16m0 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am))
  ·rw [max_eq_right cut] at hs41
   have am:30761090304+16464*zDen+23028*degY+118064*nThree+129428*nOne≤24118*degK+50696*degU+14928*degR+258984*nLow:=by linarith only [hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
   exact .inl (.p16m1 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am))
 have h32:32≤ H:=by
  clear * - range hh
  cases t <;> simp only [Window.bound] at range <;> omega
 exact (rowP45_of_scores t d k H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold db dt back dbn dtn hk hc hl hx hv hi hzz hs41 h skip41 range hrange minY caps zscore all).imp_right (fun r=>⟨r,h32⟩)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
