import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.Sphere51Row16
import ProximityPrize.SubmissionBinaryLower.Sphere51Row13
import ProximityPrize.SubmissionBinaryLower.G45512Big
import ProximityPrize.SubmissionBinaryLower.G48512BigK4
import ProximityPrize.SubmissionBinaryLower.G48512BigK5
import ProximityPrize.SubmissionBinaryLower.Net49512BigK0
import ProximityPrize.SubmissionBinaryLower.BlockG50512BigU0

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

theorem branchNet49512Big {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
    (hk:2*K=degK)
    (hc:4*c≤4*zDen+degY)
    (hl:Λ ≤ -H)
    (hi:low≤nLow)
    (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back)
    (hx:4*xT≤8*zDen+degY)
    (guard: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
      Valid51 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt-δ) (524288+zDen-degR+db-δ) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*(back+4*δ+8*dt))
    (minY:4*zDen+2*H≤ degY)
    (hh:H=512∨1024≤ H) (b1:3072≤ degY) (cm:4096≤degY∨H=512∧joint≤635):
    GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
  have paid0:=all 0 ⟨10857,13874,6677,7296,24700,420,694,0,0,0,49400,50428,32357,0,505⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG45512Big.fee49
  simp only [Weight.score] at paid0
  have paid1:=all 0 ⟨32561,41556,20061,21963,74100,1309,2092,0,0,0,89152,165634,75852,0,1512⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48512BigK4.fee49
  simp only [Weight.score] at paid1
  have paid2:=all 0 ⟨10857,13874,6677,7296,24700,420,694,0,0,0,29744,17549,-9834,0,505⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48512BigK5.fee49
  simp only [Weight.score] at paid2
  have paid3:=all 0 ⟨10359,14358,6471,7592,24700,453,727,0,0,0,29724,54276,23447,0,522⟩ 117 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet49512BigK0
  simp only [Weight.score] at paid3
  have paid4:=all 0 ⟨10325,14380,6458,7614,24700,454,729,0,0,0,29723,44855,14114,0,523⟩ 124 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG50512BigU0
  simp only [Weight.score] at paid4
  have paidS:=guard 0 ⟨292821341,707180859,165428815,417859371,999999996,22616943,50503191,14839965,0,0,999999998,1000005512,541751164,0,19219251⟩ 27087602 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row16
  simp only [Weight.score] at paidS
  have level:512≤ H:=by clear * - hh;omega
  have b0:4*zDen+1024≤ degY:=by linarith only [minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  · rw [max_eq_left cut] at hs41
    have q0:29304926208+11792*zDen+87775*degY+197600*nThree+129428*nOne≤21714*(degK-4*db-2*dt)+55496*(degU-db-dt)+26708*(degR-db)+201712*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1:88135000064+35852*zDen+263339*degY+356608*nThree+303408*nOne≤65122*(degK-4*db-2*dt)+166224*(degU-db-dt)+80244*(degR-db)+662536*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2:29304926208+11792*zDen+87775*degY+118976*nThree-39336*nOne≤21714*(degK-4*db-2*dt)+55496*(degU-db-dt)+26708*(degR-db)+70196*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3:29493737472+10592*zDen+87385*degY+118896*nThree+93788*nOne≤20718*(degK-4*db-2*dt)+57432*(degU-db-dt)+25884*(degR-db)+217104*nLow+468*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    have q4:29512615936+10540*zDen+87363*degY+118892*nThree+56456*nOne≤20650*(degK-4*db-2*dt)+57520*(degU-db-dt)+25832*(degR-db)+179420*nLow+496*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level]
    have qs:1223347416381440+509548168*zDen+3558938805*degY+5833009424*db+3133205536*dt+1733606544*δ+3999999992*nThree+2167004656*nOne≤585642682*degK+2828723436*degU+661715260*degR+4000022048*nLow+108350408*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level]
    have sharp:4096≤degY ∨ 995984372449148+431148424*zDen+2959557583*degY+5511207332*db+3176143908*dt+1065581140*δ+3999999992*nThree+303719136*nOne≤679106168*degK+1967598676*degU+827183984*degR+3446159860*nLow+18708388*back:=by
      rcases cm with far|⟨eq,cm⟩
      · exact .inl far
      right
      have paid2S:=guard 512 ⟨339553084,491899669,206795996,270112816,831452550,16991132,28262948,2869089,0,0,999999998,861539965,75929784,1662905107,16494876⟩ 4677097 (by decide) (by simpa [Range43] using eq) (fun h=> by omega) rfl (by decide) validSphere51row13
      simp only [Weight.score] at paid2S
      linarith only [hk,hc,hl,hi,hx,paid2S,hs41,level,cm]
    exact .c16m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs) (by exact_mod_cast sharp)
  · rw [max_eq_right cut] at hs41
    have q0:29304926208-36688*zDen+87775*degY+197600*nThree+129428*nOne≤33834*(degK-4*db-2*dt)+31256*(degU-db-dt)+2468*(degR-db)+201712*nLow:=by
      linarith only [hk,hc,hl,hi,paid0,hs41,level]
    have q1:88135000064-109300*zDen+263339*degY+356608*nThree+303408*nOne≤101410*(degK-4*db-2*dt)+93648*(degU-db-dt)+7668*(degR-db)+662536*nLow:=by
      linarith only [hk,hc,hl,hi,paid1,hs41,level]
    have q2:29304926208-36688*zDen+87775*degY+118976*nThree-39336*nOne≤33834*(degK-4*db-2*dt)+31256*(degU-db-dt)+2468*(degR-db)+70196*nLow:=by
      linarith only [hk,hc,hl,hi,paid2,hs41,level]
    have q3:29493737472-39520*zDen+87385*degY+118896*nThree+93788*nOne≤33246*(degK-4*db-2*dt)+32376*(degU-db-dt)+828*(degR-db)+217104*nLow+468*back:=by
      linarith only [hk,hc,hl,hi,paid3,hs41,level]
    have q4:29512615936-39668*zDen+87363*degY+118892*nThree+56456*nOne≤33202*(degK-4*db-2*dt)+32416*(degU-db-dt)+728*(degR-db)+179420*nLow+496*back:=by
      linarith only [hk,hc,hl,hi,paid4,hs41,level]
    have qs:1223347416381440-1335499928*zDen+3558938805*degY+5833009424*db+3133205536*dt+1733606544*δ+3999999992*nThree+2167004656*nOne≤1046904706*degK+1906199388*degU-260808788*degR+4000022048*nLow+108350408*back:=by
      linarith only [hk,hc,hl,hi,hx,paidS,hs41,level]
    have sharp:4096≤degY ∨ 995984372449148-1152359672*zDen+2959557583*degY+5511207332*db+3176143908*dt+1065581140*δ+3999999992*nThree+303719136*nOne≤1074983192*degK+1175844628*degU+35429936*degR+3446159860*nLow+18708388*back:=by
      rcases cm with far|⟨eq,cm⟩
      · exact .inl far
      right
      have paid2S:=guard 512 ⟨339553084,491899669,206795996,270112816,831452550,16991132,28262948,2869089,0,0,999999998,861539965,75929784,1662905107,16494876⟩ 4677097 (by decide) (by simpa [Range43] using eq) (fun h=> by omega) rfl (by decide) validSphere51row13
      simp only [Weight.score] at paid2S
      linarith only [hk,hc,hl,hi,hx,paid2S,hs41,level,cm]
    exact .c16m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs) (by exact_mod_cast sharp)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
