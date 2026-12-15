import ProximityPrize.SubmissionBinaryLower.AlphaApply39
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaPriceH16D39
import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39
import ProximityPrize.SubmissionBinaryLower.AlphaApply43
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two

-- Source unit AlphaRetained43.lean
section UnitOfAlphaRetained43
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000
open Point39
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary


private theorem chargeV (P : Point39.Weight) (h : P.S=0) (V S H G L z K r w e c χ v i bc J : ℤ) :
    P.score K r w G e c L χ (H*V) z v i bc J (H*S) =
    P.localPrice K r w G e c L χ (H*V) z v i bc J := by
  simp [Weight.score,Weight.localPrice,h]

namespace Point39

def Retained43 (t : Window) (d : FifthJet.Branch) (_k : FifthJet.Trial) : Prop :=
  d≠.z ∧ t=.h16

def selected43 (_t : Window) : Method := .simple

theorem ready43 (t : Window) (d : FifthJet.Branch) (k : FifthJet.Trial)
    (ret : Retained43 t d k) : Ready t d (selected43 t) k := by
  obtain ⟨nz,low⟩ := ret
  · subst t
    cases d
    · right
      refine ⟨eSpec,validH16E,?_⟩
      intro V S H G b L z pole strong
      exact ⟨V,chargeV (table .h16 .e .simple) rfl V S H G L z,
        fun _ h _ => eInfo h pole⟩
    · right
      refine ⟨dSpec,validH16D,?_⟩
      intro V S H G b L z pole strong
      exact ⟨V,chargeV (table .h16 .d .simple) rfl V S H G L z,
        fun _ h _ => dInfo h pole⟩
    · exact (nz rfl).elim

end Point39

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfAlphaRetained43

-- Source unit AlphaPriceBook43.lean
section UnitOfAlphaPriceBook43
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8000

structure PriceBook43 : Prop where
  P4432PsiMid : Valid43 32 psiSpec ⟨5772,6587,3440,3765,8489,519,444,0,0,0,14758,32365,16178,15294,333⟩
  P4432PsiBig : Valid43 32 psiSpec ⟨11336,13377,6865,6688,24700,147,569,108,0,0,29516,64726,32357,0,683⟩
  P4432AuxMid : Valid43 32 auxSpec ⟨6872,5501,2226,4988,7931,1674,440,343,0,888,14758,32379,16178,14622,148⟩
  P4432AuxBig : Valid43 32 auxSpec ⟨6964,5393,2644,4113,12350,774,301,552,0,561,14758,32363,16178,0,84⟩
  P4464PsiMid : Valid43 64 psiSpec ⟨5756,6597,3524,3552,6684,396,338,0,0,0,14758,32359,16178,9757,367⟩
  P4464PsiBig : Valid43 64 psiSpec ⟨57397,66112,33682,35176,123500,1188,3353,221,0,0,147582,323578,161785,0,3518⟩
  P4464AuxMid : Valid43 64 auxSpec ⟨7220,5137,2588,4477,5102,999,347,527,0,723,14758,32363,16178,7651,101⟩
  P4464AuxBig : Valid43 64 auxSpec ⟨14212,10489,5032,8728,24700,1807,687,1059,0,1305,29516,64714,32357,0,187⟩
  P44128PsiMid : Valid43 128 psiSpec ⟨80540,92361,47733,50683,164563,3569,5207,0,0,0,206615,452998,226499,198280,4976⟩
  P44128PsiBig : Valid43 128 psiSpec ⟨57748,65761,33711,35755,123500,1607,3497,106,0,0,147582,323578,161785,0,3576⟩
  P44128AuxMid : Valid43 128 auxSpec ⟨63108,60413,21132,49196,123500,21863,3575,2409,0,11076,147582,323590,161785,147593,1846⟩
  P44128AuxBig : Valid43 128 auxSpec ⟨28558,20843,10078,17673,49400,3598,1447,2102,0,2673,59033,129428,64714,0,372⟩
  P44256PsiOne : Valid43 256 psiSpec ⟨23096,26305,13653,14383,49400,935,1418,0,0,0,59033,129428,64714,98800,1452⟩
  P44256PsiThree : Valid43 256 psiSpec ⟨57032,66473,34170,35830,123500,2187,3659,0,0,0,147582,323574,161785,91202,3533⟩
  P44256PsiBig : Valid43 256 psiSpec ⟨22780,26623,13576,14312,49400,741,1462,0,0,0,59033,129430,64714,0,1411⟩
  P44256AuxOne : Valid43 256 auxSpec ⟨76176,96743,25681,72520,172900,45469,4492,0,0,21828,206615,453016,226499,243961,3638⟩
  P44256AuxFive : Valid43 256 auxSpec ⟨12737,11964,4306,9705,24700,4094,716,536,0,2094,29516,64714,32357,17043,349⟩
  P44256AuxBig : Valid43 256 auxSpec ⟨25444,23979,8653,19246,49400,7983,1431,1099,0,4098,59033,129450,64714,0,683⟩
  P44512PsiOne : Valid43 (-512) psiSpec ⟨114484,132531,68039,71974,247000,4274,7372,0,0,0,295165,647154,323570,494007,7083⟩
  P44512PsiBig : Valid43 0 psiSpec ⟨57216,66299,33993,35681,123500,1759,3543,0,0,0,147582,323584,161785,0,3587⟩
  P441024PsiOne : Valid43 1024 psiSpec ⟨80220,92705,47720,50079,172900,2763,4995,0,0,0,206615,453022,226499,217885,5020⟩
  P44512AuxOne : Valid43 (-512) auxSpec ⟨327564,413449,108096,312033,741000,193971,19819,0,0,93108,885495,1941432,970710,1032165,15518⟩
  P44512AuxBig : Valid43 0 auxSpec ⟨90680,82231,31038,66521,172900,26095,4864,4377,0,13578,206615,453008,226499,0,2263⟩
  P441024AuxOne : Valid43 1024 auxSpec ⟨108936,138087,36166,103732,247000,64756,6510,0,0,31086,295165,647162,323570,348921,5181⟩

theorem row43_of_scores (book : PriceBook43) (t : Window) (d : FifthJet.Branch) (k : FifthJet.Trial)
    (H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S : ℤ)
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hx : 4*xT ≤ 8*zDen+degY)
    (hv : V ≤ FifthJet.Price d zDen degY)
    (hi : low ≤ nLow)
    (hzz : 0 ≤ zDen)
    (hs41 : 2*S ≤ k.price42 zDen (degY-4*zDen) (8*zDen+2*degK-4*degU-4*degR))
    (h : Retained43 t d k → 0 ≤ (table t d (selected43 t)).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen
      nThree low nOne joint S)
    (skip41 : t≠.h16 → d≠.z → k=.skip → 572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤ 194*degK+600*degU+444*degR+1312*nLow+0*256)
    (range : t.bound H) (hrange : t=.h512 → H=512 ∨ 1024≤H)
    (minY : 4*zDen+2*H≤degY)
    (caps : B6444Jet.Caps H zDen degY joint)
    (zscore : d=.z → 0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1171*nThree+2597*low-1298*nOne)
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 →
      Valid43 t' (spec43 k) P → 0≤P.score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S) :
    Outcome43 degR zDen degK degU degY nLow nOne nThree := by
  have hH : 16≤H := by
    clear * - range
    cases t <;> simp only [Window.bound] at range <;> omega
  have hzeta : 4*zDen+32 ≤ degY := by linarith only [hH,minY]
  by_cases z : d=.z
  · have amount : 1189089024+1424*zDen+1006*degY+4684*nThree+5192*nOne ≤ 822*degK+2312*degU+580*degR+10388*nLow := by
      linarith only [hk,hc,hl,hx,hi,hH,zscore z]
    exact .P4316ZOpenm0 (by exact_mod_cast hzeta) (by exact_mod_cast amount)
  by_cases t16 : t=.h16
  · specialize h ⟨z,t16⟩
    subst t
    cases d
    · simp only [selected43,table,Weight.score] at h
      simp only [FifthJet.Price] at hv
      have amount : 580*524288+332*zDen+154*degY+1164*nThree+1324*nOne ≤ 240*degK+516*degU+292*degR+2608*nLow := by
        linarith only [hk,hc,hl,hx,hi,hH,hzz,hv,h]
      exact .low0 (by exact_mod_cast hzeta) (by exact_mod_cast amount)
    · simp only [selected43,table,Weight.score] at h
      simp only [FifthJet.Price] at hv
      have amount : 568*524288+432*zDen+176*degY+1164*nThree+1324*nOne ≤ 240*degK+508*degU+304*degR+2608*nLow := by
        linarith only [hk,hc,hl,hx,hi,hH,hzz,hv,h]
      exact .low1 (by exact_mod_cast hzeta) (by exact_mod_cast amount)
    · exact (z rfl).elim
  have h32 : 32≤H := by
    clear * - range t16
    cases t <;> simp [Window.bound] at range t16 <;> omega
  by_cases ks : k=.skip
  · have amount : 572*524288-32*zDen+300*degY+1164*nThree ≤ 194*degK+600*degU+444*degR+1312*nLow := by linarith only [skip41 t16 z ks]
    have b : 4*zDen+64 ≤ degY := by linarith only [minY,h32]
    exact .skip (by exact_mod_cast b) (by exact_mod_cast amount)
  have sizes : H=32 ∨ H=64 ∨ H=128 ∨ H=256 ∨ H=512 ∨ 1024≤H := by
    clear * - range h32 hrange
    cases t <;> simp [Window.bound] at range hrange <;> omega
  have high44 : (H=512 ∨ 1024≤H) →
      (H=512 ∧ degY=1024 ∧ zDen=0 ∧ joint≤1) ∨
      (H=512 ∧ degY=2048 ∧ zDen=0 ∧ joint≤256) ∨
      (H=1024 ∧ degY=2048 ∧ zDen=0 ∧ joint≤1) ∨ 3072≤degY := by
    clear * - caps minY hzz
    rintro (hh|hh)
    · have := caps.level512 hh
      omega
    by_cases h : H=1024
    · have := caps.level1024 h
      omega
    have := caps.pow (by omega)
    omega
  cases k
  · rcases sizes with hh|hh|hh|hh|hg
    · by_cases dy : degY≤15104
      · have cm := caps.level32 hh dy
        have paid := all 32 ⟨5772,6587,3440,3765,8489,519,444,0,0,0,14758,32365,16178,15294,333⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P4432PsiMid
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 15104 := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 44265159168+64248*zDen+29145*degY+177096*nThree+194136*nOne ≤ 34632*degK+79044*degU+41280*degR+388380*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P4432PsiMidm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 44265159168+32280*zDen+29145*degY+177096*nThree+194136*nOne ≤ 42624*degK+63060*degU+25296*degR+388380*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P4432PsiMidm1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      have dy : 15104≤degY := le_of_not_ge dy
      have paid := all 32 ⟨11336,13377,6865,6688,24700,147,569,108,0,0,29516,64726,32357,0,683⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P4432PsiBig
      simp only [Weight.score] at paid
      simp only [FifthJet.Trial.price42] at hs41
      have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
      have b1 : 15104 ≤ degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 28422773888+41832*zDen+91715*degY+118064*nThree+129428*nOne ≤ 22672*degK+53508*degU+27460*degR+258904*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .P4432PsiBigm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 28422773888+19976*zDen+91715*degY+118064*nThree+129428*nOne ≤ 28136*degK+42580*degU+16532*degR+258904*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .P4432PsiBigm1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · by_cases dy : degY≤7808
      · have cm := caps.level64 hh dy
        have paid := all 64 ⟨5756,6597,3524,3552,6684,396,338,0,0,0,14758,32359,16178,9757,367⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P4464PsiMid
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 7808 := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 44188893696+62544*zDen+28982*degY+177096*nThree+194136*nOne ≤ 34536*degK+79164*degU+42288*degR+388308*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P4464PsiMidm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 44188893696+27312*zDen+28982*degY+177096*nThree+194136*nOne ≤ 43344*degK+61548*degU+24672*degR+388308*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P4464PsiMidm1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      have dy : 7808≤degY := le_of_not_ge dy
      have paid := all 64 ⟨57397,66112,33682,35176,123500,1188,3353,221,0,0,147582,323578,161785,0,3518⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P4464PsiBig
      simp only [Weight.score] at paid
      simp only [FifthJet.Trial.price42] at hs41
      have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
      have b1 : 7808 ≤ degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 144406550784+212624*zDen+457411*degY+590328*nThree+647140*nOne ≤ 114794*degK+264448*degU+134728*degR+1294312*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .P4464PsiBigm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 144406550784+100048*zDen+457411*degY+590328*nThree+647140*nOne ≤ 142938*degK+208160*degU+78440*degR+1294312*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .P4464PsiBigm1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rcases caps.level128 hh with ⟨dy,cm⟩|dy
      · have paid := all 128 ⟨80540,92361,47733,50683,164563,3569,5207,0,0,0,206615,452998,226499,198280,4976⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P44128PsiMid
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 4096 := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 20605493561600+29977200*zDen+13698220*degY+82646000*nThree+90599600*nOne ≤ 16108000*degK+36944400*degU+19093200*degR+181199200*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P44128PsiMidm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 20605493561600+14054000*zDen+13698220*degY+82646000*nThree+90599600*nOne ≤ 20088800*degK+28982800*degU+11131600*degR+181199200*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P44128PsiMidm1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · have paid := all 128 ⟨57748,65761,33711,35755,123500,1607,3497,106,0,0,147582,323578,161785,0,3576⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P44128PsiBig
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
        have b1 : 4352 ≤ degY := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 145682551296+213372*zDen+456527*degY+590328*nThree+647140*nOne ≤ 115496*degK+263044*degU+134844*degR+1294312*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .P44128PsiBigm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 145682551296+98940*zDen+456527*degY+590328*nThree+647140*nOne ≤ 144104*degK+205828*degU+77628*degR+1294312*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .P44128PsiBigm1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
      · have paid := all 256 ⟨23096,26305,13653,14383,49400,935,1418,0,0,0,59033,129428,64714,98800,1452⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P44256PsiOne
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=512 := by exact dy
        have b2 : zDen=0 := by exact zz
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 58796810304+85172*zDen+182145*degY+236132*nThree+258856*nOne ≤ 46192*degK+105220*degU+54612*degR+517712*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P44256PsiOnem0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 58796810304+38708*zDen+182145*degY+236132*nThree+258856*nOne ≤ 57808*degK+81988*degU+31380*degR+517712*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P44256PsiOnem1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨23096,26305,13653,14383,49400,935,1418,0,0,0,59033,129428,64714,98800,1452⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P44256PsiOne
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1024 := by exact dy
        have b2 : zDen=0 := by exact zz
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 58746619904+85172*zDen+182145*degY+236132*nThree+258856*nOne ≤ 46192*degK+105220*degU+54612*degR+517712*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P44256PsiTwom0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 58746619904+38708*zDen+182145*degY+236132*nThree+258856*nOne ≤ 57808*degK+81988*degU+31380*degR+517712*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P44256PsiTwom1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨57032,66473,34170,35830,123500,2187,3659,0,0,0,147582,323574,161785,91202,3533⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P44256PsiThree
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1536 := by exact dy
        have b2 : zDen=256 := by exact zz
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 146629278976+214724*zDen+456483*degY+590328*nThree+647140*nOne ≤ 114064*degK+265892*degU+136680*degR+1294296*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P44256PsiThreem0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 146629278976+101668*zDen+456483*degY+590328*nThree+647140*nOne ≤ 142328*degK+209364*degU+80152*degR+1294296*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P44256PsiThreem1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨57032,66473,34170,35830,123500,2187,3659,0,0,0,147582,323574,161785,91202,3533⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P44256PsiThree
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 146483355776+214724*zDen+456483*degY+590328*nThree+647140*nOne ≤ 114064*degK+265892*degU+136680*degR+1294296*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P44256PsiFourm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 146483355776+101668*zDen+456483*degY+590328*nThree+647140*nOne ≤ 142328*degK+209364*degU+80152*degR+1294296*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P44256PsiFourm1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · have paid := all 256 ⟨57032,66473,34170,35830,123500,2187,3659,0,0,0,147582,323574,161785,91202,3533⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P44256PsiThree
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2560 := by exact dy
        have b2 : zDen=512 := by exact zz
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 146220694016+214724*zDen+456483*degY+590328*nThree+647140*nOne ≤ 114064*degK+265892*degU+136680*degR+1294296*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P44256PsiFivem0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 146220694016+101668*zDen+456483*degY+590328*nThree+647140*nOne ≤ 142328*degK+209364*degU+80152*degR+1294296*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P44256PsiFivem1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨22780,26623,13576,14312,49400,741,1462,0,0,0,59033,129430,64714,0,1411⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P44256PsiBig
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : 3072 ≤ degY := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 58486872064+86012*zDen+182749*degY+236132*nThree+258856*nOne ≤ 45560*degK+106492*degU+54304*degR+517720*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .P44256PsiBigm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 58486872064+40860*zDen+182749*degY+236132*nThree+258856*nOne ≤ 56848*degK+83916*degU+31728*degR+517720*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .P44256PsiBigm1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
      · have paid := all (-512) ⟨114484,132531,68039,71974,247000,4274,7372,0,0,0,295165,647154,323570,494007,7083⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl book.P44512PsiOne
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1024 := by exact dy
        have b2 : zDen=0 := by exact zz
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 293641664804+429628*zDen+912896*degY+1180660*nThree+1294280*nOne ≤ 228968*degK+530124*degU+272156*degR+2588616*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P44512PsiOnem0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 293641664804+202972*zDen+912896*degY+1180660*nThree+1294280*nOne ≤ 285632*degK+416796*degU+158828*degR+2588616*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P44512PsiOnem1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all (-512) ⟨114484,132531,68039,71974,247000,4274,7372,0,0,0,295165,647154,323570,494007,7083⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl book.P44512PsiOne
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        have b2 : zDen=0 := by exact zz
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 293137777664+429628*zDen+912896*degY+1180660*nThree+1294280*nOne ≤ 228968*degK+530124*degU+272156*degR+2588616*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P44512PsiTwom0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 293137777664+202972*zDen+912896*degY+1180660*nThree+1294280*nOne ≤ 285632*degK+416796*degU+158828*degR+2588616*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P44512PsiTwom1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 1024 ⟨80220,92705,47720,50079,172900,2763,4995,0,0,0,206615,453022,226499,217885,5020⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P441024PsiOne
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+2048 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        have b2 : zDen=0 := by exact zz
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 205118956428+299824*zDen+638637*degY+826460*nThree+905996*nOne ≤ 160440*degK+370820*degU+190880*degR+1812088*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P441024PsiOnem0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 205118956428+139184*zDen+638637*degY+826460*nThree+905996*nOne ≤ 200600*degK+290500*degU+110560*degR+1812088*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
          exact .P441024PsiOnem1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have hh : 512≤H := by clear * - hg;omega
        have paid := all 0 ⟨57216,66299,33993,35681,123500,1759,3543,0,0,0,147582,323584,161785,0,3587⟩ (by simpa [Range43] using hg) (fun h => by omega) rfl book.P44512PsiBig
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
        have b1 : 3072 ≤ degY := by exact dy
        rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
        · rw [max_eq_left cut] at hs41
          have amount : 146124224512+214268*zDen+456371*degY+590328*nThree+647140*nOne ≤ 114432*degK+265196*degU+135972*degR+1294336*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .P44512PsiBigm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
        · rw [max_eq_right cut] at hs41
          have amount : 146124224512+99484*zDen+456371*degY+590328*nThree+647140*nOne ≤ 143128*degK+207804*degU+78580*degR+1294336*nLow := by
            linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
          exact .P44512PsiBigm1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
  · rcases sizes with hh|hh|hh|hh|hg
    · by_cases dy : degY≤15104
      · have cm := caps.level32 hh dy
        have paid := all 32 ⟨6872,5501,2226,4988,7931,1674,440,343,0,888,14758,32379,16178,14622,148⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P4432AuxMid
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 15104 := by exact dy
        have amount : 44368573440+33384*zDen+26193*degY+177096*nThree+194136*nOne ≤ 41232*degK+66012*degU+26712*degR+388548*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .P4432AuxMidm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      have dy : 15104≤degY := le_of_not_ge dy
      have paid := all 32 ⟨6964,5393,2644,4113,12350,774,301,552,0,561,14758,32363,16178,0,84⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P4432AuxBig
      simp only [Weight.score] at paid
      simp only [FifthJet.Trial.price42] at hs41
      have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
      have b1 : 15104 ≤ degY := by exact dy
      have amount : 14170494592+14584*zDen+47234*degY+59032*nThree+64712*nOne ≤ 13928*degK+21572*degU+10576*degR+129452*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      exact .P4432AuxBigm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · by_cases dy : degY≤7808
      · have cm := caps.level64 hh dy
        have paid := all 64 ⟨7220,5137,2588,4477,5102,999,347,527,0,723,14758,32363,16178,7651,101⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P4464AuxMid
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 7808 := by exact dy
        have amount : 44190860544+41772*zDen+23012*degY+177096*nThree+194136*nOne ≤ 43320*degK+61644*degU+31056*degR+388356*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .P4464AuxMidm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      have dy : 7808≤degY := le_of_not_ge dy
      have paid := all 64 ⟨14212,10489,5032,8728,24700,1807,687,1059,0,1305,29516,64714,32357,0,187⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P4464AuxBig
      simp only [Weight.score] at paid
      simp only [FifthJet.Trial.price42] at hs41
      have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
      have b1 : 7808 ≤ degY := by exact dy
      have amount : 28856987392+28136*zDen+94064*degY+118064*nThree+129428*nOne ≤ 28424*degK+41956*degU+20128*degR+258856*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      exact .P4464AuxBigm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rcases caps.level128 hh with ⟨dy,cm⟩|dy
      · have paid := all 128 ⟨63108,60413,21132,49196,123500,21863,3575,2409,0,11076,147582,323590,161785,147593,1846⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P44128AuxMid
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
        have b1 : degY ≤ 4096 := by exact dy
        have amount : 14723647629600+7121200*zDen+10294852*degY+59032800*nThree+64714000*nOne ≤ 12621600*degK+24165200*degU+8452800*degR+129436000*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .P44128AuxMidm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · have paid := all 128 ⟨28558,20843,10078,17673,49400,3598,1447,2102,0,2673,59033,129428,64714,0,372⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P44128AuxBig
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
        have b1 : 4352 ≤ degY := by exact dy
        have amount : 58198806016+57200*zDen+188180*degY+236132*nThree+258856*nOne ≤ 57116*degK+83372*degU+40312*degR+517712*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .P44128AuxBigm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
      · have paid := all 256 ⟨76176,96743,25681,72520,172900,45469,4492,0,0,21828,206615,453016,226499,243961,3638⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P44256AuxOne
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=512 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount : 205946047516+7200*zDen+609751*degY+826460*nThree+905996*nOne ≤ 152352*degK+386972*degU+102724*degR+1812064*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .P44256AuxOnem0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨76176,96743,25681,72520,172900,45469,4492,0,0,21828,206615,453016,226499,243961,3638⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P44256AuxOne
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1024 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount : 205822115328+7200*zDen+609751*degY+826460*nThree+905996*nOne ≤ 152352*degK+386972*degU+102724*degR+1812064*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .P44256AuxTwom0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨12737,11964,4306,9705,24700,4094,716,536,0,2094,29516,64714,32357,17043,349⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P44256AuxFive
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1536 := by exact dy
        have b2 : zDen=256 := by exact zz
        have amount : 29351207296+15836*zDen+90680*degY+118064*nThree+129428*nOne ≤ 25474*degK+47856*degU+17224*degR+258856*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .P44256AuxThreem0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨12737,11964,4306,9705,24700,4094,716,536,0,2094,29516,64714,32357,17043,349⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P44256AuxFive
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        have amount : 29323938496+15836*zDen+90680*degY+118064*nThree+129428*nOne ≤ 25474*degK+47856*degU+17224*degR+258856*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .P44256AuxFourm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · have paid := all 256 ⟨12737,11964,4306,9705,24700,4094,716,536,0,2094,29516,64714,32357,17043,349⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P44256AuxFive
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2560 := by exact dy
        have b2 : zDen=512 := by exact zz
        have amount : 29274854656+15836*zDen+90680*degY+118064*nThree+129428*nOne ≤ 25474*degK+47856*degU+17224*degR+258856*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .P44256AuxFivem0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 256 ⟨25444,23979,8653,19246,49400,7983,1431,1099,0,4098,59033,129450,64714,0,683⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P44256AuxBig
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
        have b1 : 3072 ≤ degY := by exact dy
        have amount : 58509908992+32624*zDen+181688*degY+236132*nThree+258856*nOne ≤ 50888*degK+95916*degU+34612*degR+517800*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .P44256AuxBigm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
      · have paid := all (-512) ⟨327564,413449,108096,312033,741000,193971,19819,0,0,93108,885495,1941432,970710,1032165,15518⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl book.P44512AuxOne
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=1024 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount : 881110833260+35624*zDen+2614849*degY+3541980*nThree+3882840*nOne ≤ 655128*degK+1653796*degU+432384*degR+7765728*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .P44512AuxOnem0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all (-512) ⟨327564,413449,108096,312033,741000,193971,19819,0,0,93108,885495,1941432,970710,1032165,15518⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl book.P44512AuxOne
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount : 880058024960+35624*zDen+2614849*degY+3541980*nThree+3882840*nOne ≤ 655128*degK+1653796*degU+432384*degR+7765728*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .P44512AuxTwom0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have paid := all 1024 ⟨108936,138087,36166,103732,247000,64756,6510,0,0,31086,295165,647162,323570,348921,5181⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl book.P441024AuxOne
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+2048 ≤ degY := by linarith only [minY,hh]
        have b1 : degY=2048 := by exact dy
        have b2 : zDen=0 := by exact zz
        have amount : 293412639772+10432*zDen+871434*degY+1180660*nThree+1294280*nOne ≤ 217872*degK+552348*degU+144664*degR+2588648*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .P441024AuxOnem0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · have hh : 512≤H := by clear * - hg;omega
        have paid := all 0 ⟨90680,82231,31038,66521,172900,26095,4864,4377,0,13578,206615,453008,226499,0,2263⟩ (by simpa [Range43] using hg) (fun h => by omega) rfl book.P44512AuxBig
        simp only [Weight.score] at paid
        simp only [FifthJet.Trial.price42] at hs41
        have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
        have b1 : 3072 ≤ degY := by exact dy
        have amount : 204606013440+124112*zDen+638498*degY+826460*nThree+905996*nOne ≤ 181360*degK+328924*degU+124152*degR+1812032*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .P44512AuxBigm0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
  · exact (ks rfl).elim

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitOfAlphaPriceBook43

-- Source unit G4532Mid.lean
section UnitOfG4532Mid
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validG4532Mid : Valid45 32 gSpec45 ⟨54350,69211,33744,39658,123500,6658,5220,0,0,0,147582,323630,161785,245980,2091⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo : 32 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 54350*(K-r+w) ≤ 54350*K+69211*r-33744*w-123500*e-147582*v+323630*i-161785*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -69211*(K-r+w)-123500 ≤ 54350*K+69211*r-33744*w-123500*e-147582*v+323630*i-161785*b := by
      by_cases vv : v=1
      · have := hv3 vv
        linarith only [vk,vw,he.2,hi,bi,hv.1,hv.2,vv,this.1]
      by_cases ii : i=1
      · have := src ii
        linarith only [vk,vw,he.2,hi,bi,hv.1,hv.2,ii,this]
      have ii0 := show i=0 by omega
      have vv0 := show v=0 by omega
      linarith only [vk,vw,he.2,hi,bi,hv.1,ii0,vv0]
    rcases cost with h|h|h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [neg,h,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    clear hstep
    unfold Point39.Far45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 32 ≤ H := by clear * - range; omega
    have hiH : H ≤ 32 := by clear * - range; omega
    rcases hY with hY|hY|hY|hY|hY <;> rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · have hR : 11*H+6*v-6*i+2*b+8*v≤10*r := by linarith only [h,va,hY.1,so,hG]
      have hW : 6*w≤4*r+H+6*i-2*b-8*v := by linarith only [hY.1,so]
      have hvv : v+i≤e := by
        clear * - src sv hi he hv
        by_cases vv : v=1
        · have := sv vv; omega
        by_cases ii : i=1
        · have := src ii; omega
        omega
      first | linarith only [h,hvv,hR,hW,hY,hG,va,bi,b0,hi,hv.1,hv.2,he.1,he.2,hc,hL,lo] | (by_cases ee : e=1 <;> by_cases ii : i=1 <;> by_cases vv : v=1 <;> omega)
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,gSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 32 ≤ H := by clear * - range; omega
    have hiH : H ≤ 32 := by clear * - range; omega
    have hf : 0 ≤ 54350*K+69211*r-33744*w+122480*e-147582*v+323630*i-161785*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        by_cases vv : v=1
        · have nop : i=0 ∧ b=0 := by omega
          by_cases sm3 : r=3
          · have wd : w≤0 := by omega
            linarith only [wd,nop,sm3,vv,hkw,odd]
          have ge5 : 5≤r := by omega
          linarith only [ge5,vv,nop,odd,hkw,hs3]
        have vv0 : v=0 := by omega
        linarith only [vv0,ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,gSpec45] at hmt ht
    have rlo : 32≤H := by clear * - range; omega
    have rhi : H≤32 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    have cutU : 0≤2539860*s+2333940*a+12900*H+7348800*e+1304520*v+11798220*i-7167240*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-3171384*a+2539860*y+64806*H+4409280*e-5312952*v+11650680*i-5824260*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-39414*a+151560*y+22554*H+734880*e-233292*v+1452630*i-807660*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3 : 0≤2539860*s+2333940*a-141600*H+7348800*e+1304520*v+11798220*i-7167240*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
            rcases av with av|av|av|av|av|av|av|av <;> omega
        unfold s at cutUM3
        linarith only [cutUM3,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤2539860*s+2333940*a-298200*H+7348800*e+1304520*v+11798220*i-7167240*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
            rcases av with av|av|av|av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+64)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-3171384*a+2539860*y-56940*H+4409280*e-5312952*v+11650680*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
            rcases av with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+64)%3=0 := by clear * - yi h range; omega
          have cutWM1 : 0≤-3171384*a+2539860*y-56940*H+4409280*e-5312952*v+11650680*i-5824260*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
                (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
              clear * - he hi hv b0 bi ie va
              by_cases vv : v=1
              · have := va vv
                omega
              omega
            rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
              rcases av with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWM1
          linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfG4532Mid

-- Source unit G4532Big.lean
section UnitOfG4532Big
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validG4532Big : Valid45 32 gSpec45 ⟨10825,13878,6238,7378,24700,55,738,0,0,0,35500,51964,32357,0,492⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo : 32 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 10825*(K-r+w) ≤ 10825*K+13878*r-6238*w-24700*e-35500*v+51964*i-32357*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -13878*(K-r+w)-24700 ≤ 10825*K+13878*r-6238*w-24700*e-35500*v+51964*i-32357*b := by
      by_cases vv : v=1
      · have := hv3 vv
        linarith only [vk,vw,he.2,hi,bi,hv.1,hv.2,vv,this.1]
      by_cases ii : i=1
      · have := src ii
        linarith only [vk,vw,he.2,hi,bi,hv.1,hv.2,ii,this]
      have ii0 := show i=0 by omega
      have vv0 := show v=0 by omega
      linarith only [vk,vw,he.2,hi,bi,hv.1,ii0,vv0]
    rcases cost with h|h|h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [neg,h,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    clear hstep
    unfold Point39.Far45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 32 ≤ H := by clear * - range; omega
    have hiH : H ≤ 32 := by clear * - range; omega
    rcases hY with hY|hY|hY|hY|hY <;> rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · have hR : 11*H+6*v-6*i+2*b+8*v≤10*r := by linarith only [h,va,hY.1,so,hG]
      have hW : 6*w≤4*r+H+6*i-2*b-8*v := by linarith only [hY.1,so]
      have hvv : v+i≤e := by
        clear * - src sv hi he hv
        by_cases vv : v=1
        · have := sv vv; omega
        by_cases ii : i=1
        · have := src ii; omega
        omega
      first | linarith only [h,hvv,hR,hW,hY,hG,va,bi,b0,hi,hv.1,hv.2,he.1,he.2,hc,hL,lo] | (by_cases ee : e=1 <;> by_cases ii : i=1 <;> by_cases vv : v=1 <;> omega)
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,gSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 32 ≤ H := by clear * - range; omega
    have hiH : H ≤ 32 := by clear * - range; omega
    have hf : 0 ≤ 10825*K+13878*r-6238*w-24700*e-35500*v+51964*i-32357*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        by_cases vv : v=1
        · have nop : i=0 ∧ b=0 := by omega
          by_cases sm3 : r=3
          · have wd : w≤0 := by omega
            linarith only [wd,nop,sm3,vv,hkw,odd]
          have ge5 : 5≤r := by omega
          linarith only [ge5,vv,nop,odd,hkw,hs3]
        have vv0 : v=0 := by omega
        linarith only [vv0,ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,gSpec45] at hmt ht
    have rlo : 32≤H := by clear * - range; omega
    have rhi : H≤32 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    have cutU : 0≤501192*s+479796*a+57240*H-1482000*e-125232*v+1614264*i-1440228*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-614268*a+501192*y+21942*H-889200*e-1278000*v+1870704*i-1164852*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
          (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
        clear * - he hi hv b0 bi ie va
        by_cases vv : v=1
        · have := va vv
          omega
        omega
      rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      · omega
      all_goals
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
        rcases av with av|av|av|av|av|av|av|av <;> omega
    unfold y at cutW
    have cutY : 0≤-4953*a+29407*y+6596*H-148200*e-83100*v+214359*i-161667*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM1 : 0≤501192*s+479796*a+30171*H-1482000*e-125232*v+1614264*i-1440228*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
            rcases av with av|av|av|av|av <;> omega
        unfold s at cutUM1
        linarith only [cutUM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3 : 0≤501192*s+479796*a+30849*H-1482000*e-125232*v+1614264*i-1440228*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
            rcases av with av|av|av|av|av <;> omega
        unfold s at cutUM3
        linarith only [cutUM3,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤501192*s+479796*a+31527*H-1482000*e-125232*v+1614264*i-1440228*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
            rcases av with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · have modH : (y+128)%3=0 := by clear * - yi h range; omega
        have cutWM2 : 0≤-614268*a+501192*y+12411*H-889200*e-1278000*v+1870704*i-1164852*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
            rcases av with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWM2
        linarith only [cutWM2,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfG4532Big

-- Source unit G4564Mid.lean
section UnitOfG4564Mid
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validG4564Mid : Valid45 64 gSpec45 ⟨10541,14190,7127,7063,17266,912,662,0,0,0,49400,50428,32357,24314,493⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo : 64 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 10541*(K-r+w) ≤ 10541*K+14190*r-7127*w-17266*e-49400*v+50428*i-32357*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -14190*(K-r+w)-17266 ≤ 10541*K+14190*r-7127*w-17266*e-49400*v+50428*i-32357*b := by
      by_cases vv : v=1
      · have := hv3 vv
        linarith only [vk,vw,he.2,hi,bi,hv.1,hv.2,vv,this.1]
      by_cases ii : i=1
      · have := src ii
        linarith only [vk,vw,he.2,hi,bi,hv.1,hv.2,ii,this]
      have ii0 := show i=0 by omega
      have vv0 := show v=0 by omega
      linarith only [vk,vw,he.2,hi,bi,hv.1,ii0,vv0]
    rcases cost with h|h|h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [neg,h,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    clear hstep
    unfold Point39.Far45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 64 ≤ H := by clear * - range; omega
    have hiH : H ≤ 64 := by clear * - range; omega
    rcases hY with hY|hY|hY|hY|hY <;> rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · have hR : 11*H+6*v-6*i+2*b+8*v≤10*r := by linarith only [h,va,hY.1,so,hG]
      have hW : 6*w≤4*r+H+6*i-2*b-8*v := by linarith only [hY.1,so]
      have hvv : v+i≤e := by
        clear * - src sv hi he hv
        by_cases vv : v=1
        · have := sv vv; omega
        by_cases ii : i=1
        · have := src ii; omega
        omega
      have rd : 70≤r := by omega
      rcases (show r=70 ∨ r=71 ∨ r=72 ∨ 73≤r by omega) with rr|rr|rr|rr
      all_goals
        by_cases ii : i=1
        · by_cases bb : b=1 <;> omega
        by_cases vv : v=1
        · omega
        by_cases ee : e=1
        all_goals
          first | linarith only [h,hvv,hR,hW,hY,hG,va,bi,b0,hi,hv.1,hv.2,he.1,he.2,hc,hL,lo,hiH,rr,ii,vv,ee] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,gSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 64 ≤ H := by clear * - range; omega
    have hiH : H ≤ 64 := by clear * - range; omega
    have hf : 0 ≤ 10541*K+14190*r-7127*w+7048*e-49400*v+50428*i-32357*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        by_cases vv : v=1
        · have nop : i=0 ∧ b=0 := by omega
          by_cases sm3 : r=3
          · have wd : w≤0 := by omega
            linarith only [wd,nop,sm3,vv,hkw,odd]
          have ge5 : 5≤r := by omega
          linarith only [ge5,vv,nop,odd,hkw,hs3]
        have vv0 : v=0 := by omega
        linarith only [vv0,ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,gSpec45] at hmt ht
    have rlo : 64≤H := by clear * - range; omega
    have rhi : H≤64 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    have cutU : 0≤508788*s+466284*a+2751*H+422880*e-928848*v+1499316*i-1432632*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-636048*a+508788*y+13356*H+253728*e-1778400*v+1815408*i-1164852*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-11139*a+32093*y+6692*H+42288*e-169908*v+207699*i-162519*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤508788*s+466284*a-12327*H+422880*e-928848*v+1499316*i-1432632*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
            rcases av with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+128)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-636048*a+508788*y-10566*H+253728*e-1778400*v+1815408*i-1164852*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
            rcases av with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+128)%3=0 := by clear * - yi h range; omega
          have cutWM1 : 0≤-636048*a+508788*y-10566*H+253728*e-1778400*v+1815408*i-1164852*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
                (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
              clear * - he hi hv b0 bi ie va
              by_cases vv : v=1
              · have := va vv
                omega
              omega
            rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
              rcases av with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWM1
          linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfG4564Mid

-- Source unit G4564Big.lean
section UnitOfG4564Big
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validG4564Big : Valid45 64 gSpec45 ⟨10445,14316,6811,6974,24700,412,656,0,0,0,49400,50458,32357,0,488⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo : 64 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 10445*(K-r+w) ≤ 10445*K+14316*r-6811*w-24700*e-49400*v+50458*i-32357*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -14316*(K-r+w)-24700 ≤ 10445*K+14316*r-6811*w-24700*e-49400*v+50458*i-32357*b := by
      by_cases vv : v=1
      · have := hv3 vv
        linarith only [vk,vw,he.2,hi,bi,hv.1,hv.2,vv,this.1]
      by_cases ii : i=1
      · have := src ii
        linarith only [vk,vw,he.2,hi,bi,hv.1,hv.2,ii,this]
      have ii0 := show i=0 by omega
      have vv0 := show v=0 by omega
      linarith only [vk,vw,he.2,hi,bi,hv.1,ii0,vv0]
    rcases cost with h|h|h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [neg,h,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    clear hstep
    unfold Point39.Far45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 64 ≤ H := by clear * - range; omega
    have hiH : H ≤ 64 := by clear * - range; omega
    rcases hY with hY|hY|hY|hY|hY <;> rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · have hR : 11*H+6*v-6*i+2*b+8*v≤10*r := by linarith only [h,va,hY.1,so,hG]
      have hW : 6*w≤4*r+H+6*i-2*b-8*v := by linarith only [hY.1,so]
      have hvv : v+i≤e := by
        clear * - src sv hi he hv
        by_cases vv : v=1
        · have := sv vv; omega
        by_cases ii : i=1
        · have := src ii; omega
        omega
      have rd : 70≤r := by omega
      rcases (show r=70 ∨ r=71 ∨ r=72 ∨ 73≤r by omega) with rr|rr|rr|rr
      all_goals
        by_cases ii : i=1
        · by_cases bb : b=1 <;> omega
        by_cases vv : v=1
        · omega
        by_cases ee : e=1
        all_goals
          first | linarith only [h,hvv,hR,hW,hY,hG,va,bi,b0,hi,hv.1,hv.2,he.1,he.2,hc,hL,lo,hiH,rr,ii,vv,ee] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,gSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 64 ≤ H := by clear * - range; omega
    have hiH : H ≤ 64 := by clear * - range; omega
    have hf : 0 ≤ 10445*K+14316*r-6811*w-24700*e-49400*v+50458*i-32357*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        by_cases vv : v=1
        · have nop : i=0 ∧ b=0 := by omega
          by_cases sm3 : r=3
          · have wd : w≤0 := by omega
            linarith only [wd,nop,sm3,vv,hkw,odd]
          have ge5 : 5≤r := by omega
          linarith only [ge5,vv,nop,odd,hkw,hs3]
        have vv0 : v=0 := by omega
        linarith only [vv0,ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,gSpec45] at hmt ht
    have rlo : 64≤H := by clear * - range; omega
    have rhi : H≤64 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    have cutU : 0≤504204*s+477252*a+34743*H-1482000*e-947184*v+1514868*i-1437216*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-621216*a+504204*y+17223*H-889200*e-1778400*v+1816488*i-1164852*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
          (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
        clear * - he hi hv b0 bi ie va
        by_cases vv : v=1
        · have := va vv
          omega
        omega
      rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      · omega
      all_goals
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
        rcases av with av|av|av|av|av|av|av|av <;> omega
    unfold y at cutW
    have cutY : 0≤-9531*a+31809*y+8016*H-148200*e-171060*v+208743*i-162807*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤504204*s+477252*a+19569*H-1482000*e-947184*v+1514868*i-1437216*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
            rcases av with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+128)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-621216*a+504204*y+8670*H-889200*e-1778400*v+1816488*i-1164852*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
            rcases av with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+128)%3=0 := by clear * - yi h range; omega
          have cutWM1 : 0≤-621216*a+504204*y+8670*H-889200*e-1778400*v+1816488*i-1164852*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
                (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
              clear * - he hi hv b0 bi ie va
              by_cases vv : v=1
              · have := va vv
                omega
              omega
            rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
              rcases av with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWM1
          linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfG4564Big

-- Source unit G45128Mid.lean
section UnitOfG45128Mid
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validG45128Mid : Valid45 128 gSpec45 ⟨21806,27655,13531,14534,49400,1057,1324,0,0,0,98800,100856,64714,63493,1031⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo : 128 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 21806*(K-r+w) ≤ 21806*K+27655*r-13531*w-49400*e-98800*v+100856*i-64714*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -27655*(K-r+w)-49400 ≤ 21806*K+27655*r-13531*w-49400*e-98800*v+100856*i-64714*b := by
      by_cases vv : v=1
      · have := hv3 vv
        linarith only [vk,vw,he.2,hi,bi,hv.1,hv.2,vv,this.1]
      by_cases ii : i=1
      · have := src ii
        linarith only [vk,vw,he.2,hi,bi,hv.1,hv.2,ii,this]
      have ii0 := show i=0 by omega
      have vv0 := show v=0 by omega
      linarith only [vk,vw,he.2,hi,bi,hv.1,ii0,vv0]
    rcases cost with h|h|h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [neg,h,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Far45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 128 ≤ H := by clear * - range; omega
    have hiH : H ≤ 128 := by clear * - range; omega
    rcases hY with hY|hY|hY|hY|hY <;> rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · have hR : 11*H+6*v-6*i+2*b+8*v≤10*r := by linarith only [h,va,hY.1,so,hG]
      have hW : 6*w≤4*r+H+6*i-2*b-8*v := by linarith only [hY.1,so]
      have hvv : v+i≤e := by
        clear * - src sv hi he hv
        by_cases vv : v=1
        · have := sv vv; omega
        by_cases ii : i=1
        · have := src ii; omega
        omega
      have rd : 141≤r := by omega
      rcases (show r=141 ∨ r=142 ∨ r=143 ∨ 144≤r by omega) with rr|rr|rr|rr
      all_goals
        by_cases ii : i=1
        · by_cases bb : b=1 <;> omega
        by_cases vv : v=1
        · omega
        by_cases ee : e=1
        all_goals
          first | linarith only [h,hvv,hR,hW,hY,hG,va,bi,b0,hi,hv.1,hv.2,he.1,he.2,hc,hL,lo,hiH,rr,ii,vv,ee] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,gSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 128 ≤ H := by clear * - range; omega
    have hiH : H ≤ 128 := by clear * - range; omega
    have hf : 0 ≤ 21806*K+27655*r-13531*w+14093*e-98800*v+100856*i-64714*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        by_cases vv : v=1
        · have nop : i=0 ∧ b=0 := by omega
          by_cases sm3 : r=3
          · have wd : w≤0 := by omega
            linarith only [wd,nop,sm3,vv,hkw,odd]
          have ge5 : 5≤r := by omega
          linarith only [ge5,vv,nop,odd,hkw,hs3]
        have vv0 : v=0 := by omega
        linarith only [vv0,ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,gSpec45] at hmt ht
    have rlo : 128≤H := by clear * - range; omega
    have rhi : H≤128 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    have cutU : 0≤1017576*s+932508*a+5046*H+845580*e-1857696*v+2998632*i-2865264*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-1272132*a+1017576*y+11214*H+507348*e-3556800*v+3630816*i-2329704*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-15768*a+60566*y+8434*H+84558*e-331128*v+408882*i-322866*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM1 : 0≤1017576*s+932508*a-10482*H+845580*e-1857696*v+2998632*i-2865264*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
            rcases av with av|av|av|av|av <;> omega
        unfold s at cutUM1
        linarith only [cutUM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3 : 0≤1017576*s+932508*a-2718*H+845580*e-1857696*v+2998632*i-2865264*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
            rcases av with av|av|av|av|av <;> omega
        unfold s at cutUM3
        linarith only [cutUM3,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+256)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-1272132*a+1017576*y-3276*H+507348*e-3556800*v+3630816*i-2329704*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
            rcases av with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+256)%3=0 := by clear * - yi h range; omega
          have cutWM1 : 0≤-1272132*a+1017576*y-3276*H+507348*e-3556800*v+3630816*i-2329704*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
                (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
              clear * - he hi hv b0 bi ie va
              by_cases vv : v=1
              · have := va vv
                omega
              omega
            rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
              rcases av with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWM1
          linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfG45128Mid
