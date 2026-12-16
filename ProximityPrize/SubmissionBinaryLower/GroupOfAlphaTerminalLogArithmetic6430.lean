import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

-- Source unit GEnvelope45.lean
section UnitOfGEnvelope45
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
abbrev Grows45 := Grows48
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfGEnvelope45

-- Source unit PEnvelope45.lean
section UnitOfPEnvelope45
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false

inductive Prows45 (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop where
  | low0 (b0 : 4*zDen+32 ≤ degY)
      (row : 580*524288+332*zDen+154*degY+1164*nThree+1324*nOne ≤ 240*degK+516*degU+292*degR+2608*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | low1 (b0 : 4*zDen+32 ≤ degY)
      (row : 568*524288+432*zDen+176*degY+1164*nThree+1324*nOne ≤ 240*degK+508*degU+304*degR+2608*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | skip (b0 : 4*zDen+64 ≤ degY)
      (row : 572*524288-32*zDen+300*degY+1164*nThree ≤ 194*degK+600*degU+444*degR+1312*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | P4316ZOpenm0 (b0 : 4*zDen+32 ≤ degY)
      (row : 1189089024+1424*zDen+1006*degY+4736*nThree+5184*nOne ≤ 822*degK+2312*degU+580*degR+10364*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p0m0 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 268106478208+229140*zDen+184613*degY+1062588*nThree+1164852*nOne ≤ 202680*degK+484236*degU+168516*degR+2330088*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p0m1 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 268106478208+114324*zDen+184613*degY+1062588*nThree+1164852*nOne ≤ 231384*degK+426828*degU+111108*degR+2330088*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p11m0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 2948475618304+1668792*zDen+8891289*degY+11806600*nThree+12942800*nOne ≤ 2247674*degK+5384896*degU+1693500*degR+25885840*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p11m1 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 2948475618304+162168*zDen+8891289*degY+11806600*nThree+12942800*nOne ≤ 2624330*degK+4631584*degU+940188*degR+25885840*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p13m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 2955196454912+1666936*zDen+8885242*degY+11806600*nThree+12942800*nOne ≤ 2259018*degK+5362208*degU+1696600*degR+25885840*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p13m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 2955196454912+151096*zDen+8885242*degY+11806600*nThree+12942800*nOne ≤ 2637978*degK+4604288*degU+938680*degR+25885840*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfPEnvelope45

-- Source unit EEnvelope45.lean
section UnitOfEEnvelope45
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false

inductive Erows45 (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop where
  | low0 (b0 : 4*zDen+32 ≤ degY)
      (row : 580*524288+332*zDen+154*degY+1164*nThree+1324*nOne ≤ 240*degK+516*degU+292*degR+2608*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | low1 (b0 : 4*zDen+32 ≤ degY)
      (row : 568*524288+432*zDen+176*degY+1164*nThree+1324*nOne ≤ 240*degK+508*degU+304*degR+2608*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | skip (b0 : 4*zDen+64 ≤ degY)
      (row : 572*524288-32*zDen+300*degY+1164*nThree ≤ 194*degK+600*degU+444*degR+1312*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | P4316ZOpenm0 (b0 : 4*zDen+32 ≤ degY)
      (row : 1189089024+1424*zDen+1006*degY+4736*nThree+5184*nOne ≤ 822*degK+2312*degU+580*degR+10364*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e0m0 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 2678332623104+3239868*zDen+1589848*degY+10625940*nThree+11648520*nOne ≤ 2046270*degK+4803072*degU+3251988*degR+23300640*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e0m1 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 2678332623104+1444284*zDen+1589848*degY+10625940*nThree+11648520*nOne ≤ 2495166*degK+3905280*degU+2354196*degR+23300640*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e3m0 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 2910088247296+3625932*zDen+9019333*degY+11806600*nThree+10384596*nOne ≤ 2333244*degK+5214716*degU+3444656*degR+23328600*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e3m1 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 2910088247296+1405644*zDen+9019333*degY+11806600*nThree+10384596*nOne ≤ 2888316*degK+4104572*degU+2334512*degR+23328600*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e16m0 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row0 : 44673248640+4404*zDen+35907*degY+177096*nThree+194136*nOne ≤ 37098*degK+74196*degU+17508*degR+388476*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e17m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row0 : 28877846016-13716*zDen+84197*degY+118064*nThree+129428*nOne ≤ 24704*degK+49408*degU+8284*degR+258872*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e18m0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row0 : 890707112448-244164*zDen+801933*degY+3541980*nThree+3882840*nOne ≤ 741096*degK+1482192*degU+310380*degR+7766064*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e22m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row0 : 296680928656-80816*zDen+850734*degY+1180660*nThree+1294280*nOne ≤ 246878*degK+494376*degU+96640*degR+2588688*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e23m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row0 : 88929171456-24440*zDen+255189*degY+354196*nThree+388284*nOne ≤ 74132*degK+148264*degU+28908*degR+776696*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e24m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row0 : 296133139200-72744*zDen+852538*degY+1180660*nThree+1294280*nOne ≤ 247032*degK+494064*degU+95588*degR+2588688*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e25m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row0 : 295860451200-72744*zDen+852538*degY+1180660*nThree+1294280*nOne ≤ 247032*degK+494064*degU+95588*degR+2588688*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e26m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row0 : 295392906240-74992*zDen+852493*degY+1180660*nThree+1294280*nOne ≤ 247032*degK+494064*degU+93560*degR+2588688*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e27m0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row0 : 88610951168-22516*zDen+255747*degY+354196*nThree+388284*nOne ≤ 74116*degK+148232*degU+28068*degR+776632*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e28m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row0 : 88916532320+21440*zDen+255749*degY+354196*nThree+388284*nOne ≤ 74132*degK+148264*degU+28680*degR+776696*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e29m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row0 : 88765368320+21440*zDen+255749*degY+354196*nThree+388284*nOne ≤ 74132*degK+148264*degU+28680*degR+776696*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e30m0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row0 : 88754906684-24172*zDen+255339*degY+354196*nThree+388284*nOne ≤ 74116*degK+148232*degU+28404*degR+776632*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e31m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row0 : 29508263936-8276*zDen+85097*degY+118064*nThree+129428*nOne ≤ 24704*degK+49408*degU+9324*degR+258872*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e32m0 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 89337014272+135672*zDen+63491*degY+354192*nThree+388284*nOne ≤ 69222*degK+158688*degU+62472*degR+777288*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e32m1 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 89337014272+81912*zDen+63491*degY+354192*nThree+388284*nOne ≤ 82662*degK+131808*degU+35592*degR+777288*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e33m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 28716374784+39184*zDen+92018*degY+118064*nThree+129428*nOne ≤ 22698*degK+53648*degU+25392*degR+259096*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e33m1 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 28716374784+20816*zDen+92018*degY+118064*nThree+129428*nOne ≤ 27290*degK+44464*degU+16208*degR+259096*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e34m0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 744656472064+1008760*zDen+359471*degY+2951640*nThree+3235700*nOne ≤ 581970*degK+1306720*degU+644340*degR+6472040*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e34m1 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 744656472064+551800*zDen+359471*degY+2951640*nThree+3235700*nOne ≤ 696210*degK+1078240*degU+415860*degR+6472040*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e35m0 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 58317729024+74748*zDen+184944*degY+236132*nThree+258856*nOne ≤ 46180*degK+105484*degU+61292*degR+517952*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e35m1 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 58317729024+46524*zDen+184944*degY+236132*nThree+258856*nOne ≤ 53236*degK+91372*degU+47180*degR+517952*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e36m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 1486452779504800+2088314000*zDen+740798904*degY+5903300000*nThree+6471400000*nOne ≤ 1165037800*degK+2610084800*degU+1161535200*degR+12942960000*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e36m1 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 1486452779504800+1144691600*zDen+740798904*degY+5903300000*nThree+6471400000*nOne ≤ 1400943400*degK+2138273600*degU+689724000*degR+12942960000*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e37m0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 14720259817984+20314976*zDen+45959452*degY+59033000*nThree+64714000*nOne ≤ 11669356*degK+26062892*degU+11950984*degR+129429600*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e37m1 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 14720259817984+11010912*zDen+45959452*degY+59033000*nThree+64714000*nOne ≤ 13995372*degK+21410860*degU+7298952*degR+129429600*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e38m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 890341578176+1228808*zDen+2754644*degY+3541980*nThree+3529524*nOne ≤ 701936*degK+1562532*degU+714768*degR+7414768*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e38m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 890341578176+663880*zDen+2754644*degY+3541980*nThree+3529524*nOne ≤ 843168*degK+1280068*degU+432304*degR+7414768*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e39m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 889488626688+1228808*zDen+2754644*degY+3541980*nThree+3592712*nOne ≤ 701936*degK+1562532*degU+714768*degR+7477956*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e39m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 889488626688+663880*zDen+2754644*degY+3541980*nThree+3592712*nOne ≤ 843168*degK+1280068*degU+432304*degR+7477956*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e40m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 207219380480+290196*zDen+642797*degY+826460*nThree+905996*nOne ≤ 162456*degK+367092*degU+162324*degR+1812392*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e40m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 207219380480+155796*zDen+642797*degY+826460*nThree+905996*nOne ≤ 196056*degK+299892*degU+95124*degR+1812392*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e41m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 887652638528+1264060*zDen+2757623*degY+3541980*nThree+3379700*nOne ≤ 693148*degK+1577836*degU+668952*degR+7262672*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e41m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 887652638528+683004*zDen+2757623*degY+3541980*nThree+3379700*nOne ≤ 838412*degK+1287308*degU+378424*degR+7262672*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e42m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 885995519488+1263836*zDen+2758557*degY+3541980*nThree+3882840*nOne ≤ 692478*degK+1579848*degU+660604*degR+7766480*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e42m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 885995519488+680988*zDen+2758557*degY+3541980*nThree+3882840*nOne ≤ 838190*degK+1288424*degU+369180*degR+7766480*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e43m0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 147594161152+210472*zDen+459752*degY+590328*nThree+647140*nOne ≤ 115472*degK+263460*degU+110008*degR+1294680*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e43m1 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 147594161152+113256*zDen+459752*degY+590328*nThree+647140*nOne ≤ 139776*degK+214852*degU+61400*degR+1294680*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e44m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 2965507288188+4203160*zDen+9190825*degY+11806600*nThree+11279560*nOne ≤ 2319294*degK+5242216*degU+2234464*degR+24223164*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e44m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 2965507288188+2269144*zDen+9190825*degY+11806600*nThree+11279560*nOne ≤ 2802798*degK+4275208*degU+1267456*degR+24223164*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e45m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 147926955008+209940*zDen+459520*degY+590328*nThree+647140*nOne ≤ 116056*degK+262292*degU+111720*degR+1294680*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e45m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 147926955008+113172*zDen+459520*degY+590328*nThree+647140*nOne ≤ 140248*degK+213908*degU+63336*degR+1294680*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e46m0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 207098127552+291568*zDen+643011*degY+826460*nThree+905996*nOne ≤ 162546*degK+366912*degU+158404*degR+1812392*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e46m1 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 207098127552+155824*zDen+643011*degY+826460*nThree+905996*nOne ≤ 196482*degK+299040*degU+90532*degR+1812392*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e47m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 885001662464+1248352*zDen+2756711*degY+3541980*nThree+3394784*nOne ≤ 695816*degK+1574772*degU+676564*degR+7280028*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e47m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 885001662464+666848*zDen+2756711*degY+3541980*nThree+3394784*nOne ≤ 841192*degK+1284020*degU+385812*degR+7280028*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfEEnvelope45

-- Source unit AlphaJoined45.lean
section UnitOfAlphaJoined45
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

def WallRows45 (_count : ℕ) (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  Grows45 degR zDen degK degU degY nLow nOne nThree ∨
    Prows45 degR zDen degK degU degY nLow nOne nThree ∨
    Erows45 degR zDen degK degU degY nLow nOne nThree

def WallRows_x45 (count : ℕ) (x : ℕ → ℚ) : Prop :=
  WallRows45 count (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
    (x 4 + x 5) (x 5) (x 6)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfAlphaJoined45

-- Source unit BetaKernelTerminalSmallRows.lean
section UnitOfBetaKernelTerminalSmallRows
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (75001 : ℚ))
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (423870 : ℚ))
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
def Predicate9 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 19) ≤ (x 18))
def Predicate15 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 17)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 11) = (((2 : ℚ) * (x 15)) + ((2 : ℚ) * (x 16)) + (x 17) + (-(x 18)) + ((2 : ℚ) * (x 14))))
def Predicate17 (x : ℕ → ℚ) : Prop := (((x 8) + ((x 15) - ((2 : ℚ) * (x 19))) + ((4 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + (2097176 : ℚ)) ≤ ((9 : ℚ) * (x 1)))
def Predicate18 (x : ℕ → ℚ) : Prop := (((24 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10))) ≤ (((20 : ℚ) * ((x 17) + (x 19))) + ((3 : ℚ) * ((x 15) - ((2 : ℚ) * (x 19)))) + ((16 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + ((184 : ℚ) * (x 4)) + ((144 : ℚ) * (x 5)) + ((-24 : ℚ) * (x 7)) + ((-208 : ℚ) * (x 6))))
def Predicate19 (x : ℕ → ℚ) : Prop := ((((((206115319 : ℚ) + ((-(160 : ℚ)) * (x 4))) + ((-(160 : ℚ)) * (x 5))) + ((1940 : ℚ) * (x 6))) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate20 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
def Predicate21 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 14)) ≤ ((x 1) - (x 8) - (4 : ℚ)))
def Predicate22 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 14)) ≤ (((4 : ℚ) * (x 12)) - (4 : ℚ)))
def Predicate23 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 14)) ≤ ((x 9) + (-(x 8)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
def Predicate24 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
def Predicate25 (x : ℕ → ℚ) : Prop := (((((((211358194 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(160 : ℚ)) * (x 4))) + ((-(160 : ℚ)) * (x 5))) + ((1940 : ℚ) * (x 6))) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate26 (x : ℕ → ℚ) : Prop := (((((((-(21541067527994279299652 : ℚ)) + ((3897828614895838 : ℚ) * (x 2))) + ((10733513081111996 : ℚ) * (x 4))) + ((5365823801004356 : ℚ) * (x 5))) + ((-(3415371313416986 : ℚ)) * (x 6))) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate27 (x : ℕ → ℚ) : Prop := (((((((-(21541035924691239555738 : ℚ)) + ((3897828177470696 : ℚ) * (x 2))) + ((10733516270788754 : ℚ) * (x 4))) + ((5365827593057234 : ℚ) * (x 5))) + ((-(3415195363687052 : ℚ)) * (x 6))) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate28 (x : ℕ → ℚ) : Prop := (((((((-(43082135032053990529270 : ℚ)) + ((7795657225460734 : ℚ) * (x 2))) + ((21467026150297830 : ℚ) * (x 4))) + ((10731647596046670 : ℚ) * (x 5))) + ((-(6830742623039108 : ℚ)) * (x 6))) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate29 (x : ℕ → ℚ) : Prop := (((((((-(43082071825447911041442 : ℚ)) + ((7795656350610450 : ℚ) * (x 2))) + ((21467032529651346 : ℚ) * (x 4))) + ((10731655180152426 : ℚ) * (x 5))) + ((-(6830390723579240 : ℚ)) * (x 6))) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate30 (x : ℕ → ℚ) : Prop := (((25165824 : ℚ) + ((-(134 : ℚ)) * (x 4)) + ((-(96 : ℚ)) * (x 5)) + ((126 : ℚ) * (x 6)) + ((-(24 : ℚ)) * (x 10)) + ((-(24 : ℚ)) * (x 11)) + ((24 : ℚ) * (x 13)) + ((-(9 : ℚ)) * (x 15)) + ((-(19 : ℚ)) * (x 17)) + ((-(1 : ℚ)) * (x 19))) ≤ (0 : ℚ))
def Predicate31 (x : ℕ → ℚ) : Prop := ((x 16) ≥ (0 : ℚ))
structure NativeRows (x : ℕ → ℚ) : Prop where
  row0 : Predicate0 x
  row1 : Predicate1 x
  row2 : Predicate2 x
  row3 : Predicate3 x
  row4 : Predicate4 x
  row5 : Predicate5 x
  row6 : Predicate6 x
  row7 : Predicate7 x
  row8 : Predicate8 x
  row9 : Predicate9 x
  row10 : Predicate10 x
  row11 : Predicate11 x
  row12 : Predicate12 x
  row13 : Predicate13 x
  row14 : Predicate14 x
  row15 : Predicate15 x
  row16 : Predicate16 x
  row17 : Predicate17 x
  row18 : Predicate18 x
  row30 : Predicate30 x
  row31 : Predicate31 x
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate25 x ∨ Predicate26 x ∨ Predicate27 x ∨ Predicate28 x ∨ Predicate29 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate24 x
def FourthUpper (x : ℕ → ℚ) : Prop := Predicate21 x ∨ Predicate22 x ∨ Predicate23 x

def Predicate32 (x : ℕ→ℚ) := x 11≤ x 13+x 1-4
def Predicate33 (x : ℕ→ℚ) := x 11≤2*x 13+2*x 12-2
def ShiftedUpper (x : ℕ→ℚ) := Predicate32 x ∨ Predicate33 x

def Predicate34 (x : ℕ→ℚ) : Prop := x 11≤ x 10
def Predicate35 (x : ℕ→ℚ) : Prop := x 11≤2*x 8+4*x 14
def PolarUpper (x : ℕ→ℚ) : Prop := Predicate34 x ∨ Predicate35 x

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall
end UnitOfBetaKernelTerminalSmallRows

-- Source unit AlphaTerminalLogCuts6430.lean
section UnitOfAlphaTerminalLogCuts6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open BetaKernel.Table B6430Wall1R

set_option autoImplicit false
set_option maxHeartbeats 18000000

def leadingObjective (x : ℕ → ℚ) (z : ℚ) : ℚ :=
  (1000000*x 1 + 2486881*x 4 + 1243338*x 5 - 1104114*x 6 - 63521*z)/1000000

def directObjective (x : ℕ → ℚ) (z : ℚ) : ℚ :=
  (1000000*x 1 + 2501795*x 4 + 1250811*x 5 - 1061750*x 6 - 56231*z)/1000000

def evenObjective47 (x : ℕ → ℚ) (z : ℚ) : ℚ :=
  (1000000*x 1 + 2411625*x 4 + 1205709*x 5 - 1110330*x 6 - 75537*z)/1000000

def terminalPrices (x : ℕ → ℚ) (z : ℚ) : Prop :=
  285354 ≤ directObjective x z ∨ 282027 ≤ leadingObjective x z ∨ 277832 ≤ evenObjective47 x z

def qDegree (x : ℕ → ℚ) : ℚ := 524288+(x 18-x 19)/2
def uDegree (x : ℕ → ℚ) : ℚ := x 17+x 15-x 19
def yDegree (x : ℕ → ℚ) : ℚ := x 15-2*x 19

def sRow (x : ℕ → ℚ) : Prop :=
  4*x 6-2*x 5-3*x 4 ≤ x 10+x 14-qDegree x

def logRow (x : ℕ → ℚ) : Prop :=
  126*qDegree x-46*x 14-40*x 10-137*uDegree x+57*yDegree x-576*x 4-288*x 5+256*x 6 ≤ 0 ∨
  124*qDegree x-64*x 14-60*x 10-88*uDegree x+21*yDegree x-408*x 4-176*x 5+192*x 6-
    12*(qDegree x-524288) ≤ 0 ∨
  59*qDegree x-10*x 14-25*x 10-50*uDegree x+22*yDegree x-125*x 4-125*x 5+120*x 6 ≤ 0

def smallRow (x : ℕ → ℚ) : Prop :=
  8*(1048576+x 13-x 11-x 10)+(x 15-2*x 19) ≤
    2*(2*x 17+x 15+20*(x 4+x 5)-4*x 5-20*x 6)+2*(x 18-x 19)

def wall1RowI (x : ℕ → ℚ) : Prop :=
  4*(111*524288-57*x 14+66*(qDegree x-524288)-52*x 10-95*uDegree x-
    260*(x 4+x 5)+260*x 6)+127*yDegree x ≤ 0

def wall1Correction (x : ℕ → ℚ) : Prop :=
  qDegree x + 2*yDegree x ≤ x 10/2 + uDegree x + x 14 + 2*x 6 + 2*(x 4 + x 5)

def wall1RowII (x : ℕ → ℚ) : Prop :=
  104*524288 - 8*x 14 + 44*(qDegree x-524288) ≤
    32*x 10 + 116*uDegree x - 57*yDegree x + 212*(x 4+x 5) - 200*x 6

def wall1RowIII (x : ℕ → ℚ) : Prop :=
  80*524288-80*x 14+60*(qDegree x-524288)-40*x 10-60*uDegree x+
    15*yDegree x-200*(x 4+x 5)+176*x 6+16*x 5 ≤ 0

def wall1Fourth (x : ℕ → ℚ) : Prop :=
  80*524288-80*x 14+60*(qDegree x-524288)-40*x 10-60*uDegree x+
    15*yDegree x-160*(x 4+x 5)+176*x 6 ≤ 0

def lossEven72 (x : ℕ → ℚ) : Prop :=
  40*524288-40*x 14+28*(qDegree x-524288)-12*x 10-50*uDegree x+
    15*yDegree x-72*(x 4+x 5)+120*x 6 ≤ 0

/-- The native LossE inequality, including the signed degree correction. -/
def lossE (x : ℕ → ℚ) : Prop :=
  44*(524288-x 14)+16*x 18-22*x 19 ≤
    12*x 10+60*x 17+27*x 15+4*(-13*x 6+28*x 5+30*x 4)

def tsA (x : ℕ → ℚ) : Prop :=
  24*(1048576+x 13-x 11-x 10) ≤
    18*x 17+14*x 15+4*x 18-14*x 19+4*(-36*x 6+24*x 5+33*x 4)

/-- The geometric rows used in the terminal projection. -/
structure DegreeRows (x : ℕ → ℚ) : Prop where
  n0 : terminalSmall.Predicate0 x
  n1 : terminalSmall.Predicate1 x
  n3 : terminalSmall.Predicate2 x
  p8 : terminalSmall.Predicate8 x
  p9 : terminalSmall.Predicate9 x
  p10 : terminalSmall.Predicate10 x
  p11 : terminalSmall.Predicate11 x
  p12 : terminalSmall.Predicate12 x
  p13 : terminalSmall.Predicate13 x
  p14 : terminalSmall.Predicate14 x
  p15 : terminalSmall.Predicate15 x
  p16 : terminalSmall.Predicate16 x
  p17 : terminalSmall.Predicate17 x
  odd : 2*x 18+1 ≤ x 15
  first : terminalSmall.FirstPlaneUpper x
  shifted : terminalSmall.ShiftedUpper x
  polar : terminalSmall.PolarUpper x
  s : sRow x

theorem cut_disjunction {x : ℕ → ℚ} (row : DegreeRows x) :
    x 11-x 13-x 1+7/2-x 12/2 ≤ 0 ∨
      (terminalSmall.Predicate33 x ∧ terminalSmall.Predicate35 x ∧
        4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11 ≤ 0) := by
  have p8 := row.p8
  have p11 := row.p11
  have p12 := row.p12
  have p10 := row.p10
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  rcases row.shifted with c | c
  · unfold terminalSmall.Predicate32 at c
    exact Or.inl (by linarith only [p8, c])
  · rcases row.polar with p | p
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate34 at p
      exact Or.inl (by linarith only [c, p, p11])
    · refine Or.inr ⟨c, p, ?_⟩
      rcases row.first with f | f
      · unfold terminalSmall.Predicate20 at f
        linarith only [p12, f]
      · unfold terminalSmall.Predicate24 at f
        linarith only [p10, f]


theorem derivative_cut {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 300469000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301644000+1142*x 6)
    (log : logRow x) :
    terminalPrices x z := by
  unfold terminalPrices
  by_cases direct : 285354 ≤ directObjective x z
  · exact Or.inl direct
  right
  left
  unfold directObjective at direct
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate17 at p17
  unfold logRow qDegree uDegree yDegree at log
  unfold sRow qDegree at s
  unfold leadingObjective
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate16 at p16
  rcases disj with cc | ⟨c, p, bb⟩
  · rcases log with log|log|log <;> linarith only [direct,log,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    rcases log with log|log|log <;> linarith only [direct,log,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfAlphaTerminalLogCuts6430

-- Source unit AlphaTerminalLogArithmetic6430.lean
section UnitOfAlphaTerminalLogArithmetic6430
-- site data common to all G. i = lowAllowance, b = orderOneCredit.
namespace AstraLog6430
set_option maxHeartbeats 5100000
set_option maxRecDepth 6000
structure Site (i b v K r e w : ℤ) : Prop where
  ii : 0 ≤ i
  bi : b ≤ i
  bn : 0 ≤ b
  vn : 0 ≤ v
  iv : i + v ≤ 1
  en : 0 ≤ e
  eu : e ≤ 1
  er : (r-e)%2 = 0
  rn : 0 ≤ r
  k : -i ≤ K
  so : 4*v-3*i+b ≤ 2*K-w

/-- The order of the logarithmic root is chosen once for the entire curve.
A separable ratio has charge at least −1. At all greater depths the order
K−r+w, after subtracting the even second denominator, is even. -/
def gain (j l : ℕ) (i b v K r e w G L : ℤ) : ℤ :=
  if l=0 then 80*K+137*r-46*w-57*e-80*G+80*L-256*v+576*i-288*b
  else if j=3 then 30*K+22*r-6*e-16*w-15*G+15*L-48*v+102*i-58*b+3*(G-G%16)
  else 50*K+50*r-22*e-10*w-49*G+50*L-120*v+125*i
variable {i b v K r e w G L a : ℤ} {j l : ℕ}

def Depth (l : ℕ) (G L t : ℤ) : Prop :=
  (l=1 → -2≤ L ∧ (L<0 → t%4=2)) ∧
  (2≤ l → 32∣G ∧ t%4=0 ∧ (0< G → -G≤8*L))

theorem zero (s : Site i b v K r e w)
    (upper : w ≤ r+i) (neg : w < 0 → -w ≤ K)
    (three : v=1 → 2 ≤ r ∧ w ≤ 0 ∧ (w<0 → 1-w ≤ K))
    (log : -(K-r+w) ≤ L ∨ K-r+w ≤ L)
    (sep : l=0 → -1≤ L) (par : l≠0 → (K-r+w)%2=0)
    (depth : Depth l 0 L (K-r+w)) :
    0 ≤ gain j l i b v K r e w 0 L := by
  rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k,so⟩
  have iu : i≤1 := by omega
  unfold gain
  split
  · rename_i h0
    have sl := sep h0
    by_cases hv : v=1 <;> by_cases hw : w<0 <;> interval_cases i <;> interval_cases e <;> by_cases hw0 : K≤0 <;> omega
  · rename_i h0
    have pl := par h0
    split
    · norm_num
      by_cases hv : v=1 <;> by_cases hw : w<0 <;> interval_cases i <;> interval_cases e <;> by_cases hk : K≤0 <;> omega
    · by_cases h1 : l=1
      · obtain ⟨hl,ht⟩ := depth.1 h1
        by_cases hv : v=1 <;> by_cases hw : w<0 <;> interval_cases i <;> interval_cases e <;> by_cases hw0 : K≤0 <;> omega
      · have ht := (depth.2 (by omega)).2.1
        by_cases hv : v=1 <;> by_cases hw : w<0 <;> interval_cases i <;> interval_cases e <;> by_cases hw0 : K≤0 <;> omega

theorem far (s : Site i b v K r e w) (g8 : 8 ≤ G)
    (far : G ≤ r) (log : -G ≤ 4*L) (gdiv : 8 ∣ G)
    (wu : w ≤ 2*r+i) (sep : l=0 → -1≤ L) (depth : Depth l G L (K-r+w))
    (j16 : j≠3 → 16 ∣ G)
    (wide : l≠0 → j≠3 → 5*G≤4*r ∨ 2*G≤ w+r) :
    0 ≤ gain j l i b v K r e w G L := by
  rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k,so⟩
  have iu : i≤1 := by omega
  unfold gain
  split
  · rename_i h0
    have := sep h0
    omega
  · rename_i hl
    split
    · have c : 0 ≤ G-G%16 := by omega
      omega
    · rename_i hj
      have div := j16 hj
      have big : 16 ≤ G := by omega
      have hh : -G≤8*L := by
        by_cases h1 : l=1
        · have := (depth.1 h1).1
          omega
        · exact (depth.2 (by omega)).2.2 (by omega)
      rcases wide hl hj with wide | wide <;> omega

theorem near (s : Site i b v K r e w) (three : v=1 → 2 ≤ r)
    (unit : K=r-w) (log : G-L ≤ r+i)
    (g8 : 8 ≤ G) (gdiv : 8 ∣ G) (ve : v=1 → e=1) (j16 : j≠3 → 16 ∣ G) :
    0 ≤ gain j l i b v K r e w G L := by
  rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k,so⟩
  have iu : i≤1 := by omega
  unfold gain
  split
  · by_cases hv : v=1 <;> interval_cases i <;> interval_cases e <;> by_cases hr : r≤1 <;> omega
  split
  · have c : 0 ≤ G-G%16 := by omega
    by_cases hv : v=1
    · have h3 := three hv
      have h4 := ve hv
      have h5 : 3≤ r := by omega
      have h6 : 3≤ K := by omega
      omega
    · by_cases rr:r≤1
      · clear * - rn ii iu bi bn vn iv en eu er so unit log c rr
        interval_cases r <;> interval_cases i <;> interval_cases b <;> interval_cases e <;> omega
      have hmain : 0≤19*r-18*e+40*v+123*i-128*b := by omega
      linarith only [hmain,log,unit,so,c]
  · rename_i hj
    have big : 16 ≤ G := by omega
    by_cases hv : v=1
    · have h3 := three hv
      have h4 := ve hv
      have h5 : 3≤ r := by omega
      have h6 : 3≤ K := by omega
      omega
    · by_cases hk : K≤0 <;> interval_cases i <;> interval_cases e <;> omega

private theorem active48
    (ii:0≤ i) (bi:b≤ i) (bn:0≤ b) (vn:0≤ v) (iv:i+v≤1) (en:0≤ e) (eu:e≤1)
    (er:(r-e)%2=0) (so:4*v-3*i+b≤2*K-w) (g8:8≤ G) (gdiv:8∣G)
    (wl:2*G≤ w+r) (wu:w≤2*r+i-4*v)
    (pay:5*w≤4*G+4*r-2*e+5*i+2)
    (ls:-2≤ L) (mod:L<0 → (K-r+w)%4=2) :
    0≤30*K+22*r-6*e-16*w-15*G+15*L-48*v+102*i-58*b+3*(G-G%16) := by
  have core : 20*r-6*e+16*v+56*i-43*b-12*G+15*L-3*(G%16) ≤
      30*K+22*r-6*e-16*w-15*G+15*L-48*v+102*i-58*b+3*(G-G%16) := by
    linarith only [wu,so]
  have gg : G%16≤8 := by omega
  by_contra! neg
  have restrict : 20*r+13*i+16*v < 6*e+12*G-15*L+3*(G%16) := by
    linarith only [neg,core,bi]
  have rg:2*G-i+4*v≤3*r:=by linarith only [wl,wu]
  have live : G=8 ∧ (r=5 ∨ r=6 ∨ r=7) ∨ G=16 ∧ r=11 ∨ G=24 ∧ (r=16 ∨ r=17) := by
    clear * - rg restrict ls gg ii vn eu gdiv g8 iv
    have lt : G<48 := by linarith
    have cs : G=8 ∨ G=16 ∨ G=24 ∨ G=32 ∨ G=40 := by omega
    rcases cs with rfl|rfl|rfl|rfl|rfl <;> norm_num at * <;> omega
  have vu : v=0 := by
    clear * - rg live vn iv restrict eu ls ii
    rcases live with ⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩ <;> omega
  subst v
  clear * - live ii bi bn iv en eu er so wl wu pay ls mod neg
  have ib : i=0 ∧ b=0 ∨ i=1 ∧ b=0 ∨ i=1 ∧ b=1 := by omega
  clear ii bi bn iv
  rcases live with ⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩ <;>
    rcases ib with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num at * <;> by_cases lp:L<0
  all_goals first | omega | have hm := mod lp; first | omega | have wlo : 9 ≤ w := by omega
  all_goals
    have whi : w ≤ 35 := by omega
    interval_cases w <;> omega

theorem mainCase (s : Site i b v K r e w) (g8 : 8 ≤ G)
    (an : 0 ≤ a) (three : v=1 → a=1)
    (we : w=2*G+a-r) (wu : w≤2*r+i-4*v) (pay : 5*w≤4*G+4*r-2*e+5*i+2)
    (badLog : 24*L < -G →
        (8*L = -G ∧ G%3 ≠ 0 ∧ (8*(K-r+w) ≤ 9*G ∨ 11*G ≤ 8*(K-r+w))) ∨
        (16*L = -G ∧ G%3 ≠ 0 ∧ (16*(K-r+w) ≤ 21*G ∨ 23*G ≤ 16*(K-r+w))) ∨
        (L = -2 ∧ (G=8 ∨ G=16 ∨ G=24 ∨ G=32 ∨ G=40) ∧ (K-r+w)%4 = 2))
    (sep : l=0 → -1≤ L) (gdiv : 8 ∣ G) (depth : Depth l G L (K-r+w))
    (jl : j=3 → l=0 ∨ l=1) (j16 : j≠3 → 16 ∣ G) :
    0 ≤ gain j l i b v K r e w G L := by
  let D := 3*r-2*G
  have dl : a-i+4*v ≤ D := by dsimp [D]; omega
  have au : 5*a ≤ 3*D-2*e+5*i+2 := by dsimp [D]; omega
  have pe : (D-e)%2=0 := by have := s.er; dsimp [D]; omega
  rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k,so⟩
  have iu : i≤1 := by omega
  unfold gain
  split
  · rename_i hh
    have ls := sep hh
    let row := 80*K+137*r-46*w-57*e-80*G+80*L-256*v+576*i-288*b
    change 0 ≤ row
    have core : 10*G+143*D-18*a-171*e-288*v+1368*i-744*b-240 ≤ 3*row := by
      unfold row D
      linarith only [so,we,ls]
    by_cases ok : 0 ≤ row
    · exact ok
    have bd : i=0 ∧ v=0 ∧ (D=0 ∨ D=1) := by
      clear * - core ok dl pe an ii vn bn bi eu en g8 iv iu
      clear_value D row
      have vv : v=0 ∨ v=1 := by omega
      rcases vv with vv|vv <;> interval_cases i <;> interval_cases e <;> omega
    rcases bd with ⟨i0,v0,hD|hD⟩
    · have lo : 24≤ G := by unfold D at hD; omega
      omega
    · have he : e=1 := by omega
      have ha : a=0 := by omega
      have lo : 16≤ G := by unfold D at hD; omega
      have hw : w+1≤2*K := by omega
      unfold row D at *
      omega
  · rename_i hl
    split
    · rename_i hj
      have h1 : l=1 := (jl hj).resolve_left hl
      obtain ⟨ls,mod⟩ := depth.1 h1
      exact active48 ii bi bn vn iv en eu er so g8 gdiv (by omega) wu pay ls mod
    · rename_i hj
      by_cases h1 : l=1
      · have div := j16 hj
        have big : 16≤ G := by omega
        obtain ⟨lo,parity⟩ := depth.1 h1
        by_cases h16 : G=16
        · by_cases hj : 12≤ r
          · omega
          have r11 : r=11 := by omega
          by_cases hL : L<0
          · have := parity hL
            have hi : a≤2 := by omega
            interval_cases i <;> interval_cases a <;> omega
          · omega
        have big' : 32≤ G := by omega
        linarith only [big',lo,so,we,wu,an,ii,eu,bn,vn]
      have h2 : 2≤ l := by omega
      obtain ⟨d,mod,lg⟩ := depth.2 (by omega)
      have big : 32≤ G := by omega
      by_cases hl : -G≤16*L
      · linarith only [big,hl,so,we,wu,an,ii,eu,bn,vn]
      rcases badLog (by omega) with ⟨ls,_,low|high⟩ | ⟨ls,_,_⟩ | ⟨_,_,km⟩
      · linarith only [big,low,ls,so,we,wu,an,ii,eu,bn,vn]
      · by_cases hv : v=1
        · have := three hv
          linarith only [big,high,ls,we,wu,ii,eu,this,hv]
        · have vz : v=0 := by omega
          by_cases wide : 160 ≤ G
          · linarith only [wide,high,ls,we,pay,wu,en,eu,ii,vz]
          · have hG : G=32 ∨ G=64 ∨ G=96 ∨ G=128 := by omega
            rcases hG with hG|hG|hG|hG <;> interval_cases i <;> interval_cases e <;> omega
      · omega
      · omega

-- Residual III at G=8. The fourth-power congruence is essential.
theorem fourthEight (s : Site i b v K r e w) (an : 0≤ a) (three : v=1 → a=1)
    (we : w=16+a-r) (wu : w≤2*r+i-4*v) (pay : 5*w≤32+4*r-2*e+5*i+2)
    (km : (K-r+w)%4=0) :
    44*v-50*i ≤ 20*K+15*r-20*w-5*e := by
  rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k,so⟩
  by_cases large : 11 ≤ r
  · linarith only [so,ii,bn,eu,pay,large,iv]
  have lo : 5 ≤ r := by omega
  have hi : r ≤ 10 := by omega
  have aHi : a ≤ 9 := by omega
  have i01 : i=0 ∨ i=1 := by omega
  have v01 : v=0 ∨ v=1 := by omega
  rcases i01 with rfl | rfl <;> rcases v01 with rfl | rfl <;>
  interval_cases r <;> interval_cases a <;>
    (have hw : w = 16 + _ - _ := we
     subst w
     omega)

theorem pow_two_mod_three (j : ℕ) : ((2 : ℤ)^j) % 3 ≠ 0 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, Int.mul_emod]
    have small : (2 : ℤ)^j % 3 = 1 ∨ (2 : ℤ)^j % 3 = 2 := by omega
    rcases small with h | h <;> rw [h] <;> decide

/-- The only negative logarithmic orders which require the hard-case residues. -/
theorem bad_log_of_powers (j l : ℕ) (G h u d : ℤ)
    (j3 : 3 ≤ j) (hl : l + 3 ≤ j ∨ (j = 3 ∧ l = 1))
    (he : h = (2 : ℤ)^l) (hg : (2 : ℤ)^j ∣ G) (g8 : 8 ≤ G)
    (dl : -(u % 2) ≤ d) (bad : 24 * (h * d) < -G) :
    (8*(h*d) = -G ∧ G%3 ≠ 0 ∧ (8*(h*u) ≤ 9*G ∨ 11*G ≤ 8*(h*u))) ∨
      (16*(h*d) = -G ∧ G%3 ≠ 0 ∧ (16*(h*u) ≤ 21*G ∨ 23*G ≤ 16*(h*u))) ∨
      (h*d = -2 ∧ (G=8 ∨ G=16 ∨ G=24 ∨ G=32 ∨ G=40) ∧ (h*u)%4 = 2) := by
  have hp : 0 < h := by rw [he]; positivity
  have dn : d < 0 := by
    by_contra! d0
    have pp := mul_nonneg hp.le d0
    omega
  have de : d = -1 := by omega
  have odd : u % 2 = 1 := by omega
  rw [de, mul_neg_one] at bad ⊢
  rcases hl with hl | ⟨rfl, rfl⟩
  · obtain ⟨q, hq⟩ := hg
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
    have size : (2 : ℤ)^(l+3+k) = 8*h*((2 : ℤ)^k) := by
      rw [he, pow_add, pow_add]
      norm_num
      <;> ring
    rw [size] at hq
    have qeq : (2 : ℤ)^k * q = 1 ∨ (2 : ℤ)^k * q = 2 := by
      have eq : G = (8*h)*((2 : ℤ)^k*q) := by rw [hq]; ring
      have lo : 1 ≤ (2 : ℤ)^k*q := by
        by_contra! hn
        rw [eq] at g8
        have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 8*h by positivity) (show (2 : ℤ)^k*q ≤ 0 by omega)
        omega
      have hi : (2 : ℤ)^k*q < 3 := by
        by_contra! hn
        have hh := mul_le_mul_of_nonneg_left hn (show 0 ≤ 8*h by positivity)
        omega
      omega
    have branches : G=8*h ∨ G=16*h := by
      have eq : G = (8*h)*((2 : ℤ)^k*q) := by rw [hq]; ring
      rcases qeq with hx|hx <;> rw [hx] at eq <;> omega
    rcases branches with gEq|gEq
    · have gmod : G % 3 ≠ 0 := by
        rw [gEq, he, show (8 : ℤ)=2^3 by decide, ← pow_add]
        exact pow_two_mod_three _
      refine Or.inl ⟨by omega, gmod, ?_⟩
      rw [gEq]
      have hu : u ≤ 9 ∨ 11 ≤ u := by omega
      rcases hu with hu | hu
      · left; nlinarith only [mul_le_mul_of_nonneg_left hu hp.le]
      · right; nlinarith only [mul_le_mul_of_nonneg_left hu hp.le]
    · have gmod : G % 3 ≠ 0 := by
        rw [gEq, he, show (16 : ℤ)=2^4 by decide, ← pow_add]
        exact pow_two_mod_three _
      refine Or.inr (Or.inl ⟨by omega, gmod, ?_⟩)
      rw [gEq]
      have hu : u ≤ 21 ∨ 23 ≤ u := by omega
      rcases hu with hu | hu
      · left; nlinarith only [mul_le_mul_of_nonneg_left hu hp.le]
      · right; nlinarith only [mul_le_mul_of_nonneg_left hu hp.le]
  · norm_num at he hg
    subst h
    exact Or.inr (Or.inr (by omega))

/-- Round the near-place error order down to an even integer before scaling. -/
theorem near_log_bound {h t C G a w r i d1 L : ℤ}
    (hp : 0 < h) (gdiv : 2*h ∣ G) (hc : 2*C ≤ r+i)
    (cn : 0 ≤ C) (d1n : 0 ≤ d1) (an : 0 ≤ a) (hw : w-G+h ≤ i)
    (log : h*(t-t%2) ≤ L)
    (order : min (a+2*G-w-r) (G+d1-C) ≤ h*t) :
    G-L ≤ r+i := by
  have loss := mul_le_mul_of_nonneg_left (show t%2 ≤ 1 by omega) hp.le
  rw [mul_sub] at log
  rw [mul_one] at loss
  have ht : h*t-h ≤ L := by linarith only [log, loss]
  rcases min_cases (a+2*G-w-r) (G+d1-C) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin] at order
    linarith only [order, ht, hw, an]
  · rw [hmin] at order
    by_cases ch : h ≤ C
    · linarith only [order, ht, hc, d1n, ch]
    · obtain ⟨k, ke⟩ := gdiv
      have te : 2*k ≤ t := by
        by_contra! lt
        have hh := mul_le_mul_of_nonneg_left (show t ≤ 2*k-1 by omega) hp.le
        rw [mul_sub, mul_one] at hh
        have ee : h*(2*k) = G := by rw [ke]; ring
        omega
      have te' : 2*k ≤ t-t%2 := by omega
      have hh := mul_le_mul_of_nonneg_left te' hp.le
      rw [mul_sub] at hh
      have ee : h*(2*k)=G := by rw [ke]; ring
      linarith only [hh, log, ee, hc, cn]


theorem scale_dvd (j l : ℕ) (hl : l+3 ≤ j ∨ (j=3 ∧ l=1)) :
    4*(2:ℤ)^l ∣ (2:ℤ)^j := by
  have h : l+2 ≤ j := by omega
  rw [← show (2:ℤ)^2=4 by decide, ← pow_add, add_comm 2 l]
  exact pow_dvd_pow _ h

theorem depth_of_log (j l : ℕ) (G h u d z t : ℤ)
    (hl : l+3 ≤ j ∨ (j=3 ∧ l=1)) (he : h=(2:ℤ)^l)
    (gd : (2:ℤ)^j ∣ G) (zd : (2:ℤ)^j ∣ z) (ord : h*u=z+t)
    (lo : -(u%2)≤ d) : Depth l G (h*d) t := by
  constructor
  · intro l1
    have d4 : (4:ℤ) ∣ z :=
      dvd_trans (show (2:ℤ)^2 ∣ (2:ℤ)^j from pow_dvd_pow _ (by omega)) zd
    rw [l1] at he
    norm_num at he
    subst h
    omega
  · intro l2
    have jl : l+3≤ j := by omega
    have d32 : (32:ℤ) ∣ G :=
      dvd_trans (show (2:ℤ)^5 ∣ (2:ℤ)^j from pow_dvd_pow _ (by omega)) gd
    have d4 : (4:ℤ) ∣ z :=
      dvd_trans (show (2:ℤ)^2 ∣ (2:ℤ)^j from pow_dvd_pow _ (by omega)) zd
    have d4' : (4:ℤ) ∣ h*u := dvd_mul_of_dvd_left
      (show (4:ℤ) ∣ h by rw [he]; exact pow_dvd_pow 2 l2) _
    refine ⟨d32,by omega,?_⟩
    intro gp
    have div : 8*h ∣ G := by
      rw [he,show (8:ℤ)=2^3 by decide,←pow_add,add_comm]
      exact dvd_trans (pow_dvd_pow _ jl) gd
    have large := Int.le_of_dvd gp div
    have dp : -1 ≤ d := by omega
    have hp : 0 < h := by rw [he]; positivity
    linarith only [large,mul_le_mul_of_nonneg_left dp hp.le]

theorem away_log_bound {h z u y d : ℤ} (hp : 0 < h) (zd : 2*h ∣ z)
    (ordEq : h*u=z+y) (log : -(u%2) ≤ d) :
    -y ≤ h*d ∨ y ≤ h*d := by
  obtain ⟨k, ke⟩ := zd
  have dy : y = h*(u-2*k) := by rw [mul_sub, ← mul_assoc, show h*2=2*h by ring, ← ke]; omega
  have hn : -h ≤ h*d := by
    have d1 : -1 ≤ d := by omega
    simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left d1 hp.le
  by_cases even : u%2=0
  · have d0 : 0 ≤ d := by omega
    have hh := mul_nonneg hp.le d0
    omega
  · by_cases low : u-2*k ≤ -1
    · right
      have hh := mul_le_mul_of_nonneg_left low hp.le
      rw [mul_neg_one, ← dy] at hh
      omega
    · left
      have high : 1 ≤ u-2*k := by omega
      have hh := mul_le_mul_of_nonneg_left high hp.le
      rw [mul_one, ← dy] at hh
      omega

end AstraLog6430
end UnitOfAlphaTerminalLogArithmetic6430

-- Source unit AlphaFinalCut40.lean
section UnitOfAlphaFinalCut40
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open BetaKernel.Table B6430Wall1R
set_option autoImplicit false
set_option maxHeartbeats 41000000
set_option maxRecDepth 8000

def wall1RowII48 (x : ℕ → ℚ) : Prop :=
  104*524288 - 8*x 14 + 44*(qDegree x-524288) ≤
    32*x 10 + 116*uDegree x - 57*yDegree x + 212*(x 4+x 5) - 204*x 6

def smallRow47 (x : ℕ → ℚ) (z : ℚ) : Prop :=
  32*(1048576+x 13-x 11)+12*x 17+16*x 15+20*z ≤
    44*x 10+176*(x 4+x 5)-80*x 6+20*x 8+10*(x 18-x 19)+5*(x 15-2*x 19)+20*x 19

/-- The small and Hasse-flat certificates use the same geometric projection. -/
theorem complementary_cut {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 300469000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301644000+1142*x 6)
    (cases : (smallRow x ∧ smallRow47 x z) ∨ wall1RowII48 x) :
    terminalPrices x z := by
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  have r : 524288+4*x 6-x 14-x 10-3*(x 4+x 5) ≤ 0 := by linarith only [s, p14, n1]
  have hzt : z ≤ x 1 := hz.trans p9
  unfold terminalPrices directObjective leadingObjective evenObjective47
  rcases cases with sm|rii
  · left
    obtain ⟨sm, sm47⟩ := sm
    unfold smallRow at sm
    unfold smallRow47 at sm47
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,sm,sm47,hz,hzt,short39,tight42]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,sm,sm47,hz,hzt,short39,tight42]
  · left
    unfold wall1RowII48 qDegree uDegree yDegree at rii
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,rii,hz,hzt,short39,tight42]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,rii,hz,hzt,short39,tight42]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfAlphaFinalCut40
