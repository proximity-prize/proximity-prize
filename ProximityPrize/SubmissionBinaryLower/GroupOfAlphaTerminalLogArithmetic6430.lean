import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

-- Source unit GEnvelope45.lean
section UnitOfGEnvelope45
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false

inductive Grows45 (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop where
  | low0 (b0 : 4*zDen+32 ≤ degY)
      (row : 580*524288+332*zDen+154*degY+1164*nThree+1324*nOne ≤ 240*degK+516*degU+292*degR+2608*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | low1 (b0 : 4*zDen+32 ≤ degY)
      (row : 568*524288+432*zDen+176*degY+1164*nThree+1324*nOne ≤ 240*degK+508*degU+304*degR+2608*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | skip (b0 : 4*zDen+64 ≤ degY)
      (row : 572*524288-32*zDen+300*degY+1164*nThree ≤ 194*degK+600*degU+444*degR+1312*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | P4316ZOpenm0 (b0 : 4*zDen+32 ≤ degY)
      (row : 1189089024+1424*zDen+1006*degY+4684*nThree+5192*nOne ≤ 822*degK+2312*degU+580*degR+10388*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g0m0 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 444679378432+273996*zDen+346373*degY+1770984*nThree+1941420*nOne ≤ 326100*degK+830532*degU+404928*degR+3883560*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g0m1 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 444679378432-328212*zDen+346373*degY+1770984*nThree+1941420*nOne ≤ 476652*degK+529428*degU+103824*degR+3883560*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g1m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 28554916096+12916*zDen+88413*degY+142000*nThree+129428*nOne ≤ 21650*degK+55512*degU+24952*degR+207856*nLow)
      (row2 : 57258688768+20452*zDen+175410*degY+219400*nThree+238288*nOne ≤ 42418*degK+112800*degU+53448*degR+476572*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g1m1 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 28554916096-34316*zDen+88413*degY+142000*nThree+129428*nOne ≤ 33458*degK+31896*degU+1336*degR+207856*nLow)
      (row2 : 57258688768-79100*zDen+175410*degY+219400*nThree+238288*nOne ≤ 67306*degK+63024*degU+3672*degR+476572*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g2m0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 88454650368+35100*zDen+76141*degY+592800*nThree+388284*nOne ≤ 63246*degK+170280*degU+85524*degR+605136*nLow)
      (row2 : 443571500544+154332*zDen+376766*degY+1645500*nThree+1787160*nOne ≤ 325590*degK+831192*degU+418056*degR+3574392*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g2m1 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 88454650368-106884*zDen+76141*degY+592800*nThree+388284*nOne ≤ 98742*degK+99288*degU+14532*degR+605136*nLow)
      (row2 : 443571500544-583236*zDen+376766*degY+1645500*nThree+1787160*nOne ≤ 509982*degK+462408*degU+49272*degR+3574392*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g3m0 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 28909408256+12500*zDen+88140*degY+197600*nThree+129428*nOne ≤ 20890*degK+57264*degU+27244*degR+201832*nLow)
      (row2 : 58039018496+22980*zDen+175670*degY+219400*nThree+238288*nOne ≤ 43008*degK+111708*degU+53204*degR+476660*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g3m1 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 28909408256-34348*zDen+88140*degY+197600*nThree+129428*nOne ≤ 32602*degK+33840*degU+3820*degR+201832*nLow)
      (row2 : 58039018496-74460*zDen+175670*degY+219400*nThree+238288*nOne ≤ 67368*degK+62988*degU+4484*degR+476660*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g4m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 5874804080800+2142800*zDen+2504852*degY+39520000*nThree+25885600*nOne ≤ 4361200*degK+11062000*degU+5412400*degR+40342400*nLow)
      (row2 : 5912807045600+2421600*zDen+4911116*degY+21940000*nThree+23828800*nOne ≤ 4361000*degK+11050400*degU+5380400*degR+47666000*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g4m1 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 5874804080800-7754800*zDen+2504852*degY+39520000*nThree+25885600*nOne ≤ 6835600*degK+6113200*degU+463600*degR+40342400*nLow)
      (row2 : 5912807045600-7168800*zDen+4911116*degY+21940000*nThree+23828800*nOne ≤ 6758600*degK+6255200*degU+585200*degR+47666000*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g5m0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 29020726784+11148*zDen+87749*degY+197600*nThree+129428*nOne ≤ 21698*degK+55528*degU+26428*degR+201712*nLow)
      (row2 : 58582557696+24140*zDen+175701*degY+219400*nThree+238288*nOne ≤ 43250*degK+111136*degU+53352*degR+476572*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g5m1 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 29020726784-38100*zDen+87749*degY+197600*nThree+129428*nOne ≤ 34010*degK+30904*degU+1804*degR+201712*nLow)
      (row2 : 58582557696-72148*zDen+175701*degY+219400*nThree+238288*nOne ≤ 67322*degK+62992*degU+5208*degR+476572*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g6m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 29511638048+11512*zDen+87606*degY+197600*nThree+129428*nOne ≤ 21768*degK+55388*degU+27024*degR+201712*nLow)
      (row2 : 59069540540+23200*zDen+175234*degY+219400*nThree+238288*nOne ≤ 43490*degK+110688*degU+54048*degR+476604*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g6m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 29511638048-37064*zDen+87606*degY+197600*nThree+129428*nOne ≤ 33912*degK+31100*degU+2736*degR+201712*nLow)
      (row2 : 59069540540-73856*zDen+175234*degY+219400*nThree+238288*nOne ≤ 67754*degK+62160*degU+5520*degR+476604*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g7m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 29499748864+11768*zDen+87668*degY+197600*nThree+129428*nOne ≤ 21664*degK+55540*degU+27112*degR+201656*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g7m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 29499748864-36520*zDen+87668*degY+197600*nThree+129428*nOne ≤ 33736*degK+31396*degU+2968*degR+201656*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g8m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 29454975872+11768*zDen+87668*degY+197600*nThree+129428*nOne ≤ 21664*degK+55540*degU+27112*degR+201656*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g8m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 29454975872-36520*zDen+87668*degY+197600*nThree+129428*nOne ≤ 33736*degK+31396*degU+2968*degR+201656*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g9m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 29404097472+11768*zDen+87668*degY+197600*nThree+129428*nOne ≤ 21664*degK+55540*degU+27112*degR+201656*nLow)
      (row2 : 58881405312+24804*zDen+175659*degY+219400*nThree+238288*nOne ≤ 43336*degK+110996*degU+53812*degR+476604*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g9m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 29404097472-36520*zDen+87668*degY+197600*nThree+129428*nOne ≤ 33736*degK+31396*degU+2968*degR+201656*nLow)
      (row2 : 58881405312-70716*zDen+175659*degY+219400*nThree+238288*nOne ≤ 67216*degK+63236*degU+6052*degR+476604*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g10m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 29312516352+11768*zDen+87668*degY+197600*nThree+129428*nOne ≤ 21664*degK+55540*degU+27112*degR+201656*nLow)
      (row2 : 58768399872+24804*zDen+175659*degY+219400*nThree+238288*nOne ≤ 43336*degK+110996*degU+53812*degR+476604*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g10m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 29312516352-36520*zDen+87668*degY+197600*nThree+129428*nOne ≤ 33736*degK+31396*degU+2968*degR+201656*nLow)
      (row2 : 58768399872-70716*zDen+175659*degY+219400*nThree+238288*nOne ≤ 67216*degK+63236*degU+6052*degR+476604*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g11m0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 29323094016+12068*zDen+87835*degY+189824*nThree+129428*nOne ≤ 21622*degK+55624*degU+26776*degR+207256*nLow)
      (row2 : 58782542848+25140*zDen+175856*degY+219400*nThree+238288*nOne ≤ 43256*degK+111100*degU+53420*degR+476548*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g11m1 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 29323094016-36028*zDen+87835*degY+189824*nThree+129428*nOne ≤ 33646*degK+31576*degU+2728*degR+207256*nLow)
      (row2 : 58782542848-70188*zDen+175856*degY+219400*nThree+238288*nOne ≤ 67088*degK+63436*degU+5756*degR+476548*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g12m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 29501926432+12404*zDen+87834*degY+197600*nThree+129428*nOne ≤ 21748*degK+55372*degU+26776*degR+201656*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g12m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 29501926432-35404*zDen+87834*degY+197600*nThree+129428*nOne ≤ 33700*degK+31468*degU+2872*degR+201656*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g13m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 29451538432+12404*zDen+87834*degY+197600*nThree+129428*nOne ≤ 21748*degK+55372*degU+26776*degR+201656*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g13m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 29451538432-35404*zDen+87834*degY+197600*nThree+129428*nOne ≤ 33700*degK+31468*degU+2872*degR+201656*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g14m0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 29452983328+11908*zDen+87734*degY+197600*nThree+129428*nOne ≤ 21744*degK+55348*degU+26824*degR+201624*nLow)
      (row2 : 29453040332+11908*zDen+87734*degY+109700*nThree+119144*nOne ≤ 21744*degK+55348*degU+26824*degR+238304*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g14m1 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 29452983328-36476*zDen+87734*degY+197600*nThree+129428*nOne ≤ 33840*degK+31156*degU+2632*degR+201624*nLow)
      (row2 : 29453040332-36476*zDen+87734*degY+109700*nThree+119144*nOne ≤ 33840*degK+31156*degU+2632*degR+238304*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g15m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 29304926208+11792*zDen+87775*degY+197600*nThree+129428*nOne ≤ 21714*degK+55496*degU+26708*degR+201712*nLow)
      (row2 : 29365751808+11924*zDen+87779*degY+109700*nThree+119144*nOne ≤ 21718*degK+55432*degU+26748*degR+238336*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g15m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 29304926208-36688*zDen+87775*degY+197600*nThree+129428*nOne ≤ 33834*degK+31256*degU+2468*degR+201712*nLow)
      (row2 : 29365751808-36460*zDen+87779*degY+109700*nThree+119144*nOne ≤ 33814*degK+31240*degU+2556*degR+238336*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree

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
      (row : 1189089024+1424*zDen+1006*degY+4684*nThree+5192*nOne ≤ 822*degK+2312*degU+580*degR+10388*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p0m0 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 89169374080+75888*zDen+66566*degY+354192*nThree+388284*nOne ≤ 67710*degK+161712*degU+56172*degR+777288*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p0m1 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 89169374080+37488*zDen+66566*degY+354192*nThree+388284*nOne ≤ 77310*degK+142512*degU+36972*degR+777288*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p1m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 86061019648+44388*zDen+266460*degY+354196*nThree+388284*nOne ≤ 63400*degK+169732*degU+54584*degR+776696*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p1m1 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 86061019648-1244*zDen+266460*degY+354196*nThree+388284*nOne ≤ 74808*degK+146916*degU+31768*degR+776696*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p2m0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 267064075008+146460*zDen+204763*degY+1062588*nThree+1164852*nOne ≤ 203220*degK+482964*degU+160680*degR+2329896*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p2m1 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 267064075008+6300*zDen+204763*degY+1062588*nThree+1164852*nOne ≤ 238260*degK+412884*degU+90600*degR+2329896*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p3m0 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 145511692288+74440*zDen+443225*degY+590328*nThree+647140*nOne ≤ 112086*degK+269960*degU+82512*degR+1294408*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p3m1 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 145511692288-2936*zDen+443225*degY+590328*nThree+647140*nOne ≤ 131430*degK+231272*degU+43824*degR+1294408*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p4m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 5929559880000+3280800*zDen+4514736*degY+23613200*nThree+25885600*nOne ≤ 4544800*degK+10672400*degU+3390000*degR+51772800*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p4m1 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 5929559880000+215200*zDen+4514736*degY+23613200*nThree+25885600*nOne ≤ 5311200*degK+9139600*degU+1857200*degR+51772800*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p5m0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 88041519616+46632*zDen+266077*degY+354196*nThree+388284*nOne ≤ 67326*degK+161816*degU+50664*degR+776632*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p5m1 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 88041519616+424*zDen+266077*degY+354196*nThree+388284*nOne ≤ 78878*degK+138712*degU+27560*degR+776632*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p6m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 148174600136+78680*zDen+443016*degY+590328*nThree+647140*nOne ≤ 113822*degK+266488*degU+84232*degR+1294408*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p6m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 148174600136+984*zDen+443016*degY+590328*nThree+647140*nOne ≤ 133246*degK+227640*degU+45384*degR+1294408*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p7m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 148053128192+78680*zDen+443016*degY+590328*nThree+647140*nOne ≤ 113822*degK+266488*degU+84232*degR+1294408*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p7m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 148053128192+984*zDen+443016*degY+590328*nThree+647140*nOne ≤ 133246*degK+227640*degU+45384*degR+1294408*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p8m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 147752236800+80196*zDen+443442*degY+590328*nThree+647140*nOne ≤ 113094*degK+268056*degU+85364*degR+1294520*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p8m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 147752236800+3140*zDen+443442*degY+590328*nThree+647140*nOne ≤ 132358*degK+229528*degU+46836*degR+1294520*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p9m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 147638784448+84116*zDen+444488*degY+590328*nThree+647140*nOne ≤ 112564*degK+269004*degU+85456*degR+1294408*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p9m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 147638784448+8660*zDen+444488*degY+590328*nThree+647140*nOne ≤ 131428*degK+231276*degU+47728*degR+1294408*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p10m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 147393365248+84116*zDen+444488*degY+590328*nThree+647140*nOne ≤ 112564*degK+269004*degU+85456*degR+1294408*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p10m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 147393365248+8660*zDen+444488*degY+590328*nThree+647140*nOne ≤ 131428*degK+231276*degU+47728*degR+1294408*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p11m0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 58952357888+33324*zDen+177821*degY+236132*nThree+258856*nOne ≤ 44970*degK+107728*degU+33868*degR+517776*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p11m1 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 58952357888+3180*zDen+177821*degY+236132*nThree+258856*nOne ≤ 52506*degK+92656*degU+18796*degR+517776*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p12m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 59171487808+33244*zDen+177697*degY+236132*nThree+258856*nOne ≤ 45212*degK+107308*degU+33932*degR+517840*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p12m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 59171487808+2908*zDen+177697*degY+236132*nThree+258856*nOne ≤ 52796*degK+92140*degU+18764*degR+517840*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p13m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 59070711808+33244*zDen+177697*degY+236132*nThree+258856*nOne ≤ 45212*degK+107308*degU+33932*degR+517840*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p13m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 59070711808+2908*zDen+177697*degY+236132*nThree+258856*nOne ≤ 52796*degK+92140*degU+18764*degR+517840*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p14m0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 88599890964+48200*zDen+266206*degY+354196*nThree+388284*nOne ≤ 67808*degK+160916*degU+50740*degR+776696*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p14m1 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 88599890964+2184*zDen+266206*degY+354196*nThree+388284*nOne ≤ 79312*degK+137908*degU+27732*degR+776696*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p15m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 88361291776+47760*zDen+266208*degY+354196*nThree+388284*nOne ≤ 67722*degK+161088*degU+50464*degR+776696*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p15m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 88361291776+1744*zDen+266208*degY+354196*nThree+388284*nOne ≤ 79226*degK+138080*degU+27456*degR+776696*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree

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
      (row : 1189089024+1424*zDen+1006*degY+4684*nThree+5192*nOne ≤ 822*degK+2312*degU+580*degR+10388*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e0m0 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 445912705920+538848*zDen+264825*degY+1770984*nThree+1941420*nOne ≤ 341496*degK+801420*degU+541992*degR+3885240*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e0m1 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 445912705920+239136*zDen+264825*degY+1770984*nThree+1941420*nOne ≤ 416424*degK+651564*degU+392136*degR+3885240*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e1m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 1425961406336+1866176*zDen+4577529*degY+5903300*nThree+6471400*nOne ≤ 1195154*degK+2550496*degU+1685348*degR+12943600*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e1m1 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 1425961406336+924928*zDen+4577529*degY+5903300*nThree+6471400*nOne ≤ 1430466*degK+2079872*degU+1214724*degR+12943600*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e2m0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 222175257086976+263183860*zDen+135368234*degY+885495000*nThree+970710000*nOne ≤ 169335770*degK+402329680*degU+272116100*degR+1941421200*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e2m1 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 222175257086976+93485940*zDen+135368234*degY+885495000*nThree+970710000*nOne ≤ 211760250*degK+317480720*degU+187267140*degR+1941421200*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e3m0 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 203662996992+253716*zDen+631342*degY+826460*nThree+905996*nOne ≤ 163368*degK+365108*degU+241124*degR+1812232*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e3m1 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 203662996992+98260*zDen+631342*degY+826460*nThree+905996*nOne ≤ 202232*degK+287380*degU+163396*degR+1812232*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e4m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 444518160384000+534258000*zDen+276165680*degY+1770990000*nThree+1941420000*nOne ≤ 331280400*degK+819679600*degU+538895200*degR+3883080000*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e4m1 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 444518160384000+139749200*zDen+276165680*degY+1770990000*nThree+1941420000*nOne ≤ 429907600*degK+622425200*degU+341640800*degR+3883080000*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e5m0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 5861123590144+7234348*zDen+17807756*degY+23613200*nThree+25885600*nOne ≤ 4357572*degK+11046060*degU+7144416*degR+51772400*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e5m1 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 5861123590144+2025004*zDen+17807756*degY+23613200*nThree+25885600*nOne ≤ 5659908*degK+8441388*degU+4539744*degR+51772400*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e6m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 295869630191696+355565308*zDen+885109214*degY+1180660000*nThree+1294280000*nOne ≤ 219579996*degK+548841212*degU+359600116*degR+2588561200*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e6m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 295869630191696+84453180*zDen+885109214*degY+1180660000*nThree+1294280000*nOne ≤ 287358028*degK+413285148*degU+224044052*degR+2588561200*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e7m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 1478144538624+1777324*zDen+4426657*degY+5903300*nThree+6471400*nOne ≤ 1099200*degK+2742404*degU+1797800*degR+12943600*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e7m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 1478144538624+426156*zDen+4426657*degY+5903300*nThree+6471400*nOne ≤ 1436992*degK+2066820*degU+1122216*degR+12943600*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e8m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 4428279412608+5352244*zDen+13315724*degY+17709900*nThree+19414200*nOne ≤ 3282452*degK+8255228*degU+5414292*degR+38828528*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e8m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 4428279412608+1427316*zDen+13315724*degY+17709900*nThree+19414200*nOne ≤ 4263684*degK+6292764*degU+3451828*degR+38828528*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e9m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 2948804496000+3567728*zDen+8877102*degY+11806600*nThree+12942800*nOne ≤ 2188480*degK+5503844*degU+3609528*degR+25886400*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e9m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 2948804496000+950960*zDen+8877102*degY+11806600*nThree+12942800*nOne ≤ 2842672*degK+4195460*degU+2301144*degR+25886400*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e10m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 20611062851584+25288320*zDen+62103604*degY+82646200*nThree+90599600*nOne ≤ 15391918*degK+38377368*degU+24759888*degR+181200400*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e10m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 20611062851584+6352704*zDen+62103604*degY+82646200*nThree+90599600*nOne ≤ 20125822*degK+28909560*degU+15292080*degR+181200400*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e11m0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 441398745088+539124*zDen+1333260*degY+1770988*nThree+1941420*nOne ≤ 328014*degK+826376*degU+537468*degR+3883240*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e11m1 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 441398745088+145780*zDen+1333260*degY+1770988*nThree+1941420*nOne ≤ 426350*degK+629704*degU+340796*degR+3883240*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e12m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 591378104956+715252*zDen+1772972*degY+2361320*nThree+2588560*nOne ≤ 442264*degK+1091876*degU+713192*degR+5177520*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e12m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 591378104956+179892*zDen+1772972*degY+2361320*nThree+2588560*nOne ≤ 576104*degK+824196*degU+445512*degR+5177520*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e13m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 590370343936+715252*zDen+1772972*degY+2361320*nThree+2588560*nOne ≤ 442264*degK+1091876*degU+713192*degR+5177520*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e13m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 590370343936+179892*zDen+1772972*degY+2361320*nThree+2588560*nOne ≤ 576104*degK+824196*degU+445512*degR+5177520*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e14m0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 2948870402624+3573660*zDen+8895710*degY+11806600*nThree+12942800*nOne ≤ 2220082*degK+5440640*degU+3581680*degR+25886400*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e14m1 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 2948870402624+1006172*zDen+8895710*degY+11806600*nThree+12942800*nOne ≤ 2861954*degK+4156896*degU+2297936*degR+25886400*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e15m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 882882807808+1074732*zDen+2659265*degY+3541980*nThree+3882840*nOne ≤ 660682*degK+1642768*degU+1068472*degR+7765808*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e15m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 882882807808+259820*zDen+2659265*degY+3541980*nThree+3882840*nOne ≤ 864410*degK+1235312*degU+661016*degR+7765808*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e16m0 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 44673248640+4404*zDen+35907*degY+177096*nThree+194136*nOne ≤ 37098*degK+74196*degU+17508*degR+388476*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e17m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 28877846016-13716*zDen+84197*degY+118064*nThree+129428*nOne ≤ 24704*degK+49408*degU+8284*degR+258872*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e18m0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 178055831808-49140*zDen+160357*degY+708396*nThree+776568*nOne ≤ 148296*degK+296592*degU+62076*degR+1553520*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e19m0 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 87487360768-29868*zDen+254640*degY+354196*nThree+388284*nOne ≤ 74104*degK+148208*degU+26100*degR+776584*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e20m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 1482459786400-390800*zDen+1332196*degY+5903200*nThree+6471200*nOne ≤ 1235200*degK+2470400*degU+483600*degR+12943600*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e21m0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 58779614720-18548*zDen+169867*degY+236132*nThree+258856*nOne ≤ 49432*degK+98864*degU+18308*degR+517840*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e22m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 59308503416-16368*zDen+170116*degY+236132*nThree+258856*nOne ≤ 49432*degK+98864*degU+19272*degR+517840*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e23m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 29619877376-8216*zDen+85058*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9636*degR+258984*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e24m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 59197267712-14652*zDen+170499*degY+236132*nThree+258856*nOne ≤ 49432*degK+98864*degU+19116*degR+517840*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e25m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 59142730112-14652*zDen+170499*degY+236132*nThree+258856*nOne ≤ 49432*degK+98864*degU+19116*degR+517840*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e26m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 59050899456-15076*zDen+170494*degY+236132*nThree+258856*nOne ≤ 49432*degK+98864*degU+18712*degR+517840*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e27m0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 29507623936-7600*zDen+85242*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9356*degR+258984*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e28m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 29615076384+7080*zDen+85243*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9560*degR+258984*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e29m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 29564688384+7080*zDen+85243*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9560*degR+258984*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e30m0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 29555610132-8152*zDen+85106*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9468*degR+258984*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e31m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 29508263936-8276*zDen+85097*degY+118064*nThree+129428*nOne ≤ 24704*degK+49408*degU+9324*degR+258872*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e32m0 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 268383812352+412284*zDen+143940*degY+1062588*nThree+1164852*nOne ≤ 207810*degK+475992*degU+183408*degR+2332104*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e32m1 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 268383812352+248316*zDen+143940*degY+1062588*nThree+1164852*nOne ≤ 248802*degK+394008*degU+101424*degR+2332104*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e33m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 28716374784+39184*zDen+92018*degY+118064*nThree+129428*nOne ≤ 22698*degK+53648*degU+25392*degR+259096*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e33m1 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 28716374784+20816*zDen+92018*degY+118064*nThree+129428*nOne ≤ 27290*degK+44464*degU+16208*degR+259096*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e34m0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 744656472064+1008760*zDen+359471*degY+2951640*nThree+3235700*nOne ≤ 581970*degK+1306720*degU+644340*degR+6472040*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e34m1 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 744656472064+551800*zDen+359471*degY+2951640*nThree+3235700*nOne ≤ 696210*degK+1078240*degU+415860*degR+6472040*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e35m0 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 58317729024+74748*zDen+184944*degY+236132*nThree+258856*nOne ≤ 46180*degK+105484*degU+61292*degR+517952*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e35m1 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 58317729024+46524*zDen+184944*degY+236132*nThree+258856*nOne ≤ 53236*degK+91372*degU+47180*degR+517952*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e36m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 1486452779504800+2088314000*zDen+740798904*degY+5903300000*nThree+6471400000*nOne ≤ 1165037800*degK+2610084800*degU+1161535200*degR+12942960000*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e36m1 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 1486452779504800+1144691600*zDen+740798904*degY+5903300000*nThree+6471400000*nOne ≤ 1400943400*degK+2138273600*degU+689724000*degR+12942960000*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e37m0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 14720259817984+20314976*zDen+45959452*degY+59033000*nThree+64714000*nOne ≤ 11669356*degK+26062892*degU+11950984*degR+129429600*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e37m1 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 14720259817984+11010912*zDen+45959452*degY+59033000*nThree+64714000*nOne ≤ 13995372*degK+21410860*degU+7298952*degR+129429600*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e38m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 444855204320+613692*zDen+1377252*degY+1770988*nThree+1941420*nOne ≤ 351268*degK+781868*degU+357384*degR+3885240*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e38m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 444855204320+331004*zDen+1377252*degY+1770988*nThree+1941420*nOne ≤ 421940*degK+640524*degU+216040*degR+3885240*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e39m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 444428692480+613692*zDen+1377252*degY+1770988*nThree+1941420*nOne ≤ 351268*degK+781868*degU+357384*degR+3885240*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e39m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 444428692480+331004*zDen+1377252*degY+1770988*nThree+1941420*nOne ≤ 421940*degK+640524*degU+216040*degR+3885240*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e40m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 207219380480+290196*zDen+642797*degY+826460*nThree+905996*nOne ≤ 162456*degK+367092*degU+162324*degR+1812392*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e40m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 207219380480+155796*zDen+642797*degY+826460*nThree+905996*nOne ≤ 196056*degK+299892*degU+95124*degR+1812392*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e41m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 206915665792+294472*zDen+643393*degY+826460*nThree+905996*nOne ≤ 161928*degK+368548*degU+156088*degR+1812792*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e41m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 206915665792+158728*zDen+643393*degY+826460*nThree+905996*nOne ≤ 195864*degK+300676*degU+88216*degR+1812792*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e42m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 147595313664+210468*zDen+459736*degY+590328*nThree+647140*nOne ≤ 115480*degK+263444*degU+110100*degR+1294680*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e42m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 147595313664+113252*zDen+459736*degY+590328*nThree+647140*nOne ≤ 139784*degK+214836*degU+61492*degR+1294680*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e43m0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 147594161152+210472*zDen+459752*degY+590328*nThree+647140*nOne ≤ 115472*degK+263460*degU+110008*degR+1294680*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e43m1 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 147594161152+113256*zDen+459752*degY+590328*nThree+647140*nOne ≤ 139776*degK+214852*degU+61400*degR+1294680*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e44m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 148178896032+209940*zDen+459520*degY+590328*nThree+647140*nOne ≤ 116056*degK+262292*degU+111720*degR+1294680*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e44m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 148178896032+113172*zDen+459520*degY+590328*nThree+647140*nOne ≤ 140248*degK+213908*degU+63336*degR+1294680*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e45m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 147926955008+209940*zDen+459520*degY+590328*nThree+647140*nOne ≤ 116056*degK+262292*degU+111720*degR+1294680*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e45m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 147926955008+113172*zDen+459520*degY+590328*nThree+647140*nOne ≤ 140248*degK+213908*degU+63336*degR+1294680*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e46m0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 207098127552+291568*zDen+643011*degY+826460*nThree+905996*nOne ≤ 162546*degK+366912*degU+158404*degR+1812392*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e46m1 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 207098127552+155824*zDen+643011*degY+826460*nThree+905996*nOne ≤ 196482*degK+299040*degU+90532*degR+1812392*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e47m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 206439899136+291040*zDen+643196*degY+826460*nThree+905996*nOne ≤ 162424*degK+367556*degU+157972*degR+1812792*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e47m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 206439899136+155296*zDen+643196*degY+826460*nThree+905996*nOne ≤ 196360*degK+299684*degU+90100*degR+1812792*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree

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

def Predicate32 (x : ℕ→ℚ) := x 11≤x 13+x 1-4
def Predicate33 (x : ℕ→ℚ) := x 11≤2*x 13+2*x 12-2
def ShiftedUpper (x : ℕ→ℚ) := Predicate32 x ∨ Predicate33 x

def Predicate34 (x : ℕ→ℚ) : Prop := x 11≤x 10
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
  284650 ≤ directObjective x z ∨ 281376 ≤ leadingObjective x z ∨ 277188 ≤ evenObjective47 x z

def qDegree (x : ℕ → ℚ) : ℚ := 524288+(x 18-x 19)/2
def uDegree (x : ℕ → ℚ) : ℚ := x 17+x 15-x 19
def yDegree (x : ℕ → ℚ) : ℚ := x 15-2*x 19

def sRow (x : ℕ → ℚ) : Prop :=
  4*x 6-2*x 5-3*x 4 ≤ x 10+x 14-qDegree x

def logRow (x : ℕ → ℚ) : Prop :=
  126*qDegree x-46*x 14-40*x 10-137*uDegree x+57*yDegree x-576*x 4-288*x 5+256*x 6 ≤ 0 ∨
  604*qDegree x-304*x 14-303*x 10-404*uDegree x+83*yDegree x-2010*x 4-1410*x 5+910*x 6-
    100*(qDegree x-524288) ≤ 0 ∨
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
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6)
    (log : logRow x) :
    terminalPrices x z := by
  unfold terminalPrices
  by_cases direct : 284650 ≤ directObjective x z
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

-- Source unit AlphaFinalCut40.lean
section UnitOfAlphaFinalCut40
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open BetaKernel.Table B6430Wall1R
set_option autoImplicit false
set_option maxHeartbeats 41000000
set_option maxRecDepth 8000

def smallRow47 (x : ℕ → ℚ) (z : ℚ) : Prop :=
  32*(1048576+x 13-x 11)+12*x 17+16*x 15+20*z ≤
    44*x 10+176*(x 4+x 5)-80*x 6+20*x 8+10*(x 18-x 19)+5*(x 15-2*x 19)+20*x 19

/-- The small and Hasse-flat certificates use the same geometric projection. -/
theorem complementary_cut {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6)
    (cases : (smallRow x ∧ smallRow47 x z) ∨ wall1RowII x) :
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
  · right
    left
    unfold wall1RowII qDegree uDegree yDegree at rii
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,rii,hz,hzt,short39,tight42]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,rii,hz,hzt,short39,tight42]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfAlphaFinalCut40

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
  else if j=3 then 303*K+202*r-54*e-152*w-150*G+150*L-455*v+1005*i-300*b+50*(G-G%16)
  else 50*K+50*r-22*e-10*w-49*G+50*L-120*v+125*i
variable {i b v K r e w G L a : ℤ} {j l : ℕ}

def Depth (l : ℕ) (G L t : ℤ) : Prop :=
  (l=1 → -2≤L ∧ (L<0 → t%4=2)) ∧
  (2≤l → 32∣G ∧ t%4=0 ∧ (0<G → -G≤8*L))

theorem zero (s : Site i b v K r e w)
    (upper : w ≤ r+i) (neg : w < 0 → -w ≤ K)
    (three : v=1 → 2 ≤ r ∧ w ≤ 0 ∧ (w<0 → 1-w ≤ K))
    (log : -(K-r+w) ≤ L ∨ K-r+w ≤ L)
    (sep : l=0 → -1≤L) (par : l≠0 → (K-r+w)%2=0)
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
    (wu : w ≤ 2*r+i) (sep : l=0 → -1≤L) (depth : Depth l G L (K-r+w))
    (j16 : j≠3 → 16 ∣ G)
    (wide : l≠0 → j≠3 → 5*G≤4*r ∨ 2*G≤w+r) :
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
      have h5 : 3≤r := by omega
      have h6 : 3≤K := by omega
      omega
    · by_cases hk : K≤0 <;> interval_cases i <;> interval_cases e <;> omega
  · rename_i hj
    have big : 16 ≤ G := by omega
    by_cases hv : v=1
    · have h3 := three hv
      have h4 := ve hv
      have h5 : 3≤r := by omega
      have h6 : 3≤K := by omega
      omega
    · by_cases hk : K≤0 <;> interval_cases i <;> interval_cases e <;> omega

theorem mainCase (s : Site i b v K r e w) (g8 : 8 ≤ G)
    (an : 0 ≤ a) (three : v=1 → a=1)
    (we : w=2*G+a-r) (wu : w≤2*r+i-4*v) (pay : 5*w≤4*G+4*r-2*e+5*i+2)
    (badLog : 24*L < -G →
        (8*L = -G ∧ G%3 ≠ 0 ∧ (8*(K-r+w) ≤ 9*G ∨ 11*G ≤ 8*(K-r+w))) ∨
        (16*L = -G ∧ G%3 ≠ 0 ∧ (16*(K-r+w) ≤ 21*G ∨ 23*G ≤ 16*(K-r+w))) ∨
        (L = -2 ∧ (G=8 ∨ G=16 ∨ G=24 ∨ G=32 ∨ G=40) ∧ (K-r+w)%4 = 2))
    (sep : l=0 → -1≤L) (gdiv : 8 ∣ G) (depth : Depth l G L (K-r+w))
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
    · have lo : 24≤G := by unfold D at hD; omega
      omega
    · have he : e=1 := by omega
      have ha : a=0 := by omega
      have lo : 16≤G := by unfold D at hD; omega
      have hw : w+1≤2*K := by omega
      unfold row D at *
      omega
  · rename_i hl
    split
    · rename_i hj
      have h1 : l=1 := (jl hj).resolve_left hl
      obtain ⟨ls,mod⟩ := depth.1 h1
      by_cases h8 : G=8
      · subst G
        norm_num
        clear * - ii iu bn bi vn iv en eu er so we wu an pay ls mod
        have ra : 5 ≤ r := by omega
        by_cases rb : 8 ≤ r
        · omega
        have rc : r ≤ 7 := by omega
        have ah : a ≤ 4 := by omega
        by_cases hh : L < 0
        · have hm := mod hh
          interval_cases r <;> interval_cases a <;> first | omega | interval_cases i <;> omega
        · interval_cases r <;> interval_cases i <;> omega
      by_cases h16 : G=16
      · have c : G-G%16=G := by omega
        omega
      have big : 24≤G := by omega
      have c : G-8≤G-G%16 := by omega
      omega
    · rename_i hj
      by_cases h1 : l=1
      · have div := j16 hj
        have big : 16≤G := by omega
        obtain ⟨lo,parity⟩ := depth.1 h1
        by_cases h16 : G=16
        · by_cases hj : 12≤r
          · omega
          have r11 : r=11 := by omega
          by_cases hL : L<0
          · have := parity hL
            have hi : a≤2 := by omega
            interval_cases i <;> interval_cases a <;> omega
          · omega
        have big' : 32≤G := by omega
        linarith only [big',lo,so,we,wu,an,ii,eu,bn,vn]
      have h2 : 2≤l := by omega
      obtain ⟨d,mod,lg⟩ := depth.2 (by omega)
      have big : 32≤G := by omega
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
theorem fourthEight (s : Site i b v K r e w) (an : 0≤a) (three : v=1 → a=1)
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
    (lo : -(u%2)≤d) : Depth l G (h*d) t := by
  constructor
  · intro l1
    have d4 : (4:ℤ) ∣ z :=
      dvd_trans (show (2:ℤ)^2 ∣ (2:ℤ)^j from pow_dvd_pow _ (by omega)) zd
    rw [l1] at he
    norm_num at he
    subst h
    omega
  · intro l2
    have jl : l+3≤j := by omega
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
