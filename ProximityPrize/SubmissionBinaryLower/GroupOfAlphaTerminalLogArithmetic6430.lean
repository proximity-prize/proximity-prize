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
      (row : 88864153088+54456*zDen+69223*degY+354192*nThree+388284*nOne ≤ 65280*degK+166236*degU+80976*degR+776952*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g0m1 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 88864153088-66216*zDen+69223*degY+354192*nThree+388284*nOne ≤ 95448*degK+105900*degU+20640*degR+776952*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g1m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 85935205504+28908*zDen+262650*degY+354196*nThree+388284*nOne ≤ 63342*degK+169784*degU+81328*degR+776632*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g1m1 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 85935205504-122100*zDen+262650*degY+354196*nThree+388284*nOne ≤ 101094*degK+94280*degU+5824*degR+776632*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g2m0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 443565209088+154320*zDen+376766*degY+1770984*nThree+1941420*nOne ≤ 325596*degK+831204*degU+418056*degR+3883224*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g2m1 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 443565209088-583248*zDen+376766*degY+1770984*nThree+1941420*nOne ≤ 509988*degK+462420*degU+49272*degR+3883224*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g3m0 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 290343989760+116216*zDen+878608*degY+1180660*nThree+1294280*nOne ≤ 214902*degK+558264*degU+266028*degR+2588624*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g3m1 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 290343989760-370600*zDen+878608*degY+1180660*nThree+1294280*nOne ≤ 336606*degK+314856*degU+22620*degR+2588624*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g4m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 59119364565600+24048800*zDen+49225308*degY+236132000*nThree+258856000*nOne ≤ 43562400*degK+110476400*degU+53859200*degR+517712800*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g4m1 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 59119364565600-72114400*zDen+49225308*degY+236132000*nThree+258856000*nOne ≤ 67603200*degK+62394800*degU+5777600*degR+517712800*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g5m0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 204938230272+82536*zDen+614513*degY+826460*nThree+905996*nOne ≤ 151144*degK+389380*degU+187548*degR+1812056*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g5m1 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 204938230272-256536*zDen+614513*degY+826460*nThree+905996*nOne ≤ 235912*degK+219844*degU+18012*degR+1812056*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g6m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 147701113304+58100*zDen+438097*degY+590328*nThree+647140*nOne ≤ 108702*degK+276664*degU+135124*degR+1294344*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g6m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 147701113304-184492*zDen+438097*degY+590328*nThree+647140*nOne ≤ 169350*degK+155368*degU+13828*degR+1294344*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g7m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 59035491840+23200*zDen+175234*degY+236132*nThree+258856*nOne ≤ 43490*degK+110688*degU+54048*degR+517776*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g7m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 59035491840-73856*zDen+175234*degY+236132*nThree+258856*nOne ≤ 67754*degK+62160*degU+5520*degR+517776*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g8m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 58956350848+25128*zDen+175738*degY+236132*nThree+258856*nOne ≤ 43304*degK+111012*degU+53764*degR+517728*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g8m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 58956350848-70104*zDen+175738*degY+236132*nThree+258856*nOne ≤ 67112*degK+63396*degU+6148*degR+517728*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g9m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 58900205248+25128*zDen+175738*degY+236132*nThree+258856*nOne ≤ 43304*degK+111012*degU+53764*degR+517728*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g9m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 58900205248-70104*zDen+175738*degY+236132*nThree+258856*nOne ≤ 67112*degK+63396*degU+6148*degR+517728*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g10m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 147008516352+63508*zDen+439646*degY+590328*nThree+647140*nOne ≤ 108176*degK+277668*degU+133976*degR+1294296*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g10m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 147008516352-174380*zDen+439646*degY+590328*nThree+647140*nOne ≤ 167648*degK+158724*degU+15032*degR+1294296*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g11m0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 58788842496+25316*zDen+175897*degY+236132*nThree+258856*nOne ≤ 43256*degK+111156*degU+53416*degR+517776*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g11m1 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 58788842496-69820*zDen+175897*degY+236132*nThree+258856*nOne ≤ 67040*degK+63588*degU+5848*degR+517776*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g12m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 147570447520+62220*zDen+439191*degY+590328*nThree+647140*nOne ≤ 108690*degK+276752*degU+133884*degR+1294408*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g12m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 147570447520-176724*zDen+439191*degY+590328*nThree+647140*nOne ≤ 168426*degK+157280*degU+14412*degR+1294408*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g13m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 14724720640+6200*zDen+43917*degY+59032*nThree+64712*nOne ≤ 10874*degK+27688*degU+13388*degR+129460*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g13m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 14724720640-17704*zDen+43917*degY+59032*nThree+64712*nOne ≤ 16850*degK+15736*degU+1436*degR+129460*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g14m0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 14725471588+5952*zDen+43867*degY+59032*nThree+64712*nOne ≤ 10872*degK+27676*degU+13412*degR+129444*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g14m1 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 14725471588-18240*zDen+43867*degY+59032*nThree+64712*nOne ≤ 16920*degK+15580*degU+1316*degR+129444*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g15m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 58750375936+23888*zDen+175559*degY+236132*nThree+258856*nOne ≤ 43422*degK+110824*degU+53496*degR+517776*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree
  | g15m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 58750375936-72880*zDen+175559*degY+236132*nThree+258856*nOne ≤ 67614*degK+62440*degU+5112*degR+517776*nLow) : Grows45 degR zDen degK degU degY nLow nOne nThree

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
      (row : 44501907712+46164*zDen+31886*degY+177096*nThree+194136*nOne ≤ 33912*degK+80580*degU+33288*degR+388476*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p0m1 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 44501907712+11796*zDen+31886*degY+177096*nThree+194136*nOne ≤ 42504*degK+63396*degU+16104*degR+388476*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p1m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 28632483072+19900*zDen+90122*degY+118064*nThree+129428*nOne ≤ 21978*degK+54880*degU+21372*degR+258888*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p1m1 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 28632483072-8580*zDen+90122*degY+118064*nThree+129428*nOne ≤ 29098*degK+40640*degU+7132*degR+258888*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p2m0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 88760812032+68040*zDen+63441*degY+354192*nThree+388284*nOne ≤ 68286*degK+159936*degU+65916*degR+776664*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p2m1 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 88760812032-16248*zDen+63441*degY+354192*nThree+388284*nOne ≤ 89358*degK+117792*degU+23772*degR+776664*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p3m0 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 203062088448+150820*zDen+632478*degY+826460*nThree+905996*nOne ≤ 157284*degK+377164*degU+145628*degR+1812120*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p3m1 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 203062088448-43228*zDen+632478*degY+826460*nThree+905996*nOne ≤ 205796*degK+280140*degU+48604*degR+1812120*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p4m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 14783810964000+11530000*zDen+10644032*degY+59032800*nThree+64714000*nOne ≤ 11416800*degK+26568400*degU+10557200*degR+129429600*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p4m1 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 14783810964000-2185200*zDen+10644032*degY+59032800*nThree+64714000*nOne ≤ 14845600*degK+19710800*degU+3699600*degR+129429600*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p5m0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 204841690112+153124*zDen+632206*degY+826460*nThree+905996*nOne ≤ 158870*degK+374104*degU+146284*degR+1812232*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p5m1 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 204841690112-41820*zDen+632206*degY+826460*nThree+905996*nOne ≤ 207606*degK+276632*degU+48812*degR+1812232*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p6m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 88635527264+66876*zDen+270855*degY+354196*nThree+388284*nOne ≤ 68712*degK+158980*degU+63076*degR+776568*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p6m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 88635527264-16964*zDen+270855*degY+354196*nThree+388284*nOne ≤ 89672*degK+117060*degU+21156*degR+776568*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p7m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 88560241664+66876*zDen+270855*degY+354196*nThree+388284*nOne ≤ 68712*degK+158980*degU+63076*degR+776568*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p7m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 88560241664-16964*zDen+270855*degY+354196*nThree+388284*nOne ≤ 89672*degK+117060*degU+21156*degR+776568*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p8m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 206240636544+162304*zDen+633726*degY+826460*nThree+905996*nOne ≤ 158412*degK+374908*degU+148324*degR+1812120*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p8m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 206240636544-27648*zDen+633726*degY+826460*nThree+905996*nOne ≤ 205900*degK+279932*degU+53348*degR+1812120*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p9m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 147167012288+115912*zDen+452662*degY+590328*nThree+647140*nOne ≤ 113162*degK+267808*degU+105944*degR+1294408*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p9m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 147167012288-19768*zDen+452662*degY+590328*nThree+647140*nOne ≤ 147082*degK+199968*degU+38104*degR+1294408*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p10m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 440840269312+347940*zDen+1358001*degY+1770988*nThree+1941420*nOne ≤ 339418*degK+803296*degU+317840*degR+3882968*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p10m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 440840269312-59036*zDen+1358001*degY+1770988*nThree+1941420*nOne ≤ 441162*degK+599808*degU+114352*degR+3882968*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p11m0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 58763649024+46020*zDen+181085*degY+236132*nThree+258856*nOne ≤ 45208*degK+107252*degU+42052*degR+517776*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p11m1 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 58763649024-8188*zDen+181085*degY+236132*nThree+258856*nOne ≤ 58760*degK+80148*degU+14948*degR+517776*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p12m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 147530441884+115320*zDen+452485*degY+590328*nThree+647140*nOne ≤ 113570*degK+266896*degU+105368*degR+1294312*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p12m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 147530441884-20936*zDen+452485*degY+590328*nThree+647140*nOne ≤ 147634*degK+198768*degU+37240*degR+1294312*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p13m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 88337741824+69100*zDen+271482*degY+354196*nThree+388284*nOne ≤ 68170*degK+160192*degU+63220*degR+776696*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p13m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 88337741824-12692*zDen+271482*degY+354196*nThree+388284*nOne ≤ 88618*degK+119296*degU+22324*degR+776696*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p14m0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 88312819644+67580*zDen+271188*degY+354196*nThree+388284*nOne ≤ 68198*degK+160136*degU+63184*degR+776696*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p14m1 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 88312819644-15172*zDen+271188*degY+354196*nThree+388284*nOne ≤ 88886*degK+118760*degU+21808*degR+776696*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p15m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 146818111488+111940*zDen+451980*degY+590328*nThree+647140*nOne ≤ 113490*degK+267152*degU+104876*degR+1294408*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p15m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 146818111488-25980*zDen+451980*degY+590328*nThree+647140*nOne ≤ 147970*degK+198192*degU+35916*degR+1294408*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree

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
      (row : 88870379776+116520*zDen+54719*degY+354192*nThree+388284*nOne ≤ 67764*degK+160884*degU+102828*degR+776568*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e0m1 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 88870379776+79368*zDen+54719*degY+354192*nThree+388284*nOne ≤ 77052*degK+142308*degU+84252*degR+776568*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e1m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 14243856384+18808*zDen+46042*degY+59032*nThree+64712*nOne ≤ 11272*degK+26892*degU+17164*degR+129460*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e1m1 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 14243856384+10392*zDen+46042*degY+59032*nThree+64712*nOne ≤ 13376*degK+22684*degU+12956*degR+129460*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e2m0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 443475787776+529956*zDen+262520*degY+1770984*nThree+1941420*nOne ≤ 345966*degK+790080*degU+547416*degR+3882840*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e2m1 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 443475787776+295428*zDen+262520*degY+1770984*nThree+1941420*nOne ≤ 404598*degK+672816*degU+430152*degR+3882840*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e3m0 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 5798625280+7356*zDen+18392*degY+23612*nThree+25884*nOne ≤ 4572*degK+10620*degU+7052*degR+51772*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e3m1 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 5798625280+4252*zDen+18392*degY+23612*nThree+25884*nOne ≤ 5348*degK+9068*degU+5500*degR+51772*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e4m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 1480174579200+1882400*zDen+854036*degY+5903200*nThree+6471200*nOne ≤ 1212200*degK+2516000*degU+1614000*degR+12942800*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e4m1 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 1480174579200+957600*zDen+854036*degY+5903200*nThree+6471200*nOne ≤ 1443400*degK+2053600*degU+1151600*degR+12942800*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e5m0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 146127653376+185464*zDen+459373*degY+590328*nThree+647140*nOne ≤ 115010*degK+264048*degU+173976*degR+1294344*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e5m1 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 146127653376+107352*zDen+459373*degY+590328*nThree+647140*nOne ≤ 134538*degK+224992*degU+134920*degR+1294344*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e6m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 59072826000+75088*zDen+182105*degY+236132*nThree+258856*nOne ≤ 48386*degK+100896*degU+64620*degR+517776*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e6m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 59072826000+37168*zDen+182105*degY+236132*nThree+258856*nOne ≤ 57866*degK+81936*degU+45660*degR+517776*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e7m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 29511078912+37520*zDen+91048*degY+118064*nThree+129428*nOne ≤ 24202*degK+50464*degU+32308*degR+258920*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e7m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 29511078912+18544*zDen+91048*degY+118064*nThree+129428*nOne ≤ 28946*degK+40976*degU+22820*degR+258920*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e8m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 58977173760+75884*zDen+182191*degY+236132*nThree+258856*nOne ≤ 48534*degK+100600*degU+63576*degR+517776*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e8m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 58977173760+37580*zDen+182191*degY+236132*nThree+258856*nOne ≤ 58110*degK+81448*degU+44424*degR+517776*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e9m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 58912927360+75884*zDen+182191*degY+236132*nThree+258856*nOne ≤ 48534*degK+100600*degU+63576*degR+517776*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e9m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 58912927360+37580*zDen+182191*degY+236132*nThree+258856*nOne ≤ 58110*degK+81448*degU+44424*degR+517776*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e10m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 58796365824+76668*zDen+182319*degY+236132*nThree+258856*nOne ≤ 48724*degK+100284*degU+62396*degR+517840*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e10m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 58796365824+37596*zDen+182319*degY+236132*nThree+258856*nOne ≤ 58492*degK+80748*degU+42860*degR+517840*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e11m0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 58796365824+76668*zDen+182319*degY+236132*nThree+258856*nOne ≤ 48724*degK+100284*degU+62396*degR+517840*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e11m1 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 58796365824+37596*zDen+182319*degY+236132*nThree+258856*nOne ≤ 58492*degK+80748*degU+42860*degR+517840*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e12m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 14759927312+18896*zDen+45575*degY+59032*nThree+64712*nOne ≤ 12162*degK+25112*degU+15980*degR+129460*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e12m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 14759927312+9488*zDen+45575*degY+59032*nThree+64712*nOne ≤ 14514*degK+20408*degU+11276*degR+129460*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e13m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 14734733312+18896*zDen+45575*degY+59032*nThree+64712*nOne ≤ 12162*degK+25112*degU+15980*degR+129460*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e13m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 14734733312+9488*zDen+45575*degY+59032*nThree+64712*nOne ≤ 14514*degK+20408*degU+11276*degR+129460*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e14m0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 14735027048+18868*zDen+45554*degY+59032*nThree+64712*nOne ≤ 12136*degK+25132*degU+16008*degR+129428*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e14m1 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 14735027048+9332*zDen+45554*degY+59032*nThree+64712*nOne ≤ 14520*degK+20364*degU+11240*degR+129428*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e15m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 58775826432+75928*zDen+182258*degY+236132*nThree+258856*nOne ≤ 48632*degK+100404*degU+63316*degR+517776*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e15m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 58775826432+37176*zDen+182258*degY+236132*nThree+258856*nOne ≤ 58320*degK+81028*degU+43940*degR+517776*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e16m0 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 44673248640+4404*zDen+35907*degY+177096*nThree+194136*nOne ≤ 37098*degK+74196*degU+17508*degR+388476*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e17m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 14405368576-6952*zDen+42093*degY+59032*nThree+64712*nOne ≤ 12382*degK+24764*degU+4140*degR+129556*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e18m0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 178055831808-49140*zDen+160357*degY+708396*nThree+776568*nOne ≤ 148296*degK+296592*degU+62076*degR+1553520*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e19m0 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 29146375424-10008*zDen+84876*degY+118064*nThree+129428*nOne ≤ 24716*degK+49432*degU+8700*degR+258920*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e20m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 1482459786400-390800*zDen+1332196*degY+5903200*nThree+6471200*nOne ≤ 1235200*degK+2470400*degU+483600*degR+12943600*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e21m0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 58779614720-18548*zDen+169867*degY+236132*nThree+258856*nOne ≤ 49432*degK+98864*degU+18308*degR+517840*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e22m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 29637475004-8216*zDen+85058*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9636*degR+258984*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e23m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 29619877376-8216*zDen+85058*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9636*degR+258984*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e24m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 59197267712-14652*zDen+170499*degY+236132*nThree+258856*nOne ≤ 49432*degK+98864*degU+19116*degR+517840*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e25m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 29523131072-7448*zDen+85244*degY+118064*nThree+129428*nOne ≤ 24760*degK+49520*degU+9556*degR+259096*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e26m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 29507623936-7600*zDen+85242*degY+118064*nThree+129428*nOne ≤ 24732*degK+49464*degU+9356*degR+258984*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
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
  (1000000*x 1 + 2486880*x 4 + 1243338*x 5 - 1104114*x 6 - 63521*z)/1000000

def directObjective (x : ℕ → ℚ) (z : ℚ) : ℚ :=
  (1000000*x 1 + 2501795*x 4 + 1250810*x 5 - 1061750*x 6 - 56231*z)/1000000

def terminalPrices (x : ℕ → ℚ) (z : ℚ) : Prop :=
  283936 ≤ directObjective x z ∨ 280716 ≤ leadingObjective x z

def qDegree (x : ℕ → ℚ) : ℚ := 524288+(x 18-x 19)/2
def uDegree (x : ℕ → ℚ) : ℚ := x 17+x 15-x 19
def yDegree (x : ℕ → ℚ) : ℚ := x 15-2*x 19

def sRow (x : ℕ → ℚ) : Prop :=
  4*x 6-2*x 5-3*x 4 ≤ x 10+x 14-qDegree x

def logRow (x : ℕ → ℚ) : Prop :=
  126*qDegree x-46*x 14-40*x 10-137*uDegree x+57*yDegree x-576*x 4-288*x 5+256*x 6 ≤ 0 ∨
  24*qDegree x-12*x 14-12*x 10-16*uDegree x+3*yDegree x-80*x 4-56*x 5+36*x 6-
    4*(qDegree x-524288) ≤ 0 ∨
  8*qDegree x-2*x 14-3*x 10-8*uDegree x+4*yDegree x-14*x 4-14*x 5+18*x 6 ≤ 0

def smallRow (x : ℕ → ℚ) : Prop :=
  8*(1048576+x 13-x 11-x 10)+(x 15-2*x 19) ≤
    2*(2*x 17+x 15+20*(x 4+x 5)-4*x 5-20*x 6)+2*(x 18-x 19)

def wall1RowI (x : ℕ → ℚ) : Prop :=
  4*(111*524288-57*x 14+66*(qDegree x-524288)-52*x 10-95*uDegree x-
    260*(x 4+x 5)+260*x 6)+127*yDegree x ≤ 0

def wall1Correction (x : ℕ → ℚ) : Prop :=
  qDegree x + 2*yDegree x ≤ x 10/2 + uDegree x + x 14 + 2*x 6 + 2*(x 4 + x 5)

def wall1RowII (x : ℕ → ℚ) : Prop :=
  20*524288 - 2*x 14 + 8*(qDegree x-524288) ≤
    6*x 10 + 23*uDegree x - 11*yDegree x + 42*(x 4+x 5) - 44*x 6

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
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299175000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 300175000+1142*x 6)
    (log : logRow x) :
    terminalPrices x z := by
  unfold terminalPrices
  by_cases direct : 283936 ≤ directObjective x z
  · exact Or.inl direct
  right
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

/-- The five complementary certificates use the same geometric projection. -/
theorem complementary_cut {x : ℕ → ℚ} {z : ℚ} {count : ℕ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299175000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 300175000+1142*x 6)
    (cases : smallRow x ∨ (wall1RowI x ∧ wall1Correction x ∧ lossE x ∧ WallRows_x45 count x) ∨ wall1RowII x ∨
      (wall1RowIII x ∧ lossEven72 x ∧ wall1Correction x) ∨ (wall1Fourth x ∧ wall1Correction x ∧ tsA x)) :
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
  unfold terminalPrices directObjective leadingObjective
  rcases cases with sm | ⟨ri,cor,le,ar⟩ | rii | ⟨riii, le, mass⟩ | ⟨riii, mass, ta⟩
  · left
    unfold smallRow at sm
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,sm,hz,hzt,short39,tight42]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,sm,hz,hzt,short39,tight42]
  · unfold wall1RowI qDegree uDegree yDegree at ri
    unfold wall1Correction qDegree uDegree yDegree at cor
    unfold lossE at le
    unfold WallRows_x45 WallRows45 at ar
    exfalso
    rcases disj with cc | ⟨c, p, bb⟩
    · rcases ar with ar | ar | ar <;> cases ar <;> linarith
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      rcases ar with ar | ar | ar <;> cases ar <;> linarith
  · right
    unfold wall1RowII qDegree uDegree yDegree at rii
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,rii,hz,hzt,short39,tight42]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,rii,hz,hzt,short39,tight42]
  · right
    unfold wall1RowIII qDegree uDegree yDegree at riii
    unfold wall1Correction qDegree uDegree yDegree at mass
    unfold lossEven72 qDegree uDegree yDegree at le
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,riii,le,mass,short39,tight42,hz,hzt]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,riii,le,mass,short39,tight42,hz,hzt]
  · left
    unfold wall1Correction qDegree uDegree yDegree at mass
    unfold wall1Fourth qDegree uDegree yDegree at riii
    unfold tsA at ta
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,riii,mass,ta,hz,hzt,short39,tight42]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,riii,mass,ta,hz,hzt,short39,tight42]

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
  else if j=3 then 6*K+4*r-e-3*w-3*G+3*L-9*v+20*i-6*b+(G-G%16)
  else 6*K+8*r-2*w-4*e-6*G+6*L-18*v+14*i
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
      by_cases hv : v=1 <;> by_cases hw : w<0 <;> interval_cases i <;> omega
    · by_cases h1 : l=1
      · obtain ⟨hl,ht⟩ := depth.1 h1
        by_cases hv : v=1 <;> by_cases hw : w<0 <;> interval_cases i <;> interval_cases e <;> by_cases hw0 : K≤0 <;> omega
      · have ht := (depth.2 (by omega)).2.1
        by_cases hv : v=1 <;> by_cases hw : w<0 <;> interval_cases i <;> interval_cases e <;> by_cases hw0 : K≤0 <;> omega

theorem far (s : Site i b v K r e w) (g8 : 8 ≤ G)
    (far : G ≤ r) (log : -G ≤ 4*L) (gdiv : 8 ∣ G)
    (wu : w ≤ 2*r+i) (sep : l=0 → -1≤L) (depth : Depth l G L (K-r+w))
    (j16 : j≠3 → 16 ∣ G) :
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
      omega

theorem near (s : Site i b v K r e w) (three : v=1 → 2 ≤ r)
    (unit : K=r-w) (log : G-L ≤ r+i)
    (g8 : 8 ≤ G) (gdiv : 8 ∣ G) (ve : v=1 → e=1) :
    0 ≤ gain j l i b v K r e w G L := by
  rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k,so⟩
  have iu : i≤1 := by omega
  unfold gain
  split
  · by_cases hv : v=1 <;> interval_cases i <;> interval_cases e <;> by_cases hr : r≤1 <;> omega
  split
  · have c : 0 ≤ G-G%16 := by omega
    omega
  · by_cases hv : v=1 <;> interval_cases i <;> interval_cases e <;> by_cases hr : r≤1 <;> omega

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
        have lo := (depth.1 h1).1
        by_cases h16 : G=16
        · by_cases hj : 12≤r
          · omega
          have r11 : r=11 := by omega
          omega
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
          linarith only [big,high,ls,we,pay,wu,en,eu,ii,vz]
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
