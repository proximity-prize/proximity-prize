import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
def kOY (x:ℕ->ℚ) (z:ℚ):Prop:=
 1000000*x 1+2355321*x 4+1177491*x 5-1093916*x 6-82106*z+146691*x 20<290951000000
 /\1000000*x 1+2370798*x 4+1185232*x 5-1062815*x 6-72994*z+179412*x 20<295734000000
 /\(x 20+x 5<=51000->7296*(x 20+x 5)+320*x 1<=450000000->0<= -80248942-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+5504*x 6->1000000*x 1+2561511*x 4+1280670*x 5-1201544*x 6+258500*x 20+182000*x 22+330000*x 24+60000*x 25<317021000000)/\
  (x 20+x 5<=80000->0<=821344538-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6->1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20+242250*x 24<289408000000)
end ProximityPrize.SubmissionBinaryLower.ucl
