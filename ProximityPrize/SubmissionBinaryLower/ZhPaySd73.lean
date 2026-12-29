import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
section ProofsZhPaySd73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
set_option maxRecDepth 22000
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZhPaySd73
section ProofsZhPayNil73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem uDyS {i b v k r e w g a z u n D remU remA remT:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q5:0 <= e)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q8:0 <= k+i)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q12:u <= z+k-r+w/\z+k-r+w <= u)
 (q13:0 <= D+remU)
 (q15:0 <= 1-remU)
 (q16:0 <= k-a-2*g+2*w\/0 <= 2*k-r+2*w)
 (q21:0 <= remT)
 (q23:0 <= -remT)
 (q24:g <= 0/\0 <= g)
 (q25:0 <= r+i-w)
 (q27:0 <= -v\/0 <= r-2)
 (q28:0 <= -v\/0 <= -w)
 (q30:0 <= D+k-r+w\/0 <= D-k+r-w)
 (q33:0 <= -1-(46176*i-48400*v+7900*k+32100*r-14381*e-6676*w-17719*g+17719*D))
 (extra34:0 <= (0)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(4))
 (extra35:0 <= (-2)-(r-e)\/0 <= (r-e)-(0)):False:=by
 exact ugQ.peelFalse
  (jYr i b v k r e w g a z u n D remU remA remT)
  jN0
  (pC 18005 5 0x1eed662d4b367834d246a1100486c570beed662d4b36782484401689a8a6c570b37bb598b524d9e09711005a26a29315c2a950c25f0b749acc5a480043111a1e0a5494aa61be989f790c000ce66b28955e05b0a452ac3fbd093c20019ccd2512aad85229561da93de5226c490d5000861132878145abe3c0ee862fde5226c430d5290440032878145abe3c0ee862e4a2c)
  ⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q4,⟨q5,q6⟩⟩⟩,⟨⟨q7,⟨q8,q9⟩⟩,⟨q10,⟨q12,q13⟩⟩⟩⟩,⟨⟨⟨q15,⟨q16,q21⟩⟩,⟨q23,⟨q24,q25⟩⟩⟩,⟨⟨q27,⟨q28,q30⟩⟩,⟨q33,⟨extra34,extra35⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyT {i b v k r e w g a z u n D remU remA remT:ℤ}
 (q0:0 <= i)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q13:0 <= D+remU)
 (q15:0 <= 1-remU)
 (q24:0 <= g-16)
 (q27:0 <= r-g)
 (q32:0 <= 2*r+i-w)
 (q33:0 <= -1-(46176*i-48400*v+7900*k+32100*r-14381*e-6676*w-17719*g+17719*D)):False:=by
 exact ugQ.peelFalse
  (jYr i b v k r e w g a z u n D remU remA remT)
  jN1
  (pC 16705 1 0x6b62bba40034a991089a29585)
  ⟨⟨⟨q0,q2⟩,⟨q4,⟨q6,q9⟩⟩⟩,⟨⟨q13,⟨q15,q24⟩⟩,⟨q27,⟨q32,q33⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyU {i b v k r e w g a z u n D remU remA remT:ℤ}
 (q0:0 <= i)
 (q2:0 <= b)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q12:u <= z+k-r+w/\z+k-r+w <= u)
 (q21:0 <= remT)
 (q23:0 <= -remT)
 (q25:z <= 0/\0 <= z)
 (q26:0 <= -v\/0 <= e-1)
 (q27:k <= r-w/\r-w <= k)
 (q28:0 <= r+i+D-g)
 (q31:u <= 0/\0 <= u)
 (q33:0 <= -1-(46176*i-48400*v+7900*k+32100*r-14381*e-6676*w-17719*g+17719*D))
 (extra34:0 <= (0)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(4)):False:=by
 exact ugQ.peelFalse
  (jYr i b v k r e w g a z u n D remU remA remT)
  jN2
  (pC 17732 3 0x1eca53c74458beeaccc1644730e863a9484400f74adecbc4975f1e077462e5c)
  ⟨⟨⟨q0,⟨q2,q6⟩⟩,⟨⟨q7,q9⟩,⟨q12,q21⟩⟩⟩,⟨⟨⟨q23,q25⟩,⟨q26,q27⟩⟩,⟨⟨q28,q31⟩,⟨q33,extra34⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyV {i b v k r e w g a z u n D remU remA remT:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q3:0 <= v)
 (q4:0 <= 1-i-v)
 (q5:0 <= e)
 (q6:0 <= 1-e)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q11:0 <= z)
 (q12:u <= z+k-r+w/\z+k-r+w <= u)
 (q13:0 <= D+remU)
 (q15:0 <= 1-remU)
 (q19:0 <= remA)
 (q20:0 <= 1-remA)
 (q21:0 <= remT)
 (q23:0 <= -remT)
 (q24:0 <= g-16)
 (q25:z <= 0/\0 <= z)
 (q26:0 <= -v\/0 <= e-1)
 (q27:w <= 2*g+a-r/\2*g+a-r <= w)
 (q28:0 <= 2*r+i-4*v-w)
 (q29:0 <= 4*g+4*r-2*e+5*i+2-5*w)
 (q30:0 <= -v\/0 <= a-1)
 (q31:0 <= -v\/0 <= 1-a)
 (q32:0 <= -1-(46176*i-48400*v+7900*k+32100*r-14381*e-6676*w-17719*g+17719*D))
 (extra33:0 <= (0)-(r-k)\/0 <= (r-k)-(1))
 (extra34:0 <= (0)-(e)\/0 <= (e)-(1))
 (extra35:0 <= (0)-(remU)\/0 <= (remU)-(1))
 (extra36:0 <= (-1)-(D)\/0 <= (D)-(0))
 (extra37:0 <= (1)-(2*k-w)\/0 <= (2*k-w)-(2))
 (extra38:0 <= (20)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(24))
 (extra39:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra40:0 <= (-1)-(r-k)\/0 <= (r-k)-(0))
 (extra41:0 <= (16)-(g)\/0 <= (g)-(32))
 (extra42:0 <= (40)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(44))
 (extra43:0 <= (32)-(g)\/0 <= (g)-(48))
 (extra44:0 <= (0)-(2*k-w)\/0 <= (2*k-w)-(1))
 (extra45:0 <= (62)-(u-z-remU)\/0 <= (u-z-remU)-(64))
 (extra46:0 <= (48)-(g)\/0 <= (g)-(64))
 (extra47:0 <= (84)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(88))
 (extra48:0 <= (64)-(g)\/0 <= (g)-(80))
 (extra49:0 <= (104)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(108))
 (extra50:0 <= (80)-(g)\/0 <= (g)-(96))
 (uiW:0 <= (126)-(u-z-remU)\/0 <= (u-z-remU)-(128))
 (ukR:0 <= (96)-(g)\/0 <= (g)-(112))
 (uey:0 <= (148)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(152))
 (extra54:0 <= (112)-(g)\/0 <= (g)-(128))
 (extra55:0 <= (168)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(172))
 (extra56:0 <= (128)-(g)\/0 <= (g)-(144))
 (extra57:0 <= (190)-(u-z-remU)\/0 <= (u-z-remU)-(192))
 (extra58:0 <= (144)-(g)\/0 <= (g)-(160))
 (extra59:0 <= (212)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(216))
 (uig:0 <= (160)-(g)\/0 <= (g)-(176))
 (extra61:0 <= (232)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(236))
 (extra62:0 <= (176)-(g)\/0 <= (g)-(192))
 (extra63:0 <= (254)-(u-z-remU)\/0 <= (u-z-remU)-(256))
 (extra64:0 <= (192)-(g)\/0 <= (g)-(208))
 (extra65:0 <= (276)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(280))
 (extra66:0 <= (208)-(g)\/0 <= (g)-(224))
 (extra67:0 <= (296)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(300))
 (extra68:0 <= (224)-(g)\/0 <= (g)-(240))
 (extra69:0 <= (318)-(u-z-remU)\/0 <= (u-z-remU)-(320))
 (uj4:0 <= (240)-(g)\/0 <= (g)-(256))
 (uju:0 <= (340)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(344))
 (extra72:0 <= (256)-(g)\/0 <= (g)-(272))
 (extra73:0 <= (360)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(364))
 (extra74:0 <= (272)-(g)\/0 <= (g)-(288))
 (extra75:0 <= (382)-(u-z-remU)\/0 <= (u-z-remU)-(384))
 (extra76:0 <= (288)-(g)\/0 <= (g)-(304))
 (extra77:0 <= (404)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(408))
 (extra78:0 <= (304)-(g)\/0 <= (g)-(320))
 (extra79:0 <= (424)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(428))
 (extra80:0 <= (320)-(g)\/0 <= (g)-(336))
 (extra81:0 <= (446)-(u-z-remU)\/0 <= (u-z-remU)-(448))
 (extra82:0 <= (336)-(g)\/0 <= (g)-(352))
 (extra83:0 <= (468)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(472))
 (extra84:0 <= (352)-(g)\/0 <= (g)-(368))
 (extra85:0 <= (488)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(492))
 (extra86:0 <= (368)-(g)\/0 <= (g)-(384))
 (extra87:0 <= (2)-(2*k-w)\/0 <= (2*k-w)-(3))
 (extra88:0 <= (0)-(a-remA)\/0 <= (a-remA)-(2))
 (extra89:0 <= (0)-(a)\/0 <= (a)-(1))
 (extra90:0 <= (64)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(68))
 (extra91:0 <= (128)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(132))
 (extra92:0 <= (192)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(196))
 (extra93:0 <= (256)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(260))
 (extra94:0 <= (-2)-(r-k)\/0 <= (r-k)-(-1))
 (extra95:0 <= (-4)-(k-g)\/0 <= (k-g)-(-3))
 (extra96:0 <= (4)-(2*k-w)\/0 <= (2*k-w)-(5))
 (extra97:0 <= (-9)-(k-g)\/0 <= (k-g)-(-8))
 (extra98:0 <= (30)-(r-e)\/0 <= (r-e)-(32))
 (extra99:0 <= (62)-(r-e)\/0 <= (r-e)-(64))
 (extra100:0 <= (94)-(r-e)\/0 <= (r-e)-(96))
 (extra101:0 <= (126)-(r-e)\/0 <= (r-e)-(128))
 (extra102:0 <= (158)-(r-e)\/0 <= (r-e)-(160))
 (extra103:0 <= (190)-(r-e)\/0 <= (r-e)-(192))
 (extra104:0 <= (222)-(r-e)\/0 <= (r-e)-(224))
 (extra105:0 <= (254)-(r-e)\/0 <= (r-e)-(256))
 (extra106:0 <= (384)-(g)\/0 <= (g)-(400))
 (extra107:0 <= (532)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(536))
 (extra108:0 <= (400)-(g)\/0 <= (g)-(416))
 (extra109:0 <= (552)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(556))
 (extra110:0 <= (416)-(g)\/0 <= (g)-(432))
 (extra111:0 <= (286)-(r-e)\/0 <= (r-e)-(288))
 (extra112:0 <= (432)-(g)\/0 <= (g)-(448))
 (extra113:0 <= (596)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(600))
 (extra114:0 <= (448)-(g)\/0 <= (g)-(464))
 (extra115:0 <= (616)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(620))
 (extra116:0 <= (464)-(g)\/0 <= (g)-(480))
 (extra117:0 <= (318)-(r-e)\/0 <= (r-e)-(320))
 (extra118:0 <= (480)-(g)\/0 <= (g)-(496))
 (extra119:0 <= (660)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(664))
 (extra120:0 <= (496)-(g)\/0 <= (g)-(512))
 (extra121:0 <= (680)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(684))
 (extra122:0 <= (512)-(g)\/0 <= (g)-(528))
 (extra123:0 <= (350)-(r-e)\/0 <= (r-e)-(352))
 (extra124:0 <= (528)-(g)\/0 <= (g)-(544))
 (extra125:0 <= (724)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(728))
 (extra126:0 <= (544)-(g)\/0 <= (g)-(560))
 (extra127:0 <= (744)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(748))
 (extra128:0 <= (560)-(g)\/0 <= (g)-(576))
 (extra129:0 <= (382)-(r-e)\/0 <= (r-e)-(384))
 (extra130:0 <= (576)-(g)\/0 <= (g)-(592))
 (extra131:0 <= (788)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(792))
 (extra132:0 <= (592)-(g)\/0 <= (g)-(608))
 (extra133:0 <= (808)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(812))
 (extra134:0 <= (608)-(g)\/0 <= (g)-(624))
 (extra135:0 <= (414)-(r-e)\/0 <= (r-e)-(416))
 (extra136:0 <= (624)-(g)\/0 <= (g)-(640))
 (extra137:0 <= (852)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(856))
 (extra138:0 <= (640)-(g)\/0 <= (g)-(656))
 (extra139:0 <= (872)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(876))
 (extra140:0 <= (656)-(g)\/0 <= (g)-(672))
 (extra141:0 <= (446)-(r-e)\/0 <= (r-e)-(448))
 (extra142:0 <= (672)-(g)\/0 <= (g)-(688))
 (extra143:0 <= (916)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(920))
 (extra144:0 <= (688)-(g)\/0 <= (g)-(704))
 (extra145:0 <= (-1)-(2*k-w)\/0 <= (2*k-w)-(0))
 (extra146:0 <= (8)-(r-e)\/0 <= (r-e)-(10))
 (extra147:0 <= (-10)-(k-g)\/0 <= (k-g)-(-9))
 (extra148:0 <= (40)-(r-e)\/0 <= (r-e)-(42))
 (extra149:0 <= (-26)-(k-g)\/0 <= (k-g)-(-25))
 (extra150:0 <= (72)-(r-e)\/0 <= (r-e)-(74))
 (extra151:0 <= (-42)-(k-g)\/0 <= (k-g)-(-41))
 (extra152:0 <= (104)-(r-e)\/0 <= (r-e)-(106))
 (extra153:0 <= (-58)-(k-g)\/0 <= (k-g)-(-57))
 (extra154:0 <= (136)-(r-e)\/0 <= (r-e)-(138))
 (extra155:0 <= (-74)-(k-g)\/0 <= (k-g)-(-73))
 (extra156:0 <= (168)-(r-e)\/0 <= (r-e)-(170))
 (extra157:0 <= (-90)-(k-g)\/0 <= (k-g)-(-89))
 (extra158:0 <= (200)-(r-e)\/0 <= (r-e)-(202))
 (extra159:0 <= (-106)-(k-g)\/0 <= (k-g)-(-105))
 (extra160:0 <= (232)-(r-e)\/0 <= (r-e)-(234))
 (extra161:0 <= (-122)-(k-g)\/0 <= (k-g)-(-121))
 (extra162:0 <= (264)-(r-e)\/0 <= (r-e)-(266))
 (extra163:0 <= (-138)-(k-g)\/0 <= (k-g)-(-137))
 (extra164:0 <= (296)-(r-e)\/0 <= (r-e)-(298))
 (extra165:0 <= (-154)-(k-g)\/0 <= (k-g)-(-153))
 (extra166:0 <= (328)-(r-e)\/0 <= (r-e)-(330))
 (extra167:0 <= (-170)-(k-g)\/0 <= (k-g)-(-169))
 (extra168:0 <= (-20)-(k-g)\/0 <= (k-g)-(-19))
 (extra169:0 <= (-25)-(k-g)\/0 <= (k-g)-(-24))
 (extra170:0 <= (-36)-(k-g)\/0 <= (k-g)-(-35))
 (extra171:0 <= (-41)-(k-g)\/0 <= (k-g)-(-40))
 (extra172:0 <= (-52)-(k-g)\/0 <= (k-g)-(-51))
 (extra173:0 <= (-57)-(k-g)\/0 <= (k-g)-(-56))
 (extra174:0 <= (-68)-(k-g)\/0 <= (k-g)-(-67))
 (extra175:0 <= (-73)-(k-g)\/0 <= (k-g)-(-72))
 (extra176:0 <= (-84)-(k-g)\/0 <= (k-g)-(-83))
 (extra177:0 <= (-89)-(k-g)\/0 <= (k-g)-(-88))
 (extra178:0 <= (-100)-(k-g)\/0 <= (k-g)-(-99))
 (extra179:0 <= (-105)-(k-g)\/0 <= (k-g)-(-104))
 (extra180:0 <= (-3)-(r-k)\/0 <= (r-k)-(-2))
 (extra181:0 <= (6)-(2*k-w)\/0 <= (2*k-w)-(7))
 (extra182:0 <= (-19)-(k-g)\/0 <= (k-g)-(-18))
 (extra183:0 <= (-24)-(k-g)\/0 <= (k-g)-(-23))
 (extra184:0 <= (-35)-(k-g)\/0 <= (k-g)-(-34))
 (extra185:0 <= (-40)-(k-g)\/0 <= (k-g)-(-39))
 (extra186:0 <= (-51)-(k-g)\/0 <= (k-g)-(-50))
 (extra187:0 <= (-56)-(k-g)\/0 <= (k-g)-(-55))
 (extra188:0 <= (-4)-(r-k)\/0 <= (r-k)-(-3))
 (extra189:0 <= (-8)-(k-g)\/0 <= (k-g)-(-7))
 (extra190:0 <= (-3)-(k-g)\/0 <= (k-g)-(-2))
 (extra191:0 <= (3)-(2*k-w)\/0 <= (2*k-w)-(4))
 (extra192:0 <= (20)-(r-e)\/0 <= (r-e)-(22))
 (extra193:0 <= (52)-(r-e)\/0 <= (r-e)-(54))
 (extra194:0 <= (84)-(r-e)\/0 <= (r-e)-(86))
 (extra195:0 <= (0)-(v)\/0 <= (v)-(1))
 (extra196:0 <= (-15)-(k-g)\/0 <= (k-g)-(-14))
 (extra197:0 <= (-31)-(k-g)\/0 <= (k-g)-(-30))
 (extra198:0 <= (-47)-(k-g)\/0 <= (k-g)-(-46))
 (extra199:0 <= (-63)-(k-g)\/0 <= (k-g)-(-62))
 (extra200:0 <= (1)-(r-k)\/0 <= (r-k)-(2))
 (extra201:0 <= (2)-(D+u-g)\/0 <= (D+u-g)-(3))
 (extra202:0 <= (13)-(D+u-g)\/0 <= (D+u-g)-(14))
 (extra203:0 <= (18)-(D+u-g)\/0 <= (D+u-g)-(19))
 (extra204:0 <= (29)-(D+u-g)\/0 <= (D+u-g)-(30))
 (extra205:0 <= (34)-(D+u-g)\/0 <= (D+u-g)-(35))
 (extra206:0 <= (45)-(D+u-g)\/0 <= (D+u-g)-(46))
 (extra207:0 <= (50)-(D+u-g)\/0 <= (D+u-g)-(51))
 (extra208:0 <= (-3)-(2*k-w)\/0 <= (2*k-w)-(-2)):False:=by
 exact ugQ.peelBPEFalse
  (jYr i b v k r e w g a z u n D remU remA remT)
  jN3 0x1ce6080e8023244630160c0e0d92199210281176117411720d6e0d240d200d1c0d18800c1ce21cde10dc1cda1cd61cd210d01cce1cca1cc610c40c3c0826249c805e805d805c0808805b805a381a805918288058115a0d5a80578056805580548053805280518050804f804e804d804c0cb20cb4182a801a804b804a1c9e1c8a1c7e80498048804780120806804680198045804480438042082e80418040803f803e803d0cae24aa24a824a624982490248c248424802478803c803b803a8039803880378036803580348033803280318030802f802e1c22802d1829802c1c9a802b3418802a8029103410c210c010be802880270cb0004024741c72246c1c66802624601c5a802524541c4e343804040d820978802410ae80131c9680228021195c8020801f0c420c141c921c8e1c861c821c7a24681c62245c1c562450102a1c29801e801d801c104220a4082a801b1c7620a2801810290ca01c6e1c5e801780168015801418a01c481c4480111c6a80101c52800f0c34800e800d0000800b800a80088009202e80060c4a8007800114368005140c80048000800380022010 0x186a6055a0cb0170703ad06580ba0a30000000004bc802b0206a25e4004982b00000d06580ba02f0195e6055a0cb0170000020bc202800300000d06580b9c5f00000718ca0690bb00000715ca0690b900000d06580b9c8b00000d06580b9c7f000000000a1b90bd000000000a0690bd000000000a1b90b7000000000a0690b7000000000c15004100000f07ca06a44700000000065090af020540005a0cb01700000201c202800f02816312c80a804100000c05c202880f00000f07ca1ba43f06832c05d209a0110000040ade0f940d000000000c16882f0000050b5a0cb0170195e62cc016882b00000d06580b9c73000000000a1b90bb000000000a1b90b900000f07ca06a43f04022201c020902b000004054403802b0000091b50089c6b0000091a50089c670000091850089c5f0000091750089c5b0000091550089c530000091450089c4f00000911d0089c4500000000061e90430000090fd0089c2300000c0ed212a0a50000000006219815022b660a8a1b80410305432bc016882b00000d06580b9c4f00000d06580b9c4500000000062590430000000010089c6f00000f07dc0e940d0281a456c016882b00000d06580b9c6700000d06580b9c5b0000000010089c630000000010089c570305430d4016882b00000201c020902b0000000010089c4900000000061a983d0208660a8a1b8041000000000417802d0302a201c202804100000000041780010281a410c016882b03854d06580b9437000000000403802b0000000004bc8009000000001c0ea0a30215e60a8a1b804103054310c016882b0000042bc016882b0186a612c016882b00000000020280030000000004038041000000000c59940d018866284016882b03054312c016882b0000000006c19816000000000621981600000000062198a103854d06580b940d018866055a0cb017000000001e10940b000000001e0f94370202a0105a0cb017000000000202880f00000d06580ba011000000001e0f940d000000001e10943700000000061a9816000000000016882b000000001a0cb017
  (pS 26 (pS 27 (pS 28 (pC 5649 1 0xe982c0bef2fb6ee1f4d45cb8b23c58b) (pS 30 (pS 31 (pC 5649 1 0x3469886f30d38b) (pS 32 (pS 33 (pC 4433 1 0x36ddb12b85) (pC 18551 47 0xe089e14045b0e179a58b23a46532c59302909c0b097424f9efa658be607e82e05dfd87f4bb4ce267b58180831149584a71739c52fc41c0bbfb0fe97699c4cd694b06488a4ac2538b98e5995f25f37acaac5c10e5b132c39cca705488a4ac2538b94e287ea98177f61fd2ed338992d2860a51149584a71721c4efd4b02efec3fa5da67131da4ec10188a4ac2538b8ce5989e037cdeb2ab1704396c4c50e7311c1422292b094e2e23899fa8605dfd87f4bb4ce261b499827445256129c5c2712bf4ec0bbfb0fe97699c4c1692b03f62292b094e2e03965f7a237edbf6a5b9e2bd50f9267c97e1ce5f3826445256129c5be7123f4cc0bbfb0fe97699c4bd692302e88a4ac2538b78e037e5d8177f61fd2ed338976d036004c45256129c5ba72cb8f446fdb04d4b73c57aa1f24cf92e439cb871ec44256129c5b8700bf24c0bbfb0fe97699c4b7691310c9584a716d9c95f10c0bbfb0fe97699c4b5690b10c9584a716d1cb2cb806f9bd65562e0872d89661ce593fe8884ac2538b64e7cfa4605dfd87f4bb4ce258b4818864ac2538b60e46f91605dfd87f4bb4ce257b47d8864ac2538b5ce5959fd5f37acaac5c10e5b12b439cac7f11109584a716b1ced89a4ac6562e0872d8956d1e62192b094e2d5390be198177f61fd2ed338952d1d62192b094e2d4396537e97cdeb2ab1704396c4a70e7299f1444256129c5a62573e3f16c0bbfb0ff1a67c948d1c6218f3094e2d19e3f14c09bfb0ff1a67c944)) (pC 5649 1 0x3c7f588b1f4a9cb8b23a98b))) (pC 18551 31 0x1c113c280db61c2c14a532e2c8e458b0486c3858294a65c591c8b16028dd0d856ca6ed9ac33967960c2f3605863b34591d1329962c9b8cdacf71c95a670ab9bead667162c8f698cb16074f8400bc0b0ad678b23a46532c5e2c67a2edc56514e1d2102d2c985215e8926e88ce32c3a258573c789f0847f9c0b1f51932e2c4f14c580db6105652c591ddb29962f80daea6c994ca9741fcb625db40d8013092a83094e2dd3935b8269b2b1958b821cb625cb5359c7b092283094e2eb3805ba60b035a649454c19e8633896ed226123506129c5b6725485364ca654ba0fe5b12d5a42c246a0c2538b68e2c601a6cac6562e0872d8966d2c7fa124506129c5d573e5d30581ad348a2a60cf4319c4b16903091a83094e2d8391a8a9b26532a5d07f2d895ed1f6123506129c5ae715bf54d958cac5c10e5b12b5a56fc4248a0c2538ba869743762ca5d093d4bf6d110772cf3da627ebe76d698b43494c4d22b68f3091a83094e2d5390a329b26532a5d07f2d8952d1d6123506129c5a87153e94d958cac5c10e5b129da54f14248a0c2538ba669743762ca5d093d13f6d110772cf3da4b7ebe7c75a62d0d253134891a38c246a0c2538b4678ca5364ca554ba0fe5b128881a34c246a0c2538b3ea04226))) (pS 37 (pS 31 (pC 5905 1 0x21a621a561538b) (pS 32 (pS 34 (pC 4433 1 0x5eca692b1558b821ed89) (pS 35 (pC 5905 1 0x21c621a561538b) (pS 36 (pC 4433 1 0x92cb692b1558b821ed89) (pS 91 (pC 5649 1 0x18b2dca635987) (pS 39 (pC 4433 1 0x2ae63351b7385) (pS 40 (pC 5905 1 0x21d621a561538b) (pS 41 (pC 4433 1 0x22146692b1958b821ed89) (pS 42 (pC 5905 1 0x21e621a561538b) (pS 43 (pC 4433 1 0x23b62692b1958b821ed89) (pS 92 (pC 14353 1 0xf154b8f29905987) (pS 45 (pC 4433 1 0xcd83351b7385) (pS 46 (pC 5905 1 0x21f621a561538b) (pS 47 (pC 4433 1 0x22351692b1958b821ed89) (pS 48 (pC 5905 1 0x220621a561538b) (pS 49 (pC 4433 1 0x23e64692b1958b821ed89) (pS 93 (pC 14353 1 0xfd54baf29905987) (pS 51 (pC 4433 1 0xed8b351b7385) (pS 52 (pC 5905 1 0x221621a561538b) (pS 53 (pC 4433 1 0x22548692b1958b821ed89) (pS 54 (pC 5905 1 0x222621a561538b) (pS 55 (pC 4433 1 0x802d2692b1958b821ed89) (pS 94 (pC 5649 1 0xf735ca635987) (pS 57 (pC 4433 1 0x64e73351b7385) (pS 58 (pC 5905 1 0x101b002622a561538b) (pS 59 (pC 4433 1 0x806d7692b1958b821ed89) (pS 60 (pC 5905 1 0x448c0ba22a561538b) (pS 61 (pC 4433 1 0x848e6692b1958b821ed89) (pS 95 (pC 5649 1 0x265421ca655987) (pS 63 (pC 4433 1 0x13db84335237385) (pS 64 (pC 5905 1 0x112b03f622a561538b) (pS 65 (pC 4433 1 0x84ae7692b1958b821ed89) (pS 66 (pC 5905 1 0x44cc13a22a561538b) (pS 67 (pC 4433 1 0x84ce8692b1958b821ed89) (pS 96 (pC 5649 1 0xca15097aa56e587) (pS 69 (pC 4433 1 0x141b84b35237385) (pS 70 (pC 5905 1 0x113b040622a561538b) (pS 71 (pC 4433 1 0x84ee9692b1958b821ed89) (pS 72 (pC 5905 1 0x450c14a22a561538b) (pC 18824 48 0xa0b60302d6e578962b1962d1311de27d25632b170438b626244988703c3b88a256114e2e206787ee486e6a568ce161cc785752433ea95a32c3c311309de17d25632b170438b626144984703c1b88a256114e2e108982ef07e92b1958b821c5b130624c1381e05c4512b08a7170433c0f72407352b4670b0263bfba9201f54ad1961e00897eeeffe92b1958b821c5b12fe24bf381df5c4512b08a716fc44be777df4958cac5c10e2d897d125f1c0ef6e2289584538b7c19defb91eb9a95a33857b31de5d48f4faa568cb0ef444bc7779f4958cac5c10e2d8979125e1c0eeee2289584538b78225dbbbbfa4ac6562e08716c4bb892ece077571144ac229c5bb0ceebdc8e9cd4ad19c2ba99fda91d1f54ad1961dd08972ffdd25632b170438b625cc4972706d62289584538b72225c3ed74958cac5c10e2d8971125c1c1b188a256114e2dc06d8ddad9a95a33856f335356b7aa568cb0edc44b67d4e92b1958b821c5b12da24b63834b1144ac229c5b6112d5f4ba4ac6562e08716c4b5892d4e0d0c4512b08a716d43686ececd4ad19c2b49999ab3bd52b46587682259be674958cac5c10e2d896712599c19588a256114e2d988964f95d25632b170438b625944964706462289584538b641b2376366a568ce158cc82d58dea95a32c3b11181c174958cac5c10e2d894f130301062289584538b4e214b20e92b1958b821c5b129a22960c91144ac229c5a60d92e14cd4ad19c2a59952a14f54ad1961d84850ea692b1958b821c5b1292))))))))))))))))))))))))))))))))))))))) (pC 10632 3 0x17be29f8423fce058fa8c8cb8b13c298b5cc04447164722651962d7b29e2ba3662f6b750438b6248914))) (pS 23 (pS 33 (pS 80 (pS 139 (pC 14609 1 0x30a3548b7152b46587) (pS 34 (pC 12673 1 0x9b748bfb9da95a3385) (pS 140 (pS 32 (pS 36 (pC 5649 1 0x62ef6daedc5655387) (pS 91 (pC 5649 1 0x616cb62a46e587) (pS 39 (pC 4433 1 0x2ae631d1b7385) (pS 141 (pC 14609 1 0xce9548d7152b46587) (pS 41 (pC 12673 1 0x65d237ee611942d85) (pS 142 (pS 43 (pC 5649 1 0x78f077235987) (pS 92 (pC 5649 1 0x65162a36e587) (pS 45 (pC 4433 1 0xcd831d1b7385) (pS 143 (pC 14609 1 0xcf5548f7152b46587) (pS 47 (pC 12673 1 0x115d23fee611942d85) (pS 144 (pS 49 (pC 5649 1 0x7ef177235987) (pS 93 (pC 5649 1 0x65262a36e587) (pC 14728 48 0x621e4cc5c4ad19c29975ca731712b4670a69d72dcc5c4ad19c29a95cc731712b4670a620dcd731712b4670a6cadce731712b4670a6d2dcf731712b4670a6dadd0731712b4670a04d6d01816b72bb9b158cb160fedd03dc902cc3b9a806dadd27f8e95a3385713363549f73d2b465879f1b6376b63a568ce15bccd4d5ad9e95a32c3b701a9b9e7b92059876d4f0da5ba4ef1d2b4670ad66686a93ae7a568cb0f3a3686ecec74ad19c2b49999ab3b3d2b46587680333738f7240b30ece9c1b2b749be3a568ce1594cc8d526dcf4ad1961e6c6c8dd8d8e95a338563320b56367a568cb0ec40416e69ee481661d3d343106e933c74ad19c2a69992a932e7a568cb0f32364b8531d2b4670a96654a8533d2b465876102a5cc3dc902cc3a4a606a57497e3a568ce151cc80d525dcf4ad1961e5d41b84b1d234670a8a650a84b3d2b46587600285cb3dc902cc3a1a5869d7495e3a568ce1504c7ed5255cf4ad1961e553db8431d234670a7e64ca8433d2b465875f0265ca3dc902cc39ea5065d7493e3a568ce14ecc04d524dc54ad1961e4cc9ce63a368ce14e4c499acf48d1961d783df277230b30e6e9210ba48fdcc23285b0a6a6006a922e2a568cb0f220ed8b1d1b4670a66))) (pC 4433 1 0xa6f8b3171237385))))))) (pC 4433 1 0x18678331712b7385))))))) (pC 6417 1 0x5cdf6c4ca2c591e318658b)) (pC 4433 1 0x26f7b3171237385)))) (pS 87 (pS 88 (pS 32 (pS 34 (pC 5649 1 0x14857a2edc5665387) (pS 90 (pS 36 (pC 5649 1 0x62c668235987) (pS 91 (pC 5649 1 0x185b2d96646e587) (pS 39 (pC 12625 1 0x1573182eb75ad9b337385) (pS 89 (pC 10632 37 0x55f43c94e48d19c29867a2e4a72568ce1433e8f929c91a3385a6fa4e4a72468ce143be97929c91a3385310f4dc94e4ad19c2b27d3f2539234670a65dea3929c95a33859efa9e4a72468ce14d3bd5725392b4670b41f57c94e48d19c29a97ace4a72568ce1411de880c0b5b95d2d8ac658b364b85368cad19c2a59952a14cb32b465876102a7ac7412059874956014bd5ba0902cc3a3aad41b84b68c8d19c2a29942a12cb32b46587600287aa7412059874355013bd4ba0902cc3a0aa53db84368c8d19c29f9932a10cb32b465875f0267a87412059873d5400bbd3ba0902cc39da9cc9ce6d18da33853931266b2cc8d1961d783df4ce8230b30e6ea60087a5741205987355283b62da31b4670a666526598da32c3aebf7a47411859873152008bd1ba0902cc397a8c19b06d18da33852d328b2cc6d1961d71e3d13a08c2cc395a88019e85d0481661ca542) (pC 14728 19 0x4775580ba962c8e4eca32c581d73cb5701752c591c9d94658b02882b56ed5d9b36849e4efa32e33b50e0cc7da8ab75fef463234670a619761ef4632b4670a19bb1f7a3191a3385a6dd97bd18c8d19c2876ecfde8c6468ce14c42ed3de8c6568ce140eb9eab01816b72b9bb158cb163dbb472ec61661cdd68010bb372ec81661cd5660ed8ba8ef60568ce14ccca4c93a8e0568cb0ebafd764e5d8c2cc398ac8045762e5d902cc397ac419b0751dec0ad19c296994592751c0ad1961d71e2ec1cbb1859872b580032ebdcbb2059872957ab95a))))) (pC 14728 5 0x4daa33aaf35b3334670a075cf2d5c06b32c591c8994658b028e6b56ed5d9b36849e44fa32e33b50e0cc7da89b76def463234670a62d8cef4632b4670b8aed9cbb185987245b2b95a))) (pC 6161 1 0x5cdf56b328b1647b0c658b)) (pC 14728 5 0x1a54735ab5ad9b37465e849e22e33b50e0cc799a4a30aeabaed559a033855218a357372d782b66768ce140a39ad5bb5766cdd197a12788b8ced438331f6a5cdf6a3328b1647b761962c0a86c2b66cb78d4fe44fdb2ef0871679e029e6eab76e2b30538722102dd5a)) (pC 10632 24 0x1dc3e880ba94a32e2c8e22c5936adef4415b3334670a6195707a20ad99da3385a6d5c5e8e6b66668ce14c42ae4f4735b33b4670a090c06b324591cdd94658b1ef93316d2053873749112b6190da97bc06f50da338935110b091ae184538b342163b0c038177f61fee368ce24cc458ff4248b86114e2d55fbc598b69029c398a4088d90e9b752867d030ee15892f10fb091ae184538b2e215bb0fd605dfd87fb8da33892d115bf10922e184538b5478f0662da40a70e568e2216c319b52f780dea1b467125221d61235c308a7165042a761f4c0bbfb0ff71b467124e22a78a1245c308a716a6c5decc5b4814e1c91185ee4326dd4819f40c3b8562488434c246b86114e2c7d70))) (pS 80 (pS 31 (pC 6161 1 0x869886a0c2538b) (pS 34 (pC 4465 1 0x2f7e298137f61fe86d3389) (pS 30 (pS 35 (pC 5649 1 0x871886f30d38b) (pC 18536 42 0x22c06b324591e6b29962d0a5f8838177f61fe359f2534452c192228f3094e2d306c970a78303359c2a59952a14c54ad32c3b090a19166a975319f40c3b958949114305288a3cc2538b48213bf52c0bbfb0ff1acf928e2276080c451e6129c5a328370978302b59c2a29942a12c54ad32c3b010999166a175319f40c3b958943113304e88a3cc2538b42212bf4ec0bbfb0ff1acf9282225607ec451e6129c5a027b70878302b59c29f9932a10c54ad32c3af909191669975319f40c3b95893d112302e88a3cc2538b3c201bf2ec0bbfb0ff1acf92762036004c451e6129c59d1939cf06d48d670a72624cd62a469961d78802c8b324d66633e818772b126e2226218f3094e2cd8895f10c0bbfb0ff1acf926a2216218f3094e2cd01db17836a46b385333293151b4cb0ebab2d671316d86d4d5b95d7b159962fcfeab22b87ecebbb138ac2a3e7b3b1697945616eca231110310c7984a71660446f91605dfd87f8d67c92f10fb10c7984a7165c0cd83c1b52359c29699458a8da65875c596b3898b6c36a6adcaea58accb17e7f55895abf575dd89c56151dbd5d8b4bca2b0b74511588798863cc2538b2a2217c3302efec3fc6b3e49488758863cc2538b2815731e0da91ace149cc2d96c548d32c3adacb59c4c5b61b5356e5744c56658bf3faa96ac7fa3aeec4e2b0b25f4762d2f20ac2dc94448)) (pC 5905 1 0xdb017524591e265658b)))) (pC 5649 1 0x135b405d4a5cb8b23c58b))) (pS 81 (pS 188 (pC 18280 23 0x306d80ec8294acb8b23a2c5e24301d905295971647458bc2882b56b5ec9bacbd093d1719da87198f576135b5876416730ad975b95d162d4042c11603b20a58b23eacacb1635caac9098654b854c49a892b800c453cc2a716681ad635900cc32a5c2a624cc458f122229e61538b552ac8bbb3c1294c298ad34557662a56b2c3dd86b8d594530ca970a9892f12371ea229e61538b2e0d6adacfa98654b854c49688ade224453cc2a716a85589775782529852b5a632aeac54ad6587ba0d70ab23261952e1531252242e3a4453cc2a716501ad5359e930ca970a989271153c1688a79854e2d4caa5aee8f04a530a48b4ca55d18a95acb0f721ae5feb25261952e153124478cdbb4df764167314d975b95ca62c84497df05188a79854e2c7c3c) (pC 18824 27 0xbcca30adb6bb502dc680ce17051aa1be6d94ddb3586716797829528e6982b65476cd619c59e5e0a79b6dd900478ace14e1c896e21623b6d0105b8cd164724651962ef32d3bde4bdddd660ce16f3893bee4bdddd660ce16f3913bfe4bdddd660ce16f3493c0e4bdddd660ce1711decf0803bc0809f424f397d1962f0099e03db640a70e72c02aa4b86dd8175a62ace914c49b8805e084452cb08a7166c552170dbb95ad3156748a624d4495c0062296584538b3460033bf7b6c814e1ccd7e559170dbbf9ad3156748a624c44f9c2288a596114e2cc0aa8ae1b771b5a62ace914c497891b8f5114b2c229c59731ea77cf6d9029c396af8ab12e1b77db5a62ace914c49589db819114b2c229c59515465c36ee16b4c559d229892912171d22296584538b2863a4ef5edb205387275e96435fc6b25bebacc999008714f249125ec82c0d8da6fa748cb8b238531642f107c14a888c857a91b9816e357e273fb0cbcb2360a42bb6c814e1c88b0)) (pC 18037 2 0x165c18e251c2d96b2a20ad588961cfdcbd093e2e33b50e663f0))))) (pS 29 (pS 193 (pS 27 (pC 5649 1 0xe511184cc62dbb93ecf16478bcf) (pS 37 (pS 194 (pC 14609 1 0x397f09c3462570e08bcf) (pS 32 (pC 18824 23 0x6952888c266316ddc9e2cf16471179e074f8423f4c5b013c591cdd94658b4016d29222f2608a607c49b8889868c4ac229c59b0cb7c8e22f241ae114c0f8d351a44bc0f90e1a519b12b08a71f9032df1f88bc9067845303e34cce5be3b868c62c4ac229c7e391f2d32222f2608a607c4988881868c4ac229c5980cb7c6e22f2417e114c0f8d2f396f8ce1a316b12b08a71f8c32df1788bc905b845303e34b4e5be2b868c56c4ac229c7e291dad31222f2608a607c4958879868c4ac229c5950cb7c4e22f2414e114c0f8d29396f88e1a3312b8453e7e20cb7c3e22f2413e114c0f8d27396f86e1a32246114e3f0d25b49688bc9422981f124821c61a312b08a7164632df0b88bc9045845303e3488a4) (pC 18824 26 0x7962d80847719a2c8e44ca32c5ae603c3e9922c8e72ca32c5b2739eef8702b4670a72624cd649eec4660cb0ebc401693e5a366376b750438b624dc444c346c96114e2cd8895bec8605dfd87fc9da338935110b0d1b2584538b34076c5eef8702b4670a66652649eec4650cb0eba47cc8f968d98ddadd410e2d893111030d1b2584538b302236fb458177f61ff2768ce24bc43ec346c96114e2cb819b07bbe1c0ad19c2969945927bb119432c3ae11db13e5a366376b750438b624ac43cc346c96114e2ca8885bec6605dfd87fc9da33892910eb0d1b2584538b2815731eef8702b4670a4e616cb649eec4660cb0eb692efb2d8137f61ff2768ce2490438c346c96114e2c8d925eefb298137f61fc9768ce2488434c37309c23b8cc1979c4043c8a6e7f1279e3e))) (pC 5653 2 0xc505b01e105fcce5cb8b23c58b0505b01752972e2c8f162ee))) (pC 5649 1 0xa51dd84cc62dbb93ecf16478bcf)) (pC 17937 1 0xa511184f3ae62dbb93ecf16478bcf)))
  ⟨⟨⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q3,⟨q4,q5⟩⟩⟩,⟨⟨q6,⟨q9,q10⟩⟩,⟨q11,⟨q12,q13⟩⟩⟩⟩,⟨⟨⟨q15,⟨q19,q20⟩⟩,⟨q21,⟨q23,q24⟩⟩⟩,⟨⟨q25,⟨q26,q27⟩⟩,⟨⟨q28,q29⟩,⟨q30,q31⟩⟩⟩⟩⟩,⟨⟨⟨⟨q32,⟨extra33,extra34⟩⟩,⟨extra35,⟨extra36,extra37⟩⟩⟩,⟨⟨extra38,⟨extra39,extra40⟩⟩,⟨extra41,⟨extra42,extra43⟩⟩⟩⟩,⟨⟨⟨extra44,⟨extra45,extra46⟩⟩,⟨extra47,⟨extra48,extra49⟩⟩⟩,⟨⟨extra50,⟨uiW,ukR⟩⟩,⟨⟨uey,extra54⟩,⟨extra55,extra56⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨extra57,⟨extra58,extra59⟩⟩,⟨uig,⟨extra61,extra62⟩⟩⟩,⟨⟨extra63,⟨extra64,extra65⟩⟩,⟨extra66,⟨extra67,extra68⟩⟩⟩⟩,⟨⟨⟨extra69,⟨uj4,uju⟩⟩,⟨extra72,⟨extra73,extra74⟩⟩⟩,⟨⟨extra75,⟨extra76,extra77⟩⟩,⟨⟨extra78,extra79⟩,⟨extra80,extra81⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra82,⟨extra83,extra84⟩⟩,⟨extra85,⟨extra86,extra87⟩⟩⟩,⟨⟨extra88,⟨extra89,extra90⟩⟩,⟨⟨extra91,extra92⟩,⟨extra93,extra94⟩⟩⟩⟩,⟨⟨⟨extra95,⟨extra96,extra97⟩⟩,⟨extra98,⟨extra99,extra100⟩⟩⟩,⟨⟨extra101,⟨extra102,extra103⟩⟩,⟨⟨extra104,extra105⟩,⟨extra106,extra107⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨extra108,⟨extra109,extra110⟩⟩,⟨extra111,⟨extra112,extra113⟩⟩⟩,⟨⟨extra114,⟨extra115,extra116⟩⟩,⟨extra117,⟨extra118,extra119⟩⟩⟩⟩,⟨⟨⟨extra120,⟨extra121,extra122⟩⟩,⟨extra123,⟨extra124,extra125⟩⟩⟩,⟨⟨extra126,⟨extra127,extra128⟩⟩,⟨⟨extra129,extra130⟩,⟨extra131,extra132⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra133,⟨extra134,extra135⟩⟩,⟨extra136,⟨extra137,extra138⟩⟩⟩,⟨⟨extra139,⟨extra140,extra141⟩⟩,⟨extra142,⟨extra143,extra144⟩⟩⟩⟩,⟨⟨⟨extra145,⟨extra146,extra147⟩⟩,⟨extra148,⟨extra149,extra150⟩⟩⟩,⟨⟨extra151,⟨extra152,extra153⟩⟩,⟨⟨extra154,extra155⟩,⟨extra156,extra157⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨extra158,⟨extra159,extra160⟩⟩,⟨extra161,⟨extra162,extra163⟩⟩⟩,⟨⟨extra164,⟨extra165,extra166⟩⟩,⟨extra167,⟨extra168,extra169⟩⟩⟩⟩,⟨⟨⟨extra170,⟨extra171,extra172⟩⟩,⟨extra173,⟨extra174,extra175⟩⟩⟩,⟨⟨extra176,⟨extra177,extra178⟩⟩,⟨⟨extra179,extra180⟩,⟨extra181,extra182⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra183,⟨extra184,extra185⟩⟩,⟨extra186,⟨extra187,extra188⟩⟩⟩,⟨⟨extra189,⟨extra190,extra191⟩⟩,⟨⟨extra192,extra193⟩,⟨extra194,extra195⟩⟩⟩⟩,⟨⟨⟨extra196,⟨extra197,extra198⟩⟩,⟨extra199,⟨extra200,extra201⟩⟩⟩,⟨⟨extra202,⟨extra203,extra204⟩⟩,⟨⟨extra205,extra206⟩,⟨extra207,extra208⟩⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem uAoz {j:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4<=j) (mid:Middle69 i v k r e w g a)
 (tw:(e+u)%4=0) :
 0<=46176*i-48400*v+7900*k+32100*r-14381*e-6676*w-17719*g+17719*D:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 .refine uDyS (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii; omega
  .clear * - bi; omega
  .clear * - bn; omega
  .clear * - iv; omega
  .clear * - en; omega
  .clear * - eu; omega
  .clear * - rn; omega
  .clear * - ki; omega
  .clear * - so; omega
  .clear * - an; omega
  .clear * - ord; omega
  .clear * - lo; omega
  .clear * - ; omega
  .clear * - ms; omega
  .clear * - tw; omega
  .clear * - tw; omega
  .clear * - g0; omega
  .clear * - wi; omega
  .clear * - z3 vn iv ii; omega
  .clear * - z3 vn iv ii; omega
  .clear * - zl; omega
  .clear * - bd73; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
 .refine uDyT (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii; omega
  .clear * - bn; omega
  .clear * - iv; omega
  .clear * - eu; omega
  .clear * - so; omega
  .clear * - lo; omega
  .clear * - ; omega
  .clear * - ge gd; omega
  .clear * - far; omega
  .clear * - far; omega
  .clear * - bd73; omega
 .refine uDyU (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii; omega
  .clear * - bn; omega
  .clear * - eu; omega
  .clear * - rn; omega
  .clear * - so; omega
  .clear * - ord; omega
  .clear * - tw; omega
  .clear * - tw; omega
  .clear * - zz; omega
  .clear * - ve iv ii; omega
  .clear * - near; omega
  .clear * - near; omega
  .clear * - near; omega
  .clear * - bd73; omega
  .clear * - er gd zd; omega
 .refine uDyV (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii; omega
  .clear * - bi; omega
  .clear * - bn; omega
  .clear * - vn; omega
  .clear * - iv; omega
  .clear * - en; omega
  .clear * - eu; omega
  .clear * - so; omega
  .clear * - an; omega
  .clear * - zn; omega
  .clear * - ord; omega
  .clear * - lo; omega
  .clear * - ; omega
  .clear * - ; omega
  .clear * - ; omega
  .clear * - tw; omega
  .clear * - tw; omega
  .clear * - ge gd; omega
  .clear * - zz; omega
  .clear * - ve iv ii; omega
  .clear * - high; omega
  .clear * - high; omega
  .clear * - high; omega
  .clear * - high iv ii; omega
  .clear * - high iv ii; omega
  .clear * - bd73; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZhPayNil73
