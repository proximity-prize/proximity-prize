import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a b c d e f g h j k l m n o p q:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(r:j)(s:k)(t:l)(u:m)(v:n)(w:o)(x:p)(y:q):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 r s t u v w x y)
private def iY(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def kS(a b d1 c d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 b)) (Nat.shiftLeft d2 c)
private def sD(a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def BH(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def XJ:=0x222146e1d8a700bd271f95a128ad094a4e3e79fdba0a232d76938f837f5ea88e206f
private def _h1:=0x1162df015c453689216e82f4394aaca82f439daf857b4490b70a201e6a1377019240e7
private def TP:=0x422146e0ec53da4e3e95a1285684a2938f9e0fb74145271f437f5da32d7b511c40df
private def _h3:=0x8b16fe9216e845368114da2485ba0bd0f02f439d6f857b4490b78a201e6a13788ed440df
private def _h4:=0x610e0b30255654a29b704427b336d17393fb590e0884f7234b9a422bd2343187c
private def _h5:=0x22973c0bd0f65987445368229b44b30e6e7a1bce0b7e435a632d712cc3b5f9040df
private def _h6:=0x2050a21e16a58e06255f09bbba19bbbb5f8d4ed6fec4abc2fff400a2b775b510906df
private def _h7:=0x442148210a9b4ff12d0163e42
private def _h8:=0x6b16f29a05c48a6d0229b406817352e7c4b74f35ff0a97f914da0340bd1b0e3b
private def _h9:=0x1162df3490b7108a6d008a6d0490b7105e87205e87359f9216e45100fcc2bdb2d426e4476a3b
private def _ha:=0x22973c02f439659871114da0229b412cc39b9fa1bcfac86b412cc3ce32d722fc83b
private def _hb:=0x7396bac8114dbd08a9514dbc514dbc445464536e3ce49e723c3f817f31115086c71a9c27d836f
private def _hc:=0x4042146e00ec53905684a015a129b0fe938fc0606f704bd11f4371391807545b
private def _hd:=0x2290a3727629c606f7021d5a1295684b7037bbfc7f2d2ffc6a7073e9874851e4d25c1a7
private def _he:=0x12114842d0ff40b0fff84d0334
private def _hf:=0x810851b807629d05684a02b425343f6dd0505271f842fb037ba68c3b41a850fa
private def _hg:=0x1ca31ea72589f70a4e3f021d038e25038e3549c7ec0afeabe7d6c18fcf8d4e057ccac5c1a7
private def _hh:=0x2085ba7c2c2cfd7f4b749bbba1377743fa5bb90aa15196be5e39724f867f530ba9fd2dc0ff
private def _hi:=0x114428dc8ec5386a143cccb0202795a1292b425ad4286e6cb757af9958b197c2692c257
private def _hj:=0x4042d17e495a12805684a5fffc856fe981bded857250350a1c5d252d0dd8a7d7
private def _hk:=0x1008428dc00ec53882b425005684a5d7fd271fc4606f71cdba0a7f50a1c2d18769b
private def _hl:=0x310ca1016081036585324b06164842
private def _hm:=0xfde7a422e0810f14da629b6a2e0b7059adb0ebb7808a8d5e7d9a7bb54207
private def _hn:=0x2020684e4ab425015a129581bdcd27f5277c32692f7b84c52dc03687d8a7d7
private def _ho:=0x30bd25196082840206cb0a461648ae
private def _hp:=0x1042146e03b14f05684a05684a803aa2547e938fd581bdc0bd11c3bf9b89c835f
private def _hq:=0x4206817a067d24133e9228d02f0ca886970e8fd4afe8809cd2d94e437f8a3f1b97ee
private def _hr:=0x828b65392a4efb68129bbba29bbbaaa93be6233b2eb1eee2b1eeea5fc8addc9dfea58f82ef
private def _hs:=0x9340b9229b4114da0681736c38ada2fcd47d8b7d9387e0b7d14da468177bd0f817f
private def _ht:=0x9340b8914da0453680d02e36c3896d17e6a3f62df3270fc107d14da0340bdaf43f7
private def _hu:=0x481a05ed14933e92267d254681799510db8747ea3fcb6538c1f4404e1ffe372f82ef
private def _hv:=0x1ca43a3f4c856f01dd90ade5038e25038e2dcfb215bc27fad8057963dde877ce4baf2ded89f7c177
private def _hw:=0x828851b847629c0d428702b425095a12a66cb754cfe6562c93fc2692caccb0356a14305df
private def _hx:=0x101a50674e8c147f8862e801fb027fc28147
private def _hy:=0x65a2fc1d6b7a75adc88a6d0229b60705928bf2a2bb851be18bb0b4f00fceb5b819e871e41bf
private def _hz:=0x121148429f7f07c277fa059ab6
private def _hA:=0x1f968bf04d25c087114da44536d2692ed9ef8d851bea0f83db7197d66cb86de77b04247
section ProofsZhPaySd73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.tW
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
set_option maxRecDepth 22000
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZhPaySd73
section ProofsZhPayNil73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.tW
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private lemma m0H{i b v k r e w g a z u n D remU remA remT:ℤ}
 (B:0<=i)
 (C:0<=i-b)
 (E:0<=b)
 (G:0<=1-i-v)
 (H:0<=e)
 (I:0<=1-e)
 (J:0<=r)
 (K:0<=k+i)
 (L:0<=2*k-w-4*v+3*i-b)
 (f:0<=a)
 (h:u<=z+k-r+w/\z+k-r+w<=u)
 (j:0<=D+remU)
 (l:0<=1-remU)
 (m:0<=k-a-2*g+2*w\/0<=2*k-r+2*w)
 (o:0<=remT)
 (p:0 <=-remT)
 (q:g<=0/\0<=g)
 (s:0<=r+i-w)
 (t:0 <=-v\/0<=r-2)
 (x:0 <=-v\/0 <=-w)
 (y:0<=D+k-r+w\/0<=D-k+r-w)
 (A:0 <=-1-(46176*i-48400*v+7900*k+32100*r-14381*e-6676*w-17719*g+17719*D))
 (c:0<=(0)-(e+u-z-remT)\/0<=(e+u-z-remT)-(4))
 (d:0<=(-2)-(r-e)\/0<=(r-e)-(0)):False:=by
 exact tW.Ci
  (jYr i b v k r e w g a z u n D remU remA remT)
  jN0
  (WD 22 (WD 20 (WD 18 (jI 2237452 0x4967d245c9e1872785071df3b16fcc78d331c77cee49f7a7ee4f09b3e927536f824f) (jI 2425868 0x24e7d20793c11c9e0438ef39e3485536f89c778ec5bfbd3fe4f01e7d20d62df824f)) (WD 18 (WD 13 (jI 2102283 0x81e1891c1660e0b24634f36a97ea4e3de9f9c164d14da77a1f931a781af) (jI 2102283 0x9453689c1660e0b2c71df131a7dbdb7de9f9c164d14da77a1f931a781af)) (jI 2368395 0x90cfa4b2e9620ba58a0e3be8a886954dbe038ef9b16fe7af82a972b16fc097))) (WD 18 (WD 23 (nN 0x3db02f) (jI 2102157 0xce3be114da47b6e514da114da07b6f4311a5edbe1edbe7a7b1a7c0f6ddde87c097)) (WD 19 (jI 2102157 0xce3be114da47b6e514da114da07b6f15c229edbe1edbe7ab8f6dd5e87c31a7c097) (jI 2290573 0x1229b09edb18a6c114d80f6da570815e87c5c5be2e2df3d5cf6d938ef04e1fc097))))
  (_6 B (_2 C E) G (_2 H I) J (_2 K L) f (_2 h j) l (_2 m o) p (_2 q s) t (_2 x y) A (_2 c d))
  (by decide+kernel)
set_option maxHeartbeats 125000000 in
private lemma m0I{i b v k r e w g a z u n D remU remA remT:ℤ}
 (m:0<=i)
 (o:0<=b)
 (p:0<=1-i-v)
 (q:0<=1-e)
 (s:0<=2*k-w-4*v+3*i-b)
 (c:0<=D+remU)
 (d:0<=1-remU)
 (f:0<=g-16)
 (h:0<=r-g)
 (j:0<=2*r+i-w)
 (l:0 <=-1-(46176*i-48400*v+7900*k+32100*r-14381*e-6676*w-17719*g+17719*D)):False:=by
 exact tW.Ci
  (jYr i b v k r e w g a z u n D remU remA remT)
  jN1
  (jI 2146699 0x5528d02f117048a6d229b5eda1c164feaf7b69f58f401)
  (_8 m o p (_2 q s) c (_2 d f) h (_2 j l))
  (by decide+kernel)
set_option maxHeartbeats 125000000 in
private lemma m0J{i b v k r e w g a z u n D remU remA remT:ℤ}
 (s:0<=i)
 (t:0<=b)
 (x:0<=1-e)
 (y:0<=r)
 (A:0<=2*k-w-4*v+3*i-b)
 (d:u<=z+k-r+w/\z+k-r+w<=u)
 (f:0<=remT)
 (h:0 <=-remT)
 (j:z<=0/\0<=z)
 (l:0 <=-v\/0<=e-1)
 (m:k<=r-w/\r-w<=k)
 (o:0<=r+i+D-g)
 (p:u<=0/\0<=u)
 (q:0 <=-1-(46176*i-48400*v+7900*k+32100*r-14381*e-6676*w-17719*g+17719*D))
 (c:0<=(0)-(e+u-z-remT)\/0<=(e+u-z-remT)-(4)):False:=by
 exact tW.Ci
  (jYr i b v k r e w g a z u n D remU remA remT)
  jN2
  (WD 14 (WD 9 (jI 2237195 0x11b3e9212675ca886a544350e3be52675638ef951555f1f5443404fa9b7c097) (jI 1285 0x405f8fd32)) (jI 1157 0x1811f3fe))
  (_8 s (_2 t x) (_2 y A) (_2 d f) (_2 h j) (_2 l m) (_2 o p) (_2 q c))
  (by decide+kernel)
set_option maxHeartbeats 125000000 in
private lemma m0K{i b v k r e w g a z u n D remU remA remT:ℤ}
 (q0:0<=i)
 (q1:0<=i-b)
 (q2:0<=b)
 (q3:0<=v)
 (q4:0<=1-i-v)
 (q5:0<=e)
 (q6:0<=1-e)
 (q9:0<=2*k-w-4*v+3*i-b)
 (yk:0<=a)
 (yl:0<=z)
 (ym:u<=z+k-r+w/\z+k-r+w<=u)
 (yn:0<=D+remU)
 (yo:0<=1-remU)
 (yp:0<=remA)
 (yq:0<=1-remA)
 (yr:0<=remT)
 (ys:0 <=-remT)
 (yt:0<=g-16)
 (yu:z<=0/\0<=z)
 (yv:0 <=-v\/0<=e-1)
 (yw:w<=2*g+a-r/\2*g+a-r<=w)
 (yx:0<=2*r+i-4*v-w)
 (yy:0<=4*g+4*r-2*e+5*i+2-5*w)
 (yz:0 <=-v\/0<=a-1)
 (yA:0 <=-v\/0<=1-a)
 (yB:0 <=-1-(46176*i-48400*v+7900*k+32100*r-14381*e-6676*w-17719*g+17719*D))
 (xl:0<=(0)-(r-k)\/0<=(r-k)-(1))
 (xm:0<=(0)-(e)\/0<=(e)-(1))
 (xn:0<=(0)-(remU)\/0<=(remU)-(1))
 (xo:0<=(-1)-(D)\/0<=(D)-(0))
 (xp:0<=(1)-(2*k-w)\/0<=(2*k-w)-(2))
 (xq:0<=(20)-(e+u-z-remT)\/0<=(e+u-z-remT)-(24))
 (xr:0<=(0)-(i)\/0<=(i)-(1))
 (xs:0<=(-1)-(r-k)\/0<=(r-k)-(0))
 (xt:0<=(16)-(g)\/0<=(g)-(32))
 (xu:0<=(40)-(e+u-z-remT)\/0<=(e+u-z-remT)-(44))
 (xv:0<=(32)-(g)\/0<=(g)-(48))
 (xw:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))
 (xx:0<=(62)-(u-z-remU)\/0<=(u-z-remU)-(64))
 (xy:0<=(48)-(g)\/0<=(g)-(64))
 (xz:0<=(84)-(e+u-z-remT)\/0<=(e+u-z-remT)-(88))
 (xA:0<=(64)-(g)\/0<=(g)-(80))
 (xB:0<=(104)-(e+u-z-remT)\/0<=(e+u-z-remT)-(108))
 (xC:0<=(80)-(g)\/0<=(g)-(96))
 (yD:0<=(126)-(u-z-remU)\/0<=(u-z-remU)-(128))
 (yH:0<=(96)-(g)\/0<=(g)-(112))
 (yC:0<=(148)-(e+u-z-remT)\/0<=(e+u-z-remT)-(152))
 (xD:0<=(112)-(g)\/0<=(g)-(128))
 (xE:0<=(168)-(e+u-z-remT)\/0<=(e+u-z-remT)-(172))
 (xF:0<=(128)-(g)\/0<=(g)-(144))
 (xG:0<=(190)-(u-z-remU)\/0<=(u-z-remU)-(192))
 (xH:0<=(144)-(g)\/0<=(g)-(160))
 (xI:0<=(212)-(e+u-z-remT)\/0<=(e+u-z-remT)-(216))
 (yE:0<=(160)-(g)\/0<=(g)-(176))
 (xJ:0<=(232)-(e+u-z-remT)\/0<=(e+u-z-remT)-(236))
 (xK:0<=(176)-(g)\/0<=(g)-(192))
 (xL:0<=(254)-(u-z-remU)\/0<=(u-z-remU)-(256))
 (xM:0<=(192)-(g)\/0<=(g)-(208))
 (xN:0<=(276)-(e+u-z-remT)\/0<=(e+u-z-remT)-(280))
 (xO:0<=(208)-(g)\/0<=(g)-(224))
 (xP:0<=(296)-(e+u-z-remT)\/0<=(e+u-z-remT)-(300))
 (xQ:0<=(224)-(g)\/0<=(g)-(240))
 (xR:0<=(318)-(u-z-remU)\/0<=(u-z-remU)-(320))
 (yF:0<=(240)-(g)\/0<=(g)-(256))
 (yG:0<=(340)-(e+u-z-remT)\/0<=(e+u-z-remT)-(344))
 (xS:0<=(256)-(g)\/0<=(g)-(272))
 (xT:0<=(360)-(e+u-z-remT)\/0<=(e+u-z-remT)-(364))
 (xU:0<=(272)-(g)\/0<=(g)-(288))
 (xV:0<=(382)-(u-z-remU)\/0<=(u-z-remU)-(384))
 (xW:0<=(288)-(g)\/0<=(g)-(304))
 (xX:0<=(404)-(e+u-z-remT)\/0<=(e+u-z-remT)-(408))
 (xY:0<=(304)-(g)\/0<=(g)-(320))
 (xZ:0<=(424)-(e+u-z-remT)\/0<=(e+u-z-remT)-(428))
 (x0:0<=(320)-(g)\/0<=(g)-(336))
 (x1:0<=(446)-(u-z-remU)\/0<=(u-z-remU)-(448))
 (x2:0<=(336)-(g)\/0<=(g)-(352))
 (x3:0<=(468)-(e+u-z-remT)\/0<=(e+u-z-remT)-(472))
 (x4:0<=(352)-(g)\/0<=(g)-(368))
 (x5:0<=(488)-(e+u-z-remT)\/0<=(e+u-z-remT)-(492))
 (x6:0<=(368)-(g)\/0<=(g)-(384))
 (x7:0<=(2)-(2*k-w)\/0<=(2*k-w)-(3))
 (x8:0<=(0)-(a-remA)\/0<=(a-remA)-(2))
 (x9:0<=(0)-(a)\/0<=(a)-(1))
 (ya:0<=(64)-(e+u-z-remT)\/0<=(e+u-z-remT)-(68))
 (yb:0<=(128)-(e+u-z-remT)\/0<=(e+u-z-remT)-(132))
 (yc:0<=(192)-(e+u-z-remT)\/0<=(e+u-z-remT)-(196))
 (yd:0<=(256)-(e+u-z-remT)\/0<=(e+u-z-remT)-(260))
 (ye:0<=(-2)-(r-k)\/0<=(r-k)-(-1))
 (yf:0<=(-4)-(k-g)\/0<=(k-g)-(-3))
 (yg:0<=(4)-(2*k-w)\/0<=(2*k-w)-(5))
 (yh:0<=(-9)-(k-g)\/0<=(k-g)-(-8))
 (yi:0<=(30)-(r-e)\/0<=(r-e)-(32))
 (yj:0<=(62)-(r-e)\/0<=(r-e)-(64))
 (c:0<=(94)-(r-e)\/0<=(r-e)-(96))
 (d:0<=(126)-(r-e)\/0<=(r-e)-(128))
 (f:0<=(158)-(r-e)\/0<=(r-e)-(160))
 (h:0<=(190)-(r-e)\/0<=(r-e)-(192))
 (j:0<=(222)-(r-e)\/0<=(r-e)-(224))
 (l:0<=(254)-(r-e)\/0<=(r-e)-(256))
 (m:0<=(384)-(g)\/0<=(g)-(400))
 (o:0<=(532)-(e+u-z-remT)\/0<=(e+u-z-remT)-(536))
 (p:0<=(400)-(g)\/0<=(g)-(416))
 (q:0<=(552)-(e+u-z-remT)\/0<=(e+u-z-remT)-(556))
 (s:0<=(416)-(g)\/0<=(g)-(432))
 (t:0<=(286)-(r-e)\/0<=(r-e)-(288))
 (x:0<=(432)-(g)\/0<=(g)-(448))
 (y:0<=(596)-(e+u-z-remT)\/0<=(e+u-z-remT)-(600))
 (A:0<=(448)-(g)\/0<=(g)-(464))
 (B:0<=(616)-(e+u-z-remT)\/0<=(e+u-z-remT)-(620))
 (C:0<=(464)-(g)\/0<=(g)-(480))
 (E:0<=(318)-(r-e)\/0<=(r-e)-(320))
 (G:0<=(480)-(g)\/0<=(g)-(496))
 (H:0<=(660)-(e+u-z-remT)\/0<=(e+u-z-remT)-(664))
 (I:0<=(496)-(g)\/0<=(g)-(512))
 (J:0<=(680)-(e+u-z-remT)\/0<=(e+u-z-remT)-(684))
 (K:0<=(512)-(g)\/0<=(g)-(528))
 (L:0<=(350)-(r-e)\/0<=(r-e)-(352))
 (M:0<=(528)-(g)\/0<=(g)-(544))
 (N:0<=(724)-(e+u-z-remT)\/0<=(e+u-z-remT)-(728))
 (O:0<=(544)-(g)\/0<=(g)-(560))
 (P:0<=(744)-(e+u-z-remT)\/0<=(e+u-z-remT)-(748))
 (Q:0<=(560)-(g)\/0<=(g)-(576))
 (R:0<=(382)-(r-e)\/0<=(r-e)-(384))
 (S:0<=(576)-(g)\/0<=(g)-(592))
 (T:0<=(788)-(e+u-z-remT)\/0<=(e+u-z-remT)-(792))
 (U:0<=(592)-(g)\/0<=(g)-(608))
 (V:0<=(808)-(e+u-z-remT)\/0<=(e+u-z-remT)-(812))
 (W:0<=(608)-(g)\/0<=(g)-(624))
 (F:0<=(414)-(r-e)\/0<=(r-e)-(416))
 (wa:0<=(624)-(g)\/0<=(g)-(640))
 (wb:0<=(852)-(e+u-z-remT)\/0<=(e+u-z-remT)-(856))
 (wc:0<=(640)-(g)\/0<=(g)-(656))
 (wd:0<=(872)-(e+u-z-remT)\/0<=(e+u-z-remT)-(876))
 (we:0<=(656)-(g)\/0<=(g)-(672))
 (wf:0<=(446)-(r-e)\/0<=(r-e)-(448))
 (wg:0<=(672)-(g)\/0<=(g)-(688))
 (wh:0<=(916)-(e+u-z-remT)\/0<=(e+u-z-remT)-(920))
 (wi:0<=(688)-(g)\/0<=(g)-(704))
 (wj:0<=(-1)-(2*k-w)\/0<=(2*k-w)-(0))
 (wk:0<=(8)-(r-e)\/0<=(r-e)-(10))
 (wl:0<=(-10)-(k-g)\/0<=(k-g)-(-9))
 (wm:0<=(40)-(r-e)\/0<=(r-e)-(42))
 (wn:0<=(-26)-(k-g)\/0<=(k-g)-(-25))
 (wo:0<=(72)-(r-e)\/0<=(r-e)-(74))
 (wp:0<=(-42)-(k-g)\/0<=(k-g)-(-41))
 (wq:0<=(104)-(r-e)\/0<=(r-e)-(106))
 (wr:0<=(-58)-(k-g)\/0<=(k-g)-(-57))
 (ws:0<=(136)-(r-e)\/0<=(r-e)-(138))
 (wt:0<=(-74)-(k-g)\/0<=(k-g)-(-73))
 (wu:0<=(168)-(r-e)\/0<=(r-e)-(170))
 (wv:0<=(-90)-(k-g)\/0<=(k-g)-(-89))
 (ww:0<=(200)-(r-e)\/0<=(r-e)-(202))
 (wx:0<=(-106)-(k-g)\/0<=(k-g)-(-105))
 (wy:0<=(232)-(r-e)\/0<=(r-e)-(234))
 (wz:0<=(-122)-(k-g)\/0<=(k-g)-(-121))
 (wA:0<=(264)-(r-e)\/0<=(r-e)-(266))
 (wB:0<=(-138)-(k-g)\/0<=(k-g)-(-137))
 (wC:0<=(296)-(r-e)\/0<=(r-e)-(298))
 (wD:0<=(-154)-(k-g)\/0<=(k-g)-(-153))
 (wE:0<=(328)-(r-e)\/0<=(r-e)-(330))
 (wF:0<=(-170)-(k-g)\/0<=(k-g)-(-169))
 (wG:0<=(-20)-(k-g)\/0<=(k-g)-(-19))
 (wH:0<=(-25)-(k-g)\/0<=(k-g)-(-24))
 (wI:0<=(-36)-(k-g)\/0<=(k-g)-(-35))
 (wJ:0<=(-41)-(k-g)\/0<=(k-g)-(-40))
 (wK:0<=(-52)-(k-g)\/0<=(k-g)-(-51))
 (wL:0<=(-57)-(k-g)\/0<=(k-g)-(-56))
 (wM:0<=(-68)-(k-g)\/0<=(k-g)-(-67))
 (wN:0<=(-73)-(k-g)\/0<=(k-g)-(-72))
 (wO:0<=(-84)-(k-g)\/0<=(k-g)-(-83))
 (wP:0<=(-89)-(k-g)\/0<=(k-g)-(-88))
 (wQ:0<=(-100)-(k-g)\/0<=(k-g)-(-99))
 (wR:0<=(-105)-(k-g)\/0<=(k-g)-(-104))
 (wS:0<=(-3)-(r-k)\/0<=(r-k)-(-2))
 (wT:0<=(6)-(2*k-w)\/0<=(2*k-w)-(7))
 (wU:0<=(-19)-(k-g)\/0<=(k-g)-(-18))
 (wV:0<=(-24)-(k-g)\/0<=(k-g)-(-23))
 (wW:0<=(-35)-(k-g)\/0<=(k-g)-(-34))
 (wX:0<=(-40)-(k-g)\/0<=(k-g)-(-39))
 (wY:0<=(-51)-(k-g)\/0<=(k-g)-(-50))
 (wZ:0<=(-56)-(k-g)\/0<=(k-g)-(-55))
 (w0:0<=(-4)-(r-k)\/0<=(r-k)-(-3))
 (w1:0<=(-8)-(k-g)\/0<=(k-g)-(-7))
 (w2:0<=(-3)-(k-g)\/0<=(k-g)-(-2))
 (w3:0<=(3)-(2*k-w)\/0<=(2*k-w)-(4))
 (w4:0<=(20)-(r-e)\/0<=(r-e)-(22))
 (w5:0<=(52)-(r-e)\/0<=(r-e)-(54))
 (w6:0<=(84)-(r-e)\/0<=(r-e)-(86))
 (w7:0<=(0)-(v)\/0<=(v)-(1))
 (w8:0<=(-15)-(k-g)\/0<=(k-g)-(-14))
 (w9:0<=(-31)-(k-g)\/0<=(k-g)-(-30))
 (xa:0<=(-47)-(k-g)\/0<=(k-g)-(-46))
 (xb:0<=(-63)-(k-g)\/0<=(k-g)-(-62))
 (xc:0<=(1)-(r-k)\/0<=(r-k)-(2))
 (xd:0<=(2)-(D+u-g)\/0<=(D+u-g)-(3))
 (xe:0<=(13)-(D+u-g)\/0<=(D+u-g)-(14))
 (xf:0<=(18)-(D+u-g)\/0<=(D+u-g)-(19))
 (xg:0<=(29)-(D+u-g)\/0<=(D+u-g)-(30))
 (xh:0<=(34)-(D+u-g)\/0<=(D+u-g)-(35))
 (xi:0<=(45)-(D+u-g)\/0<=(D+u-g)-(46))
 (xj:0<=(50)-(D+u-g)\/0<=(D+u-g)-(51))
 (xk:0<=(-3)-(2*k-w)\/0<=(2*k-w)-(-2)):False:=by
 exact tW.Ci
  (jYr i b v k r e w g a z u n D remU remA remT)
  jN3
  (WD 26 (WD 27 (WD 28 (jI 2262028 0x23a202606817b452d9f495340bc45c937510fc45c933851bde3fb3e922a886836f) (WD 30 (WD 31 (nAe 0x598aa48553cbf421e034f) (WD 32 (WD 33 (nNc 0x8e787e8009e) (WD 34 (jI 2372236 XJ) (WD 35 (nAe 0x615242a9e1fa16e1e034f) (WD 36 (jI 2372236 (iY XJ 54 0x2000001c5720e2b91)) (WD 37 (WD 38 (nIA 0x14104842f0ff40805a734) (WD 39 (nHl _h1) (WD 40 (nO 0x2422908454ee7f40b0c2b34) (WD 41 (nAG TP) (WD 42 (nO 0x2422908454ed7f40b1c2b34) (WD 43 (nX _h3) (WD 44 (nIA 0x14104842edff40b2c2b34) (WD 45 (nHl (iY _h1 78 0x3800000000003)) (WD 46 (nO 0x2422908454eb7f40b3c2b34) (WD 47 (nAG (sD TP 11 0 0x1d00000000000213199244c8f7f3b31ab8df)) (WD 48 (nO 0x2422908454ea7f40b4c2b34) (WD 49 (nAG (sD TP 11 0 0x1c00000000000211199244c8f7f3b31ab8df)) (WD 50 (nIA 0x14104842eaff40b5c2b34) (WD 51 (jI 2364556 0x1162dfa114da1242dc82f438a556520bd0e73bf0af68490b7c5100e9a84dce032481cf) (WD 52 (nO 0x2422908454e87f40b6c2b34) (WD 53 (nAG (sD TP 11 0 0x1a00000000000215199244c8f7f3b31ab8df)) (WD 54 (nO 0x2422908454e77f40b7c2b34) (WD 55 (nAG (sD TP 11 0 0x190000000000020b199244c8f7f3b31ab8df)) (WD 56 (nIA 0x14104842e7ff40b8c2b34) (WD 57 (jI 2368907 _h4) (WD 58 (nO 0x2422908454e57f40b9c2b34) (WD 59 (nAG (sD TP 11 0 0x170000000000020f199244c8f7f3b31ab8df)) (WD 60 (nO 0x2422908454e47f40bac2b34) (WD 61 (nAG (sD TP 11 0 0x160000000000020d199244c8f7f3b31ab8df)) (WD 62 (nIA 0x14104842e4ff40bbc2b34) (WD 63 (jI 2368907 (kS _h4 126 0x5 73 0x5)) (WD 64 (nO 0x2422908454e27f40bcc2b34) (WD 65 (nAG (sD TP 11 0 0x1400000000000201199244c8f7f3b31ab8df)) (WD 66 (nO 0x2422908454e17f40bdc2b34) (WD 67 (nAG (sD TP 11 0 0x1300000000000207199244c8f7f3b31ab8df)) (WD 68 (nIA 0x14104842e1ff40bec2b34) (WD 69 (jI 2364812 0x1162df508a6d0490b7105e870a5565105e87379fc2bda09216fe5100e4d426e380c93c) (WD 70 (nAD 0x442148210a9beff405bf05634) (WD 71 (nAG (sD TP 11 0 0x110000000000023b199244c8f7f3b31ab8df)) (WD 72 (nAD 0x442148210a9bcff405c305634) (WD 73 (nAG (iY (sD TP 11 140 0x1) 0 0x239199244c8f7f3b31ab8df)) (WD 74 (WS 14 8 0x706084a7055410625209250a6834) (WD 75 (nHl (iY (sD _h1 11 137 0x1b) 0 0x75ead34ef1ab7b939578e7)) (WD 76 (nAD 0x442148210a9b8ff405cb05634) (WD 77 (nAG (sD TP 11 0 0x2e0000000000023d199244c8f7f3b31ab8df)) (WD 78 (nAD 0x442148210a9b6ff405cf05634) (WD 79 (nAG (sD TP 11 0 0x2d00000000000233199244c8f7f3b31ab8df)) (jI 2528524 0x81ccc0ec04e11f04dddd0a6eee949c23c2654567c1e7f099515b65fe8014fe428df33f32906df))))))))))))))))))))))))))))))))))))))))))) (WD 19 (jI 2393356 0x881a05f033e92133e9251a05eb8747e18747eedfe5b29c3142a202759510d7c6e5f04df) (nG 0x836826))))))) (jI 2262029 0x33bcd2208a6dd451629b718a6dc62868a6dcb638ef17fbc6d18a3b84fa27ae4834f))) (WD 19 (WD 33 (WD 80 (WD 31 (nAe 0x2cc55242a9b4f80bbf0d03ef) (WD 32 (WD 34 (nQ9 _h5) (WD 35 (nAe 0x30a92154da7c059f42c6042f) (WD 36 (WD 82 (jI 668555 0x80d2a569cd876280aff0a51280df) (jI 2397451 _h6)) (WD 83 (nAe 0x30a92154d8fd280afed6042f) (WD 39 (nX (sD _h3 11 0 0x3c050ab4b0c58479f8a4e7f1d70e2cd2b8df)) (WD 40 (nAe 0x30a92154da7c04ff42ee042f) (WD 41 (nQ9 (sD _h5 11 0 0x1600000235a8091904c40dd96b8df)) (WD 42 (nAD _h7) (WD 43 (WD 82 (jI 668555 0x406952b4e6c3b14049f85009f1280df) (jI 2397451 (iY _h6 60 0x700007))) (WD 84 (nAD (iY _h7 12 0x4005314807)) (WD 45 (nX (sD _h3 22 0 0x1ec2855a7862c239fc52724edc9a668b91440df)) (WD 46 (nAD (iY _h7 13 0x100003)) (WD 47 (nQ9 (sD _h5 11 0 0x1a00000235a809b904c40dd96b8df)) (WD 48 (nAD (iY _h7 12 0x1d00005)) (WD 49 (nMo _h8) (WD 85 (nAD (iY _h7 14 0x6c01424f01)) (WD 51 (jI 2364813 _h9) (WD 52 (nAD (iY _h7 12 0x1f0000b)) (WD 53 (jI 2233740 _ha) (WD 54 (nAD (iY _h7 13 0xf00005)) (WD 55 (nMo (iY _h8 23 0x300000000007)) (WD 86 (nAD (iY _h7 12 0x1a005013009)) (WD 57 (jI 2364813 (iY _h9 49 0x70000000800005000005)) (WD 58 (nAD (iY _h7 15 0x300001)) (WD 59 (jI 2233740 (iY _ha 47 0x1c00000000005)) (jI 2262539 0x41d1b9700d02f419f49059f4914d02f3f1ea7713fc53305c1c51443c5544376)))))))))))))))))))))))))) (jI 2540558 _hb))) (WD 87 (WD 88 (WD 34 (jI 2364427 0x1cb45f813497021e229b444536a934979851bed57d66cb8b0b4f0d3e3bb574382c836f) (WD 89 (WD 90 (WD 32 (WD 36 (nCR 0x3009da8ff82d940e40) (jI 2262284 0x10eb65380d02f833e92167d24a6817a5443f0d9b2e1b365da9fcb9270cbf8a45510d06df)) (jI 1971211 0x779e9045c1021f14da314daa8b832db0ed47c04554fb3436ff76acb82c836f)) (nV _hc)) (jI 2262284 0x10e880980d02f833e92167d24a6817af2a2b0e5456d3fe2e4986dfc51aa886bc2e0f04df))) (jI 2560779 0x42826ac752c60ef0b62f1a004f4dddd29bbbb5de1601fe3ecfda7f8add83cff31e01b7)) (jI 2393355 0x440d02f3451267d24267d24a340bdf0e8fda8fd1013b4b653869f9510d7c6e5f04df))) (jI 2393355 0x881a05e68a24cfa484cfa4946817be1d1fbbdfa2027296ca729510d7c6e5f04df)) (nG 0x836826)))) (WD 37 (WD 31 (nAe 0x598aa485e2f8b4e86034f) (WD 32 (WD 34 (nX (iY _h3 5 0x8997596e945863f0c58693bd5400004d57cc01)) (WD 35 (nAe 0x615242f17c1a17a86034f) (WD 36 (nX (iY _h3 3 0x2265d65ba51618fc316124ef5446301a4d3303b)) (WD 91 (nCV 0x486101b355ff1b543a40) (WD 39 (nV (iY _hc 0 0x1f000000330dbf2013cac3d941d41b57f581)) (WD 40 (nO 0x24229085dffe816184d0334) (WD 41 (nX (iY _h3 3 0x2265d65ba5161af50ab530c5868526024d3303b)) (WD 42 (nO 0x24229085ddfe816384d0334) (WD 43 (nX (iY _h3 3 0x2265d65ba5161df50ab530c5808526024d3303b)) (WD 92 (nCV 0x486101b353ff1854aa40) (WD 45 (nV (iY _hc 0 0x1e0000002e0dbf2193cac3d941d41b57f581)) (WD 46 (nO 0x24229085d9fe816784d0334) (WD 47 (nX (sD _h3 11 0 0x8997596e94587fd42ad4c316137333440f0a4b3907)) (WD 48 (nO 0x24229085d7fe816984d0334) (WD 49 (nX (sD _h3 11 0 0x8997596e94587bd42ad4c316137b33440f0a4b3907)) (WD 93 (nCV 0x486101b351ff15d50a40) (WD 51 (nV (iY _hc 0 0x1d000000290dbf2313cac3d941d41b57f581)) (WD 52 (nO 0x24229085d3fe816d84d0334) (WD 53 (nX (sD _h3 11 0 0x8997596e945843d42ad4c316136b33440f0a4b3907)) (WD 54 (nO 0x24229085d1fe816f84d0334) (WD 55 (nX (sD _h3 11 0 0x8997596e94584fd42ad4c316131333440f0a4b3907)) (WD 94 (nCV 0x486101b34fff13556a40) (WD 57 (nV (iY _hc 0 0x1c000000240dbf2493cac3d941d41b57f581)) (WD 58 (nO 0x24229085cdfe817384d0334) (WD 59 (nX (sD _h3 11 0 0x8997596e945857d42ad4c316130333440f0a4b3907)) (WD 60 (nO 0x24229085cbfe817584d0334) (WD 61 (nX (sD _h3 11 0 0x8997596e945853d42ad4c316130b33440f0a4b3907)) (WD 95 (nCV 0x486101b34dff10d5ca40) (WD 63 (nV (iY _hc 0 0x1b0000001f0dbf2613cac3d941d41b57f581)) (WD 64 (nO 0x24229085c7fe817984d0334) (WD 65 (nX (sD _h3 11 0 0x8997596e94585bd42ad4c316133b33440f0a4b3907)) (WD 66 (nO 0x24229085c5fe817b84d0334) (WD 67 (nX (sD _h3 11 0 0x8997596e9458a7d42ad4c316132333440f0a4b3907)) (WD 96 (nAC _hd) (WD 69 (nV (iY _hc 0 0x1a0000001a0dbf2793cac3d941d41b57f581)) (WD 70 (nAD 0x44214821707fd016fc1340634) (WD 71 (nX (sD _h3 11 0 0x8997596e9458afd42ad4c31613d333440f0a4b3907)) (WD 72 (nAD 0x442148216fffd0170c1340634) (WD 73 (nX (sD _h3 11 0 0x8997596e9458abd42ad4c31613db33440f0a4b3907)) (WD 97 (nAC (iY _hd 38 0x20000000b00000003)) (WD 75 (nV (iY _hc 0 0x19000000150dbf2913cac3d941d41b57f581)) (WD 76 (nAD 0x442148216effd0172c1340634) (WD 77 (nX (sD _h3 11 0 0x8997596e9458b3d42ad4c31613cb33440f0a4b3907)) (WD 78 (nAD 0x442148216e7fd0173c1340634) (WD 79 (nX (sD _h3 11 0 0x8997596e9458bfd42ad4c31613f333440f0a4b3907)) (WD 98 (nAC (iY _hd 39 0x60000000700000007)) (WD 99 (nV (iY _hc 0 0x170324ce80c48c8f53cac3d941d41b57f581)) (WD 100 (nAD 0x4421482168ffd017ec1340634) (WD 101 (nX (sD _h3 11 0 0x8997596e9458e3d42ad4c31613ab33440f0a4b3907)) (WD 102 (nO _he) (WD 103 (nX (sD _h3 11 0 0x8997596e9458efd42ad4c316125333440f0a4b3907)) (WD 104 (nAC (BH _hd 11 0 0x3800000067fa7870eeeec651f)) (WD 105 (nDO _hf) (WD 106 (nO (iY _he 36 0x1e000001f)) (WD 107 (nX (sD _h3 11 0 0x8997596e9458f7d42ad4c316124333440f0a4b3907)) (WD 108 (nO (iY _he 35 0x3a000003d)) (WD 109 (nX (sD _h3 11 0 0x8997596e9458f3d42ad4c316124b33440f0a4b3907)) (WD 110 (nAC (BH _hd 11 0 0x3200000067fa784ceeeec651f)) (WD 111 (nDO (kS _hf 142 0x1d 81 0x5)) (WD 112 (nO (iY _he 35 0x36000003b)) (WD 113 (nX (sD _h3 11 0 0x8997596e9458fbd42ad4c316127b33440f0a4b3907)) (WD 114 (nO (iY _he 36 0x1a000001d)) (WD 115 (nX (sD _h3 11 0 0x8997596e9458c7d42ad4c316126333440f0a4b3907)) (WD 116 (nAC (BH _hd 11 0 0x3400000067fa7858eeeec651f)) (WD 117 (nDO (kS _hf 143 0xd 82 0x3)) (WD 118 (nO (iY _he 38 0x60000007)) (WD 119 (nX (sD _h3 11 0 0x8997596e9458cfd42ad4c316121333440f0a4b3907)) (WD 120 (nO (iY _he 35 0x2e0000037)) (WD 121 (nX (sD _h3 11 0 0x8997596e9458cbd42ad4c316121b33440f0a4b3907)) (WD 122 (nAC (BH _hd 11 0 0x2e00000067fa7854eeeec651f)) (WD 123 (nDO (kS _hf 142 0x17 81 0xb)) (WD 124 (nO (iY _he 35 0x2a0000035)) (WD 125 (nX (sD _h3 11 0 0x8997596e9458d3d42ad4c316120b33440f0a4b3907)) (WD 126 (nO (iY _he 37 0xa000000d)) (WD 127 (nX (sD _h3 11 0 0x8997596e9458dfd42ad4c316123333440f0a4b3907)) (WD 128 (nAC (BH _hd 11 0 0x2000000067fa7820eeeec651f)) (WD 129 (nDO (kS _hf 144 0x5 83 0x3)) (WD 130 (nO (iY _he 36 0x120000019)) (WD 131 (nX (sD _h3 11 0 0x8997596e945927d42ad4c316122333440f0a4b3907)) (WD 132 (nO (iY _he 35 0x220000031)) (WD 133 (nX (sD _h3 11 0 0x8997596e945923d42ad4c316122b33440f0a4b3907)) (WD 134 (nAC (BH _hd 11 0 0xda00000067fa783ceeeec651f)) (WD 135 (nDO (kS _hf 142 0x11 81 0x11)) (WD 136 (nO (iY _he 35 0xde000002f)) (WD 137 (nX (sD _h3 11 0 0x8997596e94592bd42ad4c31612db33440f0a4b3907)) (nRp _hg)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (WD 138 (WD 34 (nRf _hh) (jI 2262027 0x475b29c0d02f021ecfa48b3e92a68179aa21aaa21fbc1f8a1d9b2f65c93834f)) (jI 2540558 (sD _hb 11 0 0x46fb63a0f9a8e70e6f5bb07559e0fd0e7bef))))) (WD 23 (WD 33 (WD 80 (WD 139 (nBk _hi) (WD 34 (nV _hj) (WD 140 (WD 32 (WD 36 (nAU 0xc09d76fe19ff0b04081f) (WD 91 (nBk (iY _hi 4 0xced7af0b300000441566de273c33b7bfbf7f2b985019bff2801)) (WD 39 (nV (iY _hc 8 0x1f0000000a00000a50a50b1e33be0e8b6f)) (WD 141 (nBk (iY _hi 36 0xced7af0b300000441566de273c5ab7bfbf752b47a95)) (WD 41 (jI 525959 0x623f5f12631e40411db) (WD 142 (WD 43 (nBZ 0x2461179ff0317f24e0142476) (WD 92 (nBk (sD _hi 11 0 0x676bd785980000220ab36f139e191bdfdfbfc5a3d4ae048b0807a57)) (WD 45 (nV (iY _hc 8 0x1e0000000b000008d0a50bfe33be0e8b6f)) (WD 143 (nBk (sD _hi 11 0 0x676bd785980000220ab36f139e2edbdfdfbad5a3d4ae0c8b0807a57)) (WD 47 (jI 525959 0x61bf5f92033640411db) (WD 144 (WD 49 (nBZ 0x2461177ff02f7f27e0142476) (WD 93 (nBk (sD _hi 11 0 0x676bd785980000220ab36f139e195bdfdfbe75a3d4ae3c8b0807a57)) (WD 51 (nDO (BH _hf 11 0 0x30192674cc48c8eb31e2a824704c2e28b1)) (WD 145 (nBk (sD _hi 11 0 0x676bd785980000220ab36f139e2e5bdfdfb915a3d4ae248b0807a57)) (WD 53 (jI 525703 0x613ea103e9a39c8108fb) (WD 146 (WD 55 (nBZ 0x2461175ff02d7f2ae0142476) (WD 94 (nAC (iY _hd 4 0x10000000e80000007a0000003b)) (WD 57 (nDO (BH _hf 11 0 0x34192674dc48c8bb31e2b024704c2e28b1)) (WD 147 (nBk (sD _hi 11 0 0x676bd785980000220ab36f139e2fdbdfdfb955a3d4ae5c8b0807a57)) (WD 59 (nDO (iY _hf 0 0x1ac0c933a0d787feb5586df941dc9a8aee4d41)) (WD 148 (WD 61 (nBZ 0x2461173ff02b7f2de0142476) (WD 95 (nAC (iY _hd 4 0x18000000f4000000660000003b)) (WD 63 (nDO (BH _hf 11 0 0x28192674ec48c88b31e29824704c2e28b1)) (WD 149 (nAC (iY _hd 4 0x6a8000001240000006a0000003b)) (WD 65 (nAH _hk) (WD 150 (WD 67 (nA3 _hl) (WD 96 (nAC (iY _hd 4 0x120000003b)) (WD 69 (nV (iY _hc 8 0x1a0000000f000002d0a5097e33be0e8b6f)) (WD 151 (nAC (iY _hd 4 0x65800000134000000160000003b)) (WD 71 (nAH (iY _hk 55 0x3000000004000001800001d)) (WD 152 (WD 73 (nA3 (kS _hl 107 0x5 32 0x7)) (WD 97 (nAC (iY _hd 4 0x80000002c0000001e0000003b)) (WD 75 (nV (iY _hc 8 0x190000001000000150a509de33be0e8b6f)) (WD 153 (nAC (iY _hd 4 0x64800000144000000020000003b)) (WD 77 (nAH (iY _hk 56 0x100000000c000001800000d)) (WD 154 (WD 79 (nA3 (kS _hl 108 0x3 33 0x3)) (WD 98 (nAC (iY _hd 4 0x30000000380000000a0000003b)) (WD 99 (nV (iY _hc 8 0x170324ce80c48c8413cac1ae33be0e8b6f)) (WD 155 (nAC (iY _hd 4 0x678000000ac000000d20000003b)) (WD 101 (nV (iY _hc 8 0xdf000000350dbf2553cac1ae33be0e8b6f)) (WD 156 (WD 103 (nA3 (kS _hl 108 0x9 32 0x5)) (WD 104 (nAC (BH _hd 11 0 0x3800000067fa7862eeeec66af)) (WD 105 (nV (iY _hc 8 0x110324ce80c48c8593cac1ae33be0e8b6f)) (WD 157 (nAC (iY _hd 4 0x668000000bc000000de0000003b)) (WD 107 (nV (iY _hc 8 0xdd000000310dbf26d3cac1ae33be0e8b6f)) (WD 158 (WD 109 (nA3 (kS _hl 107 0x17 34 0x1)) (WD 110 (nAC (BH _hd 11 0 0x3200000067fa787eeeeec66af)) (WD 111 (nV (iY _hc 8 0x2b0324ce80c48c8713cac1ae33be0e8b6f)) (WD 159 (nAC (iY _hd 4 0x618000000cc000000ca0000003b)) (WD 113 (nV (iY _hc 8 0xdb0000002d0dbf2853cac1ae33be0e8b6f)) (WD 160 (WD 115 (nA3 (kS _hl 110 0x3 32 0x1b)) (nRp (iY _hg 4 0x7700001040000001200000003b))) (nV (iY _hc 1 0x986218eb5fe24645e30afca2bbe7505d22dd)))))))) (nV (iY _hc 1 0x986218eb1fe24646630afd72bbe7505d22dd)))))))) (nV (iY _hc 1 0x986218eadfe24646e30afd02bbe7505d22dd)))))))) (nAH (iY _hk 1 0x26bc431d51de2464470dbf23bc677cba312a9d)))))))) (nAH (iY _hk 1 0x26bc431d49de2464490dbf22fc677c82312a9d)))))))) (nAH (iY _hk 1 0x26bc431d41de24644b0dbf223c677c6a312a9d)))))))) (nAH (iY _hk 1 0x26bc431d39de24644d0dbf217c677c72312a9d)))))))) (nAH (iY _hk 1 0x26bc431d31de24644f0dbf20bc677c5a312a9d)))))))) (nAH (iY _hk 1 0x26bc431d29de2464310dbf27fc677c22312a9d)))))))) (nV (iY _hc 1 0x986218e91fe2464789e560900000025d22dd)))))))) (jI 1970955 _hm)) (nV (iY _hc 1 0x986218e8dfe2464749e560c800000c5d22dd))))) (WD 87 (WD 88 (WD 32 (WD 34 (nCR 0x3009daaff80da40640) (WD 90 (WD 36 (nIM 0x24308d6ffc058ca41d048b6) (WD 91 (nAC (iY _hd 5 0x3c0000003e1011f81a0808fc1f)) (WD 39 (jI 2373258 _hn) (WD 89 (WD 161 (WD 41 (nA3 0x30a525096081036508030b1614c8ae) (WD 162 (WD 43 (nA3 0x30ad25116081036508030b1614c8ae) (WD 92 (nAC (iY _hd 4 0x60000000602023f0061011f831)) (WD 45 (nV (iY _hc 8 0x1e000000020000003edb01d5ac3c5e8b6f)) (WD 163 (WD 47 (nA3 _ho) (WD 164 (WD 49 (nA3 (iY _ho 91 0xf0007)) (WD 93 (nAC (iY _hd 4 0x68000000642023f01a1011f82b)) (WD 51 (nV (iY _hc 8 0x1d000000030000003edb0175ac3c468b6f)) (WD 165 (WD 53 (nA3 (iY _ho 92 0x68003)) (WD 166 (WD 55 (nA3 (iY _ho 91 0xc0005)) (WD 94 (nAC (iY _hd 4 0x10000000682023f06e1011f82d)) (WD 57 (nDO (BH _hf 11 0 0x341926744c48c806fe239ac390fc2e28b1)) (WD 167 (WD 59 (nBZ 0x2461160ff027ff8dcb542476) (WD 168 (WD 61 (nBZ 0x246115fff0287f8ccb942476) (WD 95 (nAC (iY _hd 4 0x180000006c2023f0621011f827)) (WD 63 (nV (iY _hc 8 0x1b000000050000003edb0235ac3c968b6f)) (WD 169 (WD 65 (nA3 (iY _ho 92 0x1b8005)) (WD 170 (WD 67 (nA3 (iY _ho 91 0x360009)) (WD 96 (nAC (iY _hd 4 0x502023f0761011f859)) (WD 69 (nV (iY _hc 8 0x1a000000060000003edb0255ac3cbe8b6f)) (WD 171 (WD 71 (nA3 (iY _ho 94 0x68001)) (WD 172 (WD 73 (nA3 (iY _ho 91 0x33000f)) (WD 97 (jI 2372875 0x414851b84ec5383037bc15a12855a1297037b8ff1fcb49ffc6a7993497dd30e9125f) (WD 75 (nV (iY _hc 8 0x19000000070000003edb03f5ac3ca68b6f)) (nRp (BH _hg 11 0 0xd0093b6240642241d0c25c0f))))) (nAH (iY _hk 2 0x135e218eccef12322e06df91efb6c015283a97)))) (nAH (iY _hk 1 0x26bc431d95de24645f0dbf23df6d805250752f)))))) (nAH (iY _hk 1 0x26bc431d91de24645e0dbf23df6d804250752d)))) (nAH (iY _hk 2 0x135e218ec6ef12322086df91efb6c025283a89)))))) (nAH (iY _hk 5 0x26bc431d89de2464400dbf23df6d807a50751)))) (nAH (iY _hk 1 0x26bc431d85de2464430dbf23df6d8062507511)))))) (nAH (iY _hk 1 0x26bc431d81de2464420dbf23df6d8092507517)))) (nAH (iY _hk 3 0x9af10c75f77891911436fc8f7db6026941d45)))))) (nAH (iY _hk 2 0x135e218ebcef12322206df91efb6c045283a8d)))) (nAH (iY _hk 1 0x26bc431d75de2464470dbf23df6d80b250751b)))))) (nAH (iY _hk 1 0x26bc431d71de2464460dbf23df6d80a2507519)))) (nAH (iY _hk 2 0x135e218eb6ef12322486df91efb6c055283a8f))) (WD 173 (WD 174 (WD 175 (WD 41 (nBZ 0x2461158ff01c107fc9142476) (WD 176 (WD 43 (nBZ 0x2461157ff02c103fc9542476) (WD 92 (nAC (iY _hd 4 0x7e86f23013017b270301011f831)) (WD 45 (nAH (iY _hk 29 0x52031232225a2385ec933a6373f045)) (WD 177 (WD 47 (nBZ 0x2461156ff03c0fbfc9d42476) (WD 178 (WD 49 (nBZ 0x2461155ff04c0f7fca142476) (WD 93 (nAC (iY _hd 4 0x7e86f23014c17b270061011f82b)) (WD 51 (nAH (iY _hk 28 0xa406246444b44708392674dae7e089)) (WD 179 (WD 53 (nBZ 0x2461154ff05c0effca942476) (WD 180 (WD 55 (nBZ 0x2461153ff06c0ebfcad42476) (nRp (BH _hg 11 0 0x2b093b626064224e10c25bcf))) (nHq _hp))) (nHq (kS _hp 94 0x30000001 5 0x3800000003)))))) (nHq (kS _hp 95 0x10000003 5 0x280000000d)))) (nHq (kS _hp 94 0x50000007 7 0x800000003)))))) (nHq (kS _hp 96 0x10000001 6 0x1e800000007)))) (nHq (iY _hp 5 0xe000000a000000000003c800000009))) (WD 181 (jI 2528779 0x40516ca7095277d04dddd05377745549df0c46764b58f7752bf915bb91bff407f52c7ee) (jI 2393611 _hq))) (jI 2393611 (sD _hq 11 1 0x600000002049c55aaf2573971d273f7))))))) (WD 173 (WD 174 (WD 182 (WD 36 (nBZ 0x2461151ff08c111fc8742476) (nAH (iY _hk 0 0x4d78863b43b000001c8528535c32e184a0ea3f))) (nHq (iY _hp 4 0x780000008000000000007e800000017))) (WD 181 (jI 2528524 0x8145b29c4a93bf04dddd0a6eee955277c6233b2758f770ac7bba97f915bb925fe815d4b1f05df) (jI 2393356 0x440d02f819f49099f4928d02f19510d3c3a3f0c3a3f52ff4404ed2d94e45ff14ac6e5f05df))) (jI 2372747 0x2081a13cab42505684a8725c4f037b8606f72a7f0551c297d49df06fe71466bb14f817f)))) (jI 1970955 (iY _hm 31 0xdc000003d655a83))) (WD 173 (WD 183 (WD 32 (WD 34 (nAU 0xc09d4bfe9c457e0c081f) (jI 2508043 0x10289777890551e09bbba14dddd2a0aa38c655256d881ed3fe456ee1afe178d35d4b1f05df)) (jI 1971467 0x3bcf4811706114da18a6d2a2e08dc164adb0ea5fe022b33ecd233feed5081f)) (WD 181 (jI 2528268 _hr) (jI 2372490 0x21034278714662b4250ad0961c971b81bdca47a93be60aa389dfd8a7c0bf))) (WD 82 (jI 2102156 0x41a13a3cf4c453684536c382cbb45f8b45f953f2eef0a9ed94f4684e0ebde87c0bf) (jI 2528268 (iY _hr 40 0x188a00c892d5cc00000ffe2647819d8aa0a7))))) (WD 184 (WD 31 (nAe 0x2cc55242a7fc12df869d036f) (WD 34 (jI 2102412 _hs) (WD 140 (WD 36 (nP 0x10908424503041853918) (WD 83 (WS 14 9 0x1c20a1098a6504097050a58367056048) (WD 39 (nAG (sD TP 22 0 0x921d5448f7e3213d8913225cd5bc5af8081413f)) (WD 40 (nAe 0x30a92153fe08ffa1772d036f) (WD 41 (jI 2503564 0x842d17f990add15a1282b4250c856ed68be4d775859fc0777e09bc2b928642b7021dd8a7c0bf) (WD 142 (WD 43 (nP 0x10ac8a0c8e2109820c29) (WD 84 (WS 14 9 0x1c2062a09708159c15a10941050a5836) (WD 45 (nAG (sD TP 22 0 0x921d5448f7e3213d8913221cd5bc57f8081416f)) (WD 46 (nO 0x12114842a7ff044ff40b5e16b6) (WD 47 (nMo _ht) (WD 144 (WD 49 (nP 0x10c48a0614e481820842) (WD 85 (WS 14 9 0x97070818aa50a5c1581898365042842) (WD 51 (nAG (sD TP 22 0 0x921d5448f7e3213d891322dcd5bc50f8081419f)) (WD 52 (nO 0x12114842a7ff041ff40b8e16b6) (WD 53 (jI 2504076 0x4085a2fccc856e22b425015a128190adc6b45f26bbeb0b3e603bbfd42b928190adf8ec53f7) (WD 146 (WD 55 (nP 0x10dc8a04216491820c29) (jI 2393612 (sD _hq 25 1 0x1800001528af6dd32699002a132df93398118dcbf7))) (jI 2373259 (sD _hn 25 0 0x3be7c31dce578e38ba37e50d9a358f952a8b53c315d8a7d7)))))))) (jI 2373259 (sD _hn 25 0 0x3be7c31dce578e38ba379d0d9a359f952a9353c301d8a7d7)))))))) (jI 2373258 (iY _hn 26 0x77cf86239caf0aef23ea433e460a648ae89)))))))) (jI 2373258 (iY _hn 25 0xef9f0c47395e159e47d486fc8c17e915d09))))) (nJ2 _hu)))) (WD 80 (WD 31 (nAe 0x2cc55242dbfc061f4e86034f) (WD 34 (nAG (sD TP 11 0 0x1243aa961efc6423601990d48f7fbabc138ff)) (WD 30 (WD 35 (nAe 0x615242f27d0b70a86034f) (WD 36 (WD 81 (WD 185 (jI 263047 0x20e299d127c21810f) (jI 131977 0x403150e0cfc0b3c0810f)) (jI 2663436 0x7148747e4c856fe642b78a071c45038e2dcfd90ade177eb63963ddd43be722ebcb75b13ef82ef)) (WD 91 (nBk (iY _hi 4 0xced7af0b300000441566de273c33b7bfbf7f2b985019bff2801)) (WD 39 (nV (iY _hj 26 0xd000000009e51d297947482067aa1419ea81)) (WD 40 (nO 0x24229085dffe81688150334) (WD 41 (nAG (iY TP 3 0x490eaa6cf7f434afc64500001ecdd3005)) (WD 42 (nO 0x24229085ddfe816a8150334) (WD 43 (WD 81 (WD 186 (jI 263047 0x20e297d11fc83810f) (jI 133001 0x200018a7ff6825800821)) (jI 2663180 _hv)) (WD 92 (nBk (sD _hi 11 0 0x676bd785980000220ab36f139e191bdfdfbfc5a3d4ae048b0807a57)) (WD 45 (nV (iY _hj 26 0xd100000014e51d28f947482067aa1419ea81)) (WD 46 (nO 0x24229085d9fe816e8150334) (WD 47 (nAG (sD TP 11 0 0x1243aa9a7dfd0d2bf190d2ac8f7fcd5f338f7)) (WD 48 (nO 0x24229085d7fe81708150334) (WD 49 (WD 81 (WD 187 (WS 13 7 0x45d982884a430610983dc0c) (jI 133001 0x200018a77f691f800e21)) (jI 2663180 (iY _hv 112 0x600000d))) (WD 93 (nBk (sD _hi 11 0 0x676bd785980000220ab36f139e195bdfdfbe75a3d4ae3c8b0807a57)) (WD 51 (nV (iY _hj 26 0xd200000013e51d2e7947482067aa1419ea81)) (WD 52 (nO 0x24229085d3fe81748150334) (WD 53 (nAG (sD TP 11 0 0x1243aa9abdfd0d2bf190d52c8f7fcd5f338f7)) (WD 54 (nO 0x24229085d1fe81768150334) (WD 55 (jI 2102669 (sD _ht 11 0 0xc000030bd4d8b642ca40b7e367e8643efb8070fbf7)) (WD 94 (nBk (sD _hi 11 0 0x676bd785980000220ab36f139e1a9bdfdfbea5a3d4ae548b0807a57)) (WD 57 (nV (iY _hj 26 0xd30000001ee51d2df947482067aa1419ea81)) (WD 58 (nO 0x24229085cdfe817a8150334) (WD 59 (nAG (sD TP 11 0 0x1243aa99fdfd0d2bf190d7ac8f7fcd5f338f7)) (WD 60 (nO 0x24229085cbfe817c8150334) (WD 61 (nMo (BH _ht 11 0 0x3503d16467a145b37dca0569278f61f)) (WD 95 (nBk (sD _hi 11 0 0x676bd785980000220ab36f139e1adbdfdfbed5a3d4ae4c8b0807a57)) (WD 63 (nV (iY _hc 0 0x1b0000001f0dbf2853cac36941d41b57f581)) (WD 64 (nAe 0x30a92171fe85841f0a86034f) (WD 65 (nAG (sD TP 11 0 0x1243aa983dfd0d2bf190d62c8f7fcd5f338f7)) (WD 66 (nAe 0x30a921717e85845f0a86034f) (WD 67 (nMo (BH _ht 11 0 0xa03d16467a147337dca0569278f61f)) (WD 96 (nBk (sD _hi 11 0 0x676bd785980000220ab36f139e1a1bdfdfbd05a3d4ae648b0807a57)) (WD 69 (nV (iY _hc 0 0x1a0000001a0dbf29d3cac36941d41b57f581)) (WD 70 (nAe 0x30a921707e8584df0a86034f) (WD 71 (nAG (sD TP 11 0 0x1243aa977dfd0d2bf190d8ac8f7fcd5f338f7)) (WD 72 (nAe 0x30a9216ffe85851f0a86034f) (WD 73 (jI 2102412 (iY _hs 33 0x783d164cf42801e01652185647)) (WD 97 (nBk (sD _hi 11 0 0x676bd785980000220ab36f139e1a5bdfdfbdb5a3d4ae9c8b0807a57)) (WD 75 (nV (iY _hc 0 0x19000000150dbf2b53cac36941d41b57f581)) (WD 76 (nAe 0x30a9216efe85859f0a86034f) (WD 77 (nAG (sD TP 11 0 0x1243aa97bdfd0d2bf190db2c8f7fcd5f338f7)) (jI 2393356 0x440d02f819f49099f4928d02f19510d3c3a3f0c3a3f6cff8a04ff96ca73a20279c6e5f05df))))))))))))))))))))))))))))))))))))))))))) (nJ2 0x90340bc08799f49133e92a340bcca886dc3a3f777f1414404ea5b29f6372f82ef)))) (nJ2 (iY _hu 40 0x7400000009c0000001b)))) (WD 81 (WD 188 (WD 30 (WD 31 (nAe 0x598aa4f5bd085431482ef) (WD 33 (jI 2663437 0x132968bfca15c9755b155a12e2ad0971ad8a6ffb14fe4d7e73a7a75b04ed04aa2798978572582ef) (WD 34 (nN3 0x6205a68da720af84c4280ff) (WD 185 (jI 2503947 _hw) (WD 36 (nKD 0x142a9fece2c4280a009a) (WD 83 (nAe 0x30a936ef4177dd85431482ef) (WD 39 (nN3 0x6205a68d9744829ec87010f) (WD 40 (nO 0x242293c4fd02d102a060a6e) (WD 41 (nN3 0x6205a68da7209fb0907010f) (WD 186 (jI 2503947 (iY _hw 37 0x380000000180dff9426ffca7)) (WD 43 (nKD 0x142a7fed0254600a009a) (WD 84 (nAD 0x442149b67f5459901501814ae) (WD 45 (nEJ 0x444010d068d8fe8231b1c0721) (WD 46 (nO 0x242293b8fd02dd02a060a6e) (WD 47 (nEJ 0x444010d068da7e61602200721) (WD 187 (jI 2503947 (iY _hw 37 0x300000000c00dff9566ffca7)) (WD 49 (nKD 0x142a5fed21f4900a009a) (WD 85 (nAD 0x442149b57f51da501501814ae) (WD 51 (nEJ 0x444010d068d87e832eb340721) (WD 52 (nO 0x242293acfd02e902a060a6e) (WD 53 (nEJ 0x444010d068da7e5b602380721) (jI 2393611 (iY _hq 10 0x18604888ad664fdc5b2995b95fad0aed7a579be6664be7))))))))))))))))))))))) (WD 33 (WD 80 (jI 2663435 0x1c521d1f93215bdab64a071c45038e2a77ec4fbe35fcb1eee177dd796f61df397642b782ef) (WD 87 (jI 2528267 (BH _hr 13 0 0xc450068496ae2570de766c509a5399511e4b1aae93)) (nJ2 (iY _hu 19 0x6181228ad665d116ca6875f3e31cc4d32000704be7)))) (nJ2 (BH _hu 11 0 0x6181228ad665d116ca686a33e31cd4d3203797d1671f)))) (WD 88 (WD 34 (jI 399368 0x4028fff9c756b03d4142e) (WD 35 (jI 2233357 0x21387f85b29dc8a6d1229b416ca7c5e87dee2df773eb6538bcd23a7e268b54bea9c3f82ef) (WD 33 (jI 2262029 0xcef3488229b751458a6dc629b718a3b84fb7de36a87f6c71c98fc50cf5c9027e8a6d82ef) (WD 36 (jI 2364302 0xcb45f8331ff166cb8331fe445368114da166cbb67be2527c28df0d5ccc7f82ceef1b42cd972a3f7c10f) (WD 89 (WD 189 (WD 39 (nCw 0x20146fea0c929fc65452e) (WD 40 (nAD 0x442149b17f1850165d01814ae) (WD 41 (nKx _hx) (WD 42 (nAD 0x442149b17f1750166d01814ae) (WD 43 (nKx (iY _hx 4 0x2000001)) (WD 190 (WD 45 (nCw 0x20145fea1c91dfc95452e) (WD 46 (nAD 0x442149b17f1550168d01814ae) (WD 47 (nKx (iY _hx 4 0x6000003)) (WD 48 (nAD 0x442149b17f1450169d01814ae) (WD 49 (nKx (iY _hx 6 0xe000003)) (WD 191 (WD 51 (nCw 0x20144fea2c911fcc5452e) (WD 52 (nAD 0x442149b17f125016bd01814ae) (WD 53 (nKx (iY _hx 5 0x1e000007)) (WD 54 (nAD 0x442149b17f115016cd01814ae) (WD 55 (nKx (iY _hx 4 0x3e00000f)) (WD 192 (WD 57 (nCw 0x20143fea3c905fcf5452e) (jI 2529036 0x100e66076009c23c826eee814dddd0e6545604fcca4399515a8bff83cfe317f90a37bfd02193847ae)) (nHl _hy))))))) (nHl (kS _hy 132 0x6000001 4 0x600000003)))))))) (nHl (kS _hy 133 0x2000001 5 0x1e00000007)))))))) (nHl (kS _hy 132 0x1a000003 3 0x6a00000013))) (jI 2557195 0x221a05d0cfa4073e909a8860d1b97cf1513ed37f6ca60d3f008a148809e6d02e05df)))))) (WD 33 (WD 183 (WD 34 (nCw 0x20147ff24a929fc05532e) (jI 2561292 0x81413560ea58c07785a09bbba14dddd4f98f078fb3f0c7d9fb51fc56ec1afe5e3455de1605df)) (jI 2561035 0x82826ac3a96303bc2cc5e344a6eee8a6eeecf98f171f67ea47e2b7627feef0b02ef)) (jI 2286476 0x8d09979e84d098914da08a6d9c160af43eee2df34fd6ca7cd09817f4bbbc10f)))) (WD 24 (jI 2528268 (iY _hr 5 0xe19402000000419402a00000c000007e31de691ff2a649330000000f)) (nI 0x8308a2c1a)))))) (WD 29 (WD 193 (WD 27 (jI 2266124 0x45bb08d60b645259f49167d254d60b158f75d2117158f75e6fa966230749834f) (WD 37 (WD 194 (jI 394250 0x16128502242545fa184dfc04af) (WD 32 (WD 82 (WD 34 (jI 393868 0xa803ea000f6027fa0df905f854a806b) (WD 35 (nAe 0x30a92151bf09bf8342f5036f) (WD 36 (nCs 0x6289009300d7f20b7b092b00d7) (WD 195 (jI 393994 0x2043a282489513d384df820247) (WD 39 (nCs 0x12803f4836013ee838720ab8c92500d7) (WD 196 (jI 393994 0x2043a28248950fd584cf860257) (WD 41 (nGP 0x229d1036009efa0e3e414788448a01af) (WD 42 (nO 0x12114842a37f84b7f40b1c26b6) (WD 43 (nCs 0x31448049806bf904dd84027ab00d7) (WD 197 (nKY 0x6082808482542fd1e12bf858095f) (WD 45 (nGP 0x229d1036009e7a0e5e41278c448a01af) (WD 198 (nKY 0x6082808482541fd26127f878095f) (WD 47 (nGP 0x229d1036009dfa0e7e41178e448a01af) (WD 48 (nO 0x12114842a37f8487f40b4c26b6) (WD 49 (nCs 0x31448049806bf9041d8403fab00d7) (WD 199 (nKY 0x6082808482540fd2e11ff8b8095f) (WD 51 (nCt 0x851d080d8013afa0e9f3e1242429a) (WD 200 (nKY 0x469882808853ffd3611bf8d8095f) (WD 53 (nCt 0x851d080d80139fa0ebf3c1442429a) (WD 54 (nO 0x12114842a37f8457f40b7c26b6) (WD 55 (nCt 0x122221002130035ff3a6055459a) (jI 2262540 0x420d02f419f49059f4914d02f056ca705510d15443f056ca772bfc52d02edcb8809f4)))))))))))))))))))))) (jI 2266124 0x22dd846b05b2292cfa48b3e92eb1ee8a9662a908b8ac7bad7fcd60b0dff0749834f)) (WD 31 (jI 2233357 0x109c3fa114da3387f8bee2b4b653a270feebd0fa83f229b45aa5f283f716f8bee2aec35d836f) (WD 34 (nAG (iY TP 3 0x490eaa72fbf190301691e2b907bb53001)) (WD 201 (WD 35 (nO _hz) (WD 36 (nAG (sD TP 22 0 0x921d5439f7e3215f80cc869cd5bc79ebb75c0d7)) (WD 91 (nRQ _hA) (WD 39 (nAH (iY _hk 28 0xd006246443b4470d792674b2e7e087)) (WD 40 (nO (iY _hz 10 0x500000d)) (WD 41 (nAG (sD TP 22 0 0x921d5439f7e3214200cc869cd5bc7cebb75c0d7)) (WD 42 (nO (iY _hz 10 0xb00000b)) (WD 43 (nRf (iY _hh 3 0x208000001f400000100000035)) (WD 92 (nRQ (iY _hA 4 0x40000000c0000000f)) (WD 45 (nAH (iY _hk 29 0x6803123221da2386ac933a6373f045)) (WD 46 (nO (iY _hz 10 0xf000017)) (WD 47 (nAG (sD TP 22 0 0x921d5439f7e3214100cc869cd5bc62ebb75c0d7)) (WD 48 (nO (iY _hz 10 0xd000015)) (WD 49 (nRf (iY _hh 3 0x208000001e00000010000002f)) (WD 93 (nRQ (iY _hA 4 0x180000003a00000015)) (WD 51 (nAH (iY _hk 28 0xd006246443b4470db92674dae7e089)) (WD 52 (nO (iY _hz 10 0x11000011)) (WD 53 (nAG (sD TP 22 0 0x921d5439f7e3214400cc869cd5bc68ebb75c0d7)) (WD 54 (nO (iY _hz 10 0x1700001f)) (WD 55 (nRf (iY _hh 3 0x208000001ec00000100000029)) (WD 94 (nRQ (iY _hA 4 0x1c0000002000000013)) (WD 57 (nAH (iY _hk 30 0x3401891910ed11c366499d3bb9f823)) (jI 2261772 0x400fd101306817810ecfa4967d269a05e45c932a886d510fc8b926e47c5018f851bc207))))))))))))))))))))))) (jI 2556939 0x24340b8087e7d2073e90ad02e3a8861a372fa75fb65314df008a1c544fd91013834f)))))) (WD 23 (nJ2 (BH _hu 11 0 0x9d0000001a80000015c8e9671f)) (jI 2262028 0x120d02f68a4b3e922cfa4ba372e2a886ba372e673bbbb5f1443c0afc404ea681782ef)))) (jI 2265868 0x25bb11ac17914013d9f492cfa4d3582cac7ba54b31a908b958f7540f83a4cc17)) (jI 2265867 0x12dd88d60bc8a011e6b05958f74a9663521172b1eebc9ecfa4d83a4c1a7)))
  (_6 (_8 q0 (_2 q1 q2) q3 (_2 q4 q5) q6 (_2 q9 yk) yl (_2 ym yn)) (_8 yo (_2 yp yq) yr (_2 ys yt) yu (_2 yv yw) (_2 yx yy) (_2 yz yA)) (_8 yB (_2 xl xm) xn (_2 xo xp) xq (_2 xr xs) xt (_2 xu xv)) (_8 xw (_2 xx xy) xz (_2 xA xB) xC (_2 yD yH) (_2 yC xD) (_2 xE xF)) (_8 xG (_2 xH xI) yE (_2 xJ xK) xL (_2 xM xN) xO (_2 xP xQ)) (_8 xR (_2 yF yG) xS (_2 xT xU) xV (_2 xW xX) (_2 xY xZ) (_2 x0 x1)) (_8 x2 (_2 x3 x4) x5 (_2 x6 x7) x8 (_2 x9 ya) (_2 yb yc) (_2 yd ye)) (_8 yf (_2 yg yh) yi (_2 yj c) d (_2 f h) (_2 j l) (_2 m o)) (_8 p (_2 q s) t (_2 x y) A (_2 B C) E (_2 G H)) (_8 I (_2 J K) L (_2 M N) O (_2 P Q) (_2 R S) (_2 T U)) (_8 V (_2 W F) wa (_2 wb wc) wd (_2 we wf) wg (_2 wh wi)) (_8 wj (_2 wk wl) wm (_2 wn wo) wp (_2 wq wr) (_2 ws wt) (_2 wu wv)) (_8 ww (_2 wx wy) wz (_2 wA wB) wC (_2 wD wE) wF (_2 wG wH)) (_8 wI (_2 wJ wK) wL (_2 wM wN) wO (_2 wP wQ) (_2 wR wS) (_2 wT wU)) (_8 wV (_2 wW wX) wY (_2 wZ w0) w1 (_2 w2 w3) (_2 w4 w5) (_2 w6 w7)) (_8 w8 (_2 w9 xa) xb (_2 xc xd) xe (_2 xf xg) (_2 xh xi) (_2 xj xk)))
  (by decide+kernel)
lemma hEx{j:ℕ}{i b v k r e w g a z u n D:ℤ}
 (t:Frame j 0 i b v k r e w g a z u n D)
 (y:4<=j)(m:ads i v k r e w g a)
 (h:(e+u)%4=0):
 0<=46176*i-48400*v+7900*k+32100*r-14381*e-6676*w-17719*g+17719*D:=by
 obtain⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=t
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ y) gd
 have zd:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain⟨ms,mt,mz,ma⟩:=m
 norm_num at ord cs
 by_contra! d
 rcases cs with ⟨x,A,zero,q,B⟩|⟨o,s,p,l|f|c⟩
 ·refine m0H (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bi;omega
  ·clear*-bn;omega
  ·clear*-iv;omega
  ·clear*-en;omega
  ·clear*-eu;omega
  ·clear*-rn;omega
  ·clear*-ki;omega
  ·clear*-so;omega
  ·clear*-an;omega
  ·clear*-ord;omega
  ·clear*-lo;omega
  ·clear*-;omega
  ·clear*-ms;omega
  ·clear*-h;omega
  ·clear*-h;omega
  ·clear*-x;omega
  ·clear*-A;omega
  ·clear*-q vn iv ii;omega
  ·clear*-q vn iv ii;omega
  ·clear*-B;omega
  ·clear*-d;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
 ·refine m0I (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bn;omega
  ·clear*-iv;omega
  ·clear*-eu;omega
  ·clear*-so;omega
  ·clear*-lo;omega
  ·clear*-;omega
  ·clear*-o gd;omega
  ·clear*-l;omega
  ·clear*-l;omega
  ·clear*-d;omega
 ·refine m0J (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bn;omega
  ·clear*-eu;omega
  ·clear*-rn;omega
  ·clear*-so;omega
  ·clear*-ord;omega
  ·clear*-h;omega
  ·clear*-h;omega
  ·clear*-s;omega
  ·clear*-p iv ii;omega
  ·clear*-f;omega
  ·clear*-f;omega
  ·clear*-f;omega
  ·clear*-d;omega
  ·clear*-er gd zd;omega
 ·refine m0K (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bi;omega
  ·clear*-bn;omega
  ·clear*-vn;omega
  ·clear*-iv;omega
  ·clear*-en;omega
  ·clear*-eu;omega
  ·clear*-so;omega
  ·clear*-an;omega
  ·clear*-zn;omega
  ·clear*-ord;omega
  ·clear*-lo;omega
  ·clear*-;omega
  ·clear*-;omega
  ·clear*-;omega
  ·clear*-h;omega
  ·clear*-h;omega
  ·clear*-o gd;omega
  ·clear*-s;omega
  ·clear*-p iv ii;omega
  ·clear*-c;omega
  ·clear*-c;omega
  ·clear*-c;omega
  ·clear*-c iv ii;omega
  ·clear*-c iv ii;omega
  ·clear*-d;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
