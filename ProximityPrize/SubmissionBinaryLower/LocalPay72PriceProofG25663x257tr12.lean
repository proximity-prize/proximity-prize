import ProximityPrize.SubmissionBinaryLower.BetaClose62
import ProximityPrize.SubmissionBinaryLower.TLocalF3std64
import ProximityPrize.SubmissionBinaryLower.BetaLocal64u3x64hi
import ProximityPrize.SubmissionBinaryLower.Mid72
set_option linter.all false
set_option Elab.async false
section
open ProximityPrize.SubmissionBinaryLower.IntSum73
private def Za:Proof:=(.d 22 0x306705a0b0603 0x30620aa0b0603)
private def Zb:Proof:=0x6d2f09947bd0215cd503b118c18942450b057e40f85d8e0eb6ee3018e4e903142450795cd5011424417800030e0e0d
private def Zc:Proof:=0x519ef01044e4d0d210f250785b1e9031269240fab36500e9c9d000f0000210e0816bb0ca10f25082c305109a10f250b210f24110519ef03900e
private def Zd:Proof:=0x3e84265fdc80895101797f72074e8e4104a8883e95110489a96045fdc4221fc785400030e2fee2104e8e4317274818dce2150d8f
private def Ze:Proof:=0x6d2f09947bd0215cd503942450b057e40f85d8e0eb6ee301b118c188e4e903142450795cd5011424417800030e0e0d
private def Zf:Proof:=(.d 23 0x305f0520b8603 0x305a0aa0b8603)
private def Zg:Proof:=0x465081c1c2002c11942110fb900a0109a054510e416000061301c21090c3508012cd881c2cad8102cad9028e8c
private def Zh:Proof:=0x20ab0b0602
private def Zi:Proof:=0x30a211a0a8603
private def Zj:Proof:=0x1424a0a8c043039c105085c08f01b42c4149c33504870c
private def Zk:Proof:=0x213a0c0602
private def Zl:Proof:=0x255a8850c90cc4246c6f60352a4e730d01fa4008486fc541007e902108462ab0d81fa40828116e842c000092223243310890df8a8660fd20412d6163a001a9aed031090
private def Zm:Proof:=0x309219b0b214a128605
private def Zn:Proof:=0x30020a8602
private def Zo:Proof:=0x20ab040602
private def Zp:Proof:=0x339c90a0606305a9a6b412007080423e92c0e0070842101c21050c6250460fb91030595b04a00003110fa4b43301c21049307e434e547e188f0f
private def Zq:Proof:=0x40d8118e740130e09d020e7410b9dc2d03b3a2c208e7410807e2d088fb910339deb019dc2d0107e2d09000031101c210500e10108620d0a0e10
private def Zr:Proof:=0x6150c04303a4062210705
private def Zs:Proof:=0x309219a12b0b2148605
private def Zt:Proof:=0xa6044288c5c890316387a02a02328107c5e03ac341bec710901194005802328106037d8e05c64d3f90b2573b105e1bec710896c51a4330119401080000a4440e8cbf0d9110
private def Zu:Proof:=0x3c0c582030d9a16485e50a8b0cc787
end
section ProofsF3PayNo73
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
open ProximityPrize.SubmissionBinaryLower.IntSum73
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem treeF3PayNo730 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q8:0 ≤ k+i)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q24:0 ≤ 8-remG)
 (q26:g ≤ 0∧0 ≤ g)
 (q27:0 ≤ r+i-w)
 (q28:0 ≤ w∨0 ≤ k+w)
 (q29:0 ≤ -v∨0 ≤ r-2)
 (q31:0 ≤ -v∨0 ≤ w∨0 ≤ k+w-1)
 (q32:0 ≤ D+k-r+w∨0 ≤ D-k+r-w)
 (q33:0 ≤ D+u-z-a-2*g+w+r+e+1)
 (q34:0 ≤ -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (extra35:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra36:0 ≤ (0)-(remG)∨0 ≤ (remG)-(8))
 (extra37:0 ≤ (-16)-(g-remG)∨0 ≤ (g-remG)-(0))
 (extra38:0 ≤ (0)-(r-e)∨0 ≤ (r-e)-(2)):False:=by
 exact FastIntSum73.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows73.Ybi i b v k r e w g a z u n D m t xx0 yn remG remU)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows73 in (Yf (Yp (YN Xeh (YP Xab (YC XaT Xbw))) (Yi (Yu X7 (Yv XW XZ)) (Yw XaC (Yj XaE Xbz)))) (Yl (Ym (Yg Xbu (Yh Xby (Yc (Yd (Yb Xa Xq) (Yb Xa (Ye Xd Xq)))))) (Yk Xap (Yn (Yc (Yd XX (Yd (Yb Xa Xq) (Yb Xa (Ya (Ye Xd Xq) Xc))))) Xbo))) (Yr (Yo XdL (Yq XgJ Xav)) (Ys XdJ (Yt (Yc (Yd (Yb Xa (Ya Xbf X1)) (Yb Xa (Ya X1 Xa)))) XaQ))))))
  (.d 20 0x301b0220a0603 (.d 15 (.d 17 (.d 21 0xfa00a9c9d1000e4e80a19fd30634c2a07904f1068cfd1020ea600880003098e09 (.d 22 0x306705a0b0603 0x30620b20a8603)) (.d 14 (.d 21 0xfa00a8fa01001d4c1028e4e80a19fd30634c2a078cfd0070ea600880003098e09 Za) (.d 21 0xfa00a9c9d100104f1028e4e80a19fd30634c2a078cfd0070ea600880003098e09 Za))) (.d 16 0x7d082da59100048821218c44023188819092901aaea60c6ffa820122081cc6210539e900f318841212208200003098d8e (.d 16 (.d 17 0xbb8416b2e2f000413c402104f1030abae4064df77061742fc040b540088827841462318078827841200007098f0c 0x1f4082c55a0c00698560134c2b031c9d080d9fd24185dda8115d0be0805d56829139301e1755a0900009098e8c) (.d 23 0x20bb01a078603 0xbb8416b2e2f000413c402104f1030abae02e4df77061742fc040b540080afc84142bf20078afc841200007098f0c)))))
  ⟨⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q7,q8⟩⟩⟩,⟨⟨q9,⟨q10,q19⟩⟩,⟨q20,⟨q22,q24⟩⟩⟩⟩,⟨⟨⟨q26,⟨q27,q28⟩⟩,⟨q29,⟨q31,q32⟩⟩⟩,⟨⟨q33,⟨q34,extra35⟩⟩,⟨extra36,⟨extra37,extra38⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeF3PayNo731 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q24:0 ≤ 8-remG)
 (q26:0 ≤ g-8)
 (q29:0 ≤ r-g)
 (q30:0 ≤ w+r-2*g∨0 ≤ r+i-2*g)
 (q35:0 ≤ D+u-z-a-2*g+w+r+e+1)
 (q36:0 ≤ -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG))):False:=by
 exact FastIntSum73.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows73.Ybi i b v k r e w g a z u n D m t xx0 yn remG remU)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows73 in (Yu (YN Xeh (YC Xhr (Yp XW XZ))) (Yj (Yi Xht (Yw Xbz Xcr)) (Yg (Yf XbB XfQ) (Yh XdL XgJ)))))
  (.d 12 0xfa10487531008e4e90187531021776b010ea61038ea6104174a90588a170505aa00600003072e69b000e0c 0xfa1048631100909290186311021bfeb010c621038c621041cf48060244102a473f0502441030000307024410699633000e0e)
  ⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨⟨q6,q9⟩,⟨q10,q19⟩⟩⟩,⟨⟨⟨q20,q22⟩,⟨q24,q26⟩⟩,⟨⟨q29,q30⟩,⟨q35,q36⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeF3PayNo732 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q2:0 ≤ b)
 (q3:0 ≤ v)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q11:0 ≤ z)
 (q12:0 ≤ m+i)
 (q13:0 ≤ t+i)
 (q14:0 ≤ xx0)
 (q15:0 ≤ yn)
 (q16:0 ≤ 1-yn)
 (q17:r ≤ t+2*xx0∧t+2*xx0 ≤ r)
 (q18:a+m ≤ 2*t+yn∧2*t+yn ≤ a+m)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q24:0 ≤ 8-remG)
 (q26:0 ≤ g-8)
 (q27:z ≤ 0∧0 ≤ z)
 (q29:k ≤ r-w∧r-w ≤ k)
 (q33:u ≤ 0∧0 ≤ u)
 (q34:0 ≤ -v∨0 ≤ r-2)
 (q35:0 ≤ D+u-z-a-2*g+w+r+e+1)
 (q36:0 ≤ -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (extra38:0 ≤ (0)-(r-e)∨0 ≤ (r-e)-(2))
 (extra39:0 ≤ (-2)-(m-w)∨0 ≤ (m-w)-(0))
 (extra40:0 ≤ (0)-(xx0)∨0 ≤ (xx0)-(1))
 (extra41:0 ≤ (-4)-(m-w)∨0 ≤ (m-w)-(-2))
 (extra42:0 ≤ (0)-(m)∨0 ≤ (m)-(1))
 (extra43:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra44:0 ≤ (0)-(t)∨0 ≤ (t)-(1))
 (extra45:0 ≤ (0)-(m-w)∨0 ≤ (m-w)-(2))
 (extra46:0 ≤ (0)-(w)∨0 ≤ (w)-(1))
 (extra47:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra48:0 ≤ (0)-(2*k-w)∨0 ≤ (2*k-w)-(1))
 (extra49:0 ≤ (-1)-(k-w)∨0 ≤ (k-w)-(0))
 (extra50:0 ≤ (0)-(v)∨0 ≤ (v)-(1))
 (extra51:0 ≤ (2)-(r-e)∨0 ≤ (r-e)-(4)):False:=by
 exact FastIntSum73.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows73.Ybi i b v k r e w g a z u n D m t xx0 yn remG remU)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows73 in (Yq (Yw (YC Xcg (Yu (Yp Xab XaT) (Yv X7 (Yi XW Xaf)))) (Ym (Yf (Yj Xa8 Xco) (Yg X0 (Yh Xa2 XaH))) (Yn (Yk XaR XaG) (Yl XZ (Yo Xbz Xcr))))) (YD (Yy (Ys (Yr Xak Xbs) (Yt Xcm (Yx Xap XdL))) (YA (Yz XgJ XaQ) (YB XdE (YE Xa0 XeD)))) (YK (YG (YF Xa6 Xav) (YH Xa7 (YJ Xcj Xbr))) (YL (YI Xaj XaP) (YM XcH (YO Xaq Xdb)))))))
  (.d 26 (.d 27 (.d 28 0x2ee1090afc8421020d1020b66c40e2bf200dabf200382bf210695b7640a2bf210895f9041e5b3610a94e2e40c09ecb0980001c322bf210c068c4c062d9b1010f11 (.d 29 0x1022f070a00420a0811741f3914b81c3fdf20e927f1e0820f584223914b8081232302011942121022e038722968541dc5f098000261920f584300811784104989028f91 0x3e84240f7a80749f98b07c3dea20e186bac1616cd882034c2b021054841a4fcc503801a7784c000030c81d4c21807bd4420075308449f98b028f8f)) (.d 30 (.d 31 0x302b0320f8603 (.d 23 0xfa1090ea61041cf480fb4c2a0b800030cacec1008ea61089ef500d834ef098ea610c1ef500f2cec1010e0c 0x20d20bb028603)) (.d 32 (.d 28 (.d 33 (.d 31 0x30320fb028603 0x2ee1090b7984232cec1038a7940422bf210415b7603e2cec10116760040000070c8a79403c59d81079676042c59d8104827b2c262bf210c055a0c06b3b000e0f11) (.d 23 0x7d08483a984293dea20e2d9b1041a61505cb3b0416d5ac020000030c8f7a884073d240a3dea021034ef09875308563a9843039e92060ea610b0e90 0x207084060f20b8684)) 0xc1c304141f40d0c2020f20385028708) (.d 33 0x2ee10917a20846b66c40e57e420d2bf201080003864b66c40408b101a57e40102d9b08596cd8412041a20409ecb0995f90842afc843034626035b361028e91 (.d 34 (.d 23 0xfa109000030c9ef50110ea610434c2a0b9cf48101cf4907ecec1000ea610b034ef098ea610acea610c39e91060ea610a5cf49028e0f 0x20ba0d3028603) (.d 35 0xc04508cc0e50a5034901984450b1846502870a 0xfa109000018647bd441c5b362080ea610a5ef5083e83d60343dea21061aea119a6158103a9842c3dea021034ef09875308563a98430f7a820c3dea1028e91)))))) (.d 36 0xbb81092791fc0eafc81042bf204222273e12100e1c009e47f013dea042a27b290980006432afc810c18f38034f7a81028f0d (.d 37 0x3e810931e70094ea60410753021134c2b010ab41800dc3584869856070d3b90980004864ea60430e7a421573d21028e8d (.d 38 0xfa10934c2a130ea61040ea61088f7a90aacec1000f7a812834ef09800030c8ea610c0d7a00d0f7a9028e0c (.d 39 (.d 34 0x7d08483a9842c3dea0220ea61040e7a4068d30ac08c35d600000030c81a7784c3a984301d4c2158ea61048e8c 0xc0450b104e5048c0e508d40a6111c08e13070a) 0x2ee10915f90820afc8422d69be022273f020f7a881cf7a840a7bd421509ecb0980003864afc843031e70274c58f008e8d)))))
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q6,q7⟩,⟨q9,⟨q10,q11⟩⟩⟩⟩,⟨⟨⟨q12,q13⟩,⟨q14,⟨q15,q16⟩⟩⟩,⟨⟨q17,q18⟩,⟨q19,⟨q24,q26⟩⟩⟩⟩⟩,⟨⟨⟨⟨q27,q29⟩,⟨q33,⟨q34,q35⟩⟩⟩,⟨⟨q36,extra38⟩,⟨extra39,⟨extra40,extra41⟩⟩⟩⟩,⟨⟨⟨extra42,extra43⟩,⟨extra44,⟨extra45,extra46⟩⟩⟩,⟨⟨extra47,extra48⟩,⟨extra49,⟨extra50,extra51⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeF3PayNo733 {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q2:0 ≤ b)
 (q3:0 ≤ v)
 (q4:0 ≤ 1-i-v)
 (q5:0 ≤ e)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q11:0 ≤ z)
 (q14:0 ≤ xx0)
 (q15:0 ≤ yn)
 (q16:0 ≤ 1-yn)
 (q17:r ≤ t+2*xx0∧t+2*xx0 ≤ r)
 (q18:a+m ≤ 2*t+yn∧2*t+yn ≤ a+m)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q23:0 ≤ remG)
 (q24:0 ≤ 8-remG)
 (q25:0 ≤ 7-g∨0 ≤ g-9∨0 ≤ 5-r∨0 ≤ r-7∨0 ≤ 9-w∨0 ≤ w-11∨0 ≤ 4-k∨0 ≤ k-6∨0 ≤ i-1∨0 ≤ -i-1∨0 ≤ a-1∨0 ≤ -a-1∨0 ≤ e-1∨0 ≤ -e-1∨0 ≤ m-3)
 (q26:0 ≤ g-8)
 (q27:z ≤ 0∧0 ≤ z)
 (q28:0 ≤ -v∨0 ≤ e-1)
 (q29:w ≤ 2*g+a-r∧2*g+a-r ≤ w)
 (q30:0 ≤ 2*r+i-4*v-w)
 (q31:0 ≤ 4*g+4*r-2*e+5*i+2-5*w)
 (q32:0 ≤ -v∨0 ≤ a-1)
 (q35:0 ≤ -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (extra36:0 ≤ (0)-(g-remG)∨0 ≤ (g-remG)-(16))
 (extra37:0 ≤ (0)-(r-k)∨0 ≤ (r-k)-(1))
 (extra39:0 ≤ (-1)-(D)∨0 ≤ (D)-(0))
 (extra40:0 ≤ (0)-(v)∨0 ≤ (v)-(1))
 (extra44:0 ≤ (1)-(t)∨0 ≤ (t)-(2))
 (extra45:0 ≤ (8)-(u-remU)∨0 ≤ (u-remU)-(10))
 (extra49:0 ≤ (-6)-(m-w)∨0 ≤ (m-w)-(-4))
 (extra50:0 ≤ (1)-(xx0)∨0 ≤ (xx0)-(2))
 (extra51:0 ≤ (-2)-(m-w)∨0 ≤ (m-w)-(0))
 (extra52:0 ≤ (0)-(xx0)∨0 ≤ (xx0)-(1))
 (extra54:0 ≤ (0)-(a)∨0 ≤ (a)-(1))
 (extra55:0 ≤ (4)-(r-e)∨0 ≤ (r-e)-(6))
 (extra56:0 ≤ (0)-(2*k-w)∨0 ≤ (2*k-w)-(1))
 (extra57:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra59:0 ≤ (0)-(e)∨0 ≤ (e)-(1))
 (extra60:0 ≤ (-1)-(r-k)∨0 ≤ (r-k)-(0))
 (extra63:0 ≤ (-1)-(2*k-w)∨0 ≤ (2*k-w)-(0))
 (extra65:0 ≤ (-2)-(D+u-g)∨0 ≤ (D+u-g)-(-1))
 (extra66:0 ≤ (-1)-(D+u-g)∨0 ≤ (D+u-g)-(0))
 (extra67:0 ≤ (0)-(D+u-g)∨0 ≤ (D+u-g)-(1))
 (extra68:0 ≤ (1)-(r-k)∨0 ≤ (r-k)-(2))
 (extra70:0 ≤ (1)-(D+u-g)∨0 ≤ (D+u-g)-(2))
 (extra72:0 ≤ (-2)-(r-g)∨0 ≤ (r-g)-(-1))
 (extra73:0 ≤ (10)-(r-e)∨0 ≤ (r-e)-(12))
 (extra74:0 ≤ (0)-(remG)∨0 ≤ (remG)-(8))
 (extra75:0 ≤ (30)-(u-remU)∨0 ≤ (u-remU)-(32))
 (extra76:0 ≤ (16)-(g-remG)∨0 ≤ (g-remG)-(32))
 (extra77:0 ≤ (8)-(r-e)∨0 ≤ (r-e)-(10))
 (extra78:0 ≤ (14)-(r-e)∨0 ≤ (r-e)-(16))
 (extra79:0 ≤ (9)-(D+u-g)∨0 ≤ (D+u-g)-(10))
 (extra80:0 ≤ (32)-(g-remG)∨0 ≤ (g-remG)-(48))
 (extra81:0 ≤ (24)-(r-e)∨0 ≤ (r-e)-(26))
 (extra82:0 ≤ (5)-(D+u-g)∨0 ≤ (D+u-g)-(6)):False:=by
 exact FastIntSum73.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows73.Ybi i b v k r e w g a z u n D m t xx0 yn remG remU)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows73 in (YF (Ym (Yu (YN Xdv (YC (YP Xbe XaK) Xel)) (Yj (Yi Xhu (Yw Xaf X0)) (Yg (Yf Xa2 XaH) (Yh XaR XaG)))) (Yt (Yo (Yn (Yk XZ XaC) (Yl XaE XaS)) (Yr (Yq Xbz (Yc (Yd (Yb Xa (Ya Xat Xb)) (Yd (Yb Xa (Ya Xb XaW)) (Yd Xeq (Yd (Yb Xa (Ya Xg Xat)) (Yd (Yb Xa (Ya XaW Xq)) (Yd (Yb Xa (Ya Xq XcR)) (Yd (Yb Xa (Ya Xl Xd)) (Yd (Yb Xa (Ya Xd XL)) (Yd (Yb Xa (Ya Xe Xc)) (Yd (Yb Xa (Ya XcP Xc)) (Yd XdB (Yd (Yb Xa (Ya (.neg XH) Xc)) (Yd XdA (Yd (Yb Xa (Ya (.neg Xk) Xc)) (Yb Xa (Ya XA XU)))))))))))))))))) (Ys Xcr Xak))) (YA (Yy (Yx XaA Xbt) (Yz XbA Xbx)) (YE (YB Xbp XgJ) (YD (Yc (Yd (Yb Xa (Ya Xa X1)) (Yb Xa (Ya X1 XO)))) Xbq))))) (YX (YM (YJ (YG Xbc (YH Xaq Xda)) (YI (YK Xgm (Yc (Yd (Yb Xa (Ya Xas X6)) (Yb Xa (Ya X6 Xs))))) (YL XeM XdE))) (YR (YQ (YO Xa0 Xbd) (YS (Yc (Yd (Yb Xa (Ya Xl Xp)) (Yb Xa (Ya Xp XL)))) XaP)) (YW (YT Xaj Xar) (YV XbK Xbb)))) (Y4 (Y1 (YU (YY (Yc (Yd (Yb Xa (Ya Xu XG)) (Yb Xa (Ya XG Xj)))) XbV) (Y0 XdH Xc9)) (Y2 (YZ Xc8 XfZ) (Y3 Xgi XdJ))) (Y9 (Y8 (Y7 (Yc (Yd (Yb Xa (Ya XcA XaO)) (Yb Xa (Ya XaO X3)))) (Yc (Yd (Yb Xa (Ya XO X1)) (Yb Xa (Ya X1 X3))))) (Y6 Xdc (Yc (Yd (Yb Xa (Ya XaV Xp)) (Yb Xa (Ya Xp XO)))))) (Y5 (Yaa (Yc (Yd (Yb Xa (Ya XaW XG)) (Yb Xa (Ya XG XaF)))) (Yc (Yd (Yb Xa (Ya X3 X1)) (Yb Xa (Ya X1 Xcc))))) (Yab (Yc (Yd (Yb Xa (Ya Xcb Xp)) (Yb Xa (Ya Xp Xfd)))) (Yc (Yd (Yb Xa (Ya XaB XG)) (Yb Xa (Ya XG XL)))))))))))
  (.d 29 (.d 30 (.d 45 0x7d084cb3b04321adb2080e4e90307530844775605afddae0300ddf0a800018703a984201adb218ca5100f0e8c (.d 40 0x7d084cb3b0432652c2080ea6108075308440000c38fddae034b2ef0a83a980b5bde6050652c218fdc81030e8c (.d 23 0x5510d000030e34c2a0b9b5120eab431000ea6108aa468141ca21029c4b3098ea600f0ea61080e0b (.d 27 0x5510d000030e34c2a0d8ea61081b5120eab431000ea6108aa468141ca200b9c4b3098ea600f0e0b (.d 32 0x5510d000030e2a468140ea61081b5120eab4310034c2a100ea61089ca200b9c4b3098ea600f0e0b (.d 34 0x3e84265a8702234c2b0216a1c83eb50e4121c9d2063be990895cd406cf4dfc2ac35d6020ea610815cd4862efa603cc35d601000030e0e8f 0x6a50d1d4c02238ef4327530841ba620e800061c35e80502163081c9d10139406133a9841ee4e8804ea610b0d8d)))))) (.d 31 (.d 46 (.d 27 0x3e84265fdc80895101717f72074e8e4104a8883e95110489a941b5fdc4221fc785400030e2fee2104e8e43172748188f99000d8f 0x3e84265fdc80895101717f72074e8e0364a8883e95110489a96045fdc4221fc785400030e2fee2104e8e4317274818dce3000d8f) (.d 20 0x20a30a8602 (.d 20 0x309a0ea0a0603 (.d 20 (.d 34 0x14224110c0e704141ff01b42a5048c0470c5c08a0a070c 0x20475030519ee050d84f042c6c27802223c4400fa01be00741fbb5c3420f9a6190000290e1b09e08408f11003c6c27820f41704109908d) (.d 20 (.d 27 0x413c2110b541078827881d1645c26ba17c1b104f1012151b07588c6028abae2002aeb90300003870827842016a82160b540170e8e 0xbb740eb4c2b0134c2b039568300393a1032eed40f16c620a2e1ea0d8f9f509800090e3a981082e1eb0c7a981088e0d) (.d 20 (.d 27 0x7d084c3a9841e1d4c2162b9a9041a61506c393a40c77d30142cec10025eef8540000c3857352188ea60170e8c 0x7d084cae6a0361c9d20634c2b0207530858efa60281d4c20f4bddf0a80001870ae6a4311d4c02e61aeb000e8c) (.d 20 (.d 40 (.d 34 0x50310504110c0e507fc0630114125089c0860a070b 0xc3851030519ee0a0d84f042c20f9a61923c4400fa01be00741fbb5c346c27802241704109800014870d84f04206c27820f23c4400f108d) 0xfa21a38a440e7530844dac00f37e241d0f85c06714880800030e1d4c2103552050e75984cef100a0d8c) (.d 20 (.d 42 0x3e84263be99010efa640e2b9a90403a9805c86d081503a9842cbae370183a9841e4bddf0a80000c382b9a90c4393a40c77d300a0f0e (.d 47 0x7d01099a61540445b36179a61540ea1f0b04116cdc1f45b37048609c828bae37088b913c2a000110e2eb8dc20a1f0b0c5c9d040c2ad04150f0f (.d 49 (.d 34 0x308983e84460850aa0c4c12618a0a0689 0x20475031b09e00888f11003e806f801d07eed70d1b09e083d05c1042620f9a6191990640f1b09e0840d84f042c1467b8140000290e108d) Zb))) (.d 20 (.d 27 0x5510d2b431001c4b3099ba080f0da49031b5120eaa4680a0ea6108800030e0ea610834c2a0d8e0b 0xbb740e9a61581cb87a8368b66c1e34c2b011d4c08445b188281f3ea13000090e1d4c0840b87ac31727420615683000e8d) (.d 20 (.d 47 0x3e84265fdc80895101797f72074e8e4104a8883e95110489a96045fdc4221fc785400030e2fee2104e8e4317274818dce20a0d8f (.d 49 (.d 34 0x1f42132d43907ddf4c088efa6422573520834c2b020727481986ba8285a872094bddf0a9df4c0c40000c3857352188ea60178e8e Zc) Zb)) (.d 20 0x30020a0602 (.d 20 (.d 48 0xfa0426698560216c62181a61581d13930282d8c60f96c63048c1390794578c22161de15000090e28af18411393431727420615683000e8f (.d 42 0x6d2f0995cd50115cd503947bc15057e40f85d8e0ea27270194245078e4e903000030e142450b14244183118c0f0e0d (.d 50 0x3e84265fdc80895101917f72074e8e0284a8883e95110489a96045fdc4221fc785400030e2fee2104e8e4317274818dce2150d8f 0xb212e13421e4c1e843c9858698550c9269241f144e583a113938682d8f5030000221c24d2483c843c90c8519ee150f8c))) (.d 20 0x20a3040602 (.d 20 (.d 42 (.d 51 (.d 40 0xc3450a8b041a153c0c58632140787 0x309a0ea14219a0a0605) (.d 27 0x5dc2130b5410b3118c0ccabae40c209e202209e10880003871742f8363f1c6150b54107904f08402d5005cabae200104f1038e8e 0x3e8109ae1eb0c56c6219b93a1032eed40f000090e34c2b03ae1ea0d8b0ef0ab4c2b013a981083a9810895683000e0d)) (.d 47 Zd (.d 49 (.d 34 0x1f42132d43907ddf4c088efa6422573520834c2b020727481986ba8545a872094bddf0a9df4c0c40000c3857352188ea60178e8e Zc) Zb))) (.d 20 0x302a0a0602 (.d 43 (.d 45 (.d 42 0x6150c04303a4062168705 (.d 48 0xfa0426698560225440181a61581d3a384104a8820fa544104826a50b57f704221fc7215000090e2fee08413a38431727402b15682150e8f (.d 40 0x1388109924f810b124f81078000290e2ffc9015a3c441042df81c14107cd30c99a0410a87eed70d23c4410c524f8018100c 0xc7970d124f810b124f8107914b400e9283c10982163102907cd30c8000290e23c4401512692414124f8018100b))) 0x57816acec1012cec103a8489042e9500f2bf210895683018299b0a800070e2bf2108284890c6aeb81582ee1098e0d) (.d 42 (.d 51 (.d 40 0xc3450a8d0a9e062c3158212140787 0x309a0ea14219a158605) (.d 27 0x5dc213000070e0827881cabae40c209e202209e108b118c0cd575c4003f1c6150b54107904f08402d5005c16a82165d0be0d8e8e 0x3e8109800090e34c2b03b93a1032eed40f16c621995683002e1ea0d8b0ef0ab4c2b013a981083a98108ae1eb0c4e0d)) (.d 47 Zd (.d 33 (.d 49 (.d 34 0x1f42132d43907ddf4c088b50e412573520834c2b020727481986ba85497bbe153be981880001870ae6a43177d32110ea60178e8e 0x2047503083e69865011e741e1467ba182df81c0faa4fbc074519ee0420fddae1a0a33dd070519ee0500000a4385bf0381e40479d0b2023ce841575fe426808f38220a33dd061091) Ze) (.d 49 (.d 36 (.d 35 (.d 50 0xe111046383e6190619141d382450596034048483430206151862384050c4790 0x202107447e00461d4c032107ad0c88fc083a1c9d43423f020b147b701a3f000908fc041a000061c0753102027f184c3a9841e23f02188ea610b0e90) (.d 48 0x1f42132d43907d6a1c0c00000c3869856040e4e90330d750a83fd1c2a77d30313be990815cd4862ae6a4105a872093be99088e8e (.d 38 (.d 37 (.d 50 0x3e842629f18094543a907ca87503222ca4408a7c60098543a904862e0a0201c9d43429f1883a62e090894f8c20d073c5c2a18b8281c62e09080a7c621894f8c4168e13b80c000030e0f93 0x202107447e004a1d4c032075310223f000981c9d43423f020e907ad0c91f808343a9841e09fc6130ea610b08fc086247e041628f6e03000030e0e90) (.d 34 0x308a1820fb0aa110605 0x3cd4740c883e501e357504110816ba838055a0c3420f9a6072325840fa318ac07502d744146aea0a0f102d7412902d7483640b5d4306aea0a16357505080816ba8311da764260000521c107cd3011093)) (.d 34 0x308a1820fb0aa110605 0x3cd4740c816ba026102d74119aba8208841f34c0e464b081f4631580e9aba82858055a0c34205aea0e35750507a20f9407840b5d43040b5d20db57505080816ba8311da764260000521c107cd3011093)))) 0x5510d06d248186d4483ac00b42a2a468109a61581152340481d4c2110ea601887530840712cc26548d20d800030e0e8d) Ze)))))))))))))))))))) 0xaf432eead013bab40ed6d9043cbe03cea600f9e5dc060ddf0a8000c38d6d90c793a40c0fa1098d0c)) (.d 30 (.d 43 (.d 31 (.d 52 0x927c0844afbf003a20f9a619424c10159b09e08200000a4380fddae1a2ab741090927c0840d84f0431249f001e40479c1a108c (.d 23 (.d 53 0xbb750183e80353aa4c32f9e78019fd3041d4c2023a9840ed01b0ac299a1a3a9821067f4c31ea6084400050e0d8d (.d 54 0xe4e815bd37e0ebbe9908ad4381b2b9a9042d43907cea61082cec1003c3de1ab4c2a0b800030e2b9a90c7be980f2d439048e0e (.d 41 (.d 55 0x28bf50d28ecee034be1041e97c200d855d70149911fa1900004c3817a200acabae00fa5f082106338c86ecad6984d2f8410b0f8d 0x54709800038714e10c0650912082aeb815929448080a6686e57e4211174a90c95f90840a1224311e5f02925289038e8d) 0x3e8084c727401586ffcc291bff34220299a83c053341b084e2e19000044384e27c05c67f49040ea6021019fd243192775800053350b0f8e))) 0x20ba158602)) 0x70c260dde0e9d4c404753103b5b6410ea600f9f0e432797701bcbe40000030e35b6431e4e8158d0c) (.d 56 0x927c0844afbf003a20f9a61907eed70d1b09e0820493e0420808f38382ab74109000014870d84f0431249f001e424c1103108c (.d 27 (.d 41 (.d 55 (.d 53 0x493e04226c278029107cd30c8927c084100df006e82e0803561f3a41c2ff7980ac1fbb5c34fcee001e0000290e108b (.d 57 0x927c0844d84f041020f9a619124f81081b09e0862aadd006a57df801d40479c1c83f76b8680000a43884982206124f800f108c 0x493e04226c2780294037c01ba0b82084c493e042020f9a61907eed70d2ff7980ac0000a438fcee001e61f3a41c908b)) (.d 31 (.d 58 0x708941021b98742149c20707d431309283c704870b (.d 39 (.d 42 (.d 59 (.d 53 0x41a8a150c0f8c1d041d86148b0c890c0d078813a9018d0b080c (.d 60 0x927c0844d84f04310000521c124f81082023ce0f0aadd006a249f001e3613c10415f7e00dc1fbb5c3420f9a619424c1103108c 0x493e0422c3e7483c417041098927c0840d84f005220f9a6197e77000f201be00ec0000a4380fddae1a5fef3015908b)) 0x4d5909af5da5040262281d9ce75d030538430d284881080a70b4149e94f5039e94f50105b0db0ca84881088000590e2f5da50c500d) 0x38613393a40c7530078ea61081adb218837786e78b4864d6d9043bab02a1e5dc060001870ea61088d8c) 0x4d5909af5da50c4262281ba84881081e94f5010a70b41485b0db0caf5da4138538430d1e94f5038000590e284881089ce75d03100d)) 0x232909a0a68d040115581b907cd30ca0a68d0c4204750307eed70d124f800f956d3414bd29e80f0000290e100b)) (.d 44 (.d 55 (.d 53 0x5510d0ea6108ab431001c4b21ab4c2a0d9b5121b8ea61082a4681c1ca20158ea6016000030e0e0b (.d 57 0x927c0844afbf003a849822063613c104083e69864aadd006a249f021040479c1c83f76b8680000a4386c278218924f8016108c 0x5510d0ea6108800030e1c4b309b4c2a0d9b5121b8ea61082b431001ca20158ea60162a4681c8e0b)) 0x1c30980dde1b850790d13c6900177c90434c2a0d8ea6108043f9030ea6108977c90c4ea6016000030e0e0c) (.d 53 0x1c21a8ea6108acec1000d6d90434c2a0d8e4e9030ea610800dde0e8f870160d6d90c4f16814800030e0e0c (.d 57 0x927c0844f41b006a0000521c3f3b81042ddf6e0e5770d440c249f021007eed70d1f1fa007441f34c327e7702188927c014908c (.d 55 0x5510d1b5121bab431001c4b3099ca20158ea600f0ea61080ea6108b4c2a0daa4681c800030e0e0b 0x1c3098ea6108acec1000d6d9040f168148e4e9030ea610800dde1bb4c2a0d8d6d90c4f87016000030e0e0c))))) (.d 41 0x2329098115580e924f8108a0a68c0d907cd30c924f810802047503156d341487eed70d20a68d0c7d29e80f0000290e100c (.d 32 0x1c30980dde0e9ffb900129a80db4c2a100ea61080ea61088921903029690d129a90c4753014800030e0e0c 0x1c309837783a753103bcbe400d6d80d9d4c404ea61083a98422e4e9031f0e432d6d90c5e5d84000030e0d0d))))) (.d 53 0x1c21a837783aeead013bab40ed6d9043cbe03c79770180af43200030e3a98420d6d90c793a40cea61088d0d (.d 49 (.d 61 0x609c83c161dc1d000090e0b6310f455a0c0089c9a0816c6307da61581ce4e840c0e4dc3516c6304a8af184513934316985602515e3080e8f (.d 42 0x3031c2272748180fa1099fe8e070a66c1e9ee3078c0c708161de032ec74105d8e862299b0b000061c3fd1c0417890a8299a1e8d8f (.d 57 0x927c0844afbf003a0000521c424c11031b09e0820493e04200fddae1a2ab7401a883e69864d84f0431249f003140479c1c908c 0xbb75019d4c1081d4f30c800050e0299a1c9d4c108bc88e151a0370319fd30419fd30c5d4c01881f41098e0c))) 0x1c309837783aed4f013b53c0ed995043c0f062690f018057c3400030e3a98420d9950c788b40cea61088d0d))))
  ⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨⟨q3,q4⟩,⟨q5,q6⟩⟩⟩,⟨⟨⟨q9,q10⟩,⟨q11,q14⟩⟩,⟨⟨q15,q16⟩,⟨q17,q18⟩⟩⟩⟩,⟨⟨⟨⟨q19,q20⟩,⟨q22,q23⟩⟩,⟨⟨q24,q25⟩,⟨q26,q27⟩⟩⟩,⟨⟨⟨q28,q29⟩,⟨q30,q31⟩⟩,⟨⟨q32,q35⟩,⟨extra36,extra37⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra39,⟨extra40,extra44⟩⟩,⟨⟨extra45,extra49⟩,⟨extra50,extra51⟩⟩⟩,⟨⟨⟨extra52,extra54⟩,⟨extra55,extra56⟩⟩,⟨⟨extra57,extra59⟩,⟨extra60,extra63⟩⟩⟩⟩,⟨⟨⟨⟨extra65,extra66⟩,⟨extra67,extra68⟩⟩,⟨⟨extra70,extra72⟩,⟨extra73,extra74⟩⟩⟩,⟨⟨⟨extra75,extra76⟩,⟨extra77,extra78⟩⟩,⟨⟨extra79,extra80⟩,⟨extra81,extra82⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

theorem F3PayNo73 {i b v k r e w g a z u n D m t xx0 yn:ℤ}
 (ft:Frame 3 0 i b v k r e w g a z u n D)
 (ml: -i≤m) (tl: -i≤t) (rt:t+2*xx0=r) (xx:0≤xx0)
 (yn₀:0≤yn) (yn₁:yn≤1) (factor:a+m=2*t+yn)
 (special:g=8 → r=6 → w=10 → k=5 → i=0 → a=0 → e=0 → 3≤m)
 (par:(m-w)%2=0) (pay:z+a+2*g-w-r-e-1≤D+u) :
 0≤92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-g%16):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at gd zd ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine treeF3PayNo730 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - ki; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - gd; omega
  ·clear * - g0; omega
  ·clear * - wi; omega
  ·clear * - zero; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - zl; omega
  ·clear * - pay; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
 ·refine treeF3PayNo731 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - gd; omega
  ·clear * - ge gd; omega
  ·clear * - far; omega
  ·clear * - far; omega
  ·clear * - pay; omega
  ·clear * - bd73; omega
 ·refine treeF3PayNo732 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - ml; omega
  ·clear * - tl; omega
  ·clear * - xx; omega
  ·clear * - yn₀; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - gd; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near iv ii; omega
  ·clear * - pay; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
 ·refine treeF3PayNo733 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - xx; omega
  ·clear * - yn₀; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - gd; omega
  ·clear * - gd; omega
  ·clear * - special; by_contra! nope; have lim:=special (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega); omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high iv ii; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsF3PayNo73

section ProofsF3PayNon73
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
open ProximityPrize.SubmissionBinaryLower.IntSum73
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem treeF3PayNon730 {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q8:0 ≤ k+i)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q12:0 ≤ m+i)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q24:0 ≤ 8-remG)
 (q26:g ≤ 0∧0 ≤ g)
 (q27:0 ≤ r+i-w)
 (q28:0 ≤ w∨0 ≤ k+w)
 (q29:0 ≤ -v∨0 ≤ r-2)
 (q30:0 ≤ -v∨0 ≤ -w)
 (q32:0 ≤ D+k-r+w∨0 ≤ D-k+r-w)
 (q34:0 ≤ 1-oddM)
 (q35:0 ≤ H-m+oddM)
 (q37:0 ≤ -1-(159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-remG)+3600*H))
 (extra38:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra39:0 ≤ (0)-(remG)∨0 ≤ (remG)-(8))
 (extra40:0 ≤ (-2)-(m-w-oddM)∨0 ≤ (m-w-oddM)-(0))
 (extra41:0 ≤ (-16)-(g-remG)∨0 ≤ (g-remG)-(0))
 (extra42:0 ≤ (0)-(r-e)∨0 ≤ (r-e)-(2)):False:=by
 exact FastIntSum73.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows73.Ybj i b v k r e w g a z u n D m t xx0 yn remG remU H oddM)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows73 in (Yf (Yp (YN Xeh (YP Xab (YC XaT Xbw))) (Yi (Yu X7 (Yv Xa8 XaC)) (Yw XaE (Yj Xbz Xbu)))) (Yl (Ym (Yg Xby (Yh (Yc (Yd (Yb Xa Xq) (Yb Xa (Ye Xd Xq)))) Xap)) (Yk XcG (Yn Xbo XbZ))) (Yr (Yo XcJ (Yq XgG Xav)) (Yt (Ys XdJ XeA) (Yx (Yc (Yd (Yb Xa (Ya Xbf X1)) (Yb Xa (Ya X1 Xa)))) XaQ))))))
  (.d 20 0x301b0220a0603 (.d 16 (.d 14 (.d 21 (.d 22 0xe10848084d02a119421108ca10387dc8050510e4160000613070800b0c3508012cd881c2cad8102cad9060e8c 0x70802c042681508ca10207dc8050510e416000061301c210914ff08012cd881c2cad81023e39060e8b) Zf) (.d 15 0x1c2103821350501c2108a1ec6070fb91018b2b703144390580003098423706267a1001656d0481c21091656d041e88a078b2b7008e0f 0x70840e0213505007084223c6680703ee4406144390580000c2601c210925d56c0025a58078595b0204b363010f0c)) (.d 14 (.d 21 (.d 13 (.d 22 Zg 0x70802c119400d0fb900a0109a054510e416000061301c2109109a08012cd881c2cad8102cad9028e8b) (.d 22 Zg 0x70802c119400d0fb900a0109a054510e416000061301c210914ff08012cd881c2cad81023e39028e8b)) Zf) (.d 24 0x20c2073018603 0x1c2103821350501c210893948070fb900c0c8c9031443905800030981c21093f7e30013949049904301139490402c24080c8c9008e0f))))
  ⟨⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q7,q8⟩⟩⟩,⟨⟨q9,⟨q12,q20⟩⟩,⟨q22,⟨q24,q26⟩⟩⟩⟩,⟨⟨⟨q27,⟨q28,q29⟩⟩,⟨q30,⟨q32,q34⟩⟩⟩,⟨⟨q35,⟨q37,extra38⟩⟩,⟨⟨extra39,extra40⟩,⟨extra41,extra42⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeF3PayNon731 {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q11:0 ≤ z)
 (q12:0 ≤ m+i)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q24:0 ≤ 8-remG)
 (q26:0 ≤ g-8)
 (q29:0 ≤ r-g)
 (q32:0 ≤ r+i-w∨0 ≤ w+r-2*g-a)
 (q34:0 ≤ 2*r+i-w)
 (q36:0 ≤ 1-oddM)
 (q37:0 ≤ H-m+oddM)
 (q38:0 ≤ -u∨0 ≤ r+i-2*g∨0 ≤ H-m-u+1∨0 ≤ 2*H-2*m-2*g+r+i+2∨0 ≤ H-2*r+e+a)
 (q39:0 ≤ -1-(159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-remG)+3600*H))
 (extra40:0 ≤ (-2)-(r-k)∨0 ≤ (r-k)-(-1))
 (extra42:0 ≤ (6)-(r-e)∨0 ≤ (r-e)-(8)):False:=by
 exact FastIntSum73.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows73.Ybj i b v k r e w g a z u n D m t xx0 yn remG remU H oddM)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows73 in (Yw (YC Xhq (Yu (Yp Xaf Xa8) (Yv XZ (Yi XaC XaE)))) (Ym (Yf (Yj Xbz Xcr) (Yg XbB (Yh (Yc (Yd Xfy (Yb Xa (Ya (Ya (Ye Xq Xg) XN) XH)))) XcK))) (Yl (Yk XbZ (Yn XcJ XfK)) (Yo XgG (Yq XdF (Yc (Yd (Yb Xa (Ya XL Xp)) (Yb Xa (Ya Xp XC))))))))))
  (.d 17 0x1c2103021350501c2107990430102c24088fb9101800030902c25028c8c90082c2503c1c21080f0a1059656d049656d04234d9060c8c9023f7e3000e11 (.d 17 0x1c2103021350501c21079e88b010fb9101800030904237070b2b70081c2108274e9059656d049656d041dc90088b2b7022739b000e0f (.d 17 0xc03838084d414360960201c200887dc880c0000c2403842060c0c70080e1081e070840a1a1320b1656d048b2b682085344181818e04417eb000e90 (.d 17 (.d 19 (.d 20 0x20a301b05b060604 0x5529018595b0264b363010299a02800003090070840c0f4ed070038402202135050595b4121656d0404a064188725f000f0d) 0x846c0982135050dfb3010fb9101800030901c21030f4ed0080e10088a669059656d049656d041ce81060f4ed022b4d7000e0e) (.d 13 0x70841e0426a0a01c21080f4458083ee4406000061201c21030595b804108d81a1b51e0b1656d048b2b682087b1c181656e044502b000e8f 0xbcae0e02135050f44580845ec406000061201c20068595b8040708022168f20b1656d048b2b6820701c4181656e044502b000e8e)))))
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,⟨q6,q9⟩⟩⟩,⟨⟨q11,q12⟩,⟨q19,⟨q20,q22⟩⟩⟩⟩,⟨⟨⟨q24,q26⟩,⟨q29,⟨q32,q34⟩⟩⟩,⟨⟨q36,⟨q37,q38⟩⟩,⟨q39,⟨extra40,extra42⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeF3PayNon732 {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q11:0 ≤ z)
 (q12:0 ≤ m+i)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q24:0 ≤ 8-remG)
 (q26:0 ≤ g-8)
 (q27:z ≤ 0∧0 ≤ z)
 (q28:0 ≤ -v∨0 ≤ e-1)
 (q29:k ≤ r-w∧r-w ≤ k)
 (q30:0 ≤ r+i+D-g)
 (q34:0 ≤ -v∨0 ≤ r-2)
 (q36:0 ≤ 1-oddM)
 (q37:0 ≤ H-m+oddM)
 (q39:0 ≤ -1-(159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-remG)+3600*H))
 (extra40:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra41:0 ≤ (-2)-(m-w-oddM)∨0 ≤ (m-w-oddM)-(0))
 (extra42:0 ≤ (-1)-(2*k-w)∨0 ≤ (2*k-w)-(0))
 (extra43:0 ≤ (-1)-(D+u-g)∨0 ≤ (D+u-g)-(0))
 (extra45:0 ≤ (0)-(r-e)∨0 ≤ (r-e)-(2))
 (extra46:0 ≤ (-1)-(k-w)∨0 ≤ (k-w)-(0))
 (extra47:0 ≤ (0)-(H)∨0 ≤ (H)-(1))
 (extra51:0 ≤ (0)-(w)∨0 ≤ (w)-(1)):False:=by
 exact FastIntSum73.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows73.Ybj i b v k r e w g a z u n D m t xx0 yn remG remU H oddM)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows73 in (Yg (Yp (YN Xeh (YP Xab (YC XaT X7))) (Yi (Yu Xaf (Yv Xa8 XZ)) (Yj (Yw Xbz Xcr) (Yf Xak XaA)))) (Yq (Yk (Yh Xbs (Ym XbY Xap)) (Yl (Yn XbZ XcJ) (Yo XgG Xav))) (Yt (Yr XeA (Ys Xbb XbV)) (Yy (Yx XaQ XcH) (Yz Xgd Xbr))))))
  (.d 15 (.d 19 0x209b023018603 (.d 20 (.d 21 0xa8c2070639d0482a30840408d02a6b91a050846d069372204c0001c240c73a0a0a7f6079ae46804211b4060a8c21143045070e8e 0xa8c2110639d049fce3841611f81e44ad6052f2b1068b6080540001c240c73a0a3a5660a112b5804bcac4067f38e0743045070e8e) (.d 22 (.d 24 0x6eed0120b03a014160740a4b71904c189c10888a75e0d000074240e86c8281d0d90488a75e03062700284685106138be9070f8d 0x426a09046500b023288232cd881e23e381801c2108823288180000c240426a0a08ca106c7dc804c0708028664ba001abbd070e8e) 0x6594161964835b5c20797ed2053ee40260e1084421350480006120659410109a82819640b17ed2010708028a9ec8014c09070d8f))) (.d 23 0x20ba07b018603 (.d 20 0x465042214c0904a3428c20a6a47029b79541a558bd010000542414c09051edd8828a6a47008bd5302e6de5501a3428c0edf639070f0e (.d 12 0x19650197ed2056d708180e108442135048000612065941a109a828bf69009c4581707080289d3a801656d070d8d (.d 25 0x84d4124b36301096964221656c0600000c2402135050595b41b23e380c8983f02e25a580a20b03c001656d070f0c (.d 26 0x21350492cd8c0425a580d00000c2402135050595b41b82c0f000983f02e1656c06007080321656d070f0b 0xdddc040e86d049a48a40682c0f0280003c240e86d05202f08346922906813b202e82c0f00831380329c5f5070f0c))))))
  ⟨⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q7,q9⟩⟩⟩,⟨⟨q11,⟨q12,q19⟩⟩,⟨⟨q24,q26⟩,⟨q27,q28⟩⟩⟩⟩,⟨⟨⟨q29,⟨q30,q34⟩⟩,⟨⟨q36,q37⟩,⟨q39,extra40⟩⟩⟩,⟨⟨extra41,⟨extra42,extra43⟩⟩,⟨⟨extra45,extra46⟩,⟨extra47,extra51⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem treeF3PayNon733 {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q2:0 ≤ b)
 (q3:0 ≤ v)
 (q4:0 ≤ 1-i-v)
 (q5:0 ≤ e)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q11:0 ≤ z)
 (q12:0 ≤ m+i)
 (q13:0 ≤ t+i)
 (q15:0 ≤ yn)
 (q16:0 ≤ 1-yn)
 (q17:r ≤ t+2*xx0∧t+2*xx0 ≤ r)
 (q18:a+m ≤ 2*t+yn∧2*t+yn ≤ a+m)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q23:0 ≤ remG)
 (q24:0 ≤ 8-remG)
 (q25:0 ≤ 7-g∨0 ≤ g-9∨0 ≤ 5-r∨0 ≤ r-7∨0 ≤ 9-w∨0 ≤ w-11∨0 ≤ 4-k∨0 ≤ k-6∨0 ≤ i-1∨0 ≤ -i-1∨0 ≤ a-1∨0 ≤ -a-1∨0 ≤ e-1∨0 ≤ -e-1∨0 ≤ m-3)
 (q26:0 ≤ g-8)
 (q27:z ≤ 0∧0 ≤ z)
 (q28:0 ≤ -v∨0 ≤ e-1)
 (q29:w ≤ 2*g+a-r∧2*g+a-r ≤ w)
 (q30:0 ≤ 2*r+i-4*v-w)
 (q31:0 ≤ 4*g+4*r-2*e+5*i+2-5*w)
 (q32:0 ≤ -v∨0 ≤ a-1)
 (q33:0 ≤ -v∨0 ≤ 1-a)
 (q34:0 ≤ oddM)
 (q35:0 ≤ 1-oddM)
 (q36:0 ≤ H-m+oddM)
 (q37:0 ≤ -u∨0 ≤ r+i-2*g∨0 ≤ H-m-u+1∨0 ≤ 2*H-2*m-2*g+r+i+2∨0 ≤ H-2*r+e+a)
 (q38:0 ≤ -1-(159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-remG)+3600*H))
 (extra39:0 ≤ (0)-(g-remG)∨0 ≤ (g-remG)-(16))
 (extra40:0 ≤ (-2)-(r-g)∨0 ≤ (r-g)-(-1))
 (extra41:0 ≤ (-1)-(D)∨0 ≤ (D)-(0))
 (extra42:0 ≤ (-1)-(D+u-g)∨0 ≤ (D+u-g)-(0))
 (extra43:0 ≤ (0)-(e)∨0 ≤ (e)-(1))
 (extra44:0 ≤ (2)-(xx0)∨0 ≤ (xx0)-(3))
 (extra45:0 ≤ (8)-(u-remU)∨0 ≤ (u-remU)-(10))
 (extra46:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra47:0 ≤ (0)-(a)∨0 ≤ (a)-(1))
 (extra48:0 ≤ (0)-(t)∨0 ≤ (t)-(1))
 (extra49:0 ≤ (0)-(r-k)∨0 ≤ (r-k)-(1))
 (extra50:0 ≤ (0)-(2*k-w)∨0 ≤ (2*k-w)-(1))
 (extra51:0 ≤ (4)-(r-e)∨0 ≤ (r-e)-(6))
 (extra52:0 ≤ (-1)-(r-k)∨0 ≤ (r-k)-(0))
 (extra53:0 ≤ (0)-(v)∨0 ≤ (v)-(1))
 (extra54:0 ≤ (0)-(yn)∨0 ≤ (yn)-(1))
 (extra55:0 ≤ (0)-(D+u-g)∨0 ≤ (D+u-g)-(1))
 (extra56:0 ≤ (-2)-(k-g)∨0 ≤ (k-g)-(-1))
 (extra57:0 ≤ (-2)-(r-k)∨0 ≤ (r-k)-(-1))
 (extra58:0 ≤ (-1)-(m)∨0 ≤ (m)-(0))
 (extra59:0 ≤ (1)-(D+u-g)∨0 ≤ (D+u-g)-(2))
 (extra60:0 ≤ (1)-(t)∨0 ≤ (t)-(2))
 (extra61:0 ≤ (1)-(xx0)∨0 ≤ (xx0)-(2))
 (extra62:0 ≤ (-1)-(k-g)∨0 ≤ (k-g)-(0))
 (extra63:0 ≤ (3)-(xx0)∨0 ≤ (xx0)-(4))
 (extra65:0 ≤ (8)-(r-e)∨0 ≤ (r-e)-(10))
 (extra66:0 ≤ (16)-(g-remG)∨0 ≤ (g-remG)-(32))
 (extra67:0 ≤ (0)-(remG)∨0 ≤ (remG)-(8))
 (extra68:0 ≤ (14)-(r-e)∨0 ≤ (r-e)-(16))
 (extra69:0 ≤ (1)-(w-g)∨0 ≤ (w-g)-(2))
 (extra70:0 ≤ (1)-(r-k)∨0 ≤ (r-k)-(2))
 (extra71:0 ≤ (-1)-(2*k-w)∨0 ≤ (2*k-w)-(0))
 (extra72:0 ≤ (3)-(H)∨0 ≤ (H)-(4))
 (extra73:0 ≤ (0)-(m)∨0 ≤ (m)-(1))
 (extra74:0 ≤ (1)-(2*k-w)∨0 ≤ (2*k-w)-(2))
 (extra75:0 ≤ (1)-(a)∨0 ≤ (a)-(2))
 (extra77:0 ≤ (-6)-(m-w-oddM)∨0 ≤ (m-w-oddM)-(-4))
 (extra78:0 ≤ (10)-(r-e)∨0 ≤ (r-e)-(12))
 (extra79:0 ≤ (30)-(u-remU)∨0 ≤ (u-remU)-(32))
 (extra80:0 ≤ (26)-(r-e)∨0 ≤ (r-e)-(28))
 (extra81:0 ≤ (32)-(g-remG)∨0 ≤ (g-remG)-(48))
 (extra82:0 ≤ (24)-(r-e)∨0 ≤ (r-e)-(26))
 (extra83:0 ≤ (9)-(D+u-g)∨0 ≤ (D+u-g)-(10))
 (extra84:0 ≤ (30)-(r-e)∨0 ≤ (r-e)-(32))
 (extra85:0 ≤ (48)-(g-remG)∨0 ≤ (g-remG)-(64))
 (extra86:0 ≤ (17)-(D+u-g)∨0 ≤ (D+u-g)-(18))
 (extra87:0 ≤ (46)-(r-e)∨0 ≤ (r-e)-(48))
 (extra88:0 ≤ (64)-(g-remG)∨0 ≤ (g-remG)-(80))
 (extra89:0 ≤ (2)-(2*k-w)∨0 ≤ (2*k-w)-(3))
 (extra90:0 ≤ (5)-(xx0)∨0 ≤ (xx0)-(6))
 (extra91:0 ≤ (13)-(xx0)∨0 ≤ (xx0)-(14))
 (extra92:0 ≤ (4)-(2*k-w)∨0 ≤ (2*k-w)-(5))
 (extra93:0 ≤ (-7)-(k-g)∨0 ≤ (k-g)-(-6))
 (extra94:0 ≤ (2)-(D+u-g)∨0 ≤ (D+u-g)-(3))
 (extra95:0 ≤ (5)-(D+u-g)∨0 ≤ (D+u-g)-(6))
 (extra96:0 ≤ (8)-(xx0)∨0 ≤ (xx0)-(9))
 (extra97:0 ≤ (-2)-(m-w-oddM)∨0 ≤ (m-w-oddM)-(0))
 (extra98:0 ≤ (0)-(xx0)∨0 ≤ (xx0)-(1)):False:=by
 exact FastIntSum73.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows73.Ybj i b v k r e w g a z u n D m t xx0 yn remG remU H oddM)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows73 in (YX (Yt (Yj (YC Xcg (Yv (Yp Xb2 (Yu Xab X7)) (Yi XW Xei))) (Yn (Yh (Yf Xco (Yg Xa2 XaH)) (Ym XaR (Yk XaG XZ))) (Yq (Yl XaC (Yo XaE XaS)) (Yr Xbz (Ys (Yc (Yd (Yb Xa (Ya Xat Xb)) (Yd (Yb Xa (Ya Xb XaW)) (Yd Xeq (Yd (Yb Xa (Ya Xg Xat)) (Yd (Yb Xa (Ya XaW Xq)) (Yd (Yb Xa (Ya Xq XcR)) (Yd (Yb Xa (Ya Xl Xd)) (Yd (Yb Xa (Ya Xd XL)) (Yd (Yb Xa (Ya Xe Xc)) (Yd (Yb Xa (Ya XcP Xc)) (Yd XdB (Yd (Yb Xa (Ya (.neg XH) Xc)) (Yd XdA (Yd (Yb Xa (Ya (.neg Xk) Xc)) (Yb Xa (Ya XA XU))))))))))))))))) Xcr))))) (YJ (YB (Yy (Yx Xak XaA) (Yz Xbt (YA XbA Xbx))) (YF (YE Xbp (YD XbU (Yc XdD))) (YG XbZ (YH XcJ XfK)))) (YQ (YL (YK XgG (YI (Yc (Yd (Yb Xa (Ya Xa X1)) (Yb Xa (Ya X1 XO)))) XfZ)) (YM Xbc (YO XbV Xar))) (YT (YS (Yc (Yd (Yb Xa (Ya Xi Xf)) (Yb Xa (Ya Xf XU)))) (YR Xgm Xaj)) (YW Xbd (YV Xa7 Xbq)))))) (Yak (Y6 (YZ (YU (YY XaP (Yc (Yd (Yb Xa (Ya Xl Xp)) (Yb Xa (Ya Xp XL))))) (Y0 XbK (Y1 Xaq Xck))) (Y4 (Y2 XdH (Y3 (Yc (Yd (Yb Xa (Ya Xu Xt)) (Yb Xa (Ya Xt Xj)))) XdF)) (Y7 XfU (Y8 Xc8 Xda)))) (Yad (Y5 (Y9 XeM (Yaa (Yc (Yd (Yb Xa (Ya Xj Xt)) (Yb Xa (Ya Xt Xa)))) (Yc (Yd (Yb Xa (Ya XU Xf)) (Yb Xa (Ya Xf Xl)))))) (Yab Xdc (Yae (Yc (Yd (Yb Xa (Ya XO X1)) (Yb Xa (Ya X1 X3)))) XdJ))) (Yag (Yaf (Yc (Yd (Yb Xa (Ya XaV Xp)) (Yb Xa (Ya Xp XO)))) (Yah (Yc (Yd (Yb Xa (Ya Xc Xc0)) (Yb Xa (Ya Xc0 Xi)))) Xc9)) (Yai Xbb (Yal (Yc (Yd (Yb Xa (Ya XU Xm)) (Yb Xa (Ya Xm Xl)))) Xa6))))) (Yax (Yao (Yaj (Yam XeL (Yan (Yc (Yd Xdw XdC)) (Yc (Yd (Yb Xa (Ya Xas Xa4)) (Yb Xa (Ya Xa4 Xs)))))) (Yap Xgi (Yaq (Yc (Yd (Yb Xa (Ya XcA XaO)) (Yb Xa (Ya XaO X3)))) (Yc (Yd (Yb Xa (Ya Xfd Xp)) (Yb Xa (Ya Xp (.num 28)))))))) (Yat (Yar (Yc (Yd (Yb Xa (Ya X3 X1)) (Yb Xa (Ya X1 Xcc)))) (Yas (Yc (Yd (Yb Xa (Ya Xcb Xp)) (Yb Xa (Ya Xp Xfd)))) (Yc (Yd (Yb Xa (Ya XaW XG)) (Yb Xa (Ya XG XaF)))))) (Yau (Yc (Yd (Yb Xa (Ya XcA Xp)) (Yb Xa (Ya Xp X3)))) (Yav (Yc (Yd (Yb Xa (Ya Xcc X1)) (Yb Xa (Ya X1 XaI)))) (Yc (Yd (Yb Xa (Ya (.num 17) XG)) (Yb Xa (Ya XG Xcz)))))))) (YaB (Yaw (Yay (Yc (Yd (Yb Xa (Ya (.num 46) Xp)) (Yb Xa (Ya Xp Xcc)))) (Yaz (Yc (Yd (Yb Xa (Ya XaI X1)) (Yb Xa (Ya X1 (.num 80))))) Xgj)) (YaA (Yc (Yd (Yb Xa (Ya XaB Xf)) (Yb Xa (Ya Xf XL)))) (YaC (Yc (Yd (Yb Xa (Ya Xfb Xf)) (Yb Xa (Ya Xf XaV)))) (Yc (Yd (Yb Xa (Ya Xl Xau)) (Yb Xa (Ya Xau XaB))))))) (YaF (YaD (Yc (Yd (Yb Xa (Ya (.neg Xat) Xt)) (Yb Xa (Ya Xt Xas)))) (YaE XeN (Yc (Yd (Yb Xa (Ya XaB XG)) (Yb Xa (Ya XG XL)))))) (YaG (Yc (Yd (Yb Xa (Ya XC Xf)) (Yb Xa (Ya Xf XaW)))) (YaH XeA Xa0))))))))
  (.d 33 0xe1082821350a038421f4e70404870a08539c103aa5d2084385421b2b68481c21101f72206452e40019cf80d61990b0000622595b422a9748670e15048d92 (.d 33 0x384082821344280e1021f2cad9011656c81c37ecc103d1161a07081101f720818fae9400b2b6212654d90b00004889656c4221bf6619cd32a108e90 (.d 33 (.d 35 (.d 36 (.d 37 (.d 38 0x639d0a24be442456798121307e40405460109307e40e736e104154eb4212f2b103015184144edbb0180e8d42c000071124be4422736e10cd54eb4124ff4c130f11 (.d 21 Zh (.d 21 Zi (.d 21 (.d 40 (.d 41 Zj 0x21350a0070841f1818c148595b42e01c2010a105202a0000311099e84101656d0803ee440c038410701c2005001c21063b13fc063c3490b06063422283c10cd378643401c20128f13) (.d 41 Zj 0x4b5ff0d980c4083a99c8b02a37d8e217023280108df6388405e03ac345d88d2140000291116162c08c08ca0414c06200280a3b45030f0f78844c06204163c3de029023280129091)) (.d 21 0x30a212211a0a8604 (.d 21 0x20aa1230430b30cc605 (.d 21 (.d 39 (.d 42 (.d 43 0x105660a8854811a428901943230d0708 (.d 45 (.d 46 (.d 47 0x384e5866a15242f2856186cd0b0787 0x1214305e50a8a171023505a881430d8788) (.d 24 (.d 48 0x6659028f7cd90cc0fd2010812ad50a0000131100fd210840fd2105049f350d8c90cd090f7cd8158d8dec180c90cd08aa4e720c00fd210493b5b5000116e90b1010 0x18e7428214d10cc151804249f341700001c440546108415184142f2b01392e71060214d01590c114244304508b86898300546104b917a40005cf90b0f10) Zk)) 0xb870002e7c156489c040e100859227038426a1407084210e10828fb90139443a19a887056ca9b80d656d092cada110000c440e10825a2c0168d91)) 0x1c210515d381510a680a8c0c70101c20108c0c7039656d0901c21084fb90139443811ad96f0180003111656d089656d0a01c21049226f0d0e10) (.d 40 (.d 41 0x109a85007084336baa8151f1450100e100847c5140e2cad82627d1d0840e1083e3d6d4081f722060384107038400a0070841880ec6033c6690902cba858f19a0524fa3a0900003110e94 (.d 42 (.d 46 0x4b363010070810cd7d8f2172be0d10b8070801096fc6013abe0d1083dec561500708107c4b36303ba05201180e1010701c20014007081063a89f10a0d75510dac515108ac5150148000091126bba0129014 (.d 43 0x12196428905481588272854c08c30d8788 (.d 48 0x12ad44284c482a19b637b01804d0d08580fd20042648662122a4e730d1117ca0ac0fd2041f31b1da0607e9010707e9000a00fd2041807e902108543ab0d9921988440fd2042f000092226a9a9d001093 (.d 49 0x18e7428214d10cc0001c4405cf90b01518042e1a261893ce505c1c070158151841f3dbe50902a3041c151801401518418e9a490010c11422054601496db90602f2b1030f12 0x525342401c210cc07080520b2b6170070804247fc20a83ee440c01c2107c0000c4484b0c1180e1041c07080140070841873f14120595b4224de190d3b13f86286c410a0f12)))) 0x214d4360a8c219d9c550a2182285c1518042e6dc02a430450800003888151841fa7170230a8c1070a8c00a01518418a16d6034c9650d0f4248192129422909482905460128e93)) (.d 50 0x3d628241130441420bf50540c0c7010038402103031c0e217f80c801c2108485fe21906c12c085c79608c42ff107800006220595b4245d8308510bfc01410bfc20e8595b42200e108240fb91030f94 (.d 51 0x1c210534f440a9e3350101c20109e33503baa4909260fd084e7a502389141180003113c11301baa490a0fb91033aa4908a60fd04a44dc198e10 (.d 41 0x309219a14b0b2128605 (.d 28 (.d 46 0x3ee440c259b1070260fd0b8038402103b9241603ee40b83efd10507a762190983f420475cc08c3d3b10780000622243334281e9d883512b5014112b520e89f4742213e8e0a4117b0128f93 (.d 47 0x42688501221a0aa87b060601c200427627f82d04f421780e1020f92cd8c3410bf8820525310900e10032000024441656c0b9bc7fc141bc7fe0e9656c422038400a4288710ccf92 0x30a213a11a17a120605)) (.d 47 0x2ec4690a0c06200381bec710b808ca004260c5f1030c062041a324b0105012d7fc361bec71080b0b160460000291105e03ac343018810795a2ab05ec0620014180c4041d1e1ef1088787bc052023280129113 0x30a213a11a17a120605))))))) (.d 21 (.d 42 0x21350a24b800a83ee440c63b520201c201098ed481c913741003842109656d0900e10829f0cfc0668b021600003110b2b68449137433973881501c210bce91 (.d 51 0x21350a0f1f4198fb9103139c10101c2010939c103952e90410e1508657610901c21050339f0186fa50b00003112576108952e90cd14b81510e150bce11 (.d 39 0x39d0118ee490b8fb901383b930101c201083b930385b050a10a681981c21052d96f018ee490805b0509000031105b0508a67a0151a7a30d0e10 (.d 40 (.d 41 0x309212a19b0b2148605 0x9696850070841f1957825000031100e10084850242e491261a0dc8303838400a08c0a052217f023038410700e10831f83bc0642812100fb910306e418088c0a4220384219a67a00a8e94) (.d 41 0x309212a19b0b2148605 0x1344d50415a2ab02a5b602c1280001644404d5801084d13541a2689a90764fe4f42098cebc14a99a86046ac1f090a1344d4050181a55050ced4dc341bac1f0d84d13541e98cebd08a4fe4f42e0c1b7c139113))))) (.d 21 (.d 24 (.d 48 (.d 52 0x70841423e390a20d6406001c2010893444341656d090fa4b41001c210848741046480df0180000c441656d088fa4b43301c21049ad0106807dc90d8f10 (.d 53 Zl 0x84d428056ba1b0a4d903259b106007080422cada1201c210858c7c0d0070841424ea21600003110b2b684407084127d25a001976c1a8e8f)) (.d 43 0x6c660ac3ee440c966c41801c20108b2b68480708421038420a49f340a97ae808c363343200006221656d0898b828500708412983f20031da8180e90 (.d 39 0xad7436149b0274b3620c00e10084595b424038421081c210518c7c0547c6a04600006221656d089096e85007084127d25a001976c180e8f (.d 42 (.d 47 0x30330486178c36a15a854b0cc707 0x30a212213a17a118605) 0x12634c281a3861212cd8c3407080109656c424070810841c20414606300a90500846150321580002444595b1088540cc330708104b951f8543ee41030f10)))) (.d 28 (.d 48 (.d 52 0x8ca041423daa50a224a830600901bc0c008ca00424e377104008ca04212142941183951fc361bec710900000a4441bec7108938ddc433023281049ac2c70681780eb0d1110 (.d 53 Zl 0x84d428056ba1b0a4d903259b107007080422cada1201c210858c7c0d0070841424ea21600003110b2b684407084127d25a001976c1a8e8f)) (.d 43 0x6c660ac3ee440c966c41c01c20108b2b68480708421038420a49f340a97ae808c363343200006221656d0898b828500708412983f20031da8180e90 (.d 42 (.d 47 0x30330486178c36a152856b0cc707 0x30a21220c217a118605) 0x12634c281a3861212cd8c3407080109656c424070810841c20414606300a9050084600009110540c856595b1088540cc330708104b951f8543ee41030f10))) (.d 42 (.d 47 0x3033048617a838a150c36b0cc707 0x30a21220c211a178605) 0x12634c281a3861212cd8c3407080108540c838070810841c20414606300a9050084600009111656c424595b1088540cc330708104b951f8543ee41030f10))) (.d 21 (.d 51 0x21350a0f1f419914b80a939c10101c2010939c103952e90410e1508657610901c21050339f0186fa50b00003112576108952e90cd0e15048fb91030e11 (.d 40 (.d 41 Zm 0x214d4360a8c20fc30450b8000388815180428608a104c9650d0a8c00a12129052a7170230a8c10702a3083142dac06b38aa141e84903242528441518433e6dc01505460128e93) (.d 41 Zm 0xfcdf040966c50d0b2b610b87dc810300e100108b49db0514d1b5074b2b61080c0c60149cf9b8119e03590a29a368141240220a896bfd0c8a68db078c0c6108800011110a68db0680e100129013))) (.d 21 Zn (.d 21 (.d 54 (.d 55 0x21350a114b81b139c10101c2010939c103952e80a90e1508530d9050fb91030f1f41ba5761090339f0186fa50b00003112576108952e90cd0e15048e11 0x632b808d2ca8b06c03f4820203f4801080fd2081c2da1502a5c9d62174f1ead0507b7c6818b93ac4206486603709f85b0d8888608500001244416d0aa19a854330d1090) (.d 42 (.d 45 (.d 46 (.d 47 0x1c2e305ee0b500abc2a242c386d10cc788 0x1214285ca0b4a1510230c368814c178788) (.d 24 (.d 39 (.d 48 0x66590294b2d5000d8dec1800fd2010812ad50a0f7cd80a80fd2108449f350d800013110c90cd0900fd201b0116e90b2a4e720c0c90cd088f7cd90cc0fd21049010 0x18e7428e9a490010c1142405460108853402a05461084bcac04e000071112e71060054601b0173e42ce1a260c10c11422214d10cc151841249f34170f10) (.d 47 0x3c0c90bca0a942a342c186cb0cc787 0x30a212211a17a138605)) (.d 47 0x3c0c90bca0a942a342c186cb0cc787 0x30a212211a17a0c0605))) 0xc286120c04303882a6150846901905a30cc70a) (.d 55 0x21350a2576109139c10101c2010939c103952e80a90e1508530d8150fb91030f1f41b81c201b0339f0186fa50b00003112576108952e90cd0e15048e11 0x632b808cc90cc06e03f4820203f4801080fd2081c2da1502a5c9d62174f1eac1507b7c6818b93ac42007e9003609f85b0d8888608500001244416d0aa19a854330d1090))) (.d 21 Zo (.d 21 (.d 42 (.d 47 0xc367818a151608485e6858b0cc787 0x30a217a11a1220a8605) (.d 51 0x21350a0f1f419914b815139c10101c2010939c103952e90410e1508657610901c21050339f0186fa50b00003112576108952e90cd0e150bcfb91030e11 (.d 40 (.d 41 Zm 0x214d4360a8c20f800071102a300850c1142e992ca1a1518014242520a54e2e046151820e0546106285b580d0c11420b38aa141e84903242528441518433e6dc02a05460128e93) (.d 41 Zm 0xfcdf040b2b610b87dc810300e100108000111114d1b5074b2b61080c0c60149cf9b8119e03590a29a36814124022150b49db05096bfd0c8a68db078c0c61088966c50d0a68db0680e100129013)))) (.d 21 0x302a0a8602 (.d 39 (.d 51 0x21350a2576109139c10101c2010939c103952e90410e150841c200a8fb90138f1f4198339f0186fa50b00003112576108952e90cd0e1504930d9000e11 (.d 42 (.d 45 (.d 46 (.d 56 (.d 47 0x384e50a92179608342c586630d8787 0xc1a42e30c9055046838307a85105ac2f702868b) (.d 57 (.d 47 0x184e2150c10901942c30cd85e30d0708 0x1bec7109008ca041f00002911008ca041202328010938ddc05c023281060232800720ec4ff0d9400d6046046501072002ed05e0232810854a6da428ba8dd01686fb1c4220232810ce27b9c40a1780eb0d1113) 0x1bec7109008ca041f00002911008ca041202328010938ddc05c0232810614a6da42850035811bdd35a072800bb41c008ca04217ba6b50745e03ac34ba8dd01686fb1c4220232810cc278af40a0ec4ff0d9113)) (.d 24 (.d 48 0x18e74280000711015184120546010a7ec5400214d1040151802a2f2b01390c1142405461084173e42c484a41810c11422214d10cd27cd434462ab018f10 0x18e74280000711015184120546010ba692400214d1040151802a2f2b01392e7106005461084173e42c430450910c11422214d10cf868983049f34170f10) Zk)) 0x5b050d90c110662078815015180424f39503a64b205a054600a8421d04623ca81396d0ac0616c110a0f6f94204f3950100001c443dbe50b8f0f) 0x31ce85015180664304602054601090c1181c77244100a8c0152f2b0139edf284934cac06081b21600007111edf28447724433546661a5aeb0150e90)) (.d 42 (.d 47 0xc367818a151608342c90bcb0cc787 0x30a211a17a122138605) (.d 51 0x21350a130d815139c10101c2010939c103952e90410e150841c200aa5761090f1f4198339f0186fa50b00003112576108952e90cd0e150bcfb91030e11 (.d 41 Zm 0x747468180001244407e900213243310b84d32a8200fd2002a6c6f602943eea01185346d86ca939cc34a1c1582a324331081b1bd8844269954339133e21403f480129090))))))))))))))))))) (.d 45 (.d 21 Zh (.d 21 Zi (.d 21 0x21350a0606305ae547f01807080423e92d040070842101c21051307e4341656c1283ee440c68e210b00000c443e92d0cc07084129a6b40a8f0f (.d 21 0x30a211a1220a8604 (.d 21 0x21230430b30ce0a8605 (.d 21 (.d 43 0x1656c128606305a5bd881580708042e547f018070842101c21051307e434cbf481183ee440cce07d0a16f624320000311007084129a6b40a8f0f (.d 24 0x639d0a1212905a6b405000151804205cf90b01518421054610500ccb4344304412941e0433507801585e56436000071101518412d4d760c0f0f (.d 46 0x1f20c4289839840b4069780108d616382e01d0d842c034bc08420697810508d057e1a14f15404a3fcd9a8667f9b3415855faf61b00001e4440d829a06006978104918f (.d 49 0x18e742841e4c16815180426e731008173e42c0546108415184146e7310105e564360332c1738689862507810cd41e0056000071110c1104a05461048f10 0x339c90a0606305a01c2010a69ad04801c2108407084140fb91030c6250464c1f90d0595b04a3e92c15b951f86200003110fa4b43301c21048f0f)))) (.d 21 0x298110a224a8305a0901bd02808ca00424e377104008ca04210232810506fb1c04a1780eb0d12722242c00002911138ddc4330232810483951fc366b0b1c0a910f (.d 21 (.d 28 (.d 48 0x12ad44286c6f60306b0b1d0001fa4008486fc541007e90210aa4e730d01fa40828c90cc04a3535da06045ba10b00002488886fc543307e902090462ab0d908f 0x56ba1b0a4d9031f49680007080422cad82501c2108659b107007084143e350231976c180000188884b74280384209318f80a8e8e) (.d 49 0x91d350a029cc10300fd20109b3d710087f51c0e00fd21086a4e721880fd210507f26011831da90d9b3d71010c90cc128000131107f51d0cc0fd21048d8dec0a9010 Zp)) (.d 21 0x12ad44286c6f602d2a4e730d01fa4008486fc541007e9021083f481051921980946a6bb40c08b742160000491110df8a8660fd2041208c5561b6b0b1c0a908f (.d 21 Zn (.d 21 (.d 24 0x639d0a1212905a0332d0d015180426b40500141e002a0546108415184144304412b535d83005cf90b00001c44507810cc1518412179590d8f0f (.d 46 0x1f20c4289839840b41b05340c00d2f00211ac2c705c3fcd9a0540697810840d2f020a14f15404a23415f8680743610b00000f2221fe6cd433034bc08242afd7b0d918f (.d 49 0x12ad50a0c90cc12aa4e721880fd20108af8340a80fd210840fd2105025ce30d86c6f617041e4d030116e90b000013110af8350cc0fd21049f014f00100f 0x339c90a0606305a9a6b412007080423e92c0a8070842101c21050c6250464c1f90d03ee440c1656c1280000c443e92d0cc0708412e547e188f0f))) (.d 21 Zo (.d 21 (.d 46 (.d 47 0xa60442837d8e0251e1ef016872a3f86c08ca0042c412c2064e3771040119408420000a4442f01d61a0232810524e44485938ddc433046502096b0b1c17908f 0x6fb1c04aba8dd016a2273c02a023280109fe6cd05e0232810843951fc3652a6581180000a444553e690a05e03ac3402328104808ca04144e377017110e) (.d 28 (.d 48 0x12ad50a0d8dec1813b5b50000fd20108f7cd90400fd21086a4e720e00fd21050c90cc12849f350d8116e90b000013110f7cd90cc0fd21048066580a900f 0x639d0a10c1104ae45e90001518042214d10401518421e1a260e015184144b9c4180bcac40c05cf90b00001c44214d10cc151841249f34170f0f) (.d 49 0x12ad50a0c90cc129f014f0000fd20108af8340e00fd21086a4e721880fd2105025ce30d841e4d030116e90b000013110af8350cc0fd210486c6f617100f Zp))) (.d 21 0x20ab028602 (.d 39 0x31ce8515d9c400484a60205460109212981c85344100a8c210c30441282a30054bcac04e4b9c61a462ab0182e7c8580001c44429a21985461048e90 (.d 46 (.d 47 0xa6044283c3de02d0ec4ff0d81194008541a7c410046502108232800a8bc0758686fb1c04addff382f4c6b890b00001488941a7c43304650209651ce103108f 0x15c01a428bef2d016a3083c04e02328010808ca04210232800a951a160465069f01705e03ac3400002911208f8d05e0232810486fb1c04a0ec4ff0d910e) (.d 28 (.d 48 0x12ad50a0d8dec182a4e720e00fd20108f7cd90400fd21084066581380fd200a8c90cc12849f350d8116e90b000013110f7cd90cc0fd210494b2d500100f 0x639d0a10c1104ae1a260e01518042214d1040151842149f34170151802a4b9c4180bcac40c05cf90b00001c44214d10cc1518412e9a49000f0f) 0x18e710a094d3c168e1a270d015180108853400e015181084462aa170151800a90c110128bcac1030173e10b000019110853410cc1518104ac4efb00100f))))))))))))))))) 0x31ce8510c1104a93e6a020546010a4f9a81c85344100a8c210cb9c41682a30828bcac40c0d09a00462ab0182e7c8580001c44429a21985461048e90)) (.d 28 0x4cf0d9656d090c0c70101c20108c0c703821350a01c2108631a41201c21050f1f5031b04a0e267a1000da350b00003111656d0881c21048e10 (.d 44 (.d 45 (.d 49 0x84d428303182d0a4d90300e10084fa4b4000384210b18f81200e108292cd8862056ba1b127510b00001888595b4222cada1201c21048e8f (.d 58 (.d 59 0x30d0838a189858707142c3020c33c1d8709 0x2b5d0d8fa1b01680a4d903001c20109033010a089c8e0e001c21084000031108b8af051011cc1191391d076272381d889c8f07889c8f0684b3630201656d0881656d09001c21048e20241d1013) 0x18e74282f2b1030c76a4340546010b32f1c00093440e01518421484a41d015184141a3870210c114241de850b00001c444304508824d143305461048f10)) 0x84d10a2cad88492cd8c040e100214b363038a8190701c204218c5542407081051f720818d82505a9db76001f22f0b00004889656c4222a0661987081048e91) (.d 45 (.d 37 (.d 49 0x84d428303182d099990300e100852cd88622cada1201c21085732c090070841f7d25a01030fd0d81c200b007084187d25a02116710b00001888595b422038421981c21048e93 (.d 51 0x84d428620c0169812842201c20108ea920384bb5508527cd06601c2107e645ec000fb910300e1005801c210612cd8c081a9650b00000c44604a1090f19a4334bb55048f12 (.d 41 0x309214a12b0b2198605 0x5b05090ee490b83b930101c201083b93038ee49081a7a30d1656d08ad96e18944381180003110fb910310a6814a67a1001656d0a01c21050e10))) 0x84d10a1818c05a0708010837ec8380708108518aa8480708107cfb9040c4b3630d0384005807081063b13fc001f22f0b00002444595b0128540cc3307081048f11) 0x2134428b2b62124b36301038400852cd8c0e1bf641c0708108631550901c2041f7dc82063609416870800b01c20418abc76001f22f0b00004889656c4222a0661987081048e93)))) (.d 45 (.d 39 0x6a50a02e7c08d0c11424484a60205460109212981c85344100a8c210a5ce30d02a30828bcac04e8c556035221100000038890c11422429a21985461048e91 (.d 46 (.d 60 0x119408292722204637d8e2121e1ef016872a3f86c08ca0042c412c2064e3771040119408425e03ac348e60f213000029110df63884538ddc433046502096b0b1c1e1090 (.d 61 (.d 62 0x1bec71092ea37405a889cf013808ca00427f9b341e008ca04210e547f0d94a99607a1780eb0d154f9a07c1bec7108808ca04140232810480000a4444e377017110f (.d 63 0x11940828787bc05a1ca8fe1b02328010b104b081938ddc410046502109bec710923983c0f85e03ac349c6ee219c9c888118df6388440000a444046502096b0b1c1f9090 0x23281052ea37405a889cf013808ca00427f9b341f808ca04211bec710914a99607a553e690a05e03ac341bec710883951fc360232810480000a4444e377017110f)) 0x109a21401d0d807a9839840b41b05341380d2f00211fe6cd410034bc084253c5510908d057e1a1fe6cd433034bc082853c55108855faf61b01a5e041200003c8886b0b1c171190)) (.d 28 0x13ed0a0116e8118c90cd091f014f0000fd20108af8350400fd21086a4e720e00fd2105041e4d03025ce30d800013110c90cd088af8350cc0fd210486c6f6171010 0x1a910a0173e011894d3c16aafd7b00015180108bcac1030853400e01518108415181050e1a270d10c111090000191110c111088853410cc15181048462aa171010))) 0x6a50a02e7c08d0c1142493e6a020546010a4f9a81c85344100a8c210cb9c41682a30828bcac40c8c556030684d00000038890c11422429a21985461048e91)) (.d 33 (.d 35 (.d 51 (.d 64 (.d 28 0x21350a0fb91030b2b7010b2b703a52ed0401c210529522201e88a0e1656d090e89f0b00003111656d08a52ed0cc0e1010a9bc7000e0f 0x84d4281f722060b2b7010595b81c94bb038038420a29522200f445810595b4241d13e1600003110b2b684494bb43301c202148451000e8f) (.d 21 Zh (.d 21 Zi (.d 21 0x509282a30110663039c105085c08f01a42c5089c3350bc70d (.d 21 (.d 49 0xd3f0d9e88a188b2b7010b2b703a1df40a81c2105259910015d101197e450a0e115031656d0900003111656d0880e10108e0e 0x81b042870cb02012cfa4045378c1992cfa40e1c1380a94de3421054610514de342f1a3241192d5e8622f2b103259f44240000711259f442202a30108f10) (.d 21 0x20aa2030b0603 (.d 21 0x1c21050fb910333a2c0a9dc2d01252ec199dc2d03bb85909252ed084e09d0237b0411b9deb0180003113b85908b9c390a00e1010a52ed0bce10 (.d 21 (.d 38 0x639d0a3610a848bcac40c967d202291d013259f481d19bd410523a210a91d10bc2a308292d5ec06587a21600007113610a84519bd43305460212a5bc0a8e91 (.d 65 0x61230bd054c108413089842c2c619a19868a Zq)) (.d 21 (.d 44 (.d 49 0x8f8e4282bc0040252ec19a59f480094bb42f4a5da1081c2105000018888741046770b2110fb91031dc2c0540384042770b2124b362188e8f 0x30a1440141e20cd2188a179421282850684232058181c5088a1214321808b020791) 0x3d4ff0a01c2043394a622012cd8c0e8db30199497ec008db310be36cc4210708107c00024443502e118fb9040c070810639c384224b363011428702a038401083840058e70e1090f13) (.d 21 (.d 38 0x21350a26de1090fb9103136f1011087413136f10394a79041087508508750bc1c21050285f01864650b000031126de10894a790cc0e101090f180a8e11 (.d 65 0x84d4280fb910312b5142f9674a0a92b510663b85904184ac0824b36302007084144ad4508466d542c0000311184ac4243b8590cc0384042612b1088f10 Zq)) (.d 21 Zn (.d 21 (.d 44 (.d 66 0x639d0a259f4808c657066967d2073df680a98cae8421518414632ba1790f18213a4d0848bcac40c96af60312d2d0b00003889d2684227bed21982a30108e91 (.d 38 0x21350a24609011087413136f10394a780a908750841c2105108750bd0f1900a6de1090fb91030285f01864650b000031126de10894a790cc0e10108e11 (.d 36 0x30a142f419a84860a94222118884508542470cc70b (.d 49 0x109a851c3900582cada171656d0812cc882d2cd88624ecf20a0fb910312d2c864595b04c336aa16000031112d2c83584ac04801c202125a59078e90 0x40d8119dc2d01252ec199dc2d03bb85909252ed0bc1c21053b859088fb91030e09d020620d0a33a2c200000311252ed0840e1010b9dea188e10)))) (.d 66 0x18e742825670424d0090118cae0cd340240e71610153195d0842a3083ec65742fe9342122f2b10302a30831497ec0625a5a1600007113a4d0844f7da43305460210a8c0160e93 (.d 36 0x30a142f221106660a94222119421509284870cc70b 0x84d10a0f4454213d1141992cd8c0e50a1c12000024443ee410301c2041f44046200f44542f966c50901c204181b9ef0b1497ec029d95d0101c204330384010a59b14220e100160f13))) (.d 21 Zo (.d 21 (.d 42 (.d 47 0xc365866f031a16485e50a8b040787 (.d 49 0xd3f0d9e88a188b2b7010b2b703800031101c2105259910015d101197e450a21df4179656d091656d0880e101093ce00a8e0e 0x4c5e40c70cb02012cfa4045378c1992cfa40e000071114de3421054610514de342f1a3241192d5e8621c13817a59f4424967d10880a8c042206c10a0f10)) (.d 38 0x21350a26de1090fb9103136f1011087413136f10394a79041087508508750bc1c21050285f01864650b000031126de10894a790cc0e101090f18150e11 (.d 65 0x84d4280fb910312b5142f9674a1512b510663b85904184ac0824b36302007084144ad4508466d542c0000311184ac4243b8590cc0384042612b1088f10 Zq))) (.d 21 0x302a0a8602 (.d 66 (.d 42 Zr 0x21350a108750bd36f1010fb9103136f10394a7904108750841c200a9087419a6de1090285f01864650b000031126de10894a790cc0e101092b38150e11) (.d 56 (.d 40 0xa121c33285e4198a10942250e0b070e08242c1109414078c 0x7a2283328ad88801e88a85e4b363010966c6071497ec001e88a8425eb1c0a87dc820624ed2846000048895ea70140af53a0f15ea743257a9c83a966c5088af53a0d259b142401c200849c01b0a0f94) (.d 39 0x84d10a14a784333ee40139087442f4b3630112cd8c0e4b96104108744210708106108740669b7810900002444525fb0003840070191910b01c2041f0285e2100e100429b781088f13 (.d 47 0x5091c3370414124199422a17ac0c90b0884508470b 0x3d4ff0a01c2043350a1c178f4454124b3630112cd8c0e000091101c204183d11508510118803502e11a59b1422966c509038400703d1141981c2041f525fb0000e1004211bdc138f13))))))))))))))))))) (.d 21 Zh (.d 21 Zi (.d 21 (.d 37 (.d 40 (.d 41 Zs 0x84d42801c2107c595b05200003110595b42e0fb91030595b420825280a89664410038410701c2005001c21063a32fc063c3490b0595b422275b10cc03840424d0090d0f12) (.d 41 Zs 0x4b5ff068595b1080595b01485267f050595b10b88a1a20a84b3630d0e912d0a0e0c5c1184b5ff0ca5a4781404b5ff0783ee4103096641058595b108800009110038401092d23d075012)) 0x84d4281656c1282cadc0453e300a82cadc0e259910403ee440c01c2105221a3c0638b090b00000c44259910cc038404229bc70d0f0e) (.d 21 (.d 28 0xd3f0d8b2b7010b2b7038e1150301c21051e88a0e15d1011a1df40a97e450a1656d0900003111656d0880e1010a5991000e0e (.d 44 (.d 49 0x96640381656c1992cfa41a1656d0b92cd88624d0090511dd7046967d01612cfa41e498910a184ac02a25a590c83ee440c0000311003840421656d080f10 (.d 67 0x84d4281656c198969641a00003113a6f64140fb910312d2c05825a5907b0958086fde81020595b42e7ae050b09696432620c0108595b420b2b1e188f10 (.d 59 0x20ec85860e20a8684 0x12d7f90a0b2b6019932123010a68db05000011110966c50d11ce581193212300a9a3681d8a68db0794d1b50740e1002180fcde0e07dc8103096bfd0c8a68db068b2b61080b2b610b9012))) (.d 37 (.d 29 0xd3f0d97e450a0b2b7010b2b7038e115031656d0915d1011a1df40a81c21051e88a0e80003111656d0880e1010a5991000e0e (.d 49 0x498910a0b2b60cc595b4202cada174b36218a6804804070841f4ecf01d4775c1181c200b00708418c25601525a590c87dc88180000c4401c20214d009010e91 (.d 41 Zs 0x17525428430441490c11420000071110c1142e85d69008151841f150b80e95c3e0460a8c016015184182f2b10328c268620fc590c984ac434430450880a8c04285d69010f12))) 0xd973428595b0128b2b64042cad903837ecc333ee410301c2041f2e0fc11838400580708106126ba82a06f320e07a22c34000091100e100428f70f000f10))) (.d 21 0x84d4281656c198ee164101656d08007084141656d0ba59d2c00612b00a92cd8c087ae050b00000c443b8590cc03840420fb91030f0e (.d 21 (.d 37 (.d 47 (.d 40 (.d 41 Zs 0x84d42801c2107c595b0521656d0b8595b420920b90300000c44825281789664410038410701c2005001c21063a32fc063c3490b0595b422275b10cc03840424d0090d0f12) (.d 41 Zs 0x4b5ff068c8fe3030595b0148595b10b8000091104b3630d08a1a2178e0c5c1184b5ff0ca5a478140595b1080e912d0a0966410584b5ff078595b10885267f050038401092d23d075012)) (.d 44 (.d 54 0x1656c424525310a15ea705e2cad903a3dc3c1418c5d0287a22c348868e1b128180462cad90100002444595b108837ec82a03840108f0e (.d 42 (.d 45 (.d 24 0x7a76834ccc942895a882f1110c1b1d8da814595b05a966c418311f0118f4ec0b03d3b41e1e9da1900003110b2b6844595b42401c20214d009000e90 0x60d50a10bc86c418411a0b0c1e61920a868a) 0x506a428303906c3012406811a0585079432615105a60a870d) 0x1656c424525310a15ea705e2cad90381c2006c18c5d0287a22c348f70e15128180462cad90100002444595b108837ec82a03840108f0e)) (.d 66 (.d 45 0x6fb1c4240232810cc08ca041f74d6f41793e1fa4287e493102808ca04180e8cbf0d92baec0844cefd8118119400581780eb0d00000a4441bec7108ac70f405a011940109110 0x236041682a30866151841f8dcc02f4d009038bdd88141518418a4bf60319ce421167c408c2a300588608a124d00901000038890c114226664a1402a30108e91) (.d 68 (.d 39 (.d 45 (.d 24 0x8279028ec6090ccec60907cdc8e8222a4e720c006e290b0ec6090613edf5000c90cd091d8c1016012ad50a000013110c90cd088c90cc16807e901084ad450d9010 Zk) 0x639d0a0e74086673a041f2f440444ad45038125c85873a0418935d60352a4416a1822848e74005895a8a02000071121822844bcac04e05460210684d000e91) (.d 29 0x12df0d81c210cc1c2107d5c850a0b2b7039e88a0e81c21061656d09115801393b501183840160b2b70100003111656d089eb541780e1010a5991000e11 0x20e983e88860c4160685)) (.d 45 (.d 24 (.d 46 0x1656d09148bb4280f6690d807080884b3620c1406e046794f017a218c40a91ba4168595b4223db1c170038404200003110f0d (.d 48 0x30fd0d9069e850f6c740003840444b3620c0f60408cbd1a05e4b5a2051656c180b2b6844595b42401c202100003110e8d 0x846c180a4a6851340240003840444b3620c0940c08c73a005e1a5e2050f4ec170b2b6844595b42401c202100003110e8d)) (.d 29 0x30fd0d9ed8e8012cd883a038404420d3d0a0f60408cbd1a05e4b5a0181656c168b2b6844595b42401c202100003110e8d 0x142861920ea08c85e41820a8687)) 0xb2b621255d7016a92988512cd8c0ea4bf600000091103840110fb9005e940c0230c62e212cad8844697802a07080214b363010e8e))))) (.d 42 (.d 43 0x2428415982a811a40650c885430d0708 (.d 44 (.d 45 (.d 46 (.d 47 0x1c2e242ce0b470da02b305ef0a910cc788 0x12140c36a0b4c179023285c50a91028788) (.d 49 0x12ad50a006e290b03adcd0300fd21050295230d9d697f000c90cc128a95c415800013112a4e7218807e9010864866170a95c50cd00d 0x506943230d1414811a05890a182a5079854818870b)) 0x109a851656c128125c156489c0e7dc88181c21051281a19e489c04ca9b80c940c15800062200a28540708085bee0168d8e) (.d 45 (.d 46 (.d 47 0xa60442891cf12161bec701681194083e6fb1c04a0465020c1780eb0d0000148892baec056d7d8382f0e8cbf0d8232800b004650042c4f3c2064d1e310cd08f 0x1bec7012ac70f405a000029111d35bd05e4f87e90a008ca041f4cefd811808ca04181780eb0d1f924c40a4aebb0170119400580119401083a32fc360232810cd10f) (.d 49 0x12ad50a006e290b03adcd030648661700fd2107c295230d80fd21062a4e72188c90cc128998a4158000131101fa4016007e90109e669f000a95c50cd00f 0x2d7bd010fb91031656c169dc2d0d1494d0a128181181c21050e7400a80003112d7bd0080e1010abd4e189656c128e0d)) 0x332e01084d42804970559227039f72206070841fb2b6095abbd01038420c654dc063bf60ac00031137dc02d0e100580708084940d0ccd90))) 0x1c210517250150b2b7010e7400a8b2b7038fb91031281811abd4f019494d0a00003111656c1280e1010929770d0e0d)) (.d 21 (.d 37 (.d 41 Zs 0xc0420a49020a171420181c80a88256406284430d078b) 0x21350a1656c1295a7d010fb910315a7d0390a05040a4750d01c21053485f018ebf10b000031110a050cc0e101094f8c0a8e0e) (.d 21 (.d 24 (.d 48 (.d 39 (.d 52 0x708414339c90a03ee404ead3e0180efbf41096e741a0c6250461656d0900000c441656d088efbf43300e1010b870fc064b3e90d0f0e 0x18e742843045090d1f64342f2b01383eb1830069150410c1106805461052b4f840018a250b00001c44430450881a4543302a30108f0e) (.d 52 0x708414339c90a3870fc061656d08ab4f80603befd0425b9d0684b3e90d0c6250461656d0900000c443befd0cc03840420fb91030f0e (.d 53 (.d 58 0x912c94281bec710882244f04e1780eb0d20f90306a4aebb10400000a44402328105086cc50461bec710919fde70744aebb10cc046500420e1c3f0d910e 0x12ad50a0c90cd088c90cd090347d90d99ebf10107caed0400fd2105024861032a4e720c049e6d0b000013110c90cc1d07caed0cc07e901099ebf100900f) 0x426a141656d089df7e808266640c5e8d03401c21050187e86c63bf06a210c2160000311259b1060595b42401c20213befd008e8e))) (.d 39 (.d 44 0x7a76834efbf400966c4180fb90139a3ec0c04443414623e0231e9d81607a7683d2b5102a6664a140f4ed0c80001888595b4222cada1200e10108e90 (.d 68 (.d 45 0x8279028ec6090ccc90cc16aa4e720c012ad50a13edf50504ad450d8ec60907cc90cd091d8c10160c90cd08806e290b0000131121b6dc220ec60906007e90109010 0x30fd0d9df7e8012cd88302cada1118efc168b2b68487b0204641a7a1401c210517a340540000c44133302700e10108e8d) (.d 46 0x5165c0405bcd029141b030129770d8b2b6424738710a1bd8204603840222a57102a00005110b2b642252b0c170070804214597038f0e 0xf4ec17268048012cd88301f72027252ec180a4a68504a0604603840441ce800a80001888595b4222cada1200e10108e8d))) (.d 47 0x21830320aa178604 0x30fd0d8b2b60540000c4441a7a141656d090b2b68447b0204631df82f3befd00259b106007084141eac82700e10108e8d))) (.d 28 (.d 48 (.d 52 0x708414339c90a3870fc06ad3e0180efbf41096e741a12cfa434318941180000c441656d090595b4223befd0cc03840420fb91030f0e (.d 53 (.d 58 0x8ca0414244b250a02244f03083e40c1a92baec41067f79c1d05e03ac3421b3141186fb1c4240000291106fb1c4224aebb10cc046500420e1c3f0d910e 0x12ad50a0347d90d98eed101024861032a4e720e00fd2107c0fd210606cdcd0401fa41058c90cd090c90cc1d049e6d0b000013110c90cd0887caed0cc07e901098eed1009011) 0x426a1418efc1aa59b1070efbf404061fa1b01c210517a340d0266640c210c21600003110b2b6844595b42401c20213befd008e8e)) (.d 47 0x21830320aa178604 0x30fd0d80001888595b02a038420a1656d088f60408c834f428966c41c3befd000b2b68483d5903031df82f00e10108e8d)) (.d 44 (.d 45 (.d 49 (.d 54 0x18e710a09d18c0e2473c5050e1a270d01707f0d88e9c50300dc500a90c111090000191110c1110889d18d0cc0a8c010a322441b0fe4c016900e (.d 47 0x53022144d1e300e07465f86c0000a44437d8e2121780eb0d0119400d9239e242cd7d8382f1bec7108a68f1886604650042c4f3c2061bec7016908e 0xccc94284b362188efbf0384d009050ec6d030311f011a59f40584b3e90792cfa41a4ad441783d3b43200003110595b4221656d09003840421656c168f10)) (.d 67 0x84d4281656c1980000c4425a59068595b42ee9bd90503ee440c4b4b0160969641efde8102096964327ae050b0595b420c25602198830042b2b1e188f10 (.d 59 0x30d08386161c1c302142cc1d8c33a188709 0x4b5ff050b2b603312cd8c342cad885c96bfd0a00e10043239cb046489110b14d1b41d896bfe0f29a36c1d25aff8643ee41030b2b6210283c041625aff83400009110f91))) 0x21868595b019a72db42d12cc840e47dbe8505267f050966420221dab0464b5fe0b04b5ff07896bfe1928c2682a2cad88404b5ff06800012221656c42e01c200843ee41030f92) (.d 49 (.d 45 (.d 69 (.d 47 0x14c088500000a44495d7601c02328107cdf6380b45e03ac3437d8e21204650016011940831239e242cd7d8382f1bec7108a68f18866046500421d197e1b6279e1031090 0x6fb1c4247e49300c1d35bd05e02328107ec70f405a4f87e90a133bf604604650016008ca04180000291105e03ac344aebb02286fb1c4220232810cc046500420e8cbf0d9110) (.d 48 0x12ad50a0082780c2a4e72188dc8e80e00fd2107cc90cc1813edf5000c90cd0901fa401600fd210604ad450d806e290b000013110c90cd088ec6090cc07e90109010 0x18e7428e7019003868986217a200e0151841f2f2b10314a91060430450902a30058054610612b5108a024b90b00001c444304508873a043302a30108f10)) 0x38420a20d3d0a259b10c463bf05a77dfa0209999030f60408cbd1a02a061fa1b00003110b2b6844595b42401c20213befd008e8e) (.d 37 (.d 41 Zm (.d 29 0x20ea188602 0xfc580e90c11052054610510c1142e612b10d17525428a309a1895c3e0460fc590c80001c442f2b10310c114204304508a024240002a30108f0f)) 0x31ce851eaacc04430460717a200e02a3083f26ba8625e562065929100854600b015184188608825024b90b0000388873a04330546021295230d0e90))))) (.d 21 (.d 37 (.d 47 (.d 40 (.d 41 Zs 0xefda0801c2107cb2b60a40000c442cada17021350a0b2b6840786902a070820e070801400e10831c18bc066f79a062803c178b2b6844250343301c20212ee650d0e92) (.d 41 Zs 0x4b5ff068595b1080595b01485267f050595b10b8c8fe30304b3630d08a1a2178e0c5c1184b5ff0ca5a4781404b5ff078e912d0a096641058595b108800009110038401092d23d075012)) 0x1c2020a222bf4280dfb20cc318b902837eca174b32002a25863868af53817896bfe0706fd942025aff8087815c1192d7fa12000044444b5fe84407080108f90) 0xc73a14430441290c11808bcac40c43046071ce810414a918681518414935d603024b90b0000388873a0433054602153e300a8e8e) (.d 21 Zn (.d 21 (.d 44 (.d 37 (.d 39 (.d 54 0x18e742843046022f2b01390c1181c73a002ab25220a53e301b21822848a548c34935d603024b90b000038890c1142239d021982a30108e8f (.d 66 (.d 42 0x6150c0430388849018705 0x18e742843046022f2b01390c1181c73a002ab25202a295230d21822848151806c935d603024b90b000038890c1142239d021982a30108e8f) (.d 45 (.d 47 0x53022146bec1c1787465f86d3478c02a000052221780eb0d0df63884808ca006c91cf12161bec70168df6388453478c433023280216279e013908e (.d 24 0x7a76835340240095a882f4b3620c19992850ec6d40a623e0231110c1b07a7683c3d3b4322cad82d1656d088b2b6848038404200006221e9d8160e90 Zk)) 0x30a18662211432612884641b141ea16941a7081c2e816070d))) (.d 65 (.d 55 (.d 54 0x84d4284ad450492b5106e3b8580aa60dac144b3630203ee440c000031112b5142119b550b184ac082612b1088ee1643300e1010a59d286c612b1090f10 (.d 42 (.d 45 (.d 49 0x109a8512b5141203840363b8580aa56a20dd2cd88621f722064d00900256a284266d542cc25602d612b1089dc2c86603840420000622612b1090e90 (.d 67 0x84d10a0b2b603325aff058cc3d90d83ee410308b84a010000244422e128094613421896bfe0f12cd8c3425aff864bea890b096bfe0d1656c4205346d084595b10b8f91 (.d 59 0x84d4284ef7a0b04de190d07d258153b13f86207dc88181656d09277bd03b277bd41c347108581656c1682cada110fa4b43300e1010c00003110f8f 0x12d7f90a0b2b60198000111114d1b50740fcde0a8a68da1b11ce58119d89fd0029a3681d8a68db078b2b610b87dc8103096bfd0c8b2b61080a68db0680e100218966c50d1011))) 0xc286199854816106c3011432303984a211941e901a85a5069c2070b8710) 0x84d4284ad45048070806c3b8580a92b5106e4b3630203ee440c9836a1512b5142119b550b184ac082612b1088ee1643300e101080000c44612b1090f10)) (.d 45 (.d 66 0x3e4188502a54bb0d8f196e81501a5e041433fbce10853c5510908d057e1a00b79842c91da440b453c551088f196ea1980d2f004200003c88819b3b413918e (.d 54 0x18e710a2a54ba1b073a000aaba63b050bcac10310c11109049aea210092e10b078b3c1690c11108873a010cc0a8c010800019110e1a270d100e (.d 47 0xa6044288c5c890316c51a02a0e8cbf0d85e03ac341bec7109008ca006c64d3f90b037d8e0841bec710896c51a43301194010a573b105e00002911110e 0x23edf428595b01ba5aff058966410012cd8c345267f0521dab046000091112d7fc1ea309a1792d7fc324b5ff069656c42e595b10800e100426425a138f10))) (.d 29 0x11f906acf3d06eb3cf50b8b3b0436011f90c8199641470cb0128e691046023f0160047e41e3fde10a1c32c05ae1a260eacf3d420000071100a8c0422aad0138f11 0x14d33f0a3d3f461bbd3f470b89674b0d9303710c808ca10536442a12942d3a119780eb0236442a169303700ebd3f470800000b11004650108de4c413900f))) 0x140b41190c11066223a90210c1142e4982d039260b4040546105069144281f6590319a8cc0607e2d0d90c11420930582080a8c04200007110f0f)) (.d 54 0x4ab510a192199011a2a6d03192199039ee3d40ab9a8ed05049aeb0d912cdb0d32433012b5b46c1b01b8a10b000049111ee3d50cc1fa4010900e (.d 45 (.d 46 (.d 47 0x298110a0df6380b53478c02a1d197e1b1bec70128119400d85e03ac3491cf12166bec1c178000148893478c433023280216279e103108d 0x6fb1c04ab628d01680000a4447b6e741794fb3a4285154d811808ca006c1780eb0d13478c05c84e0b1028046500420e8cbf0d910c) (.d 49 0x12ad50a03adcd03064866170a95c40a8295230d80fd201b2a4e7218806e290b000013110c90cc128a95c50cc07e90109e669f00100d 0xc73a14756530114a9186873a002a430460753e310082a30828bcac40c049721600007112182209473a0433054602149aea188e8e)) 0x27da004ad4501179588192b5140e39d00150546105295220b50c1104a0c73a1449aeb018125c8580001c4439d021982a30108e8e))) (.d 45 (.d 46 (.d 47 0x14c088506fb1c05a95d7601502328107cbc0758686fb1c42408ca002c0232810635f60e0bd239e242c000052221bec7108a68f1886604650042c4f3c2060e8cbf0d9090 0x6fb1c424b1c3d0169d35bd05e7e493102808ca041f4f87e90a133bf604604650016008ca04184aebb01705e03ac340000291106fb1c4220232810cc046500420e8cbf0d9110) (.d 24 (.d 39 (.d 48 (.d 52 0x9672942887d88c1806fb1c4244aebb00a808ca041f1780eb0d08c12504604650016008ca041809723d029afb070681bec710893478c4330119401080000a4440e8cbf0d9110 0x12ad50a1ae911010c90cc1a06cdcc0aaa4e720c00fd2107c347d90d8248601381fa401600fd21060c90cd09049e6d0b000013110c90cd0887caed0cc07e90109ae911009011) 0x18e74282f2b01392b5105c17a200a8151841f52a441810c114240a8c01601518418e1a260c0092e42c000071110c114221ce810cc0a8c042e7019000f10) (.d 69 (.d 47 Zt 0x6fb1c424b1c3d01680000a44474d6f417808ca041f4f87e90a133bf604604650016008ca04187e49301385e03ac344aebb02286fb1c4220232810cc046500420e8cbf0d9110) (.d 48 0x12ad50a0c90cc182a4e720c0dc8e80a80fd2107d3edf5010c90cd0901fa401600fd210600827813806e290b000013110c90cd088ec6090cc07e901084ad450d93edf5009011 0x18e74282f2b10312b5108a17a200a8151841f52a441810c114240a8c01601518418e1a260c0092e42c000071110c114221ce810cc0a8c042e7019000f10))) (.d 49 (.d 69 (.d 47 Zt 0x6fb1c424b1c3d01680000a44474d6f417808ca041f4f87e90a133bf604604650016008ca04187e49300c05e03ac344aebb02286fb1c4220232810cc046500420e8cbf0d9110) (.d 48 0x12ad50a0c90cc182a4e72188dc8e80a80fd2107d3edf5010c90cd0901fa401600fd21060082780c006e290b000013110c90cd088ec6090cc07e901084ad450d93edf5009011 0x18e74282f2b10312b5108a17a200a8151841f52a441810c114240a8c01601518418e1a26188092e42c000071110c114221ce810cc0a8c042e7019000f10)) (.d 37 (.d 41 Zs (.d 29 0x20ea188602 0x3f1603a5d4950a10c11052000071110c11420612b10d0bcac40c054610515c3e0460fc590c90c1142e4304508a024240402a3010a8c2686280909008f10)) 0x18e7428430441692b5143417a200a8151841f2f2b10310c1104a0a8c016015184189c2d5010092e42c0000711073a043302a3010926ba8629c2d5008f10)))) (.d 37 (.d 42 (.d 68 (.d 36 0x30a0c046120c0e2220c1f211905830624066150c33416870d 0x84d10a259b1808fb9040c966c6073d11416acad884837ecc1f935d42406f32220dfb20b037ecc18373de1600009112cad884437ecc330708021525fb000e91) (.d 39 0x40d8118e740199dc2d010e7410b9dc2d038e741080c47c150620d0a0fb9013abd4f0187e2d09000031107e2d0881c202200e1010b3a2c168e10 (.d 70 0x30a18663011c2e3039c20615184a2119432901908ca16870d (.d 36 0xe142c339090a150c23288c186c4138788 0x21344281bf6619bee4103259b181c0002444966c60249aea121e88a0b437ec88cb2b62121b9ef0b292fd801656c4220e1004403840108e8f)))) (.d 65 (.d 39 0x639d0a10c11808bcac04e430460717a200a82a3083ea548c348608a120a8c01602a3083126bac06049721600007112182284473a0433054602159290150e91 (.d 55 0x84d4284ad450492cd8c08612b0208e70e02a4ad45084070841f4ad441b83ee440c038401600708418612b109066d542c0000311184ac4223b8590cc03840429836a150f12 0x13b0b0a1b91d0dd2cd8c086e4761020cce168738786c070841f4199c25119d61181c200b007084181a5182700003111b91d85c070843301c202150024150e91)) 0x502d0464304419906674041a1f9031066740e4304508049a24080546107e0cce0820a85d0d82a3005805461060dcb4c061a4510a00001c44054610cc0a8c042430450b8f12)) 0x34268012b514045e562064ad45038bd1005418e74280a8c20fd2a4416a18220942a300580a8c20c49aeb018125c8580001c4439d021982a30108e90))) (.d 21 Zo (.d 21 (.d 66 (.d 42 Zr (.d 37 (.d 40 (.d 41 Zs (.d 45 0x77ed04021350a0254e1480003110254f0b8254f081ae470d01c2107d401f090384107070801401c2106205b7018fb91031401e169656d088940d0cc0e1010b21c2150e13 0x3e2c9031f545414800021111f54550b9f545508047fd30d0e4db70381c20107c8fd9412a6a9f011838401070708001401c2010628bd310a2599001685eb1d0d9f54550881c2010cc0e100108e4db7011014)) (.d 41 Zs 0xc49f040966c50d0b2b6014800011110b2b610ba8c268140b2b61081c18b811896bfd0c87dc8103146135074a309b068a309b078b2b61088b119b05007080109207e2151d22590a1012)) 0xc73a14430441290c11808bcac40c43046071ce810414a918681518414935d603024b90b0000388873a0433054602153e30150e8e)) (.d 47 0x84d4281656d0902cad884e1c3f0191c6cc104b3e90d00708414c8227031eed342c00003112e1a585e471b30cc03840421656d088f0e (.d 28 0xd3f0d8b2b703a1df41781c210517e450a15d1011a5991001656d089e88a0e1656d090b2b701000031100e101093ce00a8e0e (.d 44 (.d 49 0x498910a0b2b60cd2cd8862c25602f276790512d2c83c96964328eeb8234b4b0160b2b685c96644042cada10000031112cc880403840424b4b20d517200a8e91 (.d 67 0x84d4281656c19b0958086e9bd9050969641efde810203ee440c4b4b01600000c441656d0b8595b42025a590cacac7862620c0109eb8142c25a59068f10 (.d 59 0x41d90bc85860e20a8685 0x132123000b2b601994d1b5074b2b610b92d7f90a0a68db0780e1002191ce58118a68db0529a3681d8a68db068966c50d00fcde0e0b2b6108096bfd0c8000111107dc81031011))) (.d 37 (.d 29 0xd3f0d97e450a0b2b703a1df4179656d0901c210515d1011a5991001656d089e88a0e8b2b701000031100e101093ce00a8e0e (.d 41 0x309219a14a12b0b0605 0x3a44b428595b01480002444a309a1781c2041f0e100161656c42ee0c5c11ba32fc0407081061656c4225267e0e9656c4204b5ff0cba32fc02038401092cd8c346425a0a8f12)) 0xd973428595b0128b2b640e49aea1781c2041f0e100160b83f0468f70f0001c2041806f320e0b2b64040000911037ecc33038401087a22c340acaa0a8f10))))) (.d 21 0x302a0a8602 (.d 45 (.d 46 (.d 56 (.d 47 0x84d428abe65030595b05a3db1d040070802a1656d09270b505e4d0090d1a38842c00003110595b4223db1d0cc0384042e8cbf018f0e 0xc1a82d617986482a82341c183c85ca14702868b) (.d 57 (.d 42 (.d 47 0x3c0c50a8b04242f342c586630d8787 0x1bec710905e03ac34b1c3d0169e4efd05e02328107c08ca04184f87e90a133bf60460465010720ab8c40a08ca001c92baec05c0000291106fb1c4220232810cc046500420e8cbf0d9111) 0x639d0a1396143443044168151841f05461060bcac40c430450902a3041c1b261040546007298a94150254e42c000071110c11422206c10cc0a8c04257beb018f11) 0x9723d02ad8a3405a1bec710914fb3a4285154d811bdb73a0727b6e741c13478c05c7b6e750745e03ac340000291106fb1c4220232800a8046500420e8cbf0d910f)) (.d 24 (.d 48 (.d 39 (.d 52 0xd57a4280fb9013aca100603db1d040070802a00003110cd2d0461656d09270b50681656d088f6c743300e101093402434e8cbf018f0e 0x18e74282f2b013aca10400069150403eb1830054600a8d1f6434430450910c1106818a250b00001c44430450881a4543302a30108f0e) (.d 52 0x967294281bec7108a1f6230600000291113478c4100232800a85e03ac342304941186fb1c4246bec1c1a025c8f04e4d1e310cc046500420e8cbf0d910e (.d 53 (.d 58 0x967294281bec7108a1f62306a4d1e3104008ca002a1780eb0d08c1250460000291106fb1c4246bec1c1d025c8f04e4d1e310cc046500420e8cbf0d910e 0x12ad50a0c90cd08aa4e720c07caed040c90cc1d00fd200a8347d90d824861031ae91101049e6d0b000013110c90cd0907caed0cc07e90109ae91100900f) 0x21350a0b2b6844f6c7400966c41801c200a84ccc8180c3f4365e8d034108610b0000188863bf06a2cada1200e10108e8d))) (.d 37 (.d 56 (.d 55 0x109a8512b51412c25602d4ad441b9dc2c8212b5142103840154b3620c07dc881984ac424336aa16000031130958844ee1643301c20214d009000e90 0x30a186e7081432217102a612884681c141ea18141a70b870d) (.d 55 0x426a144b3620c256a282584ac05a95a883701c2107e56a2842070841873872080fb910301c200e184ac424336aa16000031130958844ee1643301c20214d009000e92 (.d 39 0x10360461ce80370e7410800001888770b05c1f7202701c200a873a085d2cd8830674583007e2d0903f16844188342801c20214d009000e8f (.d 47 0xc1042e617b819060a1630cc687 0xf0f21b1656c1b8b2b68412cd88302cada171c5c10a0d24608c9d6c404397b02701c200a8eb3c0bc0000c4401c2021275b1008e8e)))) 0x639d0a0bcac40c4ad4417073a0410054600a94a910604304412b8689830024b90b00001c441ce810cc0a8c042e7019000f0d)) (.d 28 (.d 48 (.d 52 0x9672942887d88c1813478c4100232800a85e03ac3423049411825c8f0301bec71091afb070681bec710893478c4330119401080000a4440e8cbf0d910e (.d 53 (.d 58 0x9672942887d88c1a93478c4100232800a85e03ac342304941183a32fc3609723c0c06fb1c4246bec1c1d06fb1c4224d1e310cc0465004200002911110e 0x12ad50a1ae9110007caed042a4e720e00fd200a8347d90d824861030c90cd09049e6d0b000013110c90cd0887caed0cc07e90108c90cc1d100e) 0x426a143db1d01259b1070070802a1333206030fd0d8c77e0d4421842c00006221656d088b2b684803840425e8d0343db1d008e8e)) (.d 47 0x1060e0630410b942cc2f30cc687 0x20d3d0a0b2b60b4bd1a05e03840151ec081192d680612cd8838061fa1b00003110b2b6844595b42401c20213db1d000e8d)) (.d 49 (.d 47 0xa6044280df6381716c51a0380232800a85e03ac341bec710900000a44464d3f90b2573b105e1bec710896c51a43301194010a3172240c0e8cbf0d910e 0x20d3d0a0b2b60b4bd1a05e03840154b362188f60408c96b4030061fa1b00003110b2b6844595b42401c20213db1d000e8d) (.d 37 (.d 40 (.d 41 Zs 0x8c3d090d930148d9310b8fb9103000031101c2107e59910001c21060461f010efd81183841071a41f0d0d931080461f0387080141656d0881c210cc0e1010af58e189110d0a0e14) 0x498910a0595b06625a590c92cd8c080af000e184ac41d325780a91dd70460000311309580503095907a60dac000fb91030595b42e1656d080038404230959068f11) 0xc73a14430441294a9186873a00380a8c0157aab3012c9488048608c0e049721600007110e7408660a8c042935d4312f2b1030e8e))))) (.d 66 (.d 42 Zr (.d 37 (.d 39 0x18e742843046022f2b01390c1181c73a04100a8c015295230d2182284926bac06049721600007112182284473a0433054602159290150e8f (.d 56 (.d 41 Zs 0x7b37b41a6bec1c1480000a4446bec1d0b87b37b43221006c0a93ffeb04a8ef0b0118f66f60701ecded0783a32fc361780eb0d13ffeb05a6bec1d081afb074229188c10a00465004209723c139112) (.d 57 (.d 41 Zs 0x3e2c9031f54541485eb1d0d9f54550b81c20107ce4db70381c2010608fd9412a6a9f01183840107047fd30d28bd310a1f54550800002111259900168708001c9f54550881c2010cc0e100108e4db7011014) 0x69f86c877d41d1656e071656d090f4458105744046000062221df41c22f1d0a85f91428877d0390e115030b2b6844038404203840150b2b7010e90))) 0xc73a144ad4501179588192b5140e39d0208054600aa95220b50c1104a935d603024b90b0000388873a043305460210684c150e8e)) (.d 37 (.d 70 0xc2861988466128884a169c2050c908c70b870a 0x639c42870d138090c111091c344e0752a4405a24d75108151800a8e740219800064447b8f780073a00230125c2164304442205460084bcac1030f8f) 0xc288118ad700664d009010bcac40c4d00903849894280c47c210151802a9ae84168ad70420525fb0185ea104a000071100a8c0422b5c10b8f0f)))))))))))))))))) (.d 45 (.d 39 (.d 37 (.d 46 (.d 72 0x465020a464488118df6388486fb1c05abeccc0274aebb10433fbce1205e03ac348758f213000029110df6388452baec433023280210e1c3f0d908e (.d 61 (.d 62 0x1bec71092c70f405a023281051e32dd090815cb10292baec05c1780eb0d13e4b607a0000291106fb1c4220119401083870fc36522ae81f110d (.d 73 0x1c24a1698925041c21217207c8119c1250cc70a 0x38339029aaa2d0b8b6ef50d00fd2105062da50d836d5f01800013111aaa2c248e196012a44a3d0a1aaa2d08231f681e9aaa2d08870cb017007e9010900f)) (.d 62 0xfb907c2f2b01390c1105a4ad450d10c114241ce810425b9d400000071101518414024b81e90c114221ce810cc0a8c04249aeb018f0e (.d 74 0x465020a5f6660138df6380b46fb1c42495d762081780eb0d33fbce1290eb1e07c8c89103d1bec7108a575d886604650042000052220e1c3f0d908e (.d 75 0x1bec71092c70f405a00002911008ca041478cb7425148aba4284f92d82592baec05c1780eb0d06fb1c422815cb1028046500420e1c3f0d910d 0xbcad0a056b810ccb8697010b869703806e2825856b810407bf670d0000131100fd210508d810138c90cd088c90cd09007e9010a2c97f01853e3017100f))))) (.d 24 (.d 48 0xfb9428024b8118bcac04e430441810c114241ce8104126bac064ad450d01518414000071110c114221ce810cc0a8c04296e75000f0e 0xfb9428024b81190c114242f2b01392b5105c1ce810414a91060e1a260c01518414000071110c114221ce810cc0a8c042e1bb9000f0e) Zk)) 0x7dca14024b8119795809c8608c0443046071ce810421822094151841452a461a49aeb01a9f188000001c4439d021982a30108e8e) (.d 46 (.d 60 0x465020a464488118df6388486fb1c05a95d76208000029110bc0758699fde70788758f2131bec7108a575d886604650042beccc2060e1c3f0d908e (.d 61 (.d 62 0x1bec71092c70f405a78cb741e05e03ac340232810512baec05c815cb01393e4b607a522ae81f06fb1c4220119401080000a4440e1c3f0d910d (.d 63 0x37d8e2121bec7016a575d88670eb1e07cbeccc2060232810533fbce0fc5e03ac3495d76208464488118df63884404650042000052220e1c3f0d908e 0x1bec71092c70f405a78cb741f93e4b607a522ae90a008ca04144aebb01720572c04e1780eb0d06fb1c4220119401080000a4440e1c3f0d910d)) (.d 37 (.d 77 0x709087aa16989a5041c21704885c3099c2250cc70b (.d 43 (.d 42 (.d 75 (.d 62 0x41f0d0b8c268c1284258d080815890c861729018b0d0a15080c (.d 76 0x465020a0e1c3f0da575d88679fde7098beccc2061bec710921d63c0f86fb1c05a8c89103d000029110df6388440465004295d762081780eb0d108e 0x285184e42e30c90ad05a84b6260688)) (.d 78 0x465020a46448825870e1f86d2baec43337d8e02d5f6661030df6388499fde709c2f01d61a43ac79098000148886fb1c422023280214aebb104108e (.d 79 (.d 62 0x20f984e82d42790b88566196270688 (.d 80 0x70914336281c21a16885c21f08967089410704870b 0xd0a1413a50bb215050ca5080c278b0d8415921724282412880c)) (.d 62 0xacf301f2e12ec4249510fd0cc3a02041491da45038f08d140c35b46c170193e809e09455f0d000042444b84bb10888b25fc3607404010a5443f41091da4501110f (.d 81 0x1e062c33613cc1f142a0c3658212288788 (.d 82 0x285105a42b429186584ec512170688 0x274e88502a54bb0da4769102d14f15442223415f86802de60290a78aa2121e32dd433034bc08280000791103367682700d2f00423c65ba82067f79c17118e)))))) 0xfb94281ce8104073a043396e741510c1105a054610510c1142400007110092e07a4304508926bac0602a301092b514342f2b1030f0e) 0x274e8850069781050a78aa21200b79807a91da440b419b3b41380000f2221e32dd05633fbce0b853c551088f196ea1980d2f004223415f8682a54bb0d918e)) (.d 62 0x2b3cc07c064fa01e83a02041422c97f0da5443f4103c23450324769140435b46c172e12ec04a09455f0d25443f4330740401080004244491da4503910e (.d 76 0x23281052322440f40000a44495d762081bec7016b3fbce1306fb1c04a1c387e1b43ac781f2575d8866046500422f01d61a5f666103108d (.d 75 0x8ca04140e1c3f0d85e03ac3478cb74262c70f405a4aebb01713e4b6096815cb013948aba428000029110046500421bec7012910c 0x4e9d10a054a9761b11a0afc343c65ba82123b488168cfef382e14f15404a0cd9da09c0000791100d2f020a1e32dd43301a5e008402de6025918d)))))) (.d 28 (.d 48 (.d 83 (.d 60 0x465020a464488118df6388486fb1c06095d7620867f79c1e070e1f86d0eb1e426000052221bec7108a575d8866046500422f01d61a5f666103108e (.d 61 (.d 62 0x1bec71092c70f4060815cb0139e32dd0784aebb02983870fc360232810513e4b607a0000291106fb1c4220119401085e03ac34522ae81f110d (.d 63 0x37d8e2121bec70180bc0758692baec410cfef383f0e1c3f0d811940829191220468758f03e1bec7108a575d886604650042beccc20600002911108e 0x1bec71092c70f4060815cb0139e32dd07e4aebb02983870fc360232810505e03ac344f92d81e86fb1c42201194010948aba42800002911110d)) (.d 62 0x274e80f853c55109247691030066ced04e23415f86878cb7504005bcc03d01a5e041400003c88853c551088f196ea1980d2f004233fbce14c2a54bb0d918e (.d 76 0x465020a1bec71090df6380c00000a44495d762084644881e870e1f86d0eb1e07ccfef384c1bec7108a575d8866046500422f01d61a5f666103108e (.d 75 0x1bec710900000a444b1c3d01820572c04e0e1c3f0d9e32dd0984f92d825808ca04144aebb02986fb1c4220119401085e03ac34522ae90a110d 0x274e885053c55109247691030066ced04e016f3012c78cb750408d057e1a01a5e041400003c88853c551088f196ea1980d2f004233fbce14c2a54bb0d918e))))) (.d 53 0xbcad0a006e281184ad450d8c90cc1a8dc8e9042a4e720e00fd2107cc90cd0901fa410580fd210611f3b500000013110c90cd088ec6090cc07e9010808278139010 0xfb9428024b8118bcac40c054610614a9106ae1a260e0151841f4ad442982a30416430450905e88410000071110c114221ce810cc0a8c042dc759000f10)) (.d 69 (.d 84 0x43045090254e0464e58417386898381b26104054600a82f2b10302a3041ce701900015184180546107c0c674264304508881b043302a3010966b106000007110f11 (.d 61 (.d 62 0xb95a4364a7fe20e984ea81e81fa721143d6e942400002e224a7fe02a009ab082866ef907c0a08c2060f5ba50899da9b070026ac0424a7fe20b17456c16908f (.d 63 0x8ca041458e1e90cc6fb1c4241780eb0d188c3e04691da441f97e63a07c0000291116387a4101bec7108837d8e05c0119401083870fc3689490903110e 0x1656d0913ace07a4b3620e0efbf08a0f0c90d80000c4401c21051dccc07e1656d08a164c04e00e10109431b4288e364168f0d)) (.d 62 0xfb907c1ce810cd0c1142452a44180092e07ae1bb900386898380000711073a041043045088151841402a301092b5105c2f2b1030f0e (.d 85 0x4304509081b043359ac4180bcac40c095381eb8689838054610639c06400151802a82a3041c4e584170151841f1b2610410c114220319c1f00a8c04200007110f11 0x426a1401c2107cb2b68483ee440c90ada010940d0ce42b6808092e0aa311f02e0125d0740e108312cd883800006221656d088d6420c003840420953a0b077ed040e92)))) 0xfb9428024b81190c11424e1a260e12b5108a1ce810414a91060054610500001c444304508873a043302a3010b86ee4002f2b1030f0e)) (.d 44 (.d 49 (.d 62 0xbcac1f006e281183adcd03064866170a95c40e00fd21051d697f000295230daa4e72188c90cd09000013110c90cd088a95c50cc07e9010900e (.d 54 0xfb910a0092e011878b3c16849aea17073a000e0e1a270d2ba63b050bcac10310c111090000191110c11108873a010cc0a8c010aa54ba1b100e (.d 69 (.d 63 0x6fb1c42464d3f811837d8e05c0232801b16c51a0380000291103a32fc361780eb0d188efa07c95cec41f86fb1c4225b14690cc046500428c5c8903110e (.d 61 0x595b1090e1c3f0ca38d901680000911215dad0a2da07a138e8cbf0504b3630d1c387c160e1c3f07a0d8dc1e8efbf0228595b108b18eba1f803840108e1c3f069010 0xbcad0a006e281e83adcd03064866170a95c40e1d697f0000fd21050295230daa4e72188c90cd09000013110c90cd088a95c50cc07e9010900e)) 0xbcad0a006e281183adcd03064866228a95c40e1d697f0000fd21050295230daa4e72188c90cd09000013110c90cd088a95c50cc07e9010900e))) (.d 62 0xfb907c04970232f2b10314a9186873a00388608a12054610510c1181d4f8c4000000e2243045088e7408660a8c042430460249aea188e8f (.d 86 (.d 87 (.d 61 0x30a0c346168c0820e087a62b8c33a188709 0xbcad0a07bf670d08d8110300001311056b800e00fd2105053e302b0b8697038c90cd09006e281e8c90cd08856b810cc07e90108b86970122c97e18900f) 0x595b424302b411897134320000311095e74342786d0503ee440c4b898160971341e2e1801f0efbf0ac1656d08a38d90ae00e10108971341a4ab0e188f10) 0x3ee50a0092e0462f2b103086088ac1ce800e0f167c0805461050a548c34f4c341610c11424000071110c114221ce810cc0a8c042f4c35058f0f))) (.d 49 (.d 62 0xbcac1f006e281183adcd03064866170998a40e00fd2107c295230d81fa401600fd21062a4e72188c90cd09000013110c90cd088a95c50cc07e90109e669f001010 (.d 69 (.d 63 0xdf638849239e204637d8e02d4aebb00e01194083e5e03ac3408ca002c02328106000014889193de07cd7d8383f1bec7108a68f1886604650042c4f3c2060e8cbf0d9090 (.d 68 0x43c640ce1a26188c512088000071100dc507e368a907e9033c006d150160da2a4180639d0a03590c36430450910c11422368a90cc0a8c04221822170f10 (.d 61 0x1656d0912cd886291ba4169e53c07e0000311148bb428501b81ea218c04e0f6690d8595b4223db1c228038404201c20220f0d 0xbcad0a0295230d83adcd03006e281e8998a40e2a4e72188648661701fa401600fd21061e669f010c90cd0900fd2107cc90cd0880001311007e90108a95c50cde669f009011))) 0xbcad0a006e281183adcd03064866228998a40e00fd2107c295230d81fa401600fd21062a4e72188c90cd09000013110c90cd088a95c50cc07e90109e669f001010)) (.d 62 0x3ee41f0125c08d0c1142452a461a17a200e02a3083feaacc04151802c054610610c1181d64a44020000e2243045088e7408660a8c042935d4312f2b1030e91 (.d 86 (.d 87 (.d 61 0x30a0c0820e0c3421e98ae30ce8626168709 0xbcad0a006e281e87bf670d046e600e0bdaf70380fd2107cbdaf70101fa401600fd2106000013110c90cd090592902b0c90cd08856b810cc07e9010a41afe1888d811031011) 0x45cb0108a4804646d990d0fb9040c5e8802b81c2041fe012b000384005807081061656c4241a4501f01bcc8ac595b10881c20433038401080002444045cb038f11) 0xfb9428024b8118f167c08295230d05e880380546107fe8254000a8c01601518418430450900001c444304508873a043302a3010886088ac2f2b1030f10))))))) (.d 37 (.d 65 (.d 39 0xfb942804970232f2b013a56a28092b5140e39d0208430450902a308294a9105a935d603013ed00000038890c1142239d021982a30108e8f (.d 46 (.d 88 0x7090846a2098b05041c212171c123099c2250cc70b (.d 62 0x45881f00f0a08c04fb420967d2024b57b018e09c8210716424027d8582f2b1032a5bc0b41518414027da17000071120e2c844704e43305460214b3e9038e91 (.d 89 0x70908467049410217288262c9c2121f1c2250cc70b (.d 42 (.d 44 (.d 90 0x20b4211985a22c8c20416141c212a406301087c6150c2e303870e (.d 61 0xc1a2170c1430c942870770b43078c16420907a415070c 0x3ee50a0125c0f526bac060a8c20faf2b103256a28090c114240000e221ce810cc2a308314a9105a151820b17a21040203a0a90c1142205460214ad45038e91)) (.d 43 (.d 61 0x30a184a415a85a62c9c2021ea40630114326151c2e303870d 0x3ee50a295220b408b105c0a8c20faf2b103218228482a300580a8c20c17a2104292fd80c73a0433049703d4d00901218228440001c4405460214d009038e91) 0x1964056109a85081b10cfebe82d0000c440e1083e24b82c84972100e100580e10830fb9103373de0366d5404a05a84801f4152816a11092e42e07080859b55038d93)) (.d 63 0x465020a46448811870e1f86d2baec41037d8e21267f79c1f8df6381040000a4448758f03e1780eb0d0df6388452baec433023280215f666103108e (.d 61 0x1c21050595b42425ad01392cd8c0820d3d0a21c978541656c2080c3f4361656d0887b0207a00e101080000c442f4681f8f0d 0xfb9428024b81e92b514341ce810410c1142496e741510c110822f2b103015184144304508873a043302a301080001c4449aeb018f0e)))))) (.d 28 0xfb9428024b81190c11424e1a260e12b5105c1ce810414a9105a054610500001c444304508873a043302a3010b86ee4002f2b1030f0e 0x3ee44280497008d0c111091c344e02126ba85c39d000714a910169c344e07054604140000c8890c111088e74021982a3004271037800bcac1030f8f))) 0xfb942804970232f2b103256a28092b5140e39d0208430450902a308294a91082935d603013ed00000038890c1142239d021982a30108e8f) 0x7dca14024b811979588192b5140495a8a071ce8104218220941518414a54882d49aeb01809f68000001c4439d021982a30108e8e))) (.d 35 (.d 42 (.d 45 (.d 21 Zh (.d 21 Zi (.d 21 0x30d182a304240650b085430cc707 (.d 21 (.d 28 0x1c210ccb2b60b4f343400154f2064b3620e0f33408c0da743661030152079d0a0b2b68480000c4403840211656d088e8d (.d 49 0x2079d0a0b2b60b4f343400154f2064b362188f33408c0da7436610301501c210ccb2b68480000c4403840211656d088e8d (.d 41 0x21344281e3161696d0a85255e3b00117b040c5b42b085656c4226235c0e12cd8c044b36303ad276c24693dd0ce05b642c000091101c200425b42b048f10 0x85350900003110e03908311ae188e0390b917b10312d2d0a0e0381490bf8118429b01267a1001aeab0d01c210cc429b0381c20109656d088e10))) (.d 21 0x21350a0595b05a9917b000f8a24104b363020595b4244f3940a9ae4642c00003110ffaa43301c2010845ec40c1656d088f0d (.d 21 (.d 43 0x242860aa04690194324158c342150708 (.d 24 (.d 47 0x3c0c90bc30d942b342c5866a150787 0x2079d0a0b2b60b4f34340000006220369d0d8f33408c976840a966c4181656d0900e1086607080422cada1130818178e8d) (.d 46 0xa15305a6170c36415943340c0707 (.d 49 (.d 47 0x298110a22a6a240c1780eb0d03b13fc361bec710886fb1c42400002911167eca05663f2f90b170b6a43302328010837d8e05c924ac417910d 0x2079d0a0b2b60b52cd886279a1a000369d0d8f33408c0000c442cada111656d0900e108660708042610302f25da00c0e8d) 0x1876900117b1030b2b70113e8f0d0b2b7038e0380a90bf81192d2d0a311ae189656d0901c210cc1c20109656d0880003110e0e)))) (.d 21 0xa05485a186cb041a162854586720a8788 (.d 21 (.d 48 (.d 47 0x3c0c50a8b041a16485e586630d8787 0x3d64d0a16d0a85e595b0183b13fc004b3630d1656c4223517c118000244406f33040555ac0a0dfb30cc1c20042595b1090f0d) (.d 28 (.d 39 0x2079d0a1840c0552cd883879a1a001656d088f33408c0da7436154f0271656d090d1560c00708433038402100003110e8d (.d 47 0x30320aa182178604 0x2079d0a0b2b60b52cd883879a1a001656d088f33408c0da743600006221656d091840c0bc0708433038402125da0138e8d)) (.d 49 (.d 39 0x2079d0a1840c0552cd886279a1a000369d0d8f33408c2a9e04e2cada111656d090d1560c00708433038402100003110e8d (.d 47 0x30320aa182178604 0x2079d0a0b2b60b52cd886279a1a000369d0d8f33408c0000c442cada111656d091840c0bc0708433038402125da0138e8d)) (.d 41 0x21344285b42b0496d0a85245ec10316d0ac214b36303878c585aa119d011656c42255e3b00988d7038816d90b2d276c24693dd0cc1c2004200009110f10 0x8535091656d08b11ae1887adb0d12d2d0a0e0381481c210cd0bf8119766b011766b038e03908267a018117b10301c201080003110e0390b8e10)))) (.d 21 0x20aa150602 (.d 21 Zn (.d 21 (.d 24 (.d 47 0x3c0c505430d9a16285458672178787 0x2079d0a0b2b60b4976840a79a1a004b3620c01b4e86c799a0462cada1230818178b2b68440708433038402100003110e8d) (.d 48 (.d 49 0x12ad50a0c90cc180011f80c0f28780a8c90cd092a4e7218930cf50004f3950d8116e90b000013110c90cd089025990cc0fd2010900d 0x639d0a10c110604f3950d0701c02a0000711269ad40043045090d1c440c05cf90b16d0a86243045088853443305460108f0d) (.d 49 (.d 47 0xc367818a0a942a342c90bcb0cc787 0x2079d0a0b2b60b4f3434002cada114b3621881b4e86c799a04600006221656d0912ed0060c20605e038421981c20108e8d) (.d 41 0x213442855e3b0096d0a8521e31616988d702a5b42b0852cd8c0e595b108917b040c816d90b000024445b42b049a4f74330708010a8467404b49db090f10 0x85350912d2d0a0e0390ba67a018117b10301c210cd0bf8119766b01311ae188e039081766b0380003111656d0881c20108e0381487adb0d0e10)))) (.d 21 Zo (.d 21 (.d 47 Zu (.d 28 0x1c210ccb2b60b4f343400966c41c1e6681181b4e86cc20605e40f3a141656d0912ed00540000c4403840211656d088e8d (.d 49 0x2079d0a0b2b60b4f343400966c4311e6681181b4e86cc20605e03842199656d0912ed00540000c4403840211656d088e8d (.d 41 0x21344281e3161696d0a85255e3b0016d0ac21595b108988d70384b3630112cd8c0e45ec1031a4f7433816d90b2d276c24000091101c200425b42b048f10 0x85350900003110e039080e0390b917b10312d2d0a0e0381490bf8118429b01267a1001aeab0d01c210cc429b03b11ae1881c20109656d088e10)))) (.d 21 0x302a0a8602 (.d 56 (.d 47 Zu (.d 24 0x8886834595b05a2cada114b3620c1edf2814cb8404644430381110d07888860553ce505e1e9da191656d0900001888d3d142803840214de19000e90 0x444341a1656c168595b4224b363020f6f903032e1011888860701110d078444302a4f3941783d3b4321656d0900000c4434f450a007080429917b000f10)) (.d 57 (.d 47 Zu (.d 24 0x2079d0a01b4e86d2cd883079a1a001e6681192ed0814c20605e2cad82d1656d090b2b68440708433038402100003110e8d (.d 91 (.d 29 0x2079d0a01b4e86d2cd883a79a1a001e6681192ed0060c20605e2cad82d1656d090b2b68440708433038402100003110e8d (.d 49 0x30fd0d80e10074fa4b4004105023285000c19d5c0bc595b05a452ba141656d090b2b68452cd8862038402100003110e8d (.d 41 0x30f88b681c9052307d421509141c20c085e4168c1850b141230cc70f 0x99e90c9c0710d0b6080eb1da9002780811a993d0a117b0179656d0b9656d0800003111656d089656c1481c2010a4e5e188e0e))) (.d 28 0x369d0d903ce8512cd883879a1a001e6681192ed0060c20605e2cad82d1656d090b2b68440708433038402100003110e8d (.d 92 (.d 49 0x212dd0a00e108800ad7436966c4314054d000f8d408c9d08030631f02f1656c168b2b6848595b422038405b00003110e8d (.d 41 0x84d10a01c204401c2002e16d0a8524b3630381c2041f5b42b0841c204186235c0e1578ec004b363010384041c595b108ad276c241e316168fb9040c816d90b16d0ac12693dd0cc1c2043e00009110f15 0x5b050901c211002d830110a690b90a6814a9fe100144381181c202d9656d0a10a69081b5b30d02d83038fb91031656d08ad96e1880003110e10)) (.d 41 0x84d10a16d0a8526235c0e16d0ac21ec4ff001656c4225b42b0492cd8c34b49db092d27685a816d90b117b040c693dd0cc1c2004200009110f0f 0x6751c0c2933f83c5267f0f0a4cfc5b1115fc32595b00a4b2b61083b13fa004ab2f0465267e83b499f82e0a4cfe0d2cad842e4b3628687203a179656c2114ed974280708008400011110f93)))))) (.d 28 (.d 43 0xf4ed0c8595b05a4de190012cd88381110c158cb840469e7281c93ce50704f395074595b4221656d0900000c4434f450a00708042117b1030f0f (.d 39 0x7084332cad82d3cd0d00103ce8512cd88383ccd0230369d0db08180e4c206070610320e9656d088b2b68480000c4403840210aa78138e8f (.d 47 0x3c0c186ca159a16485e5866a150787 0x369d0d8b2b60b4f34340040f3a144b3620e0f33408cc20605e2cada111656d0912ed009c0708433038402100003110e8d))) (.d 49 (.d 39 0x7084332cad82d3cd0d00103ce8512cd88623ccd0230369d0db08180e4c206070610320e9656d088b2b68480000c4403840210aa78138e8f (.d 47 0x3c0c186ca0e1a16485e5866a150787 0x369d0d8b2b60b4f34340040f3a144b362188f33408cc20605e2cada111656d0912ed009c0708433038402100003110e8d)) (.d 40 (.d 71 (.d 41 0xc3e223985a6148c1f7085c12306141c8141c2420e242c50cc70e 0x8535090e0390bb11ae188e038149656d0892d2d0a10bf8119aeab0d0e03908117b1030429b01000031101c210cc1c20108429b03a67a1000e10) (.d 41 0x84d10a2d27685a5b42a149656c4225b42b08517b040cec4ff0012cd8c345b42b04988d7038816d90b00002444693dd0cc1c20042b49db090f0f 0x2d8210c8b49db0790c1110b8b49da2390c1101490c1110894e2e01190c111082d27681c8b49db0f1693b5074b49db0687203a0e2c4efb00000019111671510a015180108d1c41030e1a270d1013)) 0x3d64d0a1656c05aec4ff001656c4224b3630d0d45f046b68541416d0a8705b42b0741bcc838595b109000024440dfb30cc1c2004245ec1030f0f))))))))))))))))))) (.d 38 0x21350a145010112494131450103958890412495085249504a8a010890f19000609f01880850b000031128a0109174a90cc1c2010917b1030e10 (.d 39 0xc73a144f39501279ca81c701c410b6dc82d4304508a18228496d0ac060b9f21600007110203a0a885344330a8c02134710138e8e (.d 47 0xc365820f031a16485e50a8b0cc787 0x379985c1bcc84c966c6076235c17a20230b5499fc227815c2355e3b00222bf8512cd8c040de66101c49c13800048881c204330e100215267f090e90)))) (.d 37 (.d 51 0x21350a1450101124941994501039588904124950868a0109124950490f18150609f01880850b000031128a0108974a90cc1c2010917b1030e10 (.d 41 Zs 0x10a6a1b4304414a182285d0c114200000e22538b81191e5481942dac06b38aa14736e015264b28690c114220a8c21985460108e8e)) 0x639d0a10c118088608c0e380e2082db730d2bb380a90c1104ab68560305cf90b0000388885344330a8c02134711030e8d)) (.d 42 (.d 45 (.d 39 0xd4a1405cf81190c118088608c0e380e2082db730d2bb388016d0ac068608a1200007112182284485344330a8c02134710138e8e (.d 60 0x1e0630465820a15061b342690f0b0cc788 (.d 28 (.d 46 (.d 61 (.d 62 0x103e285ca0b4a15103d3078186d0138788 (.d 63 0x1e062c3350a8c11983e487e186cb040788 0x232810cd3013c05cb3f650169ee9ad07e0000291105e03ac348356f0139400d607a529b690a03b13fc361bec7108808ca00421bec7109110d)) 0x490c42808d4df0d2e12ec424000109112492b140e9affbd0410929140c3624ec1709bd8fc36924ac5012e12ec422a9803d0cc3a0200420ffaa01e910e) 0x13ed0a0c90cd09064866171d859f000af83504041e4d032a4e720e0116e8118c90cd088bf5550cc0fd201082db730d80001311100d) 0x4fb10a022dd008cc90cc05a37d8da0668681d0015273986816d0ac3640db281c324331091921988449188543307e9002100004911108d))) 0xd4a1405cf811a79ca8093ce540e380e20804074152db720b56d0ac068608a1200007112182284485344330a8c02134711030e8e) 0xd4a1405cf81190c118088608c0e380e2082db730d2bb380a96d0ac068608a1200007112182284485344330a8c02134711030e8e))))))
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q5,⟨q6,q9⟩⟩,⟨q10,⟨q11,q12⟩⟩⟩⟩,⟨⟨⟨q13,⟨q15,q16⟩⟩,⟨q17,⟨q18,q19⟩⟩⟩,⟨⟨q20,⟨q22,q23⟩⟩,⟨q24,⟨q25,q26⟩⟩⟩⟩⟩,⟨⟨⟨⟨q27,q28⟩,⟨q29,⟨q30,q31⟩⟩⟩,⟨⟨q32,⟨q33,q34⟩⟩,⟨q35,⟨q36,q37⟩⟩⟩⟩,⟨⟨⟨q38,⟨extra39,extra40⟩⟩,⟨extra41,⟨extra42,extra43⟩⟩⟩,⟨⟨extra44,⟨extra45,extra46⟩⟩,⟨extra47,⟨extra48,extra49⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨extra50,extra51⟩,⟨extra52,⟨extra53,extra54⟩⟩⟩,⟨⟨extra55,⟨extra56,extra57⟩⟩,⟨extra58,⟨extra59,extra60⟩⟩⟩⟩,⟨⟨⟨extra61,⟨extra62,extra63⟩⟩,⟨extra65,⟨extra66,extra67⟩⟩⟩,⟨⟨extra68,⟨extra69,extra70⟩⟩,⟨extra71,⟨extra72,extra73⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra74,⟨extra75,extra77⟩⟩,⟨extra78,⟨extra79,extra80⟩⟩⟩,⟨⟨extra81,⟨extra82,extra83⟩⟩,⟨extra84,⟨extra85,extra86⟩⟩⟩⟩,⟨⟨⟨extra87,⟨extra88,extra89⟩⟩,⟨extra90,⟨extra91,extra92⟩⟩⟩,⟨⟨extra93,⟨extra94,extra95⟩⟩,⟨extra96,⟨extra97,extra98⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

theorem F3PayNon73 {i b v k r e w g a z u n D m t xx0 yn H:ℤ}
 (ft:Frame 3 0 i b v k r e w g a z u n D)
 (ml: -i≤m) (tl: -i≤t) (rt:t+2*xx0=r) (xx:0≤xx0)
 (yn₀:0≤yn) (yn₁:yn≤1) (factor:a+m=2*t+yn)
 (special:g=8 → r=6 → w=10 → k=5 → i=0 → a=0 → e=0 → 3≤m)
 (floor:m-(m-w)%2≤H)
 (fee:0<u → r+i<2*g → min (min (m+u-1) (m+g-(r+i)/2-1)) (2*r-e-a)≤H) :
 0≤159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-g%16)+3600*H:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at gd zd ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine treeF3PayNon730 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - ki; omega
  ·clear * - so; omega
  ·clear * - ml; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - gd; omega
  ·clear * - g0; omega
  ·clear * - wi; omega
  ·clear * - zero; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - zl; omega
  ·clear * - ; omega
  ·clear * - floor; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
 ·refine treeF3PayNon731 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - zn; omega
  ·clear * - ml; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - gd; omega
  ·clear * - ge gd; omega
  ·clear * - far; omega
  ·clear * - far; omega
  ·clear * - far; omega
  ·clear * - ; omega
  ·clear * - floor; omega
  ·clear * - fee; by_contra! nope; have lim:=fee (by omega) (by omega); omega
  ·clear * - bd73; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
 ·refine treeF3PayNon732 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - so; omega
  ·clear * - zn; omega
  ·clear * - ml; omega
  ·clear * - ord; omega
  ·clear * - gd; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near iv ii; omega
  ·clear * - ; omega
  ·clear * - floor; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
 ·refine treeF3PayNon733 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - ml; omega
  ·clear * - tl; omega
  ·clear * - yn₀; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - gd; omega
  ·clear * - gd; omega
  ·clear * - special; by_contra! nope; have lim:=special (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega); omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high iv ii; omega
  ·clear * - high iv ii; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - floor; omega
  ·clear * - fee; by_contra! nope; have lim:=fee (by omega) (by omega); omega
  ·clear * - bd73; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsF3PayNon73
