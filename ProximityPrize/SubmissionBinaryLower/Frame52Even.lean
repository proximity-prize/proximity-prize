import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _h0:=0x840d0cd4d0b0a085049464440350a094848
private def _h1:=0x21204d089e3090a0a02c8208
private def _h2:=0x3517e384f1e2d15a8549bc715474468d4b18e67c70de394a8f4aa5e84d0
private def _h3:=0x419c101c511a3020100c628808
private def _h4:=0x19e0be381ab92454e8718e1b9a7bc709134149cd1480a3341a7281d0
private def _h5:=0x10948be07e1890088881843f48
private def _h6:=0x85488ce925116740a1381b02a1248524110
private def _h7:=0x10e1d42f8c7d814205092901c3a4a8870
private def _h8:=0xa404251620b43f81a83f0e42481648
private def _h9:=0x20bf56040198cb9057d092d20
private def _ha:=0x2ca38af1c5f8d1dad0e2e4710432a0954588e328252aa39104128b10
private def _hb:=0x8122a5006749a84a3582512122a0a829248
private def _hc:=0x22ad661519da4aca0d94634349f368
private def _hd:=0x4aae48904a3515694c232322a1e8572c8
private def _he:=0x3911d286f48c8284a2583412d212220a821248
private def _hf:=0x2341fa50de909050944b331212220a841248
private def _hg:=0x81f973489e52300f688282800b328
private def _hh:=0x210341f8d04a3515392b532322a1e83b2c8
private def _hi:=0x1bac135c342e8892c9b626cb2320483d3c8
private def _hj:=0x7223a56047c84a354923512122a0a81b248
private def _hk:=0x10476ac08f90b4730e8e5242464150ca48
private def _hl:=0x20ae94ce9023e5e6e5242495348
private def _hm:=0x208e95839d97963512124a80d248
private def _hn:=0xe58d58b1c0d5688e74c986d02a3350a8151631d950
private def _ho:=0x104f4a59608f90b4727286a24246415348
private def _hp:=0x827b560643fc85a398351212320a81d248
private def _hq:=0x104f6ac14ec85a3989442924246415348
private def _hr:=0x11e764a5306f4a2a25492124a815248
private def _hs:=0x11215c48dd3092ec1b93dc7796464bd3c8
private def _ht:=0x8322be4a530810be94a4549242495348
private def _hu:=0x1a83213ea5298239524312124a86f248
private def _hv:=0x20c83ac9592b4c2bd2124a87d248
private def _hw:=0x6baa52984cb1524312124a86f248
private def _hx:=0x823b5603f48485a29874429242464150ca48
private def _hy:=0xa532849488e301d6c8484800f348
private def _hz:=0x529c4648238580e826e424240409348
private def _hA:=0x20ae94e232411c2c20eb6424240409348
private def _hB:=0x54c7794124a0a83f4b0278e0288532a01402a850
private def _hC:=0x10574a9911008e1610741fa42495348
private def _hD:=0x101509e94ca864823e5e59d4484d48
private def _hE:=0x823956088801d688083a4111d2124a859248
private def _hF:=0x411da83fc800d61a2b5b232d2124a83d248
private def _hG:=0x20be953212051a1610742b95348
private def _hH:=0x2515d4c779412028141507e96909e3a0a6541f850
private def _hI:=0x207e90fd2001592003480142780a81f248
private def _hJ:=0xa5656290fea52b1d33e09090ac0a801248
private def _hK:=0x52b23103fa80254493a65c1212128150aa48
private def _hL:=0x207ed596881fe4ad63a6741212168150ca48
private def _hM:=0x60c7abe3be248265830b2d711831c1040cb0bc179718e0a81542072c150
private def _hN:=0x588711e0c7dbc84fe395e2bc60c705611e1502a1bc17c71cc178950
private def _hO:=0x78847831f2d2624a6390631460c705de8540a82d05f1c3c8e228950
private def _hP:=0x720687f17f2c08e16f787b0638e2020e5849e264d458d24240584f1c278e0578b5929e38
private def _hQ:=0xf117f1c6f08f063d5f1c300ef68418f388c18e0b443ade2540a8300eb88950
private def _hR:=0x1287f063e5e6bcc2768c18e080e20acca81505e0be38621d150
private def _hS:=0x4a1fc18f819db30631460c7042e1150a8150060be388e1c04950
private def _hT:=0x822279734a288e300f589282800b328
private def _hU:=0x720e84f531dad2288f96d1b402a1d10a01432329850
private def _hV:=0x2743227a534a4911eaebb252122a0a853248
private def _hW:=0x4e8644f4a6b4811f2ea53325212320a84d248
private def _hX:=0x128c89ea63b5a4511f2f236b1d00a01432329850
private def _hY:=0x294d29241d07f5750ff212122a0a853248
private def _hZ:=0xa535a403a0ff2ea53721212320a84d248
private def _h00:=0xb58eddc74541fa42b01a4ac1fad02a054158318e099150
private def _h01:=0x2963b771d343fc85a0b49189553a0540a82d0631c65150
private def _h02:=0x6a9fd20a0ff20780d21e894340280501e194039050
private def _h03:=0x953fa450fc680d05a41c42965640500a03432865050
private def _h04:=0x14a11c11f2ea524e8e5242495348
private def _h05:=0x254a11c11f2f2ce8e5242495348
private def _h06:=0xa308ed0fc05094504c819e43434141f368
private def _h07:=0xa58e23b43fc83a0b48982d02a2ae3b3a0540a81d0631d950
private def _h08:=0x12d7b1c7708158240558252f0e5691502a2be390950
private def _h09:=0xc6f78e3b85232805009ca014ae473ac421e83d1bf1ca4bd0
private def _h0a:=0x4b62877092a00c228041845105b0ea060540a80305f1d950
private def _h0b:=0x18d571c770c10320ae3809320ae3a6d1c1323a0f41e8190bf1ca4bd0
private def _h0c:=0x570715d48396fe4045483d08e829658060a4239538eb48710
private def _h0d:=0x1c87f59d39a100ab1e01258828
private def _h0e:=0x13a02c42238d0af96d1d410ec468351b06aa8
private def _h0f:=0x5e80b10e1a19f2da3a821d9351b06aa8
private def _h0g:=0xc43f68280b505051690148514239024a0848
private def _h0h:=0x20c3381028255052680148512e39024aa848
private def _h0i:=0x1de4041e881112a5444b0928e22d0f8dd0cc4a88c8
private def _h0j:=0x148ce041e895032254d20382967a010254282499008
private def _h0k:=0xd4b45768a8020052a4083326b6626c130291b048
private def _h0l:=0x2a03e771c350520045dc74fda38638ec78cb1509e388e54a3a620a238
private def _h0m:=0x41bca4a0a4b0a3b027a6a0894d00
private def _h0n:=0x2d0fcb401a1000b02422a0808
private def _h0o:=0x7298b39621071de384f1dc80e28871f4495cbc4ae59fb1c009fcb6a43aa11c350
private def _h0p:=0xb5b313e0c45a82320686f6de1d0954e814b1048
private def _h0q:=0x98496740110189cd196b4468350f24888
private def _h0r:=0xe531672cf78e27c77203828fa09e382572f12b967ec704d71c231a11c350
private def _h0s:=0x845f696869686a086816c2c6a091013500
private def _h0t:=0x1c615de8010024f49da278e6da0d9960383d0c60938a3a4209a38
private def _h0u:=0x718477a40400abb44f1cdb41b32c071c60938a3a4209a38
private def _h0v:=0x3515f20202b28b8a069b5006454248920888
private def _h0w:=0xd40447c91a0909a5c5034da80068150920888
private def _h0x:=0x20cdca0d15a02c05a0107f11f4dfc72b4229a9950
private def _h0y:=0x10eaf453c711112945411b0b4ea1d09e3816564888090
private def _h0z:=0x16b02c60ba910d34a2388ea48
private def _h0A:=0x1ca6d4378b07e49e3a2abb42b2a84a0e588050
private def _h0B:=0x2fc23a907e5c808a913e0f4fcc7150a415844b28e848410
private def _h0C:=0x8b4488ed2044f89d22a2dad05c33320688d028
private def _h0D:=0x136c5440a9122a0d0544581506a971c443d036193c4828210
private def _h0E:=0x23d0a8bd102a148a835343d06a571c246501e01458964090
private def _h0F:=0x13e6250a9815ea8e0d02cda0f8dd0282a02404891288c8
private def _h0G:=0xb500217d4abf24f1c0b12a42c0a8ed0a84f1c0d01a354988050
private def _h0H:=0x9f26b1c47b31c154661d778e328e52ca57e3804f8e3f87f0ca1363a651c350
private def _h0I:=0x2d423e502a6d05c4a8278e0a89522a5b42a4180302a154ac8050
private def _h0J:=0xa78e8eb65112b2c3d4671d0d1961a07194da07429e58c813f2d340e29c7015f1c4d0
private def _h0K:=0x2dc3a6aca6391a32c5d4901d1259624870a63a48921d0ed960180df96a4871d63a851c750
private def _h0L:=0x8d2fa11ddc70952088709f1c3d17a4f440fe3a320641e8338eba81d0
private def _h0M:=0xe7151631c5d4c93a1163866054d988d06f1e330ba08c6e80d0
private def _h0N:=0xb58e23d98e1e99f0d62543bc7194729652bf1c05782f0ca1363a651c350
private def _h0O:=0x20c2bf412a82814b400a0a8b8e4645414092a848
open ProximityPrize.SubmissionBinaryLower.CutSumF
section
section UnitFrame53Part3
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxRecDepth 9000
set_option maxHeartbeats 2800000 in
theorem uBge {k l s a d o Z i b e:ℤ}
  (m:0 ≤ i)
  (f:0≤b)
  (n:0 ≤ -i+e)
  (p:0≤1-e)
  (q:0≤1+2*d-o)
  (r:0 ≤ -a-2*d+3*o+i)
  (t:0≤1-Z)
  (g:0≤a-Z)
  (h:0 ≤ -l+2*s-o)
  (u:0 ≤ -d+o-Z+i)
  (j:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (c:0 ≤ -1-d∨0≤d)
  (v:0 ≤ -1-o∨0≤o) :
    0≤3*k-2*l+a+2*d-o-2*Z+11*i:=by
 by_contra! hneg
 have hc:3*k-2*l+a+2*d-o-2*Z+11*i ≤ -1:=by clear * - hneg; omega
 rcases c with c|c
 ·linarith only[hc,f,n,p,q,r,g,h,j,c]
 ·linarith only[hc,m,f,t,g,h,u,j,c]
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end UnitFrame53Part3

section UnitFrame52Fourth
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxHeartbeats 7000000 in
theorem uCGk {o g a y m k l R T d pole₀ π₀ zd i e b v H:ℤ}
  (s0:o=2*d+y)
  (s4:i≤e)
  (s6:H≥0)
  (s9:y≥0)
  (s10:y≤1)
  (s13:a≥0)
  (s15:(a%2)≤1)
  (s16:(a%2)≤a)
  (s17:(a%2)≤d+y+i)
  (s19:2*(o+2*g)≥m)
  (s20:k≥m-2*i)
  (s23:l≤2*pole₀-o)
  (s24:zd≥0)
  (s25:4*R ≥ -m-2*i-2*a)
  (s26:T+k+3*i≥0)
  (s27:4*pole₀≤π₀+1-y)
  (s28:4*T ≥ -π₀-1)
  (s29:4*R ≥ -π₀-1+e)
  (s31:9*k-l-10*pole₀+2*a+4*d-o-3*(a%2)+31*i+3*H≥0)
  (s32:17*k-l-20*pole₀+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H≥0)
  (s33:9*k-12*pole₀+2*a+4*d-2*(a%2)+30*i+2*H≥0)
  (s35:12*k-l-13*pole₀+5*a+7*d-3*o-2*(a%2)+39*i-12*b+zd+3*R+H≥0)
  (s36:v=R+T-4∨v=R+T)
  (s37:π₀≤2*m+a+3*i∨π₀≤4*m+4*i-e)
  (s38:pole₀≤0∨pole₀ ≤ -zd-R∨pole₀ ≤ -g-T)
  (s44:2*R≥2*d+2*y-2*g-2*a∨4*R≥2*y-8*g-2*a+m-2)
  (s47:i=0∧b=0∨i=1∧b=0∨i=1∧b=1)
  (s60:k+2*i≥4∨k+2*i=2∨k+2*i=0)
  (s85:pole₀≤0∨pole₀≥1)
  (s111:d≤2∨d≥3)
  (s121:zd≤0∨zd≥1)
  (s181:o+2*g-l-2*a-4*R≤0∨o+2*g-l-2*a-4*R≥8)
  (s192:o-l+2*zd-2*a-4*R ≤ -8∨o-l+2*zd-2*a-4*R≥0)
  (s198:v-2*T ≤ -8∨v-2*T≥0)
  (s199:v-2*T≤0∨v-2*T≥8) :
  0≤10*k-2*l-7*pole₀+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+v+R+2*H:=by
 by_contra! bad
 have _hbad : 10*k-2*l-7*pole₀+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+v+R+2*H ≤ -1 := by clear * - bad; omega
 have _hm1 : a - a % 2 ≤ 2 * (a / 2) := by clear * -; omega
 have _hm2 : 2 * (a / 2) ≤ a - a % 2 := by clear * -; omega
 have _hm3 : (0 : ℤ) ≤ a % 2 := by clear * -; omega
 have _hm4 : a % 2 ≤ 1 := by clear * -; omega
 exact CutSumF._goL 16 6 [H,R,T,a,(a%2),(a / 2),b,d,e,g,i,k,l,m,o,pole₀,v,y,zd,π₀] [(_le (_a (_a (_a (_a (_s (_a (_s (_s (_a (_a (_s (_s (_m 10 (_v 11)) (_m 2 (_v 12))) (_m 7 (_v 15))) (_m 3 (_v 3))) (_m 5 (_v 7))) (_m 3 (_v 14))) (_m 2 (_v 4))) (_m 33 (_v 10))) (_m 4 (_v 6))) (_m 2 (_v 18))) (_v 16)) (_v 1)) (_m 2 (_v 0))) (_n (-1))),(_le (_v 14) (_a (_m 2 (_v 7)) (_v 17))),(_le (_a (_m 2 (_v 7)) (_v 17)) (_v 14)),(_le (_v 10) (_v 8)),(_le (_n 0) (_v 0)),(_le (_n 0) (_v 17)),(_le (_v 17) (_n 1)),(_le (_n 0) (_v 3)),(_le (_v 4) (_n 1)),(_le (_v 4) (_v 3)),(_le (_v 4) (_a (_a (_v 7) (_v 17)) (_v 10))),(_le (_v 13) (_m 2 (_a (_v 14) (_m 2 (_v 9))))),(_le (_s (_v 13) (_m 2 (_v 10))) (_v 11)),(_le (_v 12) (_s (_m 2 (_v 15)) (_v 14))),(_le (_n 0) (_v 18)),(_le (_s (_s (_g (_v 13)) (_m 2 (_v 10))) (_m 2 (_v 3))) (_m 4 (_v 1))),(_le (_n 0) (_a (_a (_v 2) (_v 11)) (_m 3 (_v 10)))),(_le (_m 4 (_v 15)) (_s (_a (_v 19) (_n 1)) (_v 17))),(_le (_s (_g (_v 19)) (_n 1)) (_m 4 (_v 2))),(_le (_a (_s (_g (_v 19)) (_n 1)) (_v 8)) (_m 4 (_v 1))),(_le (_n 0) (_a (_a (_s (_s (_a (_a (_s (_s (_m 9 (_v 11)) (_v 12)) (_m 10 (_v 15))) (_m 2 (_v 3))) (_m 4 (_v 7))) (_v 14)) (_m 3 (_v 4))) (_m 31 (_v 10))) (_m 3 (_v 0)))),(_le (_n 0) (_a (_a (_a (_s (_a (_s (_s (_a (_a (_s (_s (_m 17 (_v 11)) (_v 12)) (_m 20 (_v 15))) (_m 5 (_v 3))) (_m 10 (_v 7))) (_m 3 (_v 14))) (_m 3 (_v 4))) (_m 56 (_v 10))) (_m 8 (_v 6))) (_v 18)) (_m 2 (_v 1))) (_m 4 (_v 0)))),(_le (_n 0) (_a (_a (_s (_a (_a (_s (_m 9 (_v 11)) (_m 12 (_v 15))) (_m 2 (_v 3))) (_m 4 (_v 7))) (_m 2 (_v 4))) (_m 30 (_v 10))) (_m 2 (_v 0)))),(_le (_n 0) (_a (_a (_a (_s (_a (_s (_s (_a (_a (_s (_s (_m 12 (_v 11)) (_v 12)) (_m 13 (_v 15))) (_m 5 (_v 3))) (_m 7 (_v 7))) (_m 3 (_v 14))) (_m 2 (_v 4))) (_m 39 (_v 10))) (_m 12 (_v 6))) (_v 18)) (_m 3 (_v 1))) (_v 0))),(_al (_bo (_le (_v 16) (_s (_a (_v 1) (_v 2)) (_n 4))) (_le (_s (_a (_v 1) (_v 2)) (_n 4)) (_v 16))) (_bo (_le (_v 16) (_a (_v 1) (_v 2))) (_le (_a (_v 1) (_v 2)) (_v 16)))),(_al (_le (_v 19) (_a (_a (_m 2 (_v 13)) (_v 3)) (_m 3 (_v 10)))) (_le (_v 19) (_s (_a (_m 4 (_v 13)) (_m 4 (_v 10))) (_v 8)))),(_al (_le (_v 15) (_n 0)) (_al (_le (_v 15) (_s (_g (_v 18)) (_v 1))) (_le (_v 15) (_s (_g (_v 9)) (_v 2))))),(_al (_le (_s (_s (_a (_m 2 (_v 7)) (_m 2 (_v 17))) (_m 2 (_v 9))) (_m 2 (_v 3))) (_m 2 (_v 1))) (_le (_s (_a (_s (_s (_m 2 (_v 17)) (_m 8 (_v 9))) (_m 2 (_v 3))) (_v 13)) (_n 2)) (_m 4 (_v 1)))),(_al (_bo (_bo (_le (_v 10) (_n 0)) (_le (_n 0) (_v 10))) (_bo (_le (_v 6) (_n 0)) (_le (_n 0) (_v 6)))) (_al (_bo (_bo (_le (_v 10) (_n 1)) (_le (_n 1) (_v 10))) (_bo (_le (_v 6) (_n 0)) (_le (_n 0) (_v 6)))) (_bo (_bo (_le (_v 10) (_n 1)) (_le (_n 1) (_v 10))) (_bo (_le (_v 6) (_n 1)) (_le (_n 1) (_v 6)))))),(_al (_le (_n 4) (_a (_v 11) (_m 2 (_v 10)))) (_al (_bo (_le (_a (_v 11) (_m 2 (_v 10))) (_n 2)) (_le (_n 2) (_a (_v 11) (_m 2 (_v 10))))) (_bo (_le (_a (_v 11) (_m 2 (_v 10))) (_n 0)) (_le (_n 0) (_a (_v 11) (_m 2 (_v 10))))))),(_al (_le (_v 15) (_n 0)) (_le (_n 1) (_v 15))),(_al (_le (_v 7) (_n 2)) (_le (_n 3) (_v 7))),(_al (_le (_v 18) (_n 0)) (_le (_n 1) (_v 18))),(_al (_le (_s (_s (_s (_a (_v 14) (_m 2 (_v 9))) (_v 12)) (_m 2 (_v 3))) (_m 4 (_v 1))) (_n 0)) (_le (_n 8) (_s (_s (_s (_a (_v 14) (_m 2 (_v 9))) (_v 12)) (_m 2 (_v 3))) (_m 4 (_v 1))))),(_al (_le (_s (_s (_a (_s (_v 14) (_v 12)) (_m 2 (_v 18))) (_m 2 (_v 3))) (_m 4 (_v 1))) (_n (-8))) (_le (_n 0) (_s (_s (_a (_s (_v 14) (_v 12)) (_m 2 (_v 18))) (_m 2 (_v 3))) (_m 4 (_v 1))))),(_al (_le (_s (_v 16) (_m 2 (_v 2))) (_n (-8))) (_le (_n 0) (_s (_v 16) (_m 2 (_v 2))))),(_al (_le (_s (_v 16) (_m 2 (_v 2))) (_n 0)) (_le (_n 8) (_s (_v 16) (_m 2 (_v 2))))),(_le (_s (_v 3) (_v 4)) (_m 2 (_v 5))),(_le (_m 2 (_v 5)) (_s (_v 3) (_v 4))),(_le (_n 0) (_v 4)),(_le (_v 4) (_n 1)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0))] (_J 36 (_J 24 (_J 35 (_J 29 (_J 28 (_J 25 (_W 0x80686485a6c5e60414b564440d14b2908294848) (_W _h0)) (_J 28 (_J 25 (_W 0x4a06866a6c5e50514b564640d14b2948294848) (_W _h0)) (_J 25 (_W 0x425343463090a0a02c8208) (_W 0x3f4268b28f6984f1e20c4888f348fe1fc3e8851122d24c18854d30)))) (_J 29 (_J 28 (_J 25 (_W 0x1081a0919a913d2821012120c888ed0a094848) (_W (_x0 _h0 98 0x10a0a352afa51))) (_J 28 (_J 25 (_W _h1) (_W 0xa483352278c246088886b0c0a48)) (_J 25 (_W _h1) (_W 0x3f416979566a961c4188110e93c2785510a312d24c10854b30)))) (_J 28 (_J 25 (_J 30 (_W 0x3519150256b130a420282b0050e8ad2a2928a8) (_W 0x46803353124514108292ac8880aa2294848)) (_W 0x2149a1a3184850509450a08)) (_J 28 (_J 25 (_W _h1) (_W 0x2149a1a3184850509450a08)) (_J 25 (_W _h1) (_W 0x19a03c9ea9554b02392935254941283d10a6d23407824950)))))) (_J 26 (_W 0x10be88f145496444580320a48692a28e8) (_J 26 (_W 0x22c23911880961d0285a0240a620552d40e8) (_J 25 (_W 0x8509e5212505252144980d08a0a09104050) (_J 29 (_J 34 (_J 28 (_W _h2) (_J 28 (_W _h2) (_W 0x55c709454a870087eb402458812094f1cef0d6394845a55804b4430))) (_J 28 (_J 27 (_W _h3) (_J 33 (_J 31 (_J 32 (_W 0x30c385f1c1d610d2c6e8e07acb146398c1ce506a02c8198b08e851080b1771c1d0) (_W 0x9b09f1c3d5ca0f42682c8f028953105209253263aad1da914b293a0c638)) (_W 0x1aa1c1379605acb99e3ab2221659af1ca58e07ccb04d19c744c06fcb226e581052c3f7a1c9319a13638)) (_W _h4))) (_J 28 (_J 27 (_W _h3) (_J 32 (_J 33 (_W 0xb80e368278f368a78e3a83f8e96c72d425c71ddd3d48aa2d25a0b43a5e80d0) (_W _h4)) (_W 0xa80e17c70755a81d1ba8d4047cb1d29214ba456cb49e3b4b1d24f50e94b1c650))) (_W 0x2ee38622e54f844572624515c71909838521c65b110b3206b0)))) (_J 29 (_J 28 (_W 0x4683fcda84a084908504051c888cc880a094848) (_J 28 (_J 34 (_W 0x29e387e74130580534926b14668453090a01442828150) (_W 0x2b41fbd08c8a02260b58984d148020963a1a2540234098950c8)) (_W 0x1bf1c5329aab552a6814ad11a45326396f1c378e4294d1c9da053909e38))) (_W 0x21a07e449282b04708))))))) (_J 28 (_J 29 (_W _h5) (_J 29 (_W (_x0 _h5 70 0x42d60aa5)) (_W (_x0 _h5 70 0x42d60aa5)))) (_J 28 (_J 29 (_W _h5) (_J 29 (_W (_x0 _h5 70 0x42d60aa5)) (_W (_x0 _h5 70 0x42d60aa5)))) (_J 29 (_W _h5) (_J 29 (_W (_x0 _h5 70 0x42d60aa5)) (_W (_x0 _h5 70 0x42d60aa5))))))) (_J 24 (_W _h6) (_W _h6))) 41 ⟨_hbad,(le_of_eq s0),(ge_of_eq s0),s4,s6,s9,s10,s13,s15,s16,s17,s19,s20,s23,s24,s25,s26,s27,s28,s29,s31,s32,s33,s35,((s36).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (⟨le_of_eq _h, ge_of_eq _h⟩))),s37,s38,s44,((s47).elim (fun _h => Or.inl (⟨⟨le_of_eq (_h).1, ge_of_eq (_h).1⟩, ⟨le_of_eq (_h).2, ge_of_eq (_h).2⟩⟩)) (fun _h => Or.inr (((_h).elim (fun _h => Or.inl (⟨⟨le_of_eq (_h).1, ge_of_eq (_h).1⟩, ⟨le_of_eq (_h).2, ge_of_eq (_h).2⟩⟩)) (fun _h => Or.inr (⟨⟨le_of_eq (_h).1, ge_of_eq (_h).1⟩, ⟨le_of_eq (_h).2, ge_of_eq (_h).2⟩⟩)))))),((s60).elim (fun _h => Or.inl (_h)) (fun _h => Or.inr (((_h).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (⟨le_of_eq _h, ge_of_eq _h⟩)))))),s85,s111,s121,s181,s192,s198,s199,_hm1,_hm2,_hm3,_hm4,(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ))⟩
  (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end UnitFrame52Fourth

section UnitFrame52Eighth
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxHeartbeats 7000000 in
theorem uCGl {o g a y m k l R T d pole₀ π₀ zd i e b H:ℤ}
  (s0:o=2*d+y)
  (s4:i≤e)
  (s7:H+i≤1)
  (s9:y≥0)
  (s15:(a%2)≤1)
  (s16:(a%2)≤a)
  (s17:(a%2)≤d+y+i)
  (s21:2*o+y-a ≥ -i)
  (s23:l≤2*pole₀-o)
  (s24:zd≥0)
  (s25:4*R ≥ -m-2*i-2*a)
  (s26:T+k+3*i≥0)
  (s28:4*T ≥ -π₀-1)
  (s29:4*R ≥ -π₀-1+e)
  (s32:17*k-l-20*pole₀+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H≥0)
  (s34:10*k-13*pole₀+3*a+4*d-2*(a%2)+33*i-4*b+R+H≥0)
  (s35:12*k-l-13*pole₀+5*a+7*d-3*o-2*(a%2)+39*i-12*b+zd+3*R+H≥0)
  (s37:π₀≤2*m+a+3*i∨π₀≤4*m+4*i-e)
  (s38:pole₀≤0∨pole₀ ≤ -zd-R∨pole₀ ≤ -g-T)
  (s41:m=0∨k≥m-2*i+b)
  (s43:pole₀≤0∨l=2*pole₀-o)
  (s44:2*R≥2*d+2*y-2*g-2*a∨4*R≥2*y-8*g-2*a+m-2)
  (s47:i=0∧b=0∨i=1∧b=0∨i=1∧b=1)
  (s51:k = -2*i∨k≥2-2*i)
  (s59:e=0∨g=0∧y=0∨g≥1∧y=1)
  (s62:(a%2)=1∨k=0∨k≥4)
  (s64:2*(o+2*g)≥3*m∨2*R=o+2*g-m-i-a)
  (s127:l-y≤0∨l-y≥2)
  (s134:a-(a%2)≤2∨a-(a%2)≥4)
  (s181:o+2*g-l-2*a-4*R≤0∨o+2*g-l-2*a-4*R≥8)
  (s199:R-T≤0∨R-T≥8) :
  0≤7*k-2*l-5*pole₀+2*a-2*(a%2)+24*i-8*b+R:=by
 by_contra! bad
 have _hbad : 7*k-2*l-5*pole₀+2*a-2*(a%2)+24*i-8*b+R ≤ -1 := by clear * - bad; omega
 have _hm1 : a - a % 2 ≤ 2 * (a / 2) := by clear * -; omega
 have _hm2 : 2 * (a / 2) ≤ a - a % 2 := by clear * -; omega
 have _hm3 : (0 : ℤ) ≤ a % 2 := by clear * -; omega
 have _hm4 : a % 2 ≤ 1 := by clear * -; omega
 exact CutSumF._goL 16 6 [H,R,T,a,(a%2),(a / 2),b,d,e,g,i,k,l,m,o,pole₀,y,zd,π₀] [(_le (_a (_s (_a (_s (_a (_s (_s (_m 7 (_v 11)) (_m 2 (_v 12))) (_m 5 (_v 15))) (_m 2 (_v 3))) (_m 2 (_v 4))) (_m 24 (_v 10))) (_m 8 (_v 6))) (_v 1)) (_n (-1))),(_le (_v 14) (_a (_m 2 (_v 7)) (_v 16))),(_le (_a (_m 2 (_v 7)) (_v 16)) (_v 14)),(_le (_v 10) (_v 8)),(_le (_a (_v 0) (_v 10)) (_n 1)),(_le (_n 0) (_v 16)),(_le (_v 4) (_n 1)),(_le (_v 4) (_v 3)),(_le (_v 4) (_a (_a (_v 7) (_v 16)) (_v 10))),(_le (_g (_v 10)) (_s (_a (_m 2 (_v 14)) (_v 16)) (_v 3))),(_le (_v 12) (_s (_m 2 (_v 15)) (_v 14))),(_le (_n 0) (_v 17)),(_le (_s (_s (_g (_v 13)) (_m 2 (_v 10))) (_m 2 (_v 3))) (_m 4 (_v 1))),(_le (_n 0) (_a (_a (_v 2) (_v 11)) (_m 3 (_v 10)))),(_le (_s (_g (_v 18)) (_n 1)) (_m 4 (_v 2))),(_le (_a (_s (_g (_v 18)) (_n 1)) (_v 8)) (_m 4 (_v 1))),(_le (_n 0) (_a (_a (_a (_s (_a (_s (_s (_a (_a (_s (_s (_m 17 (_v 11)) (_v 12)) (_m 20 (_v 15))) (_m 5 (_v 3))) (_m 10 (_v 7))) (_m 3 (_v 14))) (_m 3 (_v 4))) (_m 56 (_v 10))) (_m 8 (_v 6))) (_v 17)) (_m 2 (_v 1))) (_m 4 (_v 0)))),(_le (_n 0) (_a (_a (_s (_a (_s (_a (_a (_s (_m 10 (_v 11)) (_m 13 (_v 15))) (_m 3 (_v 3))) (_m 4 (_v 7))) (_m 2 (_v 4))) (_m 33 (_v 10))) (_m 4 (_v 6))) (_v 1)) (_v 0))),(_le (_n 0) (_a (_a (_a (_s (_a (_s (_s (_a (_a (_s (_s (_m 12 (_v 11)) (_v 12)) (_m 13 (_v 15))) (_m 5 (_v 3))) (_m 7 (_v 7))) (_m 3 (_v 14))) (_m 2 (_v 4))) (_m 39 (_v 10))) (_m 12 (_v 6))) (_v 17)) (_m 3 (_v 1))) (_v 0))),(_al (_le (_v 18) (_a (_a (_m 2 (_v 13)) (_v 3)) (_m 3 (_v 10)))) (_le (_v 18) (_s (_a (_m 4 (_v 13)) (_m 4 (_v 10))) (_v 8)))),(_al (_le (_v 15) (_n 0)) (_al (_le (_v 15) (_s (_g (_v 17)) (_v 1))) (_le (_v 15) (_s (_g (_v 9)) (_v 2))))),(_al (_bo (_le (_v 13) (_n 0)) (_le (_n 0) (_v 13))) (_le (_a (_s (_v 13) (_m 2 (_v 10))) (_v 6)) (_v 11))),(_al (_le (_v 15) (_n 0)) (_bo (_le (_v 12) (_s (_m 2 (_v 15)) (_v 14))) (_le (_s (_m 2 (_v 15)) (_v 14)) (_v 12)))),(_al (_le (_s (_s (_a (_m 2 (_v 7)) (_m 2 (_v 16))) (_m 2 (_v 9))) (_m 2 (_v 3))) (_m 2 (_v 1))) (_le (_s (_a (_s (_s (_m 2 (_v 16)) (_m 8 (_v 9))) (_m 2 (_v 3))) (_v 13)) (_n 2)) (_m 4 (_v 1)))),(_al (_bo (_bo (_le (_v 10) (_n 0)) (_le (_n 0) (_v 10))) (_bo (_le (_v 6) (_n 0)) (_le (_n 0) (_v 6)))) (_al (_bo (_bo (_le (_v 10) (_n 1)) (_le (_n 1) (_v 10))) (_bo (_le (_v 6) (_n 0)) (_le (_n 0) (_v 6)))) (_bo (_bo (_le (_v 10) (_n 1)) (_le (_n 1) (_v 10))) (_bo (_le (_v 6) (_n 1)) (_le (_n 1) (_v 6)))))),(_al (_bo (_le (_v 11) (_m (-2) (_v 10))) (_le (_m (-2) (_v 10)) (_v 11))) (_le (_s (_n 2) (_m 2 (_v 10))) (_v 11))),(_al (_bo (_le (_v 8) (_n 0)) (_le (_n 0) (_v 8))) (_al (_bo (_bo (_le (_v 9) (_n 0)) (_le (_n 0) (_v 9))) (_bo (_le (_v 16) (_n 0)) (_le (_n 0) (_v 16)))) (_bo (_le (_n 1) (_v 9)) (_bo (_le (_v 16) (_n 1)) (_le (_n 1) (_v 16)))))),(_al (_bo (_le (_v 4) (_n 1)) (_le (_n 1) (_v 4))) (_al (_bo (_le (_v 11) (_n 0)) (_le (_n 0) (_v 11))) (_le (_n 4) (_v 11)))),(_al (_le (_m 3 (_v 13)) (_m 2 (_a (_v 14) (_m 2 (_v 9))))) (_bo (_le (_m 2 (_v 1)) (_s (_s (_s (_a (_v 14) (_m 2 (_v 9))) (_v 13)) (_v 10)) (_v 3))) (_le (_s (_s (_s (_a (_v 14) (_m 2 (_v 9))) (_v 13)) (_v 10)) (_v 3)) (_m 2 (_v 1))))),(_al (_le (_s (_v 12) (_v 16)) (_n 0)) (_le (_n 2) (_s (_v 12) (_v 16)))),(_al (_le (_s (_v 3) (_v 4)) (_n 2)) (_le (_n 4) (_s (_v 3) (_v 4)))),(_al (_le (_s (_s (_s (_a (_v 14) (_m 2 (_v 9))) (_v 12)) (_m 2 (_v 3))) (_m 4 (_v 1))) (_n 0)) (_le (_n 8) (_s (_s (_s (_a (_v 14) (_m 2 (_v 9))) (_v 12)) (_m 2 (_v 3))) (_m 4 (_v 1))))),(_al (_le (_s (_v 1) (_v 2)) (_n 0)) (_le (_n 8) (_s (_v 1) (_v 2)))),(_le (_s (_v 3) (_v 4)) (_m 2 (_v 5))),(_le (_m 2 (_v 5)) (_s (_v 3) (_v 4))),(_le (_n 0) (_v 4)),(_le (_v 4) (_n 1)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0))] (_J 24 (_J 21 (_J 25 (_J 30 (_W 0x4a918658f922395a34294d1c342526608c7a8bb0) (_W 0x221a1d5811c7d814209550243a488870)) (_W _h7)) (_J 30 (_W 0x518640f922395a34294d1c342526608c7a8bb0) (_W 0x11a1cd811c7d814209550243a488870))) (_J 24 (_J 21 (_J 25 (_W (_x0 _h7 96 0x1e6da8e7)) (_W _h7)) (_W (_x0 _h7 96 0x1066da4e7))) (_J 25 (_J 27 (_J 20 (_J 26 (_W 0x20be16e3) (_J 26 (_J 21 (_W _h8) (_W (_x0 _h8 75 0xc00003))) (_J 21 (_W _h8) (_W (_x0 _h8 75 0xc00003))))) (_J 20 (_J 21 (_J 19 (_J 29 (_W 0x22565923d2c0d7961fd88e1f870aa11154a282c412a7c7354222d4730638) (_W _h9)) (_J 29 (_W 0x8959648f4b035e587f62387e942a854552ac62093912e39aa0242d4730638) (_W 0x3933427c939a0aa3a2a0b41a129ad284102a6f412008092))) (_J 29 (_W 0x2a839a91c460e1fd507e50244288594813922546a8b90) (_W _h9))) (_J 26 (_W 0x20be16e3) (_J 26 (_J 31 (_J 22 (_W 0x421a0a128b305aa08ee42ff43483648) (_J 32 (_J 29 (_W 0x10b424d4810cc280a44728de1a0) (_W 0x252129c2cb0a03cca861590575010a)) (_W 0x3d001e618a07dc0482025c0))) (_J 21 (_W 0x954085aa913da12b250694a880d48) (_W 0x12a8108d535ada12b250694a880d48))) (_J 21 (_W 0x1480b5a15da8640501ab3500e42481648) (_W 0x1480b5615da8740501ab3500e42481648)))))) (_J 27 (_W 0x1104670cf) (_W 0x108ae10cf))) (_J 20 (_J 21 (_W 0x1520f42f99302520c085049ca094988) (_W 0x1520ec2f97302520c085049ca094988)) (_J 20 (_J 19 (_J 21 (_W _ha) (_W (_x0 _ha 166 0xb04413930bbce1))) (_J 21 (_W (_xL _ha 6 4 0x1ce0000000a00014140000000000c01806f8ab04f1)) (_W (_x0 _ha 94 0xb2d76cdc5519d4045fd71fcf969bf01f)))) (_J 19 (_J 26 (_W 0x20be16e3) (_J 26 (_J 21 (_W 0xb5069485a17d299306a1d9d21c828494b0948) (_J 28 (_W 0xa5009e82211c28498906a004c1d7901594248) (_W 0x56814e40908e1404c88350ece909c82acd48))) (_J 21 (_W 0x149a85a15da8253260d43b3a4390920ad48) (_W 0x293501c2bb50eb260d43b3a4390920ad48)))) (_J 28 (_J 32 (_J 21 (_J 23 (_W 0x19209e3cba60ca28c4930ba01c5243a1d31a0241210804850) (_W 0x1a21b53e9e55d169561f40598b41a51004008a92c8)) (_J 23 (_W 0x648674ba60c8f8c4930ba01c5243a1d31a0241210804850) (_W 0x1a21053e9e531169321f4029852291a6340089d2c8))) (_J 21 (_W 0x22c2aa25a5073c81a0d2d4d6448a1a0083434011e8) (_W 0x4584544b4a6bc81a0d2d4d6448a1a0083434011e8))) (_J 26 (_W 0x20be16e3) (_J 26 (_J 21 (_W 0x12a60c16847ca4a6d41a8013074a4e56583248) (_J 23 (_W 0x8f0688fd29010628c1a87675e4356444f483048) (_W 0x4b87447c92a0d2d26c1a87675e54404011ea48))) (_J 21 (_W 0x2d01310b44a23bd04a6e41a87675e434833ea48) (_J 23 (_W 0xb58d0488f9804528350ecebc8690557481048) (_W 0x8b39a01423894022a6386b1c234466741a4d80919050)))))))))))) 37 ⟨_hbad,(le_of_eq s0),(ge_of_eq s0),s4,s7,s9,s15,s16,s17,s21,s23,s24,s25,s26,s28,s29,s32,s34,s35,s37,s38,((s41).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (_h))),((s43).elim (fun _h => Or.inl (_h)) (fun _h => Or.inr (⟨le_of_eq _h, ge_of_eq _h⟩))),s44,((s47).elim (fun _h => Or.inl (⟨⟨le_of_eq (_h).1, ge_of_eq (_h).1⟩, ⟨le_of_eq (_h).2, ge_of_eq (_h).2⟩⟩)) (fun _h => Or.inr (((_h).elim (fun _h => Or.inl (⟨⟨le_of_eq (_h).1, ge_of_eq (_h).1⟩, ⟨le_of_eq (_h).2, ge_of_eq (_h).2⟩⟩)) (fun _h => Or.inr (⟨⟨le_of_eq (_h).1, ge_of_eq (_h).1⟩, ⟨le_of_eq (_h).2, ge_of_eq (_h).2⟩⟩)))))),((s51).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (_h))),((s59).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (((_h).elim (fun _h => Or.inl (⟨⟨le_of_eq (_h).1, ge_of_eq (_h).1⟩, ⟨le_of_eq (_h).2, ge_of_eq (_h).2⟩⟩)) (fun _h => Or.inr (⟨(_h).1, ⟨le_of_eq (_h).2, ge_of_eq (_h).2⟩⟩)))))),((s62).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (((_h).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (_h)))))),((s64).elim (fun _h => Or.inl (_h)) (fun _h => Or.inr (⟨le_of_eq _h, ge_of_eq _h⟩))),s127,s134,s181,s199,_hm1,_hm2,_hm3,_hm4,(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ))⟩
  (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end UnitFrame52Eighth

section UnitFrame52Even
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxHeartbeats 8000000 in
theorem uCGj {o g a y m k l R T d pole₀ π₀ zd i e b v H Ex:ℤ}
  (s0:o=2*d+y)
  (s1:i≥0)
  (s2:b ≤ i)
  (s4:i≤e)
  (s6:H≥0)
  (s8:Ex≥H)
  (s13:a≥0)
  (s16:(a%2)≤a)
  (s18:m≥0)
  (s19:2*(o+2*g)≥m)
  (s20:k≥m-2*i)
  (s21:2*o+y-a ≥ -i)
  (s24:zd≥0)
  (s26:T+k+3*i≥0)
  (s28:4*T ≥ -π₀-1)
  (s29:4*R ≥ -π₀-1+e)
  (s32:21*k-20*pole₀+6*a+4*d+68*i-4*b+8*v≥0)
  (s36:2*v≥R+T-2)
  (s37:π₀≤2*m+a+3*i∨π₀≤4*m+4*i-e)
  (s39:4*R≥m-2*i-2*a∨2*R≥o+2*g-m-i-a)
  (s43:pole₀≤0∨l=2*pole₀-o)
  (s44:2*R≥2*d+2*y-2*g-2*a∨4*R≥2*y-8*g-2*a+m-2)
  (s46:y=0∨y=1)
  (s54:d = -1∨d=0∨d≥1)
  (s59:e=0∨g=0∧y=0∨g≥1∧y=1)
  (s61:(a%2)=0∨k = -2∨k=2∨k≥6)
  (s62:(a%2)=1∨k=0∨k≥4)
  (s65:pole₀≤0∨4*pole₀≤π₀-4*zd∨4*pole₀ ≤ -y-4*T)
  (s69:e=0∨i=1∨a=0∨Ex≥1)
  (s73:m=0∨a≥m-e+i∨m≥a+e-i+2)
  (s74:b=0∨m=0∨k≥m-2*i+1)
  (s75:v ≤ -2∨v ≥ -1)
  (s76:R ≤ -1∨R≥0)
  (s77:a-(a%2)≤2∨a-(a%2)≥4)
  (s83:v-T ≤ -2∨v-T≥0)
  (s86:2*y-o-l+2*g-2*a ≤ -8∨2*y-o-l+2*g-2*a ≥ -4)
  (s91:v-T≤0∨v-T≥2)
  (s94:a-(a%2)≤6∨a-(a%2)≥8) :
  0≤6*k-pole₀+2*a+23*i-5*b+7*v+Ex:=by
 by_contra! bad
 have _hbad : 6*k-pole₀+2*a+23*i-5*b+7*v+Ex ≤ -1 := by clear * - bad; omega
 have _hm1 : a - a % 2 ≤ 2 * (a / 2) := by clear * -; omega
 have _hm2 : 2 * (a / 2) ≤ a - a % 2 := by clear * -; omega
 have _hm3 : (0 : ℤ) ≤ a % 2 := by clear * -; omega
 have _hm4 : a % 2 ≤ 1 := by clear * -; omega
 exact CutSumF._goL 16 6 [Ex,H,R,T,a,(a%2),(a / 2),b,d,e,g,i,k,l,m,o,pole₀,v,y,zd,π₀] [(_le (_a (_a (_s (_a (_a (_s (_m 6 (_v 12)) (_v 16)) (_m 2 (_v 4))) (_m 23 (_v 11))) (_m 5 (_v 7))) (_m 7 (_v 17))) (_v 0)) (_n (-1))),(_le (_v 15) (_a (_m 2 (_v 8)) (_v 18))),(_le (_a (_m 2 (_v 8)) (_v 18)) (_v 15)),(_le (_n 0) (_v 11)),(_le (_v 7) (_v 11)),(_le (_v 11) (_v 9)),(_le (_n 0) (_v 1)),(_le (_v 1) (_v 0)),(_le (_n 0) (_v 4)),(_le (_v 5) (_v 4)),(_le (_n 0) (_v 14)),(_le (_v 14) (_m 2 (_a (_v 15) (_m 2 (_v 10))))),(_le (_s (_v 14) (_m 2 (_v 11))) (_v 12)),(_le (_g (_v 11)) (_s (_a (_m 2 (_v 15)) (_v 18)) (_v 4))),(_le (_n 0) (_v 19)),(_le (_n 0) (_a (_a (_v 3) (_v 12)) (_m 3 (_v 11)))),(_le (_s (_g (_v 20)) (_n 1)) (_m 4 (_v 3))),(_le (_a (_s (_g (_v 20)) (_n 1)) (_v 9)) (_m 4 (_v 2))),(_le (_n 0) (_a (_s (_a (_a (_a (_s (_m 21 (_v 12)) (_m 20 (_v 16))) (_m 6 (_v 4))) (_m 4 (_v 8))) (_m 68 (_v 11))) (_m 4 (_v 7))) (_m 8 (_v 17)))),(_le (_s (_a (_v 2) (_v 3)) (_n 2)) (_m 2 (_v 17))),(_al (_le (_v 20) (_a (_a (_m 2 (_v 14)) (_v 4)) (_m 3 (_v 11)))) (_le (_v 20) (_s (_a (_m 4 (_v 14)) (_m 4 (_v 11))) (_v 9)))),(_al (_le (_s (_s (_v 14) (_m 2 (_v 11))) (_m 2 (_v 4))) (_m 4 (_v 2))) (_le (_s (_s (_s (_a (_v 15) (_m 2 (_v 10))) (_v 14)) (_v 11)) (_v 4)) (_m 2 (_v 2)))),(_al (_le (_v 16) (_n 0)) (_bo (_le (_v 13) (_s (_m 2 (_v 16)) (_v 15))) (_le (_s (_m 2 (_v 16)) (_v 15)) (_v 13)))),(_al (_le (_s (_s (_a (_m 2 (_v 8)) (_m 2 (_v 18))) (_m 2 (_v 10))) (_m 2 (_v 4))) (_m 2 (_v 2))) (_le (_s (_a (_s (_s (_m 2 (_v 18)) (_m 8 (_v 10))) (_m 2 (_v 4))) (_v 14)) (_n 2)) (_m 4 (_v 2)))),(_al (_bo (_le (_v 18) (_n 0)) (_le (_n 0) (_v 18))) (_bo (_le (_v 18) (_n 1)) (_le (_n 1) (_v 18)))),(_al (_bo (_le (_v 8) (_n (-1))) (_le (_n (-1)) (_v 8))) (_al (_bo (_le (_v 8) (_n 0)) (_le (_n 0) (_v 8))) (_le (_n 1) (_v 8)))),(_al (_bo (_le (_v 9) (_n 0)) (_le (_n 0) (_v 9))) (_al (_bo (_bo (_le (_v 10) (_n 0)) (_le (_n 0) (_v 10))) (_bo (_le (_v 18) (_n 0)) (_le (_n 0) (_v 18)))) (_bo (_le (_n 1) (_v 10)) (_bo (_le (_v 18) (_n 1)) (_le (_n 1) (_v 18)))))),(_al (_bo (_le (_v 5) (_n 0)) (_le (_n 0) (_v 5))) (_al (_bo (_le (_v 12) (_n (-2))) (_le (_n (-2)) (_v 12))) (_al (_bo (_le (_v 12) (_n 2)) (_le (_n 2) (_v 12))) (_le (_n 6) (_v 12))))),(_al (_bo (_le (_v 5) (_n 1)) (_le (_n 1) (_v 5))) (_al (_bo (_le (_v 12) (_n 0)) (_le (_n 0) (_v 12))) (_le (_n 4) (_v 12)))),(_al (_le (_v 16) (_n 0)) (_al (_le (_m 4 (_v 16)) (_s (_v 20) (_m 4 (_v 19)))) (_le (_m 4 (_v 16)) (_s (_g (_v 18)) (_m 4 (_v 3)))))),(_al (_bo (_le (_v 9) (_n 0)) (_le (_n 0) (_v 9))) (_al (_bo (_le (_v 11) (_n 1)) (_le (_n 1) (_v 11))) (_al (_bo (_le (_v 4) (_n 0)) (_le (_n 0) (_v 4))) (_le (_n 1) (_v 0))))),(_al (_bo (_le (_v 14) (_n 0)) (_le (_n 0) (_v 14))) (_al (_le (_a (_s (_v 14) (_v 9)) (_v 11)) (_v 4)) (_le (_a (_s (_a (_v 4) (_v 9)) (_v 11)) (_n 2)) (_v 14)))),(_al (_bo (_le (_v 7) (_n 0)) (_le (_n 0) (_v 7))) (_al (_bo (_le (_v 14) (_n 0)) (_le (_n 0) (_v 14))) (_le (_a (_s (_v 14) (_m 2 (_v 11))) (_n 1)) (_v 12)))),(_al (_le (_v 17) (_n (-2))) (_le (_n (-1)) (_v 17))),(_al (_le (_v 2) (_n (-1))) (_le (_n 0) (_v 2))),(_al (_le (_s (_v 4) (_v 5)) (_n 2)) (_le (_n 4) (_s (_v 4) (_v 5)))),(_al (_le (_s (_v 17) (_v 3)) (_n (-2))) (_le (_n 0) (_s (_v 17) (_v 3)))),(_al (_le (_s (_a (_s (_s (_m 2 (_v 18)) (_v 15)) (_v 13)) (_m 2 (_v 10))) (_m 2 (_v 4))) (_n (-8))) (_le (_n (-4)) (_s (_a (_s (_s (_m 2 (_v 18)) (_v 15)) (_v 13)) (_m 2 (_v 10))) (_m 2 (_v 4))))),(_al (_le (_s (_v 17) (_v 3)) (_n 0)) (_le (_n 2) (_s (_v 17) (_v 3)))),(_al (_le (_s (_v 4) (_v 5)) (_n 6)) (_le (_n 8) (_s (_v 4) (_v 5)))),(_le (_s (_v 4) (_v 5)) (_m 2 (_v 6))),(_le (_m 2 (_v 6)) (_s (_v 4) (_v 5))),(_le (_n 0) (_v 5)),(_le (_v 5) (_n 1)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0))] (_J 38 (_J 22 (_J 20 (_J 27 (_J 28 (_Z 27 45) (_J 28 (_J 34 (_J 35 (_J 36 (_W 0x6a00dc409454964600050d60) (_W 0x2d11d3072942f831325502c0794540600c2a2d9830)) (_J 36 (_W _hb) (_W _hc))) (_J 35 (_J 36 (_W 0x1888f53517c5515c2001682240) (_W 0x1047661bda4aca0d945d434349f368)) (_W 0x16a4e48a8be155750fc2024080b208))) (_W _hd))) (_J 27 (_J 28 (_J 36 (_W 0x823a508ed89350946b1388b00a4245415348) (_W 0x1a803f661bda4aca0d94554b4349f368)) (_J 28 (_Z 27 45) (_Z 27 28))) (_J 27 (_J 28 (_J 36 (_W 0x40041fa50de9350946b049052122a0a829248) (_W 0x80083f4a1bd26aeac49052124a81b248)) (_J 28 (_Z 28 44) (_Z 27 28))) (_W (_x0 _hd 119 0x1))))) (_J 28 (_J 27 (_Z 27 44) (_J 27 (_J 21 (_J 36 (_W 0x721fa508ed89350946b138832521204815348) (_W 0x53470fc42cb11c9a45068fa054be988d1693473142287d0db1dc50)) (_J 36 (_W 0x721fa508ed89350946b138832521204815348) (_W 0x3241fcd8e238744a0042281528a7683869922941284508b1da50))) (_J 27 (_J 21 (_W 0xb58e3257ad04a150de3aa8531ee4ad05a1513e38f61d2d0) (_J 32 (_J 36 (_W _he) (_W 0x1087f5658435684802160)) (_J 32 (_W 0xcd01a17ee84fc9120946a2b868e4641707a0d83ac8) (_W 0x10e0117d984fc81215094ab2a4272322a1e83b2c8)))) (_J 21 (_W 0x2915c6a242400690321fa42400a837248) (_W 0x415c30012965401802d0d40))))) (_J 28 (_J 21 (_J 32 (_J 36 (_W _hf) (_W 0x35656535704002160)) (_J 32 (_J 36 (_W _hf) (_W _hg)) (_J 36 (_W 0xa534e6da909050944b8b924244415348) (_W 0x442cb62345b26b141a3e8152fa0fd3471142287d0db1dc50)))) (_J 32 (_J 36 (_W (_x0 _he 137 0xf)) (_W 0x35656535704002160)) (_J 32 (_J 36 (_W (_x0 _he 137 0xf)) (_W _hg)) (_J 36 (_W 0xa534e6da919050944b5203924244415348) (_W 0x19b1dda0ec3aa50021140a94546a920941284508b1da50))))) (_J 21 (_W 0x2913c6aa42400690321fa42400a837248) (_W 0x413c34012965401802d0d40))))) (_J 20 (_J 35 (_J 29 (_J 34 (_J 27 (_J 36 (_W 0x6a00d8131454964600050d60) (_W 0x9714c288f1406810f16a282800b328)) (_J 27 (_J 36 (_W 0x6a4813045486549500010d60) (_W 0x2d11d30729501847325502c0794540600c2a2d9830)) (_J 27 (_J 36 (_W (_x0 _hb 56 0x285010064efbca10c85cbd)) (_W 0x408474ac911eaeac49812124a81b248)) (_W (_x0 _hd 111 0x71c9f))))) (_J 28 (_J 36 (_W 0x4223d4d6027d744c404802d1140) (_W 0x1088ed2404f1c684802d60)) (_J 28 (_J 36 (_W 0x1888f535809f515c2001682240) (_W 0x104766cd11caca0d945d434349f368)) (_W 0xa54c8620fea12955893e8c8c97a0bc3ac8)))) (_J 29 (_J 27 (_J 28 (_Z 27 46) (_J 28 (_J 34 (_J 36 (_W 0x844fa71c1b05b1e449b6f614e39de47463478740e86f0771d9d0) (_W 0x9d09e26659da80c23ab8e868670da1146bc79142280d0db1dc50)) (_J 36 (_W 0x4c84f4a295011c0951242ea12124a86f248) (_W 0xe44f8b1f34473a64c3681519a6340a8151631d950))) (_W _hh))) (_J 27 (_J 28 (_J 36 (_W _hi) (_W 0x46864478b1f34473a64c3681519a4344a8151631d950)) (_J 28 (_Z 27 46) (_Z 27 28))) (_J 27 (_J 36 (_W _hj) (_W 0xe4474ac08f9752923512124a80d248)) (_W (_x0 _hh 111 0x42820e9))))) (_J 36 (_J 24 (_W _hk) (_W _hk)) (_J 27 (_J 28 (_Z 27 46) (_J 28 (_J 24 (_J 32 (_W 0x168af163b631d342d07e96911e3acb6a0540aa950) (_J 32 (_W 0x128c89ea63b1a4511f2f236b0d00a014729850) (_W _hl))) (_W 0x168c89f163e688e74ce86d29a6340a8151631d950)) (_J 24 (_W 0x104f4ac0c87f97963512124a80d248) (_W 0x104f4ac0c87f97963512124a80d248)))) (_J 27 (_J 28 (_J 24 (_J 32 (_W 0x1686a13e2c76c63a695ac96911e3aca6a2540aa950) (_J 32 (_W 0x940d0c88ea63b1a4511f2f236a8d10a014729850) (_W _hl))) (_W 0xb40d0c88f163e688e74ce86d29a4344a8151631d950)) (_J 28 (_Z 27 46) (_Z 27 28))) (_J 27 (_J 24 (_W 0x1064474ac08f97963512124a80d248) (_W 0x1064474ac08f97963512124a80d248)) (_J 24 (_W _hm) (_W _hm)))))))) (_J 33 (_J 27 (_J 29 (_J 36 (_W 0xc515823846484852600010d60) (_W 0x12d41411c602a291002d60)) (_J 29 (_J 28 (_Z 27 46) (_J 28 (_J 36 (_J 39 (_W 0x10e3642065a5b1dc49b6f6020659de47463478740e86f0771d9d0) (_W 0x42eaaa278447e84a352943248a6464543d04ac8)) (_W _hn)) (_W _hh))) (_J 24 (_J 28 (_Z 27 47) (_J 28 (_J 36 (_W _ho) (_W (_x0 _hn 61 0x7c85f48d6b76b911b2838f80783))) (_J 36 (_W _hp) (_W (_x0 _hm 73 0x837e22aa5f1))))) (_J 28 (_Z 27 47) (_J 28 (_J 36 (_W _ho) (_W (_x0 _hn 61 0x7c85f48d6b76b911b2838f80783))) (_W (_x0 _hh 66 0x42c7890ae4a269fc8091))))))) (_J 27 (_J 24 (_J 29 (_J 36 (_W 0x728613046486549500010d60) (_W (_x0 _hc 71 0x16997))) (_J 29 (_J 36 (_W _hi) (_W (_x0 _hn 159 0x1))) (_J 36 (_W _hq) (_W (_x0 _hn 61 0x7980fc8d6b76b911b2838f80783))))) (_J 29 (_J 36 (_W 0x728613046486549500010d60) (_W (_x0 _hc 71 0x16997))) (_J 29 (_J 36 (_W _hi) (_W (_x0 _hn 159 0x1))) (_J 36 (_W _hq) (_W (_x0 _hn 61 0x7980fc8d6b76b911b2838f80783)))))) (_J 27 (_J 24 (_J 29 (_J 36 (_W (_x0 _hb 93 0x16187)) (_W (_x0 _hc 71 0x16997))) (_J 29 (_J 36 (_W _hj) (_W (_x0 _hn 159 0x1))) (_J 36 (_W (_x0 _hp 95 0x2b2daa08f)) (_W (_x0 _hn 61 0x7980fc8d6b76b911b2838f80783))))) (_J 29 (_J 36 (_W (_x0 _hb 93 0x16187)) (_W (_x0 _hc 71 0x16997))) (_J 29 (_J 36 (_W _hj) (_W (_x0 _hn 159 0x1))) (_J 36 (_W (_x0 _hp 95 0x2b2daa08f)) (_W (_x0 _hn 61 0x7980fc8d6b76b911b2838f80783)))))) (_J 24 (_J 29 (_W (_x0 _hd 56 0x43c9dc0220da7f207c257)) (_J 29 (_W (_x0 _hh 111 0x42820e9)) (_W (_x0 _hh 66 0x720ef98269fc8091)))) (_J 29 (_W (_x0 _hd 56 0x43c9dc0220da7f207c257)) (_J 29 (_W (_x0 _hh 111 0x42820e9)) (_W (_x0 _hh 66 0x720ef98269fc8091)))))))) (_J 27 (_J 29 (_W 0x8704d5843c4c5002d1140) (_J 29 (_W 0x1aea94a608e5493a26492124a817248) (_J 24 (_W _hr) (_W _hr)))) (_J 27 (_J 28 (_J 24 (_J 29 (_W 0x422b84d584a3bf4f5002d60) (_J 29 (_W _hs) (_W _ht))) (_J 29 (_W 0x422b84d584a3bf4f5002d60) (_J 29 (_W _hs) (_W _ht)))) (_J 28 (_Z 27 46) (_Z 27 28))) (_J 27 (_J 28 (_J 24 (_J 29 (_W 0x211113c26ac2bc01682240) (_J 29 (_W _hu) (_W _hv))) (_J 29 (_W 0x211113c26ac2bc01682240) (_J 29 (_W _hu) (_W _hv)))) (_J 28 (_Z 28 45) (_Z 27 28))) (_J 24 (_J 29 (_W 0x43826ac3127c01682240) (_J 29 (_W _hw) (_W (_x0 _hv 50 0x80dc0000d29d83)))) (_J 29 (_W 0x43826ac3127c01682240) (_J 29 (_W _hw) (_W (_x0 _hv 50 0x80dc0000d29d83)))))))))) (_J 36 (_J 29 (_J 21 (_W 0x295921fa4142512c3a2349212220a801248) (_W 0x52b243fc8284a2587412329212220a801248)) (_J 29 (_J 21 (_W 0xa5603f48484a2549274429242454150aa48) (_W 0x14ac07f9090944a924e82425242454150aa48)) (_J 21 (_J 24 (_W _hx) (_W _hx)) (_J 24 (_W (_x0 _hk 58 0x411dea1c55407c939df6333)) (_W (_x0 _hk 58 0x411dea1c55407c939df6333)))))) (_J 32 (_J 31 (_J 24 (_J 29 (_W _hy) (_J 29 (_W _hz) (_W _hA))) (_J 29 (_W _hy) (_J 29 (_W _hz) (_W _hA)))) (_J 31 (_J 29 (_J 28 (_W 0x827d60411c602a2a0802d60) (_J 28 (_W 0x1ab2a0033d704002160) (_W 0x2952a520a1fd5d597302424950ea48))) (_J 29 (_J 30 (_W 0x52a64440238580e827242495348) (_J 30 (_W 0x9509e94ca864823e5d4a49d4484d48) (_J 30 (_J 21 (_J 28 (_W 0x10870a704f) (_J 28 (_W _hB) (_W 0x25582220075a2020e905392124a859248))) (_J 28 (_W 0x10870a704f) (_J 28 (_W _hB) (_W 0x14ac0a8009612004a892042ad2124a833248)))) (_W 0x14a9909008f975292741f95348)))) (_J 30 (_J 24 (_W _hC) (_W _hC)) (_J 30 (_J 24 (_W _hD) (_W _hD)) (_J 30 (_J 21 (_J 24 (_J 28 (_W 0x108f0a704f) (_J 28 (_W (_x0 _hB 55 0x4a82277c70cb08112ee892615e6b)) (_W _hE))) (_J 28 (_W 0x108f0a704f) (_J 28 (_W (_x0 _hB 55 0x4a82277c70cb08112ee892615e6b)) (_W _hE)))) (_J 24 (_J 28 (_W 0x108f0a704f) (_J 28 (_W (_x0 _hB 55 0x4a82277c70cb08112ee892615e6b)) (_W _hF))) (_J 28 (_W 0x108f0a704f) (_J 28 (_W (_x0 _hB 55 0x4a82277c70cb08112ee892615e6b)) (_W _hF))))) (_J 28 (_J 26 (_J 24 (_W _hG) (_W _hG)) (_J 26 (_J 21 (_J 37 (_W 0x5c071f42bb501032dc78e0682d8e1fb3509a0342fc7434089cb15c4ecb6b638) (_W 0x2341f8e7642b8efa0034c6a140029017c7afd3d98d0)) (_W 0x1084904f7b1d81581508e10ac1202ac129787445e1c84950)) (_W 0x105f4a9909008f9796741f95348))) (_J 28 (_J 24 (_W _hH) (_W _hH)) (_J 21 (_J 24 (_W _hI) (_W _hI)) (_J 24 (_J 26 (_W (_x0 _hG 97 0x1)) (_J 26 (_W 0x524227bd8f1681513042d0480ad3611c3f5f1c0404950) (_Z 24 48))) (_W 0x104f4a9909008f9796741f95348)))))))))) (_J 21 (_J 24 (_J 29 (_W _hJ) (_J 29 (_W _hK) (_W _hL))) (_J 29 (_W _hJ) (_J 29 (_W _hK) (_W _hL)))) (_J 27 (_J 28 (_Z 27 47) (_J 28 (_J 26 (_W 0x88211bc622d) (_J 26 (_W 0x10848cef63b5f1c096b04a409fc7456bc0a8150104950) (_W 0x108cef63b5f1c0968a604a409fc7456bc0a8150104950))) (_J 25 (_J 24 (_W _hM) (_W _hM)) (_J 25 (_J 23 (_J 24 (_W 0xc18e27f12831c2f8e178af1831c13782f42a05457c710639601c150) (_J 35 (_J 37 (_W 0xc18e28847e20bc5fc7498fe3b5e0bcb88245712024689890) (_W 0x390248a240a9498529225b30202120080d04908)) (_W 0x1a11dc18ea8474be38e2a4065817f2d711831c11fc70c4385e6540a8713ff1c150))) (_J 24 (_W 0x306389fc4a0c70be3ae23063822d05e0bcca81515f1c418e768150) (_J 35 (_J 37 (_W 0x2c438888fc4178af0e85a2f0ec182f0063c4122b890122ec418890) (_W 0x1680245120515605a44b36040400081706908)) (_W 0x1b71dc18eadc74be38e2a4065817f2c0318a3063824a8e18878540a8713ff1c150)))) (_J 23 (_J 24 (_W _hN) (_W _hN)) (_J 24 (_W _hO) (_W _hO))))))) (_J 27 (_J 26 (_W 0x8c011bc622d) (_J 26 (_W _hP) (_W (_x0 _hP 201 0x1c86040fb581cd567ce9)))) (_J 27 (_J 28 (_J 25 (_J 26 (_W 0x83f8c011bc432d) (_J 26 (_W 0x8483f9121237846309) (_W (_x2 _hM 147 0x9859674dfe93d8bdc6530cce3001 54 0x60001)))) (_J 25 (_J 26 (_W 0x83f8c011bc432d) (_J 26 (_W 0x8483f9121237846309) (_W _hQ))) (_J 26 (_W 0x83f8c011bc432d) (_J 26 (_W (_x2 _hQ 219 0x3f801 122 0x3f807)) (_W (_x0 _hQ 122 0x284363f3d6e014fc07741b1d1f807)))))) (_J 28 (_Z 28 46) (_Z 27 28))) (_J 23 (_J 24 (_W _hR) (_W _hR)) (_J 24 (_W _hS) (_W _hS))))))))) (_J 32 (_J 28 (_J 27 (_Z 27 46) (_J 27 (_J 24 (_J 29 (_W _hT) (_J 29 (_W _hU) (_W (_x0 _hU 63 0xf6918a4b5ef9d2e5950e468c681)))) (_J 29 (_W _hT) (_J 29 (_W _hU) (_W (_x0 _hU 63 0xf6918a4b5ef9d2e5950e468c681))))) (_J 27 (_J 24 (_J 29 (_W _hV) (_J 29 (_W _hW) (_W (_x0 _hW 63 0x8d118560a4246b3c63141)))) (_J 29 (_W _hV) (_J 29 (_W _hW) (_W (_x0 _hW 63 0x8d118560a4246b3c63141))))) (_J 24 (_J 29 (_W (_x0 _hV 78 0x9cc4177d9fbb6d91)) (_J 29 (_W (_x0 _hW 86 0x139882efb37f2991)) (_W (_x0 _hW 63 0x9d2c4177d9bf9270eb141)))) (_J 29 (_W (_x0 _hV 78 0x9cc4177d9fbb6d91)) (_J 29 (_W (_x0 _hW 86 0x139882efb37f2991)) (_W (_x0 _hW 63 0x9d2c4177d9bf9270eb141)))))))) (_J 28 (_J 24 (_J 29 (_W (_x0 _hg 70 0xe00000adb7)) (_J 29 (_W (_x2 _hU 154 0x1c803 52 0x801)) (_W _hX))) (_J 29 (_W (_x0 _hg 70 0xe00000adb7)) (_J 29 (_W (_x2 _hU 154 0x1c803 52 0x801)) (_W _hX)))) (_J 24 (_J 29 (_W _hY) (_J 29 (_W _hZ) (_W (_x0 _hZ 63 0x826ef5eec04e101726b9)))) (_J 29 (_W _hY) (_J 29 (_W _hZ) (_W (_x0 _hZ 63 0x826ef5eec04e101726b9))))))) (_J 21 (_J 24 (_J 29 (_W _h00) (_J 29 (_W _h01) (_W (_x0 _h01 81 0xb453fac603673be1a6fd5fec70b5)))) (_J 29 (_W _h00) (_J 29 (_W _h01) (_W (_x0 _h01 81 0xb453fac603673be1a6fd5fec70b5))))) (_J 24 (_J 29 (_W _h02) (_J 29 (_W _h03) (_W (_x0 _h03 80 0x9d14d03a47677800404a8c43)))) (_J 29 (_W _h02) (_J 29 (_W _h03) (_W (_x0 _h03 80 0x9d14d03a47677800404a8c43))))))))))) (_J 21 (_J 20 (_J 24 (_J 29 (_W 0x6a238238c0545210002d60) (_J 29 (_W _h04) (_W _h05))) (_J 29 (_W 0x6a238238c0545210002d60) (_J 29 (_W _h04) (_W _h05)))) (_J 24 (_J 29 (_W _h06) (_J 29 (_W _h07) (_W (_x0 _h07 89 0x59ad493824a7e18604f8980383)))) (_J 29 (_W _h06) (_J 29 (_W _h07) (_W (_x0 _h07 89 0x59ad493824a7e18604f8980383)))))) (_J 20 (_J 23 (_J 24 (_W _h08) (_W _h08)) (_J 24 (_W _h09) (_W _h09))) (_J 23 (_J 24 (_W _h0a) (_W _h0a)) (_J 24 (_W _h0b) (_W _h0b)))))) 44 ⟨_hbad,(le_of_eq s0),(ge_of_eq s0),s1,s2,s4,s6,s8,s13,s16,s18,s19,s20,s21,s24,s26,s28,s29,s32,s36,s37,s39,((s43).elim (fun _h => Or.inl (_h)) (fun _h => Or.inr (⟨le_of_eq _h, ge_of_eq _h⟩))),s44,((s46).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (⟨le_of_eq _h, ge_of_eq _h⟩))),((s54).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (((_h).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (_h)))))),((s59).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (((_h).elim (fun _h => Or.inl (⟨⟨le_of_eq (_h).1, ge_of_eq (_h).1⟩, ⟨le_of_eq (_h).2, ge_of_eq (_h).2⟩⟩)) (fun _h => Or.inr (⟨(_h).1, ⟨le_of_eq (_h).2, ge_of_eq (_h).2⟩⟩)))))),((s61).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (((_h).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (((_h).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (_h))))))))),((s62).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (((_h).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (_h)))))),s65,((s69).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (((_h).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (((_h).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (_h))))))))),((s73).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (_h))),((s74).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (((_h).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (_h)))))),s75,s76,s77,s83,s86,s91,s94,_hm1,_hm2,_hm3,_hm4,(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ))⟩
  (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end UnitFrame52Even
end

section
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxHeartbeats 8000000 in
theorem uCGi {o g a y m k l R T d pole₀ π₀ zd i e b v H:ℤ}
  (s0:o=2*d+y)
  (s1:i≥0)
  (s2:b ≤ i)
  (s4:i≤e)
  (s6:H≥0)
  (s7:H+i≤1)
  (s11:g≥0)
  (s21:2*o+y-a ≥ -i)
  (s23:l≤2*pole₀-o)
  (s25:4*R ≥ -m-2*i-2*a)
  (s26:T+k+3*i≥0)
  (s28:4*T ≥ -π₀-1)
  (s31:2*k-3*pole₀+a+2*d-(a%2)+8*i-b+2*zd+v≥0)
  (s32:10*k-2*l-10*pole₀+3*a+6*d-2*o-(a%2)+34*i-2*b+4*zd+2*v+H≥0)
  (s33:3*k-l-3*pole₀+2*a+2*d-3*(a%2)+13*i-b+6*zd+3*v≥0)
  (s34:3*k-5*pole₀+2*a+4*d-2*(a%2)+13*i-2*b+7*zd+3*v≥0)
  (s36:π₀≤2*m+a+3*i∨π₀≤4*m+4*i-e)
  (s37:pole₀≤0∨pole₀ ≤ -zd-R∨pole₀ ≤ -g-T)
  (s43:2*R≥2*d+2*y-2*g-2*a∨4*R≥2*y-8*g-2*a+m-2)
  (s44:(a%2)=0∨(a%2)=1)
  (s45:y=0∨y=1)
  (s52:(a%2)=1∨a=0∨a≥2)
  (s53:d = -1∨d=0∨d≥1)
  (s55:zd=0∨zd≥1)
  (s61:(a%2)=1∨k=0∨k≥4)
  (s63:2*(o+2*g)≥3*m∨2*R=o+2*g-m-i-a)
  (s70:k=m-2*i∨k≥m-2*i+1)
  (s73:b=0∨m=0∨k≥m-2*i+1)
  (s74:g-zd=v∨g-zd=v+2)
  (s78:R-T-3*v≤4∨R-T-3*v≥8)
  (s79:v ≤ -4∨v≥0)
  (s80:k+2*(a%2)-4*v≤12∨k+2*(a%2)-4*v≥16)
  (s82:pole₀-3*v≤12∨pole₀-3*v≥13) :
  0≤10*k-7*l-pole₀+4*a+9*d-7*o-2*(a%2)+39*i-6*b+10*zd+5*v:=by
 by_contra! bad
 have _hbad : 10*k-7*l-pole₀+4*a+9*d-7*o-2*(a%2)+39*i-6*b+10*zd+5*v ≤ -1 := by clear * - bad; omega
 have _hm1 : a - a % 2 ≤ 2 * (a / 2) := by clear * -; omega
 have _hm2 : 2 * (a / 2) ≤ a - a % 2 := by clear * -; omega
 have _hm3 : (0 : ℤ) ≤ a % 2 := by clear * -; omega
 have _hm4 : a % 2 ≤ 1 := by clear * -; omega
 exact CutSumF._goL 20 6 [H,R,T,a,(a%2),(a / 2),b,d,e,g,i,k,l,m,o,pole₀,v,y,zd,π₀] [(_le (_a (_a (_s (_a (_s (_s (_a (_a (_s (_s (_m 10 (_v 11)) (_m 7 (_v 12))) (_v 15)) (_m 4 (_v 3))) (_m 9 (_v 7))) (_m 7 (_v 14))) (_m 2 (_v 4))) (_m 39 (_v 10))) (_m 6 (_v 6))) (_m 10 (_v 18))) (_m 5 (_v 16))) (_n (-1))),(_le (_v 14) (_a (_m 2 (_v 7)) (_v 17))),(_le (_a (_m 2 (_v 7)) (_v 17)) (_v 14)),(_le (_n 0) (_v 10)),(_le (_v 6) (_v 10)),(_le (_v 10) (_v 8)),(_le (_n 0) (_v 0)),(_le (_a (_v 0) (_v 10)) (_n 1)),(_le (_n 0) (_v 9)),(_le (_g (_v 10)) (_s (_a (_m 2 (_v 14)) (_v 17)) (_v 3))),(_le (_v 12) (_s (_m 2 (_v 15)) (_v 14))),(_le (_s (_s (_g (_v 13)) (_m 2 (_v 10))) (_m 2 (_v 3))) (_m 4 (_v 1))),(_le (_n 0) (_a (_a (_v 2) (_v 11)) (_m 3 (_v 10)))),(_le (_s (_g (_v 19)) (_n 1)) (_m 4 (_v 2))),(_le (_n 0) (_a (_a (_s (_a (_s (_a (_a (_s (_m 2 (_v 11)) (_m 3 (_v 15))) (_v 3)) (_m 2 (_v 7))) (_v 4)) (_m 8 (_v 10))) (_v 6)) (_m 2 (_v 18))) (_v 16))),(_le (_n 0) (_a (_a (_a (_s (_a (_s (_s (_a (_a (_s (_s (_m 10 (_v 11)) (_m 2 (_v 12))) (_m 10 (_v 15))) (_m 3 (_v 3))) (_m 6 (_v 7))) (_m 2 (_v 14))) (_v 4)) (_m 34 (_v 10))) (_m 2 (_v 6))) (_m 4 (_v 18))) (_m 2 (_v 16))) (_v 0))),(_le (_n 0) (_a (_a (_s (_a (_s (_a (_a (_s (_s (_m 3 (_v 11)) (_v 12)) (_m 3 (_v 15))) (_m 2 (_v 3))) (_m 2 (_v 7))) (_m 3 (_v 4))) (_m 13 (_v 10))) (_v 6)) (_m 6 (_v 18))) (_m 3 (_v 16)))),(_le (_n 0) (_a (_a (_s (_a (_s (_a (_a (_s (_m 3 (_v 11)) (_m 5 (_v 15))) (_m 2 (_v 3))) (_m 4 (_v 7))) (_m 2 (_v 4))) (_m 13 (_v 10))) (_m 2 (_v 6))) (_m 7 (_v 18))) (_m 3 (_v 16)))),(_al (_le (_v 19) (_a (_a (_m 2 (_v 13)) (_v 3)) (_m 3 (_v 10)))) (_le (_v 19) (_s (_a (_m 4 (_v 13)) (_m 4 (_v 10))) (_v 8)))),(_al (_le (_v 15) (_n 0)) (_al (_le (_v 15) (_s (_g (_v 18)) (_v 1))) (_le (_v 15) (_s (_g (_v 9)) (_v 2))))),(_al (_le (_s (_s (_a (_m 2 (_v 7)) (_m 2 (_v 17))) (_m 2 (_v 9))) (_m 2 (_v 3))) (_m 2 (_v 1))) (_le (_s (_a (_s (_s (_m 2 (_v 17)) (_m 8 (_v 9))) (_m 2 (_v 3))) (_v 13)) (_n 2)) (_m 4 (_v 1)))),(_al (_bo (_le (_v 4) (_n 0)) (_le (_n 0) (_v 4))) (_bo (_le (_v 4) (_n 1)) (_le (_n 1) (_v 4)))),(_al (_bo (_le (_v 17) (_n 0)) (_le (_n 0) (_v 17))) (_bo (_le (_v 17) (_n 1)) (_le (_n 1) (_v 17)))),(_al (_bo (_le (_v 4) (_n 1)) (_le (_n 1) (_v 4))) (_al (_bo (_le (_v 3) (_n 0)) (_le (_n 0) (_v 3))) (_le (_n 2) (_v 3)))),(_al (_bo (_le (_v 7) (_n (-1))) (_le (_n (-1)) (_v 7))) (_al (_bo (_le (_v 7) (_n 0)) (_le (_n 0) (_v 7))) (_le (_n 1) (_v 7)))),(_al (_bo (_le (_v 18) (_n 0)) (_le (_n 0) (_v 18))) (_le (_n 1) (_v 18))),(_al (_bo (_le (_v 4) (_n 1)) (_le (_n 1) (_v 4))) (_al (_bo (_le (_v 11) (_n 0)) (_le (_n 0) (_v 11))) (_le (_n 4) (_v 11)))),(_al (_le (_m 3 (_v 13)) (_m 2 (_a (_v 14) (_m 2 (_v 9))))) (_bo (_le (_m 2 (_v 1)) (_s (_s (_s (_a (_v 14) (_m 2 (_v 9))) (_v 13)) (_v 10)) (_v 3))) (_le (_s (_s (_s (_a (_v 14) (_m 2 (_v 9))) (_v 13)) (_v 10)) (_v 3)) (_m 2 (_v 1))))),(_al (_bo (_le (_v 11) (_s (_v 13) (_m 2 (_v 10)))) (_le (_s (_v 13) (_m 2 (_v 10))) (_v 11))) (_le (_a (_s (_v 13) (_m 2 (_v 10))) (_n 1)) (_v 11))),(_al (_bo (_le (_v 6) (_n 0)) (_le (_n 0) (_v 6))) (_al (_bo (_le (_v 13) (_n 0)) (_le (_n 0) (_v 13))) (_le (_a (_s (_v 13) (_m 2 (_v 10))) (_n 1)) (_v 11)))),(_al (_bo (_le (_s (_v 9) (_v 18)) (_v 16)) (_le (_v 16) (_s (_v 9) (_v 18)))) (_bo (_le (_s (_v 9) (_v 18)) (_a (_v 16) (_n 2))) (_le (_a (_v 16) (_n 2)) (_s (_v 9) (_v 18))))),(_al (_le (_s (_s (_v 1) (_v 2)) (_m 3 (_v 16))) (_n 4)) (_le (_n 8) (_s (_s (_v 1) (_v 2)) (_m 3 (_v 16))))),(_al (_le (_v 16) (_n (-4))) (_le (_n 0) (_v 16))),(_al (_le (_s (_a (_v 11) (_m 2 (_v 4))) (_m 4 (_v 16))) (_n 12)) (_le (_n 16) (_s (_a (_v 11) (_m 2 (_v 4))) (_m 4 (_v 16))))),(_al (_le (_s (_v 15) (_m 3 (_v 16))) (_n 12)) (_le (_n 13) (_s (_v 15) (_m 3 (_v 16))))),(_le (_s (_v 3) (_v 4)) (_m 2 (_v 5))),(_le (_m 2 (_v 5)) (_s (_v 3) (_v 4))),(_le (_n 0) (_v 4)),(_le (_v 4) (_n 1)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0)),(_le (_n 0) (_n 0))] (_J 28 (_J 29 (_J 19 (_J 21 (_J 26 (_Z 21 42) (_J 26 (_J 22 (_W 0x22d08877ca2a4d22cdb810682d1a888) (_J 30 (_W 0x27d10b343f8a662d4f4d4c7010d664318a4050) (_J 32 (_W 0x8140e8d2041f950b43e7040004c181910888) (_W 0x5ea3b4689fd56c4095b37d1c162f05f1cc4110)))) (_J 22 (_W 0x2442b8b3ca2a4d22cdb810682d1a888) (_W 0x2442b8b3ca2a4d22cdb810682d1a888)))) (_J 22 (_J 30 (_W _h0c) (_W _h0c)) (_J 30 (_W 0x5f8575211c5c808a913e0f4fcc7150a40f92f8e848410) (_J 32 (_W 0x234238b15211d14d6d0ccd247010a41a8b924050) (_W 0xb447289e54189481b100a50b20888))))) (_J 19 (_J 24 (_J 21 (_J 22 (_W _h0d) (_W _h0d)) (_J 22 (_W 0x2519c8d250fdaea021018100) (_W (_x0 _h0d 88 0xb)))) (_J 24 (_J 25 (_J 30 (_W _h0e) (_J 32 (_W 0x424087047) (_W _h0f))) (_J 30 (_W (_x0 _h0e 90 0x4e0ba1806d64c1)) (_J 32 (_W (_x2 _h0e 104 0x1382e87acb3 43 0x3)) (_W (_x0 _h0f 79 0xbc1743df6dd9))))) (_J 25 (_J 30 (_W (_x0 _h0e 89 0x9c3b4300dac0e3)) (_J 32 (_W 0x424087047) (_W (_x0 _h0f 78 0x23077990d3)))) (_J 30 (_W (_x0 _h0e 89 0x9c09ec2412e8e3)) (_W (_x0 _h0e 89 0x9c09ec2412e8e3)))))) (_J 25 (_J 27 (_J 21 (_J 22 (_W _h0g) (_W _h0g)) (_J 22 (_W _h0h) (_W (_x0 _h0g 131 0xb)))) (_J 20 (_J 21 (_J 22 (_J 30 (_W 0x21cd0100404a04c43316c660909542909048) (_J 31 (_W _h0i) (_W _h0j))) (_J 30 (_W 0x10e680802005024083316c662941302911048) (_J 31 (_W _h0i) (_W _h0j)))) (_J 22 (_J 30 (_W _h0k) (_W _h0k)) (_J 30 (_W 0x8467680802005024083316c662941302911048) (_J 31 (_W (_x0 _h0i 110 0x3bb3d8117d824055)) (_W _h0j))))) (_W 0xc43f2828096c00516901485142428a0848))) (_J 21 (_J 30 (_J 27 (_J 22 (_W _h0l) (_W _h0l)) (_J 20 (_J 24 (_W _h0m) (_J 24 (_W _h0m) (_W 0x1e90600c7a2ac183320b6624c0b06913028))) (_W 0x31cd0505012d80ab0071a942428a0848))) (_J 34 (_J 22 (_J 33 (_W 0x29d279c5c732647c9391304a4e37c02534d8050) (_W 0xa942e47c05857564a48f9a91c60192c12538050)) (_J 24 (_W _h0d) (_J 24 (_J 23 (_Z 21 45) (_J 23 (_W 0x4483fec28480d0800f356450868) (_J 33 (_W 0x11623d009d5893763163cc28788f20e28) (_W 0x1a89e540584f08682e8da354383b16828)))) (_J 33 (_W 0x14ccb0bab0a058960e949264628) (_W 0x148288e1016042e34a2a400))))) (_J 20 (_J 22 (_J 23 (_Z 21 44) (_J 23 (_W _h0n) (_J 27 (_W _h0o) (_W _h0p)))) (_J 23 (_Z 21 44) (_J 23 (_J 27 (_W _h0q) (_W 0xa68b21c4742425d52401446204608474888)) (_J 27 (_W _h0o) (_W _h0p))))) (_J 22 (_J 23 (_Z 21 44) (_J 23 (_W _h0n) (_J 27 (_W _h0o) (_W _h0r)))) (_J 23 (_Z 21 44) (_J 23 (_J 27 (_W _h0q) (_W 0x98496746213831a32d6935110294888)) (_J 27 (_W _h0o) (_W _h0r)))))))) (_J 24 (_J 22 (_W 0x2517c8d250fdaea021018100) (_W (_x0 _h0d 90 0x3))) (_J 24 (_J 22 (_W (_x0 _h0d 90 0x3)) (_W (_x0 _h0d 90 0x3))) (_J 20 (_J 22 (_J 27 (_W (_x0 _h0h 126 0x7)) (_J 30 (_W _h0s) (_W (_x0 _h0k 99 0x1c67f8154048bf)))) (_J 27 (_W (_x0 _h0h 126 0x7)) (_J 30 (_W _h0s) (_W _h0s)))) (_J 22 (_J 27 (_W (_x0 _h0h 126 0x7)) (_W 0x10e17fa0a02835200a55014144e905012e868)) (_J 27 (_W (_x0 _h0h 126 0x7)) (_W 0x4185fc8280c690052680148512e428aa848)))))))))) (_J 29 (_J 26 (_J 22 (_J 25 (_J 30 (_W _h0t) (_J 32 (_W 0x424087047) (_W _h0u))) (_J 30 (_W _h0v) (_W 0x31438aef40080127a4ec3d4f1c5b41632c0707a11438531c88a969a4709a38))) (_J 25 (_J 30 (_W _h0t) (_J 32 (_W 0x424087047) (_W _h0u))) (_J 30 (_W _h0v) (_J 32 (_W 0xd447c91a0101a5c5034da8006854248920888) (_W 0x1a88f941014348b8a069b500d4248920888))))) (_J 26 (_J 32 (_J 23 (_J 22 (_J 30 (_W _h0w) (_W 0x314388211de8a78e2a8555761ea78e2da0b196038278e2d908a969a4709a38)) (_J 30 (_W _h0w) (_W _h0w))) (_J 23 (_J 21 (_J 30 (_W _h0x) (_W _h0x)) (_J 30 (_W (_x0 _h0x 139 0x2e0583d3)) (_W (_x0 _h0x 139 0x2e0583d3)))) (_J 22 (_J 30 (_W _h0y) (_W 0x125f2ca5f96258712c39108a960844bace381172e2bf962347097e581172d22b96860cb024e58)) (_J 30 (_W _h0y) (_W 0x1bf1c8bf962584b11790711f7d0671d8eb961c80bf963e908b9692c70ae38))))) (_J 23 (_J 22 (_W 0x71804477a41402abb44f1cdb41b32c071b658a3a4209a38) (_W 0x71804477a41402abb44f1cdb41b32c071b658a3a4209a38)) (_J 23 (_W 0x933551e0d23606d10aad1320ce3b13f2d192631dd50) (_J 22 (_W 0x85e347a41402abb44f1cdb41b32c071b658a3a4209a38) (_J 25 (_W 0x45fcb15efc752c2588bc8388fbe8338ec75cb0e47e908b9692c70ae38) (_W 0x8757a51112909e392a08d85a750e916564888090)))))) (_W 0x4010b70b))) (_Z 28 29))) (_J 19 (_J 21 (_J 23 (_Z 21 40) (_J 23 (_J 26 (_Z 21 41) (_J 26 (_J 30 (_W _h0z) (_W _h0z)) (_J 30 (_W (_x0 _h0z 74 0x1a706b)) (_W (_x0 _h0z 74 0x1a706b))))) (_J 22 (_J 26 (_Z 21 41) (_J 26 (_W _h0A) (_W (_x0 _h0A 119 0x140f163d)))) (_J 26 (_Z 21 41) (_J 26 (_W _h0A) (_W (_x0 _h0A 119 0x140f163d))))))) (_J 30 (_J 22 (_W _h0B) (_W _h0B)) (_J 22 (_W 0xae0e23a907ffc808a907a11d052cb00c148290e1c8e68eb48710) (_J 32 (_W 0x11ac2c5483f8a6b686669238085200c2251924050) (_W 0x16e289e54189481b100a50b20888))))) (_J 19 (_J 24 (_J 21 (_J 22 (_W 0x2519da4a1fb5d404a0a44100) (_J 25 (_J 26 (_Z 21 43) (_J 26 (_W 0x188ec0a11cad589d20a254348a19866650d068) (_W _h0C))) (_J 26 (_Z 21 42) (_J 26 (_W (_x0 _h0C 106 0x280000018a1)) (_W (_x0 _h0C 106 0xbc0f87bc8a1)))))) (_J 22 (_W 0x251fda4a1fb5d404a0a44100) (_W 0x251fda4a1fb5d404a0a44100))) (_J 24 (_J 25 (_J 30 (_W (_x0 _h0e 93 0x30d74ec1)) (_J 32 (_W 0x424087047) (_W (_x0 _h0f 83 0xe28f61)))) (_J 30 (_W (_x0 _h0e 90 0x4e0bb9ebca1cc1)) (_J 32 (_W 0x22d8e8bd1088f96d1d410ec5e8351b06aa8) (_W (_x0 _h0f 79 0xbc17a1501dd9))))) (_J 25 (_J 30 (_W (_x0 _h0e 89 0x9c3b73d79430e3)) (_J 32 (_W 0x424087047) (_W (_x0 _h0f 78 0x178f742a030d3)))) (_J 30 (_W (_x0 _h0e 89 0x9d03565392e8e3)) (_W (_x0 _h0e 89 0x9d03565392e8e3)))))) (_J 18 (_J 22 (_J 21 (_J 30 (_W _h0D) (_J 32 (_W _h0E) (_W _h0F))) (_W 0x4e85f02a4c9e834811020d054648143d03a0745290d0c8)) (_J 26 (_J 30 (_W (_x0 _h0D 181 0x4d1f9)) (_J 32 (_W (_x0 _h0E 178 0x470cb)) (_W (_x0 _h0F 158 0x278fd0ab)))) (_J 26 (_J 21 (_J 30 (_W 0x22492b0d192abc9bc706c0693503605462c700c1fc77548c8150) (_J 32 (_W 0x4492545a3b464aaf25f1c1b3ea06c1262c700c27c77548c8150) (_W 0x6da2147aa04e2ad89f4b62a63809921244c924050))) (_W _h0G)) (_W (_x0 _h0G 164 0x8cb3943))))) (_J 21 (_J 23 (_Z 21 40) (_J 23 (_J 20 (_J 22 (_J 27 (_W _h0H) (_W _h0I)) (_J 27 (_J 30 (_W _h0J) (_W _h0K)) (_W _h0I))) (_J 22 (_J 27 (_W _h0H) (_W _h0L)) (_J 27 (_J 30 (_W _h0J) (_W _h0K)) (_W _h0L)))) (_J 20 (_J 22 (_J 27 (_W (_x0 _h0H 186 0xaaa24877d4ed629)) (_J 30 (_W _h0M) (_W _h0M))) (_J 27 (_W (_x0 _h0H 186 0xaaa24877d4ed629)) (_J 30 (_W _h0M) (_W _h0M)))) (_J 22 (_J 27 (_W (_x0 _h0H 186 0xaaa24877d4ed629)) (_W _h0N)) (_J 27 (_W (_x0 _h0H 186 0xaaa24877d4ed629)) (_W _h0N)))))) (_J 20 (_J 22 (_J 27 (_W _h0O) (_J 30 (_W (_x0 _h0M 191 0xe589)) (_W (_x0 _h0M 191 0xe589)))) (_J 27 (_W _h0O) (_J 30 (_W (_x0 _h0M 191 0xe589)) (_W (_x0 _h0M 191 0xe589))))) (_J 22 (_J 27 (_W _h0O) (_W (_x0 _h0O 41 0xa4e541e505a5004082e903))) (_J 27 (_W _h0O) (_W (_x0 _h0O 41 0xa4e541e505a5004082e903)))))))))) 39 ⟨_hbad,(le_of_eq s0),(ge_of_eq s0),s1,s2,s4,s6,s7,s11,s21,s23,s25,s26,s28,s31,s32,s33,s34,s36,s37,s43,((s44).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (⟨le_of_eq _h, ge_of_eq _h⟩))),((s45).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (⟨le_of_eq _h, ge_of_eq _h⟩))),((s52).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (((_h).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (_h)))))),((s53).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (((_h).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (_h)))))),((s55).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (_h))),((s61).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (((_h).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (_h)))))),((s63).elim (fun _h => Or.inl (_h)) (fun _h => Or.inr (⟨le_of_eq _h, ge_of_eq _h⟩))),((s70).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (_h))),((s73).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (((_h).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (_h)))))),((s74).elim (fun _h => Or.inl (⟨le_of_eq _h, ge_of_eq _h⟩)) (fun _h => Or.inr (⟨le_of_eq _h, ge_of_eq _h⟩))),s78,s79,s80,s82,_hm1,_hm2,_hm3,_hm4,(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ)),(le_refl (0 : ℤ))⟩
  (by decide +kernel)
end ucs
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
