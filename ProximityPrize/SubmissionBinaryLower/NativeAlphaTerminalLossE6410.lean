import ProximityPrize.SubmissionBinaryLower.LightIdentity54
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
private def KB (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def MH (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def O5 (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def Qt (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def oU:=0x910722e501805b9452a64899440307f111910fdc8651
private def kY:=0x488b9406016e514a992265100ca2a4445c447511c651
private def iZ:=0x5a83917264c1f824394265955447aac1f83f0a015029134720ee39
private def oJ:=0x2d45c99307e090e5099655511eab07e5450280530a64d15c70ee39
private def rZ:=0x2d54c827258e72ac502e00726644a6c02a0508eee39
private def jY:=0x3f5628674b8e5dc7aae3882296390c507f1c0ea1d08fde39
private def oK:=0x56470e63dc21cc008248efaf089b05b1d428fb983f4b1c258e62470445496101132d2d8e00e639
private def tY:=0xd506d1cd58e55c72ac221b4797c95c7ba4d2958ab8e133481142229d6639
private def yG:=0x16a2963c32096963ccab140b801c999102b8f0d80530a11e8c70ee39
private def yH:=0x5ac71c639971db90671c0517232e3cb31ee78e5c9db0671eb911e0d51a9258f38c702ce59
private def qY:=0x5ac732e3b720ce380a2e465c79663dcf1cb93b60ce3a1072d3911e0d4da9a58f07acb02ce59
private def zI:=0x5a8258f0c824258f1c96558a2e4d5819172aac02a0508eee39
private def _hc:=0x8116d1dcb8e12470943822b2c3ae11ca316b1cca8ec4bcb49439971c328f12c73423908b2425e58491c8a1961ac73105e659
private def yF:=0x48804690ca8120c7480d4b031e96b06124818c445c447551c651
private def _he:=0xa52611cc98e58c727c2234a250e98c73d2d4689d523e2c638629446c9112aa4d6386a211f639
private def _hf:=0x9107a011940342418e901a96060043b4b98310611910fde8651
private def _hg:=0xbb08a314cc8390488aa64b2915a58f4c8390ee1489a0508a0ee39
private def _hh:=0x2ec62999072091154c96522b4b1e990723742f8532681418c70ee39
private def _hi:=0x2ec15c72ae38571d8d04c571e6522b5a514c68770a6561415c70ee39
private def _hj:=0x2ec55c70ae3b1a098ae3cca456b4a298d1631c5f0a856142ec70ee39
private def _hk:=0x2e838a91dcb05e1c050a91cb93541d598ebaef472e412c75c417874ba397244d9a83f6a22ce59
private def _hl:=0xba0e16a4d00a0b5468738e6cc75d6be38da2e63b9a0fd6b353eb6a22ce59
private def _hm:=0xbb01a0ee381a8990e38cbca19258347aab98e2f8542661436c70ee39
private def _hn:=0x2ec28c709638771c258e868a4cf2c31c393ca4580c278579e00c1f8525281428c70ee39
private def _ho:=0xbb04b1c3b8e12c743452679618e1c9e522c0613dabc773c01b05352814054cb0ee39
private def _hp:=0x264e24772e38a207c238f9511ea6a344e5c747c58847b22ca382252e38a24d6386a211f639
private def _hq:=0x33d21c71b4228056ea4de3aeb571dc38e0e8c514a17da9438e2da3502a02ce59
private def _hr:=0x468251102a21604038041151091491a4845232c3a260913a5151334868a51
private def _hs:=0x5d8ab8e15c7634124c92b8f32915ad61a26418c76641f853266142ec70ee39
private def _ht:=0x7e86d8e3a8778e3aa64a60e84ccb0c4ddc7005a283f4c1e260e4e89d43a4bd36c71de39
private def _hu:=0xfd01132c3d8e25c70f63b8a193dc844cb1a4ddc7cae38a8ee915bb8551d43a5dd044cb1de39
private def _hv:=0x2e83d8a0b6380a3156bc73663aebb71cc53320b63a7b1dc5032cd4d3876d434c702ce59
private def _hw:=0xac8e07e4b02765812b2c09d97008cc8e899cb13a3b951c536b613238bf3238964a5149310f07e4b025659
private def _hx:=0xac8e04ecb02565813b2e011991d13396274772a38a6d6c26470fc85cb73238964a4d49b10f1044b025659
private def _hy:=0xba0e6bc715e3a8a0b6380a314abc79663aebb71cc53320b63a12b2dc5032cd4d3876d408ccb02ce59
private def _hz:=0x7e8750ef1c754c94c1d09996189bb8e00b4507e9838f31da60e4e89d33a6bd073cb1de39
private def _hA:=0x1762963c1a09096382c7201472915ad0689e8346a80532946a141f8500a0ee39
private def _hB:=0xa68902aa04038040142b022923490b0708e34468a10898a02154868951
private def _hC:=0x2963d5d1c298e609c102e010d23d2e504468ed282c5c33e128a820e63ada090a639
private def _hD:=0x46b0102a21604038041114b144a48d2422981d528688913a5151134868a51
private def _hE:=0x1220f4023280604832d203520fc18f4b5834063131910fde8651
private def _hF:=0x488046500c09065a406a41f831e96b06124c18c4c5c447551c651
private def _hG:=0xd30e53c736e38ab1c418e1a8278f77c742c65a46620e5b16f2d418e6dc707556c7cd63916f2c480edac7286e59
private def _hH:=0x1671c6d8e4484b33a38e88a01436c7af43aa61d75ab8ed094519d1c66a70f9a8a146a22ce59
private def _hI:=0x5da8d049326ae39ca456b5468993320fc291340a2ee39
private def _hJ:=0x18f1c09796460cb7042480d1601c0c1973bc7cb6399272463876c0395b1c4d49a56d44bcb03be59
private def _hK:=0x3f43a8099963bc799298381332c313771c0168ac9838f31d260e4e81d33a6bd473cb1de39
private def _hL:=0x1b2010e638711daf0894e0e6381ac8fb882d45e29c214749c5881132269d7e4716639
private def _hM:=0x3f436c71d404ccb1de3cc94c1c09996189bb8e00b4564c1da60e4e81d43a4bd76c71de39
private def _hN:=0x5a8278e121dc709892ac1ec7017941f9902ab4cd589900a814bb53c70ee39
private def _hO:=0x5a8243b8e13125583d8e02f283f320556982d8e9589900a614fb6ac70ee39
private def _hP:=0xbb2571e0d048571dc52ca456b46291901a3154ca8532b0a2ee39
private def _hQ:=0xbb0771ea43b8ef296522c1a0963a32496385a8e54299330a2ee39
private def _hR:=0x16a2963c320924c12c7995a2a0503224c12c744c4280540a44d65c70ee39
private def _hS:=0xba0e16a4d00a0b43090d0e71cd98ebad7c71b5268e13c22b55a94f46a22ce59
private def _hT:=0x16c1c398e709e104e004254769cb089b0260b63ac2a9c2bc48e9493b11132d538e00e639
private def _hU:=0x18b8a492946494847498a01c0d9c534902015028e504c1a2ee39
private def _hV:=0x18b4a49394249483fca4a00c05964453c90a015028e555a2ee39
private def _hW:=0x2d452c78641212c76e4b2b454260ac0c90550a014c284f0a0ee39
private def _hX:=0x18b32498649484fc88a26c8c845536015028e551a2ee39
private def _hY:=0xad54a0145cab38fae83932603c128b904b1db916a0d51a8cb8f65c722ce59
private def _hZ:=0xfd07b1c4b8e1ec7714327b808996349bb8f95c7151dd22909596fb8549d33a7dd48fcb1de39
private def AWq:=0xbb0571cbb8ec68a4a90771e652289f94a5148e68520661455c70ee39
private def AVL:=0xbb1771d8d149520ee3cca4513f2948318ed48e6053066146ec70ee39
private def AVM:=0x16a2ee3b32292641dc7994278d23646415c76644d80530a13e8c70ee39
private def AV6:=0x5a83927244c1f824393265959447aac1f8470a015029135720ee39
private def AXp:=0x48939406010e4c99296320a51380308e5c232227e51
private def AbW:=0xd90fb1c448e29471123a4215112963812f2c773591f090120963cae4b1d114225457ec716639
private def Adl:=0xd90891c528e22474842a2252c7025e58ee6b23e1202412c795421a5b4b1d113227454824b16639
private def AbX:=0xd90731c04388e02d7844a70731c0d647dc416aaf14e89c5881142249d5cc716639
private def Abk:=0x1220e501804393264a58c8013a0314ec5c232227e51
private def AdG:=0x16a09639771d99149320ee3cca13c691b2328644d80540a11d2c70ee39
private def Afu:=0x529308eaa89f088d26943a631cf5351a27542889f2620fec9112aa4d6386a411f639
private def AhW:=0x3545b47492ac221b4777c95c7da4d2228ab212a440899124e0216639
private def Abl:=0x7e84b8e7ac7811938c3ac78ee3e488211502598798c6481d43a43d65c71de39
private def AhX:=0x7e8f58f0232718758f1dc7c910422a04b30e2bc778c6481d33a63d451cb1de39
private def Aes:=0x6a8368e8255844368eef92b8fb49a4431562109a4c08a111487f6639
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open ProximityPrize.SubmissionBinaryLower.CutSumF
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
def ZR.u4o:ZR->ℤ
 | .three=> -13
 | .one=>28
 | .zero=>30
 | _=>0
private theorem PL
  (a h o g g1 yd zd P wp m yy zz e2 th k kr XC R fw x Vv sc ep pb:ℤ)
  (ha:0<=a) (hh:0<=h) (ho:0<=o) (hg:0<=g) (Mo:0<=g1)
  (hyd:0<=yd) (hzd:0<=zd) (hP:0<=P) (hwp:0<=wp) (hm:0<=m) (Md:m<=2*th)
  (hyy:yy=0\/yy=1) (hff:a+h=2*o+yy) (hsf:o=2*e2+zz) (hwr:th=o+2*g)
  (hep:2*ep-m=0\/2*ep-m=1) (hdl:2*ep<=k)
  (hsc:(2*m<=th/\XC<=0)\/(th<=2*m/\XC<=2*m-th))
  (hpe:(ep<=th-m/\ep<=a+2*R)\/th-m-a=2*R)
  (hmp:g-R-pb<=P)
  (hpb:(th-ep-h<=0/\pb=0)\/(0<=th-ep-h/\2*pb-(th-ep-h)=0)\/(0<=th-ep-h/\2*pb-(th-ep-h)=1))
  (hcf:P=e2+2*wp)
  (hcr:(wp=g+zd/\g+zd<=g1+yd)\/(wp=g1+yd/\g1+yd<=g+zd)\/(g+zd=g1+yd/\g+zd<=wp))
  (Clg:fw=wp+(R-g1)) (Ln:k=2*kr)
  (CMi:XC= -(o+2*fw)) (LP:x=e2+wp) (Lg:Vv=kr-2*x)
  (LR:sc=k+R-g1)
  (chg H az:ℤ) (hH:16<=H) (DeP:0<=chg) (Lx:g1-H<=chg)
  (Bur:4*az=zd+4*x+3*Vv-sc-zz)
  (MT:(g1=0/\zz=0)\/(g1=0/\zz=1)\/(g1=H/\zd=0/\zz=0)\/(2*H<=g1/\zd=0/\zz=0))
  (Mc:16*az<=5*H\/6*H<=16*az):
  11*(g1-R)<=3*k+30*x+6*zz+3*chg+(0):=by
 suffices BDu:11*(g1-R)-(3*k+30*x+6*zz+3*chg)<=0 by linarith only[BDu]
 have N0:0<=yy:=by rcases hyy with h | h<;>omega
 have MZ:yy<=1:=by rcases hyy with h | h<;>omega
 have DeS:0<=2*ep-m:=by rcases hep with h | h<;>omega
 have DeT:2*ep-m<=1:=by rcases hep with h | h<;>omega
 by_contra! _bad
 let K3:=_W 0x48a8300e722a54c913288060fe2232223e51
 let K2:=_W 0x10a07f0470e7
 let K4:=_W 0x24c234191b22f8312b0600cca0b0a41b291
 let K5:=_W oU
 let K6:=_W kY
 let K8:=_W 0xad00d3249a641689909f144d91908a86c02a0518acee39
 let K9:=_W 0x6280b53241852340a4a2399532094e223224cb651
 let L5:=_W 0xe5810e802015d5d4554a91302a404401011d40c23224ab651
 let L6:=_W 0x24cfc81902a11a156d5e92f0f245490871322045088f9032b6639
 let L7:=_W iZ
 let Kj:=_W oJ
 let L8:=_W (KB oU 142 0x1222a0400807)
 let K7:=_W (KB kY 152 0x244140807)
 let L9:=_W 0x2da3846b14b34b86d12e06c23ab8f2282b8e249c903a87455c7dde39
 let LC:=_W 0x5ab1904e4b1ce558a0645c900c905436014c28470a0ee39
 let LI:=_W 0x5c80dc983008720fc1a99588066e4e2232223e51
 let LL:=_W rZ
 let Ls:=_W 0x5cc7090fd784605c472b57882d55e616c408a1108f6639
 let Lo:=_W jY
 let Lq:=_W 0x2441f8300e722a54c913288060fe2232223e51
 let Lw:=_W 0xb9003f0601ce441a99588060fe2232223e51
 let M5:=_W 0xac8e248095963f474b40d80115a2256583672a3d924aa3b362b40424b4b46482935211c7d4b025659
 let M8:=_W oK
 let M9:=_W 0xab8e119390722e44a12dc845149645b922ba261402a05172cee39
 let MM:=_W 0x1651c3b5ca034728693f2e86611ddc791415c70e40695903a8745dc7dde39
 let MN:=_W tY
 let MP:=_W (KB tY 211 0x20001)
 let Mr:=_W (KB iZ 181 0x1801)
 let Mx:=_W (KB oJ 191 0x1801)
 let N9:=_W 0x16a096394b1e1904b4b1e6558a05c00e4cc894d80540a0fd2c70ee39
 let NL:=_W yG
 let Nn:=_W 0x3f425c732e38971dc50cb971e3b8f55c710452c7218a0fe381d43a0fe5c71de39
 let Nr:=_W 0x2d452c78641212c78e4b2ac54260ac0c90540a014c28470a0ee39
 let Nt:=_W 0x5c809ca03008720fc1a99588066e4e2232223e51
 exact AMY 24 6 [H,P,R,Vv,a,az,chg,e2,ep,fw,g,g1,h,k,kr,XC,m,o,pb,sc,th,wp,x,yd,yy,zd,zz] [(LF Aqy (_a SQ ATe)),(LF (_a SQ ATe) Aqy),(LF (_n 16) OX),(LF AW1 (_s (_a ADV Os) Xw)),(LF (_s (_a ADV Os) Xw) AW1),(LF OK (_s AKP (_m 2 Aqy))),(LF (_s AKP (_m 2 Aqy)) OK),(_p QN),(LF OB (_a SQ (_m 2 ATe))),(LF (_a SQ (_m 2 ATe)) OB),(_p QX),(LF (_s Xw OX) QX),(OM (oG (oG (LF ATe (_a Xr AZ3)) (LF (_a Xr AZ3) ATe)) (LF (_a Xr AZ3) (_a Xw AhZ))) (OM (oG (oG (LF ATe (_a Xw AhZ)) (LF (_a Xw AhZ) ATe)) (LF (_a Xw AhZ) (_a Xr AZ3))) (oG (oG (LF (_a Xr AZ3) (_a Xw AhZ)) (LF (_a Xw AhZ) (_a Xr AZ3))) (LF (_a Xr AZ3) ATe)))),(LF ADV (_m 2 AKP)),(LF (_m 2 AKP) ADV),(LF (_m 2 Rw) ADV),(_p (_s (_m 2 Rw) AIy)),(LF (_s (_m 2 Rw) AIy) (_n 1)),(LF (_a QN lA) (_a (_m 2 AMz) A2W)),(LF (_a (_m 2 AMz) A2W) (_a QN lA)),(_p Xr),(OM (oG (oG (LF Xw (_n 0)) (LF (_n 0) Xw)) (oG (LF Aqg (_n 0)) (LF (_n 0) Aqg))) (OM (oG (oG (LF Xw (_n 0)) (LF (_n 0) Xw)) (oG (LF Aqg (_n 1)) (LF (_n 1) Aqg))) (OM (oG (oG (LF Xw OX) (LF OX Xw)) (oG (oG (LF AZ3 (_n 0)) (LF (_n 0) AZ3)) (oG (LF Aqg (_n 0)) (LF (_n 0) Aqg)))) (oG (LF (_m 2 OX) Xw) (oG (oG (LF AZ3 (_n 0)) (LF (_n 0) AZ3)) (oG (LF Aqg (_n 0)) (LF (_n 0) Aqg))))))),(_p lA),(LF AHv (_g (_a AMz (_m 2 UC)))),(LF (_g (_a AMz (_m 2 UC))) AHv),(_p AIy),(LF AIy (_m 2 ANL)),(LF (_s (_s Xr Os) ANp) OB),(_p AMz),(OM (oG (LF (_s (_s ANL Rw) lA) (_n 0)) (oG (LF ANp (_n 0)) (LF (_n 0) ANp))) (OM (oG (_p (_s (_s ANL Rw) lA)) (oG (LF (_s (_m 2 ANp) (_s (_s ANL Rw) lA)) (_n 0)) (LF (_n 0) (_s (_m 2 ANp) (_s (_s ANL Rw) lA))))) (oG (_p (_s (_s ANL Rw) lA)) (oG (LF (_s (_m 2 ANp) (_s (_s ANL Rw) lA)) (_n 1)) (LF (_n 1) (_s (_m 2 ANp) (_s (_s ANL Rw) lA))))))),(OM (oG (LF Rw (_s ANL AIy)) (LF Rw (_a QN (_m 2 Os)))) (oG (LF (_s (_s ANL AIy) QN) (_m 2 Os)) (LF (_m 2 Os) (_s (_s ANL AIy) QN)))),(LF UC (_a ATe (_s Os Xw))),(LF (_a ATe (_s Os Xw)) UC),(LF (_m 4 Qh) (_s (_s (_a (_a AZ3 (_m 4 Aqy)) (_m 3 OK)) AW1) Aqg)),(LF (_s (_s (_a (_a AZ3 (_m 4 Aqy)) (_m 3 OK)) AW1) Aqg) (_m 4 Qh)),(OM (LF (_m 16 Qh) (_m 5 OX)) (LF (_m 6 OX) (_m 16 Qh))),(OM (oG (LF (_m 2 AIy) ANL) (LF AHv (_n 0))) (oG (LF ANL (_m 2 AIy)) (LF AHv (_s (_m 2 AIy) ANL)))),(LF AMz (_a (_m 2 SQ) Aqg)),(LF (_a (_m 2 SQ) Aqg) AMz),(_p ATe),(LF ANL (_a AMz (_m 2 Xr))),(LF (_a AMz (_m 2 Xr)) ANL),(_p AhZ),(_p A2W),(LF A2W (_n 1)),(_p AZ3),(_lt (_n 0) (_s (_m 11 (_s Xw Os)) (_a (_a (_a (_m 3 ADV) (_m 30 Aqy)) (_m 6 Aqg)) (_m 3 QX)))),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0))] (_J 36 (_J 30 (_J 29 (_J 12 (_J 21 K3 (_J 21 (_C 7 (-1) K2 K4) (_J 21 Lq (_W 0x2d452c78641212c78e4b2ac50729dc0c905456014c28470a0ee39)))) (_J 12 (_J 21 K3 (_J 21 (_C 7 (-1) K2 K4) (_J 21 K5 K6))) (_J 21 K3 (_J 21 (_C 7 (-1) K2 K4) (_J 21 L8 K7))))) (_J 29 (_J 12 (_J 21 K3 (_J 21 (_C 7 (-1) K2 Lw) (_J 21 Lq Nr))) (_J 12 (_J 21 (_W 0x1620963a72311969639724a23d0a4e412c730c225cac303a87452c7dde39) (_J 21 (_C 7 (-1) K2 K8) (_J 21 K5 K6))) (_J 21 K3 (_J 21 (_C 7 (-1) K2 LI) (_J 21 L8 K7))))) (_J 12 (_J 21 K3 (_J 21 (_C 7 (-1) K2 Nt) (_J 21 Lq Nr))) (_J 12 (_J 21 K3 (_J 21 (_C 7 (-1) K2 Lw) (_J 21 K5 K6))) (_J 21 K3 (_J 21 (_C 7 (-1) K2 LI) (_J 21 L8 K7))))))) (_J 29 (_J 12 (_J 21 K3 (_J 21 (_C 7 (-1) K2 K4) (_J 21 L7 Kj))) (_J 12 (_J 21 K3 (_J 21 (_C 7 (-1) K2 K4) (_J 21 (_W yH) (_W qY)))) (_J 21 K3 (_J 21 (_C 7 (-1) K2 K4) (_J 21 (_W (KB yH 239 0x16b1cc4005d0020001)) (_W (KB qY 264 0xb58e3f0020001))))))) (_J 29 (_J 12 (_J 21 (_W zI) (_J 21 (_C 7 (-1) K2 K8) (_J 21 L7 Kj))) (_J 12 (_J 21 K3 (_J 21 (_C 7 (-1) K2 K8) (_J 21 K5 K6))) (_J 21 (_W (KB zI 170 0x20007)) (_J 21 (_C 7 (-1) K2 K8) (_J 21 Mr Mx))))) (_J 12 (_J 21 K3 (_J 21 (_C 7 (-1) K2 Nt) (_J 21 L7 Kj))) (_J 12 (_J 21 K3 (_J 21 (_C 7 (-1) K2 Lw) (_J 21 K5 K6))) (_J 21 K3 (_J 21 (_C 7 (-1) K2 LI) (_J 21 Mr Mx)))))))) (_J 30 (_J 29 (_J 12 (_J 21 Lo (_J 21 (_C 7 (-1) K2 K9) (_J 21 (_W (KB rZ 58 0x16aba9fa2eecedee074439ae549fd0d)) LC))) (_J 12 (_J 21 (_W 0xb104b1d258e6232d2c78a23d0a496384b1c140b08b4b1d9d03a87452c7dde39) (_J 21 (_C 7 (-1) K2 K9) (_J 21 (_W 0x5a8258e52c786412d2c79956281917240320fcd80540a0fd2c70ee39) (_W (Qt yG 5 3 0x70b8e980355a6ebd8a32482cf026d29))))) (_J 21 Lo (_J 21 (_C 7 (-1) K2 M9) (_J 21 (_W 0x7e80b59634c7038658ef1d451c9701c8e1961a476ee3ea8701c57701c549d43a5dd05acb1de39) (_W 0x7e8698e070cb1de3a8a392e0391c32c348eddc7d50e0387e3065a701c549d33a7dd0bbcb1de39)))))) (_J 29 (_J 12 (_J 21 Lo (_J 21 (_C 7 (-1) K2 L9) (_J 21 (_W (KB rZ 159 0x2d1b5)) LC))) (_J 12 (_J 21 (_W (KB jY 142 0x32e38fa121e90000a0005)) (_J 21 (_C 7 (-1) K2 L9) (_J 21 N9 NL))) (_J 21 (_W (O5 rZ 2 0 0x70b8e980157dc082112b556dd)) (_J 21 (_C 7 (-1) K2 L9) (_J 21 Nn M5))))) (_J 12 (_J 21 LL (_J 21 (_C 7 (-1) K2 Ls) (_J 21 (_W (MH rZ 158 0x5a8b03 20 0x38001)) LC))) (_J 12 (_J 21 LL (_J 21 (_C 7 (-1) K2 Ls) (_J 21 N9 NL))) (_J 21 LL (_J 21 (_C 7 (-1) K2 Ls) (_J 21 Nn M5))))))) (_J 29 (_J 12 (_J 21 L6 (_J 21 (_C 7 (-1) K2 K9) (_J 21 (_J 35 M8 (_W 0x353f4f24713c288055641d4b0e488fd1631de48e298d12eacd63a6a592389e3ae38fa2903ee59)) (_W 0x33d1d4716c348055c64f03d7b1dba8e178e924a8d41a9b52751c5b42a02ce59)))) (_J 12 (_J 21 L6 (_J 21 (_C 7 (-1) K2 K9) (_J 21 (_W 0x128020b4568a90490b5a03160d0fc68290af111912a413008651) (_W 0x250b4568a90490b5a03160d0fc68295029111912a4130a8651)))) (_J 21 L6 (_J 21 (_C 7 (-1) K2 M9) (_J 21 (_W 0x2d413c7090f638771e24ab17b1c05e56320748c9d5ab20a814bb13c70ee39) (_W 0x2d4121ec70ee3c49562f6380bcac640e9193a85b1d2b20a614fb2ac70ee39)))))) (_J 29 (_J 12 (_J 21 L5 (_J 21 (_C 7 (-1) K2 MM) (_J 21 (_J 35 M8 (_W _hc)) (_W 0xcf4c616c348055c64f03d7b1cd4ba8eb48f104a9dc1a9b52751c5b42a02ce59)))) (_J 12 (_J 21 L5 (_J 21 (_C 7 (-1) K2 MM) (_J 21 (_W 0xc50771c4908b1c491025126c6e4701cd3c7c6c6581545e66c4d8114222555dc716639) (_W 0x244023280604831d20352c0c008769709240c41845c447551c651)))) (_J 21 L5 (_J 21 (_C 7 (-1) K2 (_W 0x17200d408740100aeaea29532a404401011d40c23224ab651)) (_J 21 (_W 0x1220f40234865409063a406a5818f4b5833063111910fde8651) (_W yF)))))) (_C 18 0 (_W 0x1080a70ef) (_J 12 (_J 21 MN (_J 21 MN (_J 21 (_J 35 (_W 0x2440a884e4a40100e010450424520692160e29a340489d28a02134868a51) (_W _he)) (_W 0x1aa2da3b0956110da3cbe4ae3dd22aa394a562ae38129a40899124d0216639)))) (_J 12 (_J 21 (_W 0x1a65246289b0cd2e0da39621ec92b61048d8c50829240ea1d182dde39) (_J 21 (_C 7 (-1) (_W 0x10a0870470e7) (_W 0x2da384c923144d8669706d1cc55927048d8c50829240ea1d182dde39)) (_J 21 (_W _hf) (_W (KB yF 165 0x20c8272d659))))) (_J 21 MP (_J 21 MP (_J 21 (_W (KB _hf 157 0x20c9d504e5acb)) (_W (KB yF 165 0x1)))))))))))) 47 ⟨(LP).le,(LP).ge,hH,(LR).le,(LR).ge,(Lg).le,(Lg).ge,ha,(hcf).le,(hcf).ge,DeP,Lx,(hcr).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩)),(Ln).le,(Ln).ge,hdl,DeS,DeT,(hff).le,(hff).ge,hg,(MT).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,⟨⟨(((_x).2).1).le,(((_x).2).1).ge⟩,⟨(((_x).2).2).le,(((_x).2).2).ge⟩⟩⟩) (fun _x=>⟨(_x).1,⟨⟨(((_x).2).1).le,(((_x).2).1).ge⟩,⟨(((_x).2).2).le,(((_x).2).2).ge⟩⟩⟩))),hh,(CMi).le,(CMi).ge,hm,Md,hmp,ho,(hpb).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩)),(hpe).imp (fun _x=>_x) (fun _x=>⟨(_x).le,(_x).ge⟩),(Clg).le,(Clg).ge,(Bur).le,(Bur).ge,Mc,hsc,(hsf).le,(hsf).ge,hwp,(hwr).le,(hwr).ge,hyd,N0,MZ,hzd,_bad,(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ))⟩
   (by decide+kernel)
private theorem PR
  (a h o g g1 yd zd P wp m yy zz e2 th k kr XC R fw x Vv sc ep pb:ℤ)
  (ha:a=0) (hh:0<=h) (ho:0<=o) (hg:0<=g) (Mo:0<=g1)
  (hyd:0<=yd) (hzd:0<=zd) (hP:0<=P) (hwp:0<=wp) (hm:0<=m) (Md:m<=2*th)
  (hyy:yy=0\/yy=1) (hff:a+h=2*o+yy) (hsf:o=2*e2+zz) (hwr:th=o+2*g)
  (hep:2*ep-m=0\/2*ep-m=1) (hdl:2*ep<=k)
  (hsc:(2*m<=th/\XC<=0)\/(th<=2*m/\XC<=2*m-th))
  (hpe:(ep<=th-m/\ep<=a+2*R)\/th-m-a=2*R)
  (hmp:g-R-pb<=P)
  (hpb:(th-ep-h<=0/\pb=0)\/(0<=th-ep-h/\2*pb-(th-ep-h)=0)\/(0<=th-ep-h/\2*pb-(th-ep-h)=1))
  (hcf:P=e2+2*wp)
  (hcr:(wp=g+zd/\g+zd<=g1+yd)\/(wp=g1+yd/\g1+yd<=g+zd)\/(g+zd=g1+yd/\g+zd<=wp))
  (Clg:fw=wp+(R-g1)) (Ln:k=2*kr)
  (CMi:XC= -(o+2*fw)) (LP:x=e2+wp) (Lg:Vv=kr-2*x)
  (LR:sc=k+R-g1)
  (Bv9:0<=a+zz+4*sc)
  (chg H az:ℤ) (hH:16<=H) (DeP:0<=chg) (Lx:g1-H<=chg)
  (Bur:4*az=zd+4*x+3*Vv-sc-zz)
  (MT:(g1=0/\zz=0)\/(g1=H/\zd=0/\zz=1)\/(2*H<=g1/\zd=0/\zz=1))
  (Mc:16*az<=5*H\/6*H<=16*az):
  11*(g1-R)<=3*k+30*x+6*zz+3*chg+(0):=by
 suffices BDu:11*(g1-R)-(3*k+30*x+6*zz+3*chg)<=0 by linarith only[BDu]
 have N0:0<=yy:=by rcases hyy with h | h<;>omega
 have MZ:yy<=1:=by rcases hyy with h | h<;>omega
 have DeS:0<=2*ep-m:=by rcases hep with h | h<;>omega
 have DeT:2*ep-m<=1:=by rcases hep with h | h<;>omega
 by_contra! _bad
 let K3:=_W 0xb60f8283f1672cd98e89b46cc72b4dfc7ab456a353de6922ce59
 let K2:=_W 0x176a34121fab8e72915ad28a6343b8532b0a2ee39
 let K4:=_W 0xb60e459cb02ce5c0a82ce5cb31d1368d98e56988597568ad36a9bcd207ccb02ce59
 let K5:=_W (MH oK 127 0x900ca80b6204420c8915d16e29903f8bde02318850e77 60 0x1)
 let K6:=_W _hg
 let K8:=_W _hh
 let K9:=_W 0xbb0671c0d0771c0d44c871c65e50c92c1a3d44b8532661419c70ee39
 let L5:=_W _hi
 let L6:=_W _hj
 let L7:=_W 0xf5e501229c24949170d0ca224968ad0ae147280340a2ee39
 let Kj:=_W (KB _hi 159 0x5d82962400020007)
 let L8:=_W (KB _hj 176 0x2ec54b120007)
 let K7:=_W 0x10a09704f0f7
 let L9:=_W 0x2ed068a43f771ce522eca594b5738299330a2ee39
 let LC:=_W 0x1a61ca78eadc715638831c3504f1cdb8ef7c742c65a46620e5a16f2c0b796a0c72a63ab71d2d8f5ac742de59766d638ca086e59
 let LI:=_W 0x708703ae585a04ae582372d6d01a055095cb034c4acb42cd6909596c683f5ad94d387794075cb04ae59
 let LL:=_W 0xe10e16812b9608dcb5b40681542572c0d312b2d0b35a42565b1a23ae5d5ad94d3877940ebcb04ae59
 let Ls:=_W 0x1741c08396459cb02ce5c0a4b4459cb966381a3d934168798e23ad21acd4d6076d4041cb02ce59
 let Lo:=_W 0x21408e07e20b704f047
 let Lq:=_W 0x2180fe203f07704f03f
 let Lw:=_W _hk
 let M5:=_W 0x6bc713d15c78341215c7314e28a532b5a314cc80d48a465829cb30a2ee39
 let M8:=_W 0x3ce384c1e2b8f068242b8e709c51ba656b40230a0d4c24a5829e730a2ee39
 let M9:=_W _hl
 let MM:=_W 0x28cce8a427050da3348af29681d0c9493a19c289d12b0a2ee39
 let MN:=_W _hm
 let MP:=_W (KB _hm 176 0x2e7b69e36025dd)
 let Mr:=_W 0x1220f4023486540cd203520fc18ab1689f1319160d1e8651
 let Mx:=_W 0x5db0d0487eae39ca456b4a298d10a17c2a158500a0ee39
 exact AMY 24 7 [H,P,R,Vv,a,az,chg,e2,ep,fw,g,g1,h,k,kr,XC,m,o,pb,sc,th,wp,x,yd,yy,zd,zz] [(LF Aqy (_a SQ ATe)),(LF (_a SQ ATe) Aqy),(LF (_n 16) OX),(LF AW1 (_s (_a ADV Os) Xw)),(LF (_s (_a ADV Os) Xw) AW1),(LF OK (_s AKP (_m 2 Aqy))),(LF (_s AKP (_m 2 Aqy)) OK),(LF QN (_n 0)),(_p QN),(LF OB (_a SQ (_m 2 ATe))),(LF (_a SQ (_m 2 ATe)) OB),(_p QX),(LF (_s Xw OX) QX),(OM (oG (oG (LF ATe (_a Xr AZ3)) (LF (_a Xr AZ3) ATe)) (LF (_a Xr AZ3) (_a Xw AhZ))) (OM (oG (oG (LF ATe (_a Xw AhZ)) (LF (_a Xw AhZ) ATe)) (LF (_a Xw AhZ) (_a Xr AZ3))) (oG (oG (LF (_a Xr AZ3) (_a Xw AhZ)) (LF (_a Xw AhZ) (_a Xr AZ3))) (LF (_a Xr AZ3) ATe)))),(LF ADV (_m 2 AKP)),(LF (_m 2 AKP) ADV),(LF (_m 2 Rw) ADV),(OM (oG (LF (_s (_m 2 Rw) AIy) (_n 0)) (LF (_n 0) (_s (_m 2 Rw) AIy))) (oG (LF (_s (_m 2 Rw) AIy) (_n 1)) (LF (_n 1) (_s (_m 2 Rw) AIy)))),(_p (_s (_m 2 Rw) AIy)),(LF (_s (_m 2 Rw) AIy) (_n 1)),(LF (_a QN lA) (_a (_m 2 AMz) A2W)),(LF (_a (_m 2 AMz) A2W) (_a QN lA)),(_p Xr),(_p Xw),(OM (oG (oG (LF Xw (_n 0)) (LF (_n 0) Xw)) (oG (LF Aqg (_n 0)) (LF (_n 0) Aqg))) (OM (oG (oG (LF Xw OX) (LF OX Xw)) (oG (oG (LF AZ3 (_n 0)) (LF (_n 0) AZ3)) (oG (LF Aqg (_n 1)) (LF (_n 1) Aqg)))) (oG (LF (_m 2 OX) Xw) (oG (oG (LF AZ3 (_n 0)) (LF (_n 0) AZ3)) (oG (LF Aqg (_n 1)) (LF (_n 1) Aqg)))))),(LF AHv (_g (_a AMz (_m 2 UC)))),(LF (_g (_a AMz (_m 2 UC))) AHv),(_p AIy),(LF AIy (_m 2 ANL)),(LF (_s (_s Xr Os) ANp) OB),(_p AMz),(OM (oG (LF (_s (_s ANL Rw) lA) (_n 0)) (oG (LF ANp (_n 0)) (LF (_n 0) ANp))) (OM (oG (_p (_s (_s ANL Rw) lA)) (oG (LF (_s (_m 2 ANp) (_s (_s ANL Rw) lA)) (_n 0)) (LF (_n 0) (_s (_m 2 ANp) (_s (_s ANL Rw) lA))))) (oG (_p (_s (_s ANL Rw) lA)) (oG (LF (_s (_m 2 ANp) (_s (_s ANL Rw) lA)) (_n 1)) (LF (_n 1) (_s (_m 2 ANp) (_s (_s ANL Rw) lA))))))),(OM (oG (LF Rw (_s ANL AIy)) (LF Rw (_a QN (_m 2 Os)))) (oG (LF (_s (_s ANL AIy) QN) (_m 2 Os)) (LF (_m 2 Os) (_s (_s ANL AIy) QN)))),(LF UC (_a ATe (_s Os Xw))),(LF (_a ATe (_s Os Xw)) UC),(LF (_m 4 Qh) (_s (_s (_a (_a AZ3 (_m 4 Aqy)) (_m 3 OK)) AW1) Aqg)),(LF (_s (_s (_a (_a AZ3 (_m 4 Aqy)) (_m 3 OK)) AW1) Aqg) (_m 4 Qh)),(_p (_a (_a QN Aqg) (_m 4 AW1))),(OM (LF (_m 16 Qh) (_m 5 OX)) (LF (_m 6 OX) (_m 16 Qh))),(OM (oG (LF (_m 2 AIy) ANL) (LF AHv (_n 0))) (oG (LF ANL (_m 2 AIy)) (LF AHv (_s (_m 2 AIy) ANL)))),(LF AMz (_a (_m 2 SQ) Aqg)),(LF (_a (_m 2 SQ) Aqg) AMz),(_p ATe),(LF ANL (_a AMz (_m 2 Xr))),(LF (_a AMz (_m 2 Xr)) ANL),(_p AhZ),(OM (oG (LF A2W (_n 0)) (LF (_n 0) A2W)) (oG (LF A2W (_n 1)) (LF (_n 1) A2W))),(_p A2W),(LF A2W (_n 1)),(_p AZ3),(_lt (_n 0) (_s (_m 11 (_s Xw Os)) (_a (_a (_a (_m 3 ADV) (_m 30 Aqy)) (_m 6 Aqg)) (_m 3 QX)))),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0))] (_J 39 (_J 32 (_J 31 (_J 13 (_J 24 K2 (_J 24 (_C 7 (-1) K7 (_W 0x55c70d13c68243f571c8d22b5ac343b8532b0a2ee39)) (_W 0x8a417aec70d46bc7a57e5921b2d358bb966bc74ae38571c5d8e5ac775e3b571db58eea878541ac7086e59))) (_J 13 (_J 24 K2 (_J 24 Kj L8)) (_J 24 (_W 0x5d83b8e1dc7434531dc79948bb2965ab8f338299330a2ee39) (_J 24 L5 L6)))) (_J 31 (_J 13 (_J 24 L9 (_J 24 (_C 7 (-1) K7 M5) Mx)) (_J 13 (_J 24 L9 (_J 24 Kj L8)) (_J 24 L9 (_J 24 L5 L6)))) (_J 13 (_J 24 K2 (_J 24 (_C 7 (-1) K7 M5) Mx)) (_J 13 (_J 24 K2 (_J 24 Kj L8)) (_J 24 K2 (_J 24 L5 L6)))))) (_J 31 (_J 13 (_J 24 L7 (_J 24 K6 K8)) (_J 13 (_J 24 L7 (_J 24 K9 (_W 0x2b238a11c5e8e284776c008ab8e857cb0a03b951c56b68e55c796c45f4b6ae38124a4d49ab8f4b74b025659))) (_J 24 L7 (_J 24 (_W 0x2b23815f2c508e057cb17a3bb600455c742be58501dca8e2b5b472ae3cb6aae38124a51492b8f457cb025659) (_W (O5 _hj 40 0 0xacaa90ddc23e741143653f1a86f305435c23c8b842ec70ee39)))))) (_J 31 (_J 13 (_J 24 Lw (_J 24 K6 K8)) (_J 13 (_J 24 (_W 0x2e83e0a0fc59cb366381a3d9346cc7234d7c719da9df36a22ce59) (_J 24 K9 MN)) (_J 24 (_W (KB _hk 271 0x20001)) (_J 24 Ls MP)))) (_J 13 (_J 24 Lw (_J 24 K6 K8)) (_J 13 (_J 24 K2 (_J 24 K9 MN)) (_J 24 (_W 0xbb1771e243b8e52c7794b29160d04b1c4b8e8c92d24b1d3960a6bc3b0a2ee39) (_J 24 Ls MP))))))) (_J 32 (_J 31 (_J 13 (_J 24 M9 (_J 24 (_C 7 (-1) K7 (_W 0x5cc70961abc2342e6395adc416aaf07ec4489049109f6639)) (_W 0x5d8ab8f068242b8f6296522b5a1953080d10aaa542a158500a0ee39))) (_J 13 (_J 24 (_W 0x2ccf24282724278e6e9159d01a2f432828e6e7051c92b0a2ee39) (_J 24 (_W _hn) (_W _ho))) (_J 24 (_W 0x2ed02824243f6f1ce522bcaba2129275638298b30a2ee39) (_J 24 (_W (KB _hn 213 0x5a000f)) (_W 0x2e839e71c08396e680505a7ce391a5663aeb5f1c6d1731dcd110b2ead56a9d6d407ccb02ce59))))) (_J 31 (_J 13 (_J 24 M9 (_J 24 (_C 7 (-1) K7 M8) (_W 0x2ec55c78341215c7384e296522b5a011841cc763442961252a153398500a0ee39))) (_J 13 (_J 24 (_W 0x559e4e42565e47d1aa45634326a80d2c91a5959c144688330a2ee39) (_J 24 (_W 0x2ec15c72ce3bc8c84c671e6522b1a19354f21fe70530661415c70ee39) (_W 0x384385a046e585a5b40681542572c0d312b2d0b35a42565b1a24265d5ab9513877940facb04ae59))) (_J 24 (_W (KB _hl 211 0x807)) (_J 24 LI LL)))) (_J 13 (_J 24 (_W 0x384381bf2da4258e0a80df9777c742565a1672e3c951ca58e7343b29933ca24ae59) (_J 24 (_C 7 (-1) K7 M8) (_W (KB (O5 _hl 15 237 0x1) 0 0x1141ecf352ee410d2e4e59)))) (_J 13 (_J 24 (_W 0x5aa990487e9639cad140c8b9201907e6c42a0509eee39) (_J 24 (_W 0x2ec17c7190ee38ca1a298fe384bca0925db42fe70532661417c70ee39) (_W 0x5d8643b8e32868a63f8e12f2824976d56b1ee68542661432c70ee39))) (_J 24 (_W 0xbb1571d8d048571ec52ca456b432a6101a0fd4b0532b0a2ee39) (_J 24 LI LL)))))) (_J 31 (_J 13 (_J 24 MM (_J 24 (_J 38 (_J 46 (_J 17 (_E (_a (_s (_s (_a (_s (_g Os) SQ) Rw) Xr) AIy) ANL) 0 Lo Lq) K5) (_J 17 (_E (_a (_s (_s (_a (_s (_g Os) SQ) Rw) Xr) AIy) ANL) 0 Lo Lq) K5)) (_W _hp)) (_W _hq))) (_J 13 (_J 24 MM (_J 24 (_W 0xb504b1cbb8f531dc79941f991ca20c011c288540a66512c70ee39) (_W 0x1220119403033480d483f062ac5ae4ac4c5c6034551c651))) (_J 24 (_W 0x2e83910f2dc500a021e5d871d598ebad5c7096b6398a3919da98736a22ce59) (_J 24 (_W 0x5b071ce391672c0b39702a0b3972cc744da366395a13d68ad46a7bcd239c702ce59) K4)))) (_J 31 (_J 13 (_J 24 K3 (_J 24 (_J 38 (_J 46 (_J 17 (_E (_a (_s (_s (_a (_s (_g Os) SQ) Rw) Xr) AIy) ANL) 0 Lo Lq) K5) (_J 17 (_E (_a (_s (_s (_a (_s (_g Os) SQ) Rw) Xr) AIy) ANL) 0 Lo Lq) (_W _hr))) (_W (MH _hc 141 0x1022da3b975cafe6fcdb74d8643d302bb87d742e54d41d662e8c60000000007900bc80c0003 78 0x41))) LC)) (_J 13 (_J 24 K3 (_J 24 (_W 0xc50771c4908b1c49102514046e4701cd3c70fcd8b80e0a83f0246c48a1112a2bd1dc716639) (_W 0x18a12422c712440945011b91c0734f1c3f362e0382a9123a0246c4899122a2bd0404b16639))) (_J 24 K3 (_J 24 Mr K4)))) (_J 13 (_J 24 K3 (_J 24 (_C 7 (-1) K7 (_J 38 (_J 46 (_J 17 (_E (_a (_s (_s (_a (_s (_g Os) SQ) Rw) Xr) AIy) ANL) 0 (_W 0x21608e07e20b704f047) (_W 0x21a0fe203f07704f03f)) (_W (KB _hr 90 0x2a0c48bd953120fc124dce7cf014d4835987))) (_J 17 (_E (_a (_s (_s (_a (_s (_g Os) SQ) Rw) Xr) AIy) ANL) 0 (_W 0x21608e07e20b704f047) (_W 0x21a0fe203f07704f03f)) (_W (KB _hr 90 0x4708a09091b0c00c474c8cf014d4835987)))) (_W 0x8cb9629c790e3c1a090de39651df51771d451d15a0441947601a274994754c9a9054771cfd03a54e39))) LC)) (_J 13 (_J 24 K3 (_J 24 (_W 0x2441e8046500c0cd203520fc18ab1689f1319160d1e8651) (_W 0x122011940302808e901a907e0c00853592404818c5c6174551c651))) (_J 24 K3 (_J 24 Mr K4)))))))) 51 ⟨(LP).le,(LP).ge,hH,(LR).le,(LR).ge,(Lg).le,(Lg).ge,(ha).le,(ha).ge,(hcf).le,(hcf).ge,DeP,Lx,(hcr).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩)),(Ln).le,(Ln).ge,hdl,(hep).imp (fun _x=>⟨(_x).le,(_x).ge⟩) (fun _x=>⟨(_x).le,(_x).ge⟩),DeS,DeT,(hff).le,(hff).ge,hg,Mo,(MT).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,⟨⟨(((_x).2).1).le,(((_x).2).1).ge⟩,⟨(((_x).2).2).le,(((_x).2).2).ge⟩⟩⟩) (fun _x=>⟨(_x).1,⟨⟨(((_x).2).1).le,(((_x).2).1).ge⟩,⟨(((_x).2).2).le,(((_x).2).2).ge⟩⟩⟩)),(CMi).le,(CMi).ge,hm,Md,hmp,ho,(hpb).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩)),(hpe).imp (fun _x=>_x) (fun _x=>⟨(_x).le,(_x).ge⟩),(Clg).le,(Clg).ge,(Bur).le,(Bur).ge,Bv9,Mc,hsc,(hsf).le,(hsf).ge,hwp,(hwr).le,(hwr).ge,hyd,(hyy).imp (fun _x=>⟨(_x).le,(_x).ge⟩) (fun _x=>⟨(_x).le,(_x).ge⟩),N0,MZ,hzd,_bad,(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ))⟩
   (by decide+kernel)
private theorem P9
  (a h o g g1 yd zd P wp m yy zz e2 th k kr XC R fw x Vv sc ep pb:ℤ)
  (ha:1<=a) (hh:0<=h) (ho:0<=o) (hg:0<=g) (Mo:0<=g1)
  (hyd:0<=yd) (hzd:0<=zd) (hP:0<=P) (hwp:0<=wp) (hm:0<=m) (Md:m<=2*th)
  (hyy:yy=0\/yy=1) (hff:a+h=2*o+yy) (hsf:o=2*e2+zz) (hwr:th=o+2*g)
  (hep:2*ep-m=0\/2*ep-m=1) (hdl:2*ep<=k)
  (hsc:(2*m<=th/\XC<=0)\/(th<=2*m/\XC<=2*m-th))
  (hpe:(ep<=th-m/\ep<=a+2*R)\/th-m-a=2*R)
  (hmp:g-R-pb<=P)
  (hpb:(th-ep-h<=0/\pb=0)\/(0<=th-ep-h/\2*pb-(th-ep-h)=0)\/(0<=th-ep-h/\2*pb-(th-ep-h)=1))
  (hcf:P=e2+2*wp)
  (hcr:(wp=g+zd/\g+zd<=g1+yd)\/(wp=g1+yd/\g1+yd<=g+zd)\/(g+zd=g1+yd/\g+zd<=wp))
  (Clg:fw=wp+(R-g1)) (Ln:k=2*kr)
  (CMi:XC= -(o+2*fw)) (LP:x=e2+wp) (Lg:Vv=kr-2*x)
  (LR:sc=k+R-g1)
  (Bv9:0<=a+zz+4*sc)
  (chg H az:ℤ) (hH:16<=H) (DeP:0<=chg) (Lx:g1-H<=chg)
  (Bur:4*az=zd+4*x+3*Vv-sc-zz)
  (MT:(g1=0/\zz=0)\/(g1=H/\zd=0/\zz=1)\/(2*H<=g1/\zd=0/\zz=1))
  (Mc:16*az<=5*H\/6*H<=16*az):
  11*(g1-R)<=3*k+30*x+6*zz+3*chg+(0):=by
 suffices BDu:11*(g1-R)-(3*k+30*x+6*zz+3*chg)<=0 by linarith only[BDu]
 have N0:0<=yy:=by rcases hyy with h | h<;>omega
 have MZ:yy<=1:=by rcases hyy with h | h<;>omega
 have DeS:0<=2*ep-m:=by rcases hep with h | h<;>omega
 have DeT:2*ep-m<=1:=by rcases hep with h | h<;>omega
 by_contra! _bad
 let K3:=_W 0x2d54c8249354b1ce568aa140c89342621442a05226aee39
 let K2:=_W 0x7eac50c972b2e39771f2b8e2098628b947231c4ea1d272bde39
 let K4:=_W 0xa5045703f08fe405f03f
 let K5:=_W (O5 _hi 25 0 0xacaa90ddc23e742801dc9288fad09e809d2e70ee39)
 let K6:=_W _hs
 let K8:=_W 0x176c34124caab8e72915ad61a2640299907e14c998500a0ee39
 let K9:=_W 0x5c8027830087ee441b195880611e2632223e51
 let L5:=_W 0x1741cf38e041cb7340282d0c25ce391a5663aeb5f1c6d59a384042cb78456ab539e6d407ccb02ce59
 let L6:=_W 0x1741c738e79c7020e5b9a014168612e71c8d2b31d75af8e36acd1c298456b3529e6d439c702ce59
 let L7:=_W 0x2d838e71c8b396059cb814564742ce5cb31d1369ad3591e2c8e568ad46a47cd239c702ce59
 let Kj:=_W (KB oK 127 0x900ca80b6204420c8915d16e29903f8bde02318850e6f)
 let L8:=_W 0x3a4fac71f4368151c60fed47cfe39c9eb1d6d1a60b639eb1ce31ba395328f58e2087a4ae59
 let K7:=_W _ht
 let L9:=_W 0x1760ae39671de46424a12671e6522b1a19b9285108e70521661415c70ee39
 let LC:=_W 0x1762ce3bc8c849424ce3cca456343372508318ed08e6853166142ec70ee39
 let LI:=_W 0x11a6540881504921127acf4de91512e09292132215028bd026aee39
 let LL:=_W 0xb504b1e190484b1c1307f95a2817021912a496392626c42a05226aee39
 let Ls:=_W 0x5a8a58ecc824258e0983fcad1542819126496392621442a05226aee39
 let Lo:=_W 0x2ec15c72ae3c1a0926495c79948ad6b0d132864238522661415c70ee39
 let Lq:=_W (KB _hg 39 0x2000007)
 let Lw:=_W (KB _hh 45 0x30000000007)
 let M5:=_W (MH _hg 178 0x1801 39 0x2000007)
 let M8:=_W 0x2eca2919072091154c96522b4b1e990725742f8532661418c70ee39
 let M9:=_W 0x479c5032034138c93922b5a7144c80d0fe146281330a2ee39
 let MM:=_W 0x16a0e4c983f04872a4cb2b288f5583f37281442a05226aee39
 let MN:=_W 0x16a2e48983f04872a4cb2b288f5583f37281442a05226aee39
 let MP:=_W 0x5cc70961abc2342e6395adc416aaf08ec4489049108f6639
 exact AMY 24 7 [H,P,R,Vv,a,az,chg,e2,ep,fw,g,g1,h,k,kr,XC,m,o,pb,sc,th,wp,x,yd,yy,zd,zz] [(LF Aqy (_a SQ ATe)),(LF (_a SQ ATe) Aqy),(LF (_n 16) OX),(LF AW1 (_s (_a ADV Os) Xw)),(LF (_s (_a ADV Os) Xw) AW1),(LF OK (_s AKP (_m 2 Aqy))),(LF (_s AKP (_m 2 Aqy)) OK),(LF (_n 1) QN),(LF OB (_a SQ (_m 2 ATe))),(LF (_a SQ (_m 2 ATe)) OB),(_p QX),(LF (_s Xw OX) QX),(OM (oG (oG (LF ATe (_a Xr AZ3)) (LF (_a Xr AZ3) ATe)) (LF (_a Xr AZ3) (_a Xw AhZ))) (OM (oG (oG (LF ATe (_a Xw AhZ)) (LF (_a Xw AhZ) ATe)) (LF (_a Xw AhZ) (_a Xr AZ3))) (oG (oG (LF (_a Xr AZ3) (_a Xw AhZ)) (LF (_a Xw AhZ) (_a Xr AZ3))) (LF (_a Xr AZ3) ATe)))),(LF ADV (_m 2 AKP)),(LF (_m 2 AKP) ADV),(LF (_m 2 Rw) ADV),(OM (oG (LF (_s (_m 2 Rw) AIy) (_n 0)) (LF (_n 0) (_s (_m 2 Rw) AIy))) (oG (LF (_s (_m 2 Rw) AIy) (_n 1)) (LF (_n 1) (_s (_m 2 Rw) AIy)))),(_p (_s (_m 2 Rw) AIy)),(LF (_s (_m 2 Rw) AIy) (_n 1)),(LF (_a QN lA) (_a (_m 2 AMz) A2W)),(LF (_a (_m 2 AMz) A2W) (_a QN lA)),(_p Xr),(_p Xw),(OM (oG (oG (LF Xw (_n 0)) (LF (_n 0) Xw)) (oG (LF Aqg (_n 0)) (LF (_n 0) Aqg))) (OM (oG (oG (LF Xw OX) (LF OX Xw)) (oG (oG (LF AZ3 (_n 0)) (LF (_n 0) AZ3)) (oG (LF Aqg (_n 1)) (LF (_n 1) Aqg)))) (oG (LF (_m 2 OX) Xw) (oG (oG (LF AZ3 (_n 0)) (LF (_n 0) AZ3)) (oG (LF Aqg (_n 1)) (LF (_n 1) Aqg)))))),(_p lA),(LF AHv (_g (_a AMz (_m 2 UC)))),(LF (_g (_a AMz (_m 2 UC))) AHv),(_p AIy),(LF AIy (_m 2 ANL)),(LF (_s (_s Xr Os) ANp) OB),(_p AMz),(OM (oG (LF (_s (_s ANL Rw) lA) (_n 0)) (oG (LF ANp (_n 0)) (LF (_n 0) ANp))) (OM (oG (_p (_s (_s ANL Rw) lA)) (oG (LF (_s (_m 2 ANp) (_s (_s ANL Rw) lA)) (_n 0)) (LF (_n 0) (_s (_m 2 ANp) (_s (_s ANL Rw) lA))))) (oG (_p (_s (_s ANL Rw) lA)) (oG (LF (_s (_m 2 ANp) (_s (_s ANL Rw) lA)) (_n 1)) (LF (_n 1) (_s (_m 2 ANp) (_s (_s ANL Rw) lA))))))),(OM (oG (LF Rw (_s ANL AIy)) (LF Rw (_a QN (_m 2 Os)))) (oG (LF (_s (_s ANL AIy) QN) (_m 2 Os)) (LF (_m 2 Os) (_s (_s ANL AIy) QN)))),(LF UC (_a ATe (_s Os Xw))),(LF (_a ATe (_s Os Xw)) UC),(LF (_m 4 Qh) (_s (_s (_a (_a AZ3 (_m 4 Aqy)) (_m 3 OK)) AW1) Aqg)),(LF (_s (_s (_a (_a AZ3 (_m 4 Aqy)) (_m 3 OK)) AW1) Aqg) (_m 4 Qh)),(_p (_a (_a QN Aqg) (_m 4 AW1))),(OM (LF (_m 16 Qh) (_m 5 OX)) (LF (_m 6 OX) (_m 16 Qh))),(OM (oG (LF (_m 2 AIy) ANL) (LF AHv (_n 0))) (oG (LF ANL (_m 2 AIy)) (LF AHv (_s (_m 2 AIy) ANL)))),(LF AMz (_a (_m 2 SQ) Aqg)),(LF (_a (_m 2 SQ) Aqg) AMz),(_p ATe),(LF ANL (_a AMz (_m 2 Xr))),(LF (_a AMz (_m 2 Xr)) ANL),(_p AhZ),(OM (oG (LF A2W (_n 0)) (LF (_n 0) A2W)) (oG (LF A2W (_n 1)) (LF (_n 1) A2W))),(_p A2W),(LF A2W (_n 1)),(_p AZ3),(_lt (_n 0) (_s (_m 11 (_s Xw Os)) (_a (_a (_a (_m 3 ADV) (_m 30 Aqy)) (_m 6 Aqg)) (_m 3 QX)))),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0))] (_J 39 (_J 32 (_J 31 (_J 12 (_J 23 K3 (_J 23 (_C 7 (-1) K4 K9) K8)) (_J 12 (_J 23 K3 (_J 23 (_W _hu) (_W (MH _hu 90 0x1a8ba215bf26c06d470cc4692ac35c257606da6cfaa079820d 28 0xcd)))) (_J 23 Ls (_J 23 K5 K6)))) (_J 31 (_J 12 (_J 23 K3 (_J 23 (_C 7 (-1) K4 K9) K8)) (_J 12 (_J 23 K3 (_J 23 Lo (_W (MH _hs 201 0x2ec54b120007 28 0xd000003c0010000005)))) (_J 23 Ls (_J 23 K5 K6)))) (_J 12 (_J 23 K3 (_J 23 (_C 7 (-1) K4 K9) K8)) (_J 12 (_J 23 K3 (_J 23 Lo (_W (KB _hs 201 0x2ec54b120007)))) (_J 23 K3 (_J 23 K5 K6)))))) (_J 31 (_J 12 (_J 23 M9 (_J 23 (_W 0x1741c2b8f6282d8e028c55af1cd98ebaedc7314cc82d8fa281907ed493876d415c702ce59) (_W _hv))) (_J 12 (_J 23 M9 (_J 23 (_W _hw) (_W _hx))) (_J 23 (_W 0x4790b257e5aaf1c0d5962a815f962bc70fcc2cb43ccd5cb35e3baf1c0d596c57cb057e59af1dab8f26c7429c5bea2c2e59) (_J 23 (_W 0x5d07020e59af1c578ea282d8e028c52af1e598ebaedc7314cc82d8fa281907ed493876d4041cb02ce59) (_W _hy))))) (_J 31 (_J 12 (_J 23 MM (_J 23 Lq Lw)) (_J 12 (_J 23 K3 (_J 23 K7 (_W _hz))) (_J 23 MN (_J 23 M5 M8)))) (_J 12 (_J 23 MM (_J 23 Lq Lw)) (_J 12 (_J 23 K3 (_J 23 K7 (_W (KB _hz 29 0x140000000000038010000f)))) (_J 23 MN (_J 23 M5 M8))))))) (_J 32 (_J 31 (_J 12 (_J 23 K2 (_J 23 (_C 7 (-1) (_W 0x10a09704f0f7) (_W 0x5cc70913d784685c472b5b882d55e816c448a1108f6639)) (_W 0x2e8392a934028150ec021e639b31d75af8e39874338ee69353e94ead41fb506a02ce59))) (_J 12 (_J 23 K2 (_J 23 (_W 0xbb0731c250571c2531a0929c9cc7024f2915ad05609d06b2713052426141cc70ee39) (_W 0xbb04a0ae384a63412539398e049e522b5a0ac13a0d27f1da712853426143cc70ee39))) (_J 23 K2 (_J 23 (_W (O5 _hi 45 0 0xacaa90ddc23e741900220ee8924a5fe4fe141415c70ee39)) (_W (O5 _hs 20 0 0x6203fc2c83e559149bc0e4708a64c0fe0ee39)))))) (_J 31 (_J 12 (_J 23 LL (_J 23 (_C 7 (-1) K4 MP) (_W _hA))) (_J 12 (_J 23 (_W 0x61c7025e5a971c9d05a2ec3a12f2cf121472c6959a625e5a3a221c5aab1cbb0e6ac72be3c5f1c897961d87a77e59) (_J 23 L9 LC)) (_J 23 (_W 0x5aa9904926a9639cad140ca00c89342626c42a05226aee39) (_J 23 L6 L5)))) (_J 12 (_J 23 LL (_J 23 (_C 7 (-1) K4 MP) (_W (KB _hA 90 0x368350cb8f)))) (_J 12 (_J 23 K2 (_J 23 L9 LC)) (_J 23 (_W 0x2d412c70963b320924c92c7995a281940191262963a2626c42a05226aee39) (_J 23 L6 L5)))))) (_J 31 (_J 12 (_J 23 L8 (_J 23 (_J 38 (_J 46 (_J 16 (_C 7 0 (_W 0xa78f1e80d01a9901854449a51290a49255038a924449104a8941a905009d0) (_C 3 (-1) (_W _hB) (_W _hC))) Kj) (_J 16 (_C 3 (-1) (_W (KB _hB 223 0x1)) (_W (KB _hC 248 0x1))) Kj)) (_W (MH _hp 138 0x3 53 0x3))) (_W (MH _hq 100 0x3 43 0x7)))) (_J 12 (_J 23 (_W 0x853aa03432124383f6241634726a964b4151aa21cd3028d5046792ee39) (_J 23 (_W 0x11612238ff1cff8e6547054408ed2ff1c5734a1c743fda32a389fb40294a291951c298f2447025659) (_W 0x22c3fc73fe39951c151023b4bfc715cd2871d0ff68ca8f64477b40294a291951c298f048cb025659))) (_J 23 L8 (_J 23 L7 (_W 0xb60e459cb02ce5c0a2b23a1672e598e89b43696d34202165b591dad36a67cd207ccb02ce59))))) (_J 31 (_J 12 (_J 23 LI (_J 23 (_C 7 (-1) K4 (_J 38 (_J 46 (_J 16 (_C 18 0 (_C 7 0 (_W 0x53c70f55e80d01a45472030a88934a2521493838a924449104a8941a905009d0) (_W _hD)) (_W (KB _hD 102 0x1cb0080000000a501e0f0541697d780a6a41ad))) (_W (KB oK 127 0x9010a80b6204420c8915d16e29903f8bde02318850e6f))) (_W (KB _hD 153 0xa5b401d05a0903c1e0a82f))) (_W (MH _hc 264 0x8939622476d22afa01ef0000c00d0aa65c0000ac00003 67 0x1b40000030100fa807535d8c0ef2cc63)))) (_W 0x1a61ca78eadc715638831c3504f1eef8e858cb48cc41cb62de5a831cdb8e14c7ab63d6b1d0b79624076d638ca086e59))) (_J 12 (_J 23 LI (_J 23 (_W _hE) (_W _hF))) (_J 23 (_W _hG) (_J 23 L7 (_W 0x2d8391672c0b397028ac8e859cb9663a26d0dad323810b2dac8e768ad36a67cd207ccb02ce59))))) (_C 18 0 (_W 0x1080b70ff) (_J 12 (_J 23 (_W _hH) (_J 23 (_C 7 (-1) (_W 0xa5045f03f08fe405f03f) (_J 38 (_W (KB _hD 102 0x11b5a80e82c612501e0f0541697d780a6a41ad)) (_W (MH _he 169 0x40000000003 86 0x803)))) (_W (KB (O5 _hG 17 343 0x1) 0 0x1a6d739a7ac3fd521f25dc3586816ba6e59)))) (_J 12 (_J 23 (_W 0x3f495c7314423271af58e5dc7c91054259870a63bc63244ea1d21ebde39) (_J 23 (_W (KB _hE 155 0x1)) (_W (KB _hF 172 0x1)))) (_J 23 (_W (KB _hH 262 0x20001)) (_J 23 (_W 0x2d838e71c8b396059cba14564742ce5cb31d1369ad3591e2c8e568ad46a47cd239c702ce59) (_W 0x2d8391672c0b397428ac8e859cb9663a26d0dad323810b2dac8e768ad36a67cd207ccb02ce59)))))))))) 51 ⟨(LP).le,(LP).ge,hH,(LR).le,(LR).ge,(Lg).le,(Lg).ge,ha,(hcf).le,(hcf).ge,DeP,Lx,(hcr).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩)),(Ln).le,(Ln).ge,hdl,(hep).imp (fun _x=>⟨(_x).le,(_x).ge⟩) (fun _x=>⟨(_x).le,(_x).ge⟩),DeS,DeT,(hff).le,(hff).ge,hg,Mo,(MT).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,⟨⟨(((_x).2).1).le,(((_x).2).1).ge⟩,⟨(((_x).2).2).le,(((_x).2).2).ge⟩⟩⟩) (fun _x=>⟨(_x).1,⟨⟨(((_x).2).1).le,(((_x).2).1).ge⟩,⟨(((_x).2).2).le,(((_x).2).2).ge⟩⟩⟩)),hh,(CMi).le,(CMi).ge,hm,Md,hmp,ho,(hpb).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩)),(hpe).imp (fun _x=>_x) (fun _x=>⟨(_x).le,(_x).ge⟩),(Clg).le,(Clg).ge,(Bur).le,(Bur).ge,Bv9,Mc,hsc,(hsf).le,(hsf).ge,hwp,(hwr).le,(hwr).ge,hyd,(hyy).imp (fun _x=>⟨(_x).le,(_x).ge⟩) (fun _x=>⟨(_x).le,(_x).ge⟩),N0,MZ,hzd,_bad,(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ))⟩
   (by decide+kernel)
private theorem P7
  (a h o g g1 yd zd P wp m yy zz e2 th k kr XC R fw x Vv sc ep pb:ℤ)
  (ha:a=1) (hh:2<=h) (ho:0<=o) (hg:0<=g) (Mo:0<=g1)
  (hyd:0<=yd) (hzd:0<=zd) (hP:0<=P) (hwp:0<=wp) (hm:0<=m) (Md:m<=2*th)
  (hyy:yy=0\/yy=1) (hff:a+h=2*o+yy) (hsf:o=2*e2+zz) (hwr:th=o+2*g)
  (hep:2*ep-m=0\/2*ep-m=1) (hdl:2*ep<=k)
  (hsc:(2*m<=th/\XC<=0)\/(th<=2*m/\XC<=2*m-th))
  (hpe:(ep<=th-m/\ep<=a+2*R)\/th-m-a=2*R)
  (hmp:g-R-pb<=P)
  (hpb:(th-ep-h<=0/\pb=0)\/(0<=th-ep-h/\2*pb-(th-ep-h)=0)\/(0<=th-ep-h/\2*pb-(th-ep-h)=1))
  (hcf:P=e2+2*wp)
  (hcr:(wp=g+zd/\g+zd<=g1+yd)\/(wp=g1+yd/\g1+yd<=g+zd)\/(g+zd=g1+yd/\g+zd<=wp))
  (Clg:fw=wp+(R-g1)) (Ln:k=2*kr)
  (CMi:XC= -(o+2*fw)) (LP:x=e2+wp) (Lg:Vv=kr-2*x)
  (LR:sc=k+R-g1)
  (Bv9:18<=a+zz+4*sc)
  (chg H az:ℤ) (hH:16<=H) (DeP:0<=chg) (Lx:g1-H<=chg)
  (Bur:4*az=zd+4*x+3*Vv-sc-zz)
  (MT:(g1=0/\zz=0)\/(g1=H/\zd=0/\zz=1)\/(2*H<=g1/\zd=0/\zz=1))
  (Mc:16*az<=5*H\/6*H<=16*az):
  11*(g1-R)<=3*k+30*x+6*zz+3*chg+(-13):=by
 suffices BDu:11*(g1-R)-(3*k+30*x+6*zz+3*chg)<= -13 by linarith only[BDu]
 have N0:0<=yy:=by rcases hyy with h | h<;>omega
 have MZ:yy<=1:=by rcases hyy with h | h<;>omega
 have DeS:0<=2*ep-m:=by rcases hep with h | h<;>omega
 have DeT:2*ep-m<=1:=by rcases hep with h | h<;>omega
 by_contra! _bad
 let K3:=_W _hI
 let K2:=_W 0x2ed86824993571ce522b5aa344c805232c14c9a0500a0ee39
 let K4:=_W 0x99e160dbcb236e5b1b72c6b8e12c708ee5bdb1d0d996122bc7120382bf2d0d79775c715d07cb5c63a1262cc1f96940cb26ce59
 let K5:=_W 0xe10e075cb0b4095cb046e5ada0340a8ca8e095cb034c4acb42cd6a8d1951dca8e56ae52f6994075cb04ae59
 let K6:=_W _hJ
 let K8:=_W 0x18f1c8c196e084901a2c0381832e778f96c7324e48c70e057cb4c0395b1c4d39a76d4a3cb03be59
 let K9:=_W 0x6c9648f0f844528ed9074fa39ea6a3441084b8ecf8cb8e18a258e6c9114422d6386a211f639
 let L5:=_W _hK
 let L6:=_W 0x5d07221e5c8a014043cb70e3ab31d75ab8e122dc77146dc709516c78d5039b502a02ce59
 let L7:=_W _hL
 let Kj:=_W (KB _hK 232 0x3f4c78e3848032d)
 let L8:=_W _hM
 let K7:=_W (KB _hM 211 0x7e99795590e3848032d)
 let L9:=_W _hN
 let LC:=_W _hO
 let LI:=_W 0x16a096394b1e19049260963ccad150281912664c4280540a44d52c70ee39
 let LL:=_W (O5 _hi 25 0 0xaca290ddc23e743001dc728b3ad09e609d2e70ee39)
 let Ls:=_W (Qt _hs 7 0 0x20000000000060000000004033a380cd8069a80fe5)
 let Lo:=_W 0x2b238c11d84570021823b601d4a8f9a4732a3bae32a384c691c2945261a25659
 let Lq:=_W 0x1768141212529b78e72915e4a5a4ad03a494734290740a2ee39
 let Lw:=_W 0x913771c251c936424b28091887eee3b361b416c726c1f9d1771c4743a3de39
 let M5:=_W 0x16a09639771c3b8f125483b8f3283f320648554d489b00a814b352c70ee39
 let M8:=_W 0x16a2ee38771e24a90771e6507e640c90aa82b8e9489b00a614f368c70ee39
 let M9:=_W 0x1466b2388221516474b2388a3da13663b5b1c2f8f24ab51b31c2f46a22ce59
 let MM:=_W _hP
 let MN:=_W (KB _hP 179 0x60007)
 let MP:=_W (MH iZ 101 0x38000060001 28 0x1)
 let Mr:=_W (MH oJ 111 0x38000060001 34 0x1)
 let Mx:=_W (Qt _hP 3 1 0x60a108cbf3fe9eaca735b59ff)
 let N9:=_W 0x1222e501804393264a58c801398314e1185c22e227c4651
 let NL:=_W 0x6c83a8f158443a8ef192c8fb48042d8ed58ad8e133681142261b6639
 let Nn:=_W 0x5db24b11c9771ce50c92c1acc41680d1620fc290b40a2ee39
 let Nr:=_W _hQ
 let Nt:=_W (KB _hQ 183 0x20001)
 exact AMY 24 6 [H,P,R,Vv,a,az,chg,e2,ep,fw,g,g1,h,k,kr,XC,m,o,pb,sc,th,wp,x,yd,yy,zd,zz] [(LF Aqy (_a SQ ATe)),(LF (_a SQ ATe) Aqy),(LF (_n 16) OX),(LF AW1 (_s (_a ADV Os) Xw)),(LF (_s (_a ADV Os) Xw) AW1),(LF OK (_s AKP (_m 2 Aqy))),(LF (_s AKP (_m 2 Aqy)) OK),(LF QN (_n 1)),(LF (_n 1) QN),(LF OB (_a SQ (_m 2 ATe))),(LF (_a SQ (_m 2 ATe)) OB),(_p QX),(LF (_s Xw OX) QX),(OM (oG (oG (LF ATe (_a Xr AZ3)) (LF (_a Xr AZ3) ATe)) (LF (_a Xr AZ3) (_a Xw AhZ))) (OM (oG (oG (LF ATe (_a Xw AhZ)) (LF (_a Xw AhZ) ATe)) (LF (_a Xw AhZ) (_a Xr AZ3))) (oG (oG (LF (_a Xr AZ3) (_a Xw AhZ)) (LF (_a Xw AhZ) (_a Xr AZ3))) (LF (_a Xr AZ3) ATe)))),(LF ADV (_m 2 AKP)),(LF (_m 2 AKP) ADV),(LF (_m 2 Rw) ADV),(_p (_s (_m 2 Rw) AIy)),(LF (_s (_m 2 Rw) AIy) (_n 1)),(LF (_a QN lA) (_a (_m 2 AMz) A2W)),(LF (_a (_m 2 AMz) A2W) (_a QN lA)),(_p Xr),(OM (oG (oG (LF Xw (_n 0)) (LF (_n 0) Xw)) (oG (LF Aqg (_n 0)) (LF (_n 0) Aqg))) (OM (oG (oG (LF Xw OX) (LF OX Xw)) (oG (oG (LF AZ3 (_n 0)) (LF (_n 0) AZ3)) (oG (LF Aqg (_n 1)) (LF (_n 1) Aqg)))) (oG (LF (_m 2 OX) Xw) (oG (oG (LF AZ3 (_n 0)) (LF (_n 0) AZ3)) (oG (LF Aqg (_n 1)) (LF (_n 1) Aqg)))))),(LF (_n 2) lA),(LF AHv (_g (_a AMz (_m 2 UC)))),(LF (_g (_a AMz (_m 2 UC))) AHv),(_p AIy),(LF (_s (_s Xr Os) ANp) OB),(_p AMz),(OM (oG (LF (_s (_s ANL Rw) lA) (_n 0)) (oG (LF ANp (_n 0)) (LF (_n 0) ANp))) (OM (oG (_p (_s (_s ANL Rw) lA)) (oG (LF (_s (_m 2 ANp) (_s (_s ANL Rw) lA)) (_n 0)) (LF (_n 0) (_s (_m 2 ANp) (_s (_s ANL Rw) lA))))) (oG (_p (_s (_s ANL Rw) lA)) (oG (LF (_s (_m 2 ANp) (_s (_s ANL Rw) lA)) (_n 1)) (LF (_n 1) (_s (_m 2 ANp) (_s (_s ANL Rw) lA))))))),(OM (oG (LF Rw (_s ANL AIy)) (LF Rw (_a QN (_m 2 Os)))) (oG (LF (_s (_s ANL AIy) QN) (_m 2 Os)) (LF (_m 2 Os) (_s (_s ANL AIy) QN)))),(LF UC (_a ATe (_s Os Xw))),(LF (_a ATe (_s Os Xw)) UC),(LF (_m 4 Qh) (_s (_s (_a (_a AZ3 (_m 4 Aqy)) (_m 3 OK)) AW1) Aqg)),(LF (_s (_s (_a (_a AZ3 (_m 4 Aqy)) (_m 3 OK)) AW1) Aqg) (_m 4 Qh)),(LF (_n 18) (_a (_a QN Aqg) (_m 4 AW1))),(OM (LF (_m 16 Qh) (_m 5 OX)) (LF (_m 6 OX) (_m 16 Qh))),(OM (oG (LF (_m 2 AIy) ANL) (LF AHv (_n 0))) (oG (LF ANL (_m 2 AIy)) (LF AHv (_s (_m 2 AIy) ANL)))),(LF AMz (_a (_m 2 SQ) Aqg)),(LF (_a (_m 2 SQ) Aqg) AMz),(_p ATe),(LF ANL (_a AMz (_m 2 Xr))),(LF (_a AMz (_m 2 Xr)) ANL),(_p AhZ),(LF A2W (_n 1)),(_p AZ3),(_lt (_n (-13)) (_s (_m 11 (_s Xw Os)) (_a (_a (_a (_m 3 ADV) (_m 30 Aqy)) (_m 6 Aqg)) (_m 3 QX)))),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0))] (_J 37 (_J 30 (_J 29 (_J 13 (_J 22 K3 (_J 22 (_W (KB _hI 168 0x2e9c5)) K2)) (_J 13 (_J 22 K3 (_J 22 (_W (KB (Qt _hn 7 166 0x1) 0 0x30000033a2f6244009680fe5)) (_W (MH _ho 180 0x1 28 0x30020000000100000005)))) (_J 22 K3 (_J 22 (_W 0xbb0831c450831c2b8ec6824af0831c193ca456b40182f31aabc01b0525281420c70ee39) (_W 0xbb08a10638571d8d0495e10638327948ad680305e634a3c74bc01a85352814044cb0ee39))))) (_J 29 (_J 13 (_J 22 (_W 0xbb41a292a4ddc73948a23e52905a4a4734290340a2ee39) (_J 22 MM K2)) (_J 13 (_J 22 K3 (_J 22 LI (_W _hR))) (_J 22 MN (_J 22 LL Ls)))) (_J 13 (_J 22 K3 (_J 22 MM K2)) (_J 13 (_J 22 K3 (_J 22 LI (_W 0x5a8bb8ecc8a4a90771e650be6c9482b8e9489b00a614f368c70ee39))) (_J 22 MN (_J 22 LL Ls)))))) (_J 29 (_J 13 (_J 22 Nn (_J 22 (_W 0x2e838571ec505b1c0518a75e39b31d75db8e6291905b1ec5032cd493878d415c702ce59) (_W (MH _hv 215 0x3 49 0x800000000004000030000007)))) (_J 13 (_J 22 Nn (_J 22 (_W 0x1c21c1cf96079cb04ae581e72e15110f2c21f963cc76256586b1c8b44f1c08796278879621c7d94ac079940e7cb04ae59) (_W 0x384381e72c12b96079cb854443cb087e58f31d895961ac722d13c7021e5e39f2d0879621c7d94ac079941cfcb04ae59))) (_J 22 (_W 0x1760b416a24b105a192ae39ca19258359888d1620fc290b40a2ee39) (_J 22 (_W 0xba0e041cb35e38af1d4505b1c0518a15e3cb31d75db8e6291905b1ec5032cd493878d4041cb02ce59) (_W (KB (KB (KB _hy 223 0x1) 152 0x1) 53 0x4000030000007)))))) (_J 29 (_J 13 (_J 22 Nr (_J 22 MP Mr)) (_J 13 (_J 22 (_W 0x4d98d249124342e8c52287eb4329482d21239a145680340a2ee39) (_J 22 K7 Kj)) (_J 22 Nt (_J 22 L8 L5)))) (_J 13 (_J 22 Nr (_J 22 MP Mr)) (_J 13 (_J 22 (_W 0x1741f051591d8b3966cc70347b2682d5791c2f8e96472355a92f46a22ce59) (_J 22 K7 Kj)) (_J 22 Nt (_J 22 L8 L5))))))) (_J 30 (_J 29 (_J 13 (_J 22 (_W _hS) (_J 22 (_W (KB _hS 235 0x1)) (_W 0x16ac6412499a58e72b45032603224c02913136014c299350a0ee39))) (_J 13 (_J 22 (_W 0xbb41a292b4525dc7394124a2fad05a192b4734290740a2ee39) (_J 22 (_W 0x3f405acb1a638ef1c698ea28e4b80e070cb0d23b771c3fa8701c4f701c549d43a5dd45acb1de39) (_W 0x7e8698e3bc71a63a8a392e0381c32c348eddc70fea1c07c3065a701c549d33a7dd4bbcb1de39))) (_J 22 (_W 0x46dcb184382372c11b96b680d02a32a382372c0d312b2d0b35aa3465472b465472b57297b4ca24ae59) (_J 22 (_W (KB _hn 67 0x5d3e12d0ee280d343bf3370eb0d64534029dba21787f94e0279809)) (_W (MH _ho 180 0x5a000f0000000001 71 0x400003)))))) (_J 29 (_J 13 (_J 22 Lo (_J 22 Mx N9)) (_J 13 (_J 22 Lq (_J 22 K6 K8)) (_J 22 (_W 0x1b23663a5e311663b591d2c8e2b83f8e1ec70e38a348e08a1135eb6639) (_J 22 K5 L7)))) (_J 13 (_J 22 Lo (_J 22 Mx N9)) (_J 13 (_J 22 Lq (_J 22 K6 K8)) (_J 22 (_W 0xe10e46fcb49096382a037e5bdf1d09596859cb8e44acb6963912b2c664b8f729933ca24ae59) (_J 22 K5 L7)))))) (_J 29 (_J 13 (_J 22 (_W 0x26cd6924993ba3148a1fad3320b41689907e145681340a2ee39) (_J 22 (_J 36 (_W _hT) (_W (KB _hp 120 0x2602b83fc064d343cdbc98a3bc9bee026c0cc98a1b51))) (_W 0x13e0be3bb71c2b8e2280548a4ae3aeb571ddb8e6292508ebe386a56e384e1e3502a02ce59))) (_J 13 (_J 22 Lw (_J 22 (_W 0x25c27c71a6386a1a639651c54e4e90f71c5b3ee11f48b28e1fe90a93a87459471dd67c71de39) (_W 0x4b8698e1a8698e594715393a43dc716cfb847d22ca3c9f1d690a93a87459471dd44fcb1de39))) (_J 22 Lw (_J 22 (_W 0x508278e2283d8e13c7254925583d8e029d107e148a9ab35621402a0512a04d53c70ee39) (_W 0x5084507b1c278e4a924ab07b1c053a20fc29153560b63a562140298522a04d6ac70ee39))))) (_J 29 (_J 13 (_J 22 NL (_J 22 (_J 36 K4 K9) L6)) (_J 13 (_J 22 M9 (_J 22 L9 LC)) (_J 22 (_W 0x1741c8b3970280b396ecc7566388a3d934043cba21e585f1e438f5a9df36a22ce59) (_J 22 M5 M8)))) (_J 13 (_J 22 NL (_J 22 (_J 36 K4 K9) L6)) (_J 13 (_J 22 M9 (_J 22 L9 LC)) (_J 22 (_W 0x3646cc7911663b591d2c8e15b2f0991ecc8e38a2f0e08a1135eb6639) (_J 22 M5 M8)))))))) 47 ⟨(LP).le,(LP).ge,hH,(LR).le,(LR).ge,(Lg).le,(Lg).ge,(ha).le,(ha).ge,(hcf).le,(hcf).ge,DeP,Lx,(hcr).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩)),(Ln).le,(Ln).ge,hdl,DeS,DeT,(hff).le,(hff).ge,hg,(MT).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,⟨⟨(((_x).2).1).le,(((_x).2).1).ge⟩,⟨(((_x).2).2).le,(((_x).2).2).ge⟩⟩⟩) (fun _x=>⟨(_x).1,⟨⟨(((_x).2).1).le,(((_x).2).1).ge⟩,⟨(((_x).2).2).le,(((_x).2).2).ge⟩⟩⟩)),hh,(CMi).le,(CMi).ge,hm,hmp,ho,(hpb).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩)),(hpe).imp (fun _x=>_x) (fun _x=>⟨(_x).le,(_x).ge⟩),(Clg).le,(Clg).ge,(Bur).le,(Bur).ge,Bv9,Mc,hsc,(hsf).le,(hsf).ge,hwp,(hwr).le,(hwr).ge,hyd,MZ,hzd,_bad,(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ))⟩
   (by decide+kernel)
private theorem Pe
  (a h o g g1 yd zd P wp m yy zz e2 th k kr XC R fw x Vv sc ep pb:ℤ)
  (ha:0<=a) (hh:(-1)<=h) (ho:(-1)<=o) (hg:0<=g) (Mo:0<=g1)
  (hyd:0<=yd) (hzd:0<=zd) (hP:0<=P) (hwp:0<=wp) (hm:0<=m) (Md:m<=2*th)
  (hyy:yy=0\/yy=1) (hff:a+h=2*o+yy) (hsf:o=2*e2+zz) (hwr:th=o+2*g)
  (hep:2*ep-m=0\/2*ep-m=1) (hdl:2*ep-2<=k)
  (hsc:(2*m<=th/\XC<=2)\/(th<=2*m/\XC<=2*m-th+2))
  (hpe:(ep<=th-m/\ep-1<=a+2*R)\/th-m-1-a=2*R)
  (hmp:g-1-R-pb<=P)
  (hpb:(th-ep-h-1<=0/\pb=0)\/(0<=th-ep-h-1/\2*pb-(th-ep-h-1)=0)\/(0<=th-ep-h-1/\2*pb-(th-ep-h-1)=1))
  (hcf:P=e2+2*wp)
  (hcr:(wp=g+zd/\g+zd<=g1+yd)\/(wp=g1+yd/\g1+yd<=g+zd)\/(g+zd=g1+yd/\g+zd<=wp))
  (Clg:fw=wp+(R-g1)) (Ln:k=2*kr)
  (CMi:XC= -(o+2*fw)) (LP:x=e2+wp) (Lg:Vv=kr-2*x)
  (LR:sc=k+R-g1)
  (Bv9: -10<=a+zz+4*sc)
  (chg H az:ℤ) (hH:16<=H) (DeP:0<=chg) (Lx:g1-H<=chg)
  (Bur:4*az=zd+4*x+3*Vv-sc-zz)
  (MT:(g1=0/\zz=0)\/(g1=H/\zd=0/\zz=1)\/(2*H<=g1/\zd=0/\zz=1))
  (Mc:16*az<=5*H\/6*H<=16*az):
  11*(g1-R)<=3*k+30*x+6*zz+3*chg+(28):=by
 suffices BDu:11*(g1-R)-(3*k+30*x+6*zz+3*chg)<=28 by linarith only[BDu]
 have N0:0<=yy:=by rcases hyy with h | h<;>omega
 have MZ:yy<=1:=by rcases hyy with h | h<;>omega
 have DeS:0<=2*ep-m:=by rcases hep with h | h<;>omega
 have DeT:2*ep-m<=1:=by rcases hep with h | h<;>omega
 by_contra! _bad
 let K3:=_W _hU
 let K2:=_W (KB _hU 74 0x62805ed81bc3c043c78009c274600000d)
 let K4:=_W (KB _hT 22 0x1800100000000004000000001)
 let K5:=_W _hV
 let K6:=_W (MH _hV 191 0xb 66 0xa0d2b8a40b000000f)
 let K8:=_W (KB _hU 74 0x1e1ef6d1fe7f600000d)
 let K9:=_W (KB iZ 28 0x700000c0000000007800000000001)
 let L5:=_W (MH oJ 128 0x1c00003 34 0x100000000001)
 let L6:=_W _hW
 let L7:=_W 0x8f07e341241ab922b5ac3441a0307e14628658508a2ee39
 let Kj:=_W _hX
 let L8:=_W 0xbb2571e0d048571c15392ca456b42ca4f01a254144a51a8560a4ee39
 let K7:=_W 0x1aa2da3a0956110da3bbe4ae3ed22aa394a562ae3812ba40899124e0216639
 let L9:=_W _hY
 let LC:=_W (MH _hY 144 0xad4108f04e2b698844dad9cb5 82 0x37)
 let LI:=_W 0x9117280c021c993252c6414a2700651a5c22e227c4651
 let LL:=_W (KB (Qt _hW 15 183 0x1) 3 0x5096a8513ab2e1ef)
 exact AMY 24 6 [H,P,R,Vv,a,az,chg,e2,ep,fw,g,g1,h,k,kr,XC,m,o,pb,sc,th,wp,x,yd,yy,zd,zz] [(LF Aqy (_a SQ ATe)),(LF (_a SQ ATe) Aqy),(LF (_n 16) OX),(_p OB),(LF AW1 (_s (_a ADV Os) Xw)),(LF (_s (_a ADV Os) Xw) AW1),(LF OK (_s AKP (_m 2 Aqy))),(LF (_s AKP (_m 2 Aqy)) OK),(_p QN),(LF OB (_a SQ (_m 2 ATe))),(LF (_a SQ (_m 2 ATe)) OB),(_p QX),(LF (_s Xw OX) QX),(OM (oG (oG (LF ATe (_a Xr AZ3)) (LF (_a Xr AZ3) ATe)) (LF (_a Xr AZ3) (_a Xw AhZ))) (OM (oG (oG (LF ATe (_a Xw AhZ)) (LF (_a Xw AhZ) ATe)) (LF (_a Xw AhZ) (_a Xr AZ3))) (oG (oG (LF (_a Xr AZ3) (_a Xw AhZ)) (LF (_a Xw AhZ) (_a Xr AZ3))) (LF (_a Xr AZ3) ATe)))),(LF ADV (_m 2 AKP)),(LF (_m 2 AKP) ADV),(LF (_s (_m 2 Rw) (_n 2)) ADV),(_p (_s (_m 2 Rw) AIy)),(LF (_s (_m 2 Rw) AIy) (_n 1)),(LF (_a QN lA) (_a (_m 2 AMz) A2W)),(LF (_a (_m 2 AMz) A2W) (_a QN lA)),(_p Xr),(_p Xw),(OM (oG (oG (LF Xw (_n 0)) (LF (_n 0) Xw)) (oG (LF Aqg (_n 0)) (LF (_n 0) Aqg))) (OM (oG (oG (LF Xw OX) (LF OX Xw)) (oG (oG (LF AZ3 (_n 0)) (LF (_n 0) AZ3)) (oG (LF Aqg (_n 1)) (LF (_n 1) Aqg)))) (oG (LF (_m 2 OX) Xw) (oG (oG (LF AZ3 (_n 0)) (LF (_n 0) AZ3)) (oG (LF Aqg (_n 1)) (LF (_n 1) Aqg)))))),(LF (_n (-1)) lA),(LF AHv (_g (_a AMz (_m 2 UC)))),(LF (_g (_a AMz (_m 2 UC))) AHv),(_p AIy),(LF AIy (_m 2 ANL)),(LF (_s (_s (_s Xr (_n 1)) Os) ANp) OB),(LF (_n (-1)) AMz),(OM (oG (LF (_s (_s (_s ANL Rw) lA) (_n 1)) (_n 0)) (oG (LF ANp (_n 0)) (LF (_n 0) ANp))) (OM (oG (_p (_s (_s (_s ANL Rw) lA) (_n 1))) (oG (LF (_s (_m 2 ANp) (_s (_s (_s ANL Rw) lA) (_n 1))) (_n 0)) (LF (_n 0) (_s (_m 2 ANp) (_s (_s (_s ANL Rw) lA) (_n 1)))))) (oG (_p (_s (_s (_s ANL Rw) lA) (_n 1))) (oG (LF (_s (_m 2 ANp) (_s (_s (_s ANL Rw) lA) (_n 1))) (_n 1)) (LF (_n 1) (_s (_m 2 ANp) (_s (_s (_s ANL Rw) lA) (_n 1)))))))),(OM (oG (LF Rw (_s ANL AIy)) (LF (_s Rw (_n 1)) (_a QN (_m 2 Os)))) (oG (LF (_s (_s (_s ANL AIy) (_n 1)) QN) (_m 2 Os)) (LF (_m 2 Os) (_s (_s (_s ANL AIy) (_n 1)) QN)))),(LF UC (_a ATe (_s Os Xw))),(LF (_a ATe (_s Os Xw)) UC),(LF (_m 4 Qh) (_s (_s (_a (_a AZ3 (_m 4 Aqy)) (_m 3 OK)) AW1) Aqg)),(LF (_s (_s (_a (_a AZ3 (_m 4 Aqy)) (_m 3 OK)) AW1) Aqg) (_m 4 Qh)),(LF (_n (-10)) (_a (_a QN Aqg) (_m 4 AW1))),(OM (LF (_m 16 Qh) (_m 5 OX)) (LF (_m 6 OX) (_m 16 Qh))),(OM (oG (LF (_m 2 AIy) ANL) (LF AHv (_n 2))) (oG (LF ANL (_m 2 AIy)) (LF AHv (_a (_s (_m 2 AIy) ANL) (_n 2))))),(LF AMz (_a (_m 2 SQ) Aqg)),(LF (_a (_m 2 SQ) Aqg) AMz),(_p ATe),(LF ANL (_a AMz (_m 2 Xr))),(LF (_a AMz (_m 2 Xr)) ANL),(_p AhZ),(LF A2W (_n 1)),(_p AZ3),(_lt (_n 28) (_s (_m 11 (_s Xw Os)) (_a (_a (_a (_m 3 ADV) (_m 30 Aqy)) (_m 6 Aqg)) (_m 3 QX)))),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0))] (_J 39 (_J 32 (_J 31 (_J 13 (_J 23 K3 (_J 23 L7 L6)) (_J 13 (_J 23 K3 (_J 23 (_W (MH _hu 187 0x1 38 0x600000001)) (_W _hZ))) (_J 23 K3 (_J 23 (_W (MH _hu 187 0x1e5a2043dfcadcc2183b0000000001 38 0x600000001)) (_W (KB _hZ 248 0xf2d7cadcc2183b)))))) (_J 31 (_J 13 (_J 23 K2 (_J 23 L7 L6)) (_J 13 (_J 23 K2 (_J 23 (_W AWq) (_W AVL))) (_J 23 K2 (_J 23 (_W (KB AWq 178 0x5d82962480020001)) (_W (KB AVL 195 0x2ec5cb120001)))))) (_J 13 (_J 23 LL (_J 23 L7 L6)) (_J 13 (_J 23 LC (_J 23 (_W (KB oU 25 0x400003000000000078000000f)) (_W AVM))) (_J 23 LC (_J 23 (_W 0x488391720e4c180539452c64899440308f1119111dc8651) (_W (KB AVM 200 0x2d45cad20001)))))))) (_J 31 (_J 13 (_J 23 K5 (_J 23 K9 L5)) (_J 13 (_J 23 K5 (_J 23 (_W (MH _hw 211 0x1 42 0x18000000001)) (_W (MH _hx 232 0x1 42 0x18000000001)))) (_J 23 K5 (_J 23 (_W (MH _hw 211 0x69800010000000001 42 0x18000000001)) (_W (MH _hx 232 0x69800010000000001 42 0x18000000001)))))) (_J 31 (_J 13 (_J 23 K6 (_J 23 K9 L5)) (_J 13 (_J 23 K6 (_J 23 (_W (MH _hR 90 0x80015e45cf716f8640e79aa05983360f87 28 0x37)) (_W (KB _hR 28 0x800000000700200000007002000d)))) (_J 23 K6 (_J 23 (_W AV6) (_W (MH _hR 208 0x2d453ad20007 28 0x800000000700200000007002000d)))))) (_J 13 (_J 23 LL (_J 23 K9 L5)) (_J 13 (_J 23 L9 (_J 23 (_W (MH _ht 191 0x1 34 0x200000001)) (_W (MH _hz 212 0x1 38 0x200000001)))) (_J 23 L9 (_J 23 (_W (O5 _hM 7 0 0x31942cd21290e6bc91fa061549ec2b9)) (_W (O5 _hK 7 0 0x63284417d8ea1290e684e0f81ed9645ec2b9))))))))) (_J 32 (_J 31 (_J 13 (_J 23 K8 (_J 23 (_W AXp) (_W (Qt _hW 3 1 0x42d44e6812fd7a0b2d6a375a79ff)))) (_J 13 (_J 23 K8 (_J 23 (_W AbW) (_W Adl))) (_J 23 K8 (_J 23 (_W (KB AbW 235 0x1a93e95b018dcc5180b)) (_W (KB Adl 260 0xd49818dcc5180b)))))) (_J 31 (_J 13 (_J 23 K2 (_J 23 L8 LI)) (_J 13 (_J 23 K2 (_J 23 (_W AbX) (_W (MH _hL 223 0x365b01dc92da3 89 0x8000000001)))) (_J 23 K2 (_J 23 (_W (KB AbX 206 0x6cb5d92c51dc92da3)) (_W (KB _hL 89 0x8000000001)))))) (_J 13 (_J 23 (_W Abk) (_J 23 L8 LI)) (_J 13 (_J 23 (_W 0x32d2084901a3056387cb6399201ce48ab8e14c770456c7135268e08f704723be59) (_J 23 (_W AdG) (_W (MH yG 145 0x10000003 37 0x2000000001)))) (_J 23 (_W (KB Abk 146 0x807)) (_J 23 (_W 0x2ec15c72ce38671d646424830671e6522b1a192a4f241a031cd0ac1455c70ee39) (_W 0x1762ce38671d646424830671e6522b1a192a4f2418318ec18e60507e146ec70ee39))))))) (_J 31 (_J 13 (_J 23 K3 (_J 23 (_J 38 K4 (_W Afu)) (_W AhW))) (_J 13 (_J 23 K3 (_J 23 (_W (KB (O5 _hN 11 178 0x19) 0 0xc5844f06f19440f1d08febb012639)) (_W (KB (O5 _hO 4 188 0x19) 0 0x31610bacb2450010a3245a546b7e0da9)))) (_J 23 K3 (_J 23 (_W 0x5a8278e121ec70ee3c49320f6380bca0fcc81902225c2399100540a11d3c70ee39) (_W 0xb50487b1c3b8f124c83d8e02f283f320640889745b1d99100530a13eac70ee39))))) (_J 31 (_J 13 (_J 23 Kj (_J 23 (_J 38 K4 (_W (KB Afu 87 0x5293adcf194a59b3378e774b68330cf04d605521a051e89027))) K7)) (_J 13 (_J 23 Kj (_J 23 (_W Abl) (_W AhX))) (_J 23 Kj (_J 23 (_W (KB Abl 205 0x7e8487a5f0020007)) (_W (KB AhX 226 0x3f47b3d20007)))))) (_J 13 (_J 23 (_W Aes) (_J 23 (_J 38 K4 (_W (KB Afu 87 0x529308e35afe15d835752bc7ce727979bc349aeead409d4e89297))) K7)) (_J 13 (_J 23 (_W 0x2a63ba22d4228cd8f456cbdf426c74c638f62d47347033659631ccd8e67071063c831c93797482cb2a4e59) (_J 23 (_W (KB _hN 70 0xca37870007)) (_W (KB _hO 86 0x30000001)))) (_J 23 (_W (KB Aes 194 0x20003)) (_J 23 (_W (MH _hN 185 0x5aaf39dd517c9ed67 70 0xca37870007)) (_W (MH _hO 202 0x2d57817c9ed67 86 0x30000001)))))))))) 49 ⟨(LP).le,(LP).ge,hH,hP,(LR).le,(LR).ge,(Lg).le,(Lg).ge,ha,(hcf).le,(hcf).ge,DeP,Lx,(hcr).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩)),(Ln).le,(Ln).ge,hdl,DeS,DeT,(hff).le,(hff).ge,hg,Mo,(MT).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,⟨⟨(((_x).2).1).le,(((_x).2).1).ge⟩,⟨(((_x).2).2).le,(((_x).2).2).ge⟩⟩⟩) (fun _x=>⟨(_x).1,⟨⟨(((_x).2).1).le,(((_x).2).1).ge⟩,⟨(((_x).2).2).le,(((_x).2).2).ge⟩⟩⟩)),hh,(CMi).le,(CMi).ge,hm,Md,hmp,ho,(hpb).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩)),(hpe).imp (fun _x=>_x) (fun _x=>⟨(_x).le,(_x).ge⟩),(Clg).le,(Clg).ge,(Bur).le,(Bur).ge,Bv9,Mc,hsc,(hsf).le,(hsf).ge,hwp,(hwr).le,(hwr).ge,hyd,MZ,hzd,_bad,(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ))⟩
   (by decide+kernel)
private theorem P8
  (a h o g g1 yd zd P wp m yy zz e2 th k kr XC R fw x Vv sc ep pb:ℤ)
  (ha:0<=a) (hh:(-1)<=h) (ho:(-1)<=o) (hg:0<=g) (Mo:0<=g1)
  (hyd:0<=yd) (hzd:0<=zd) (hP:0<=P) (hwp:0<=wp) (hm:0<=m) (Md:m<=2*th)
  (hyy:yy=0\/yy=1) (hff:a+h=2*o+yy) (hsf:o=2*e2+zz) (hwr:th=o+2*g)
  (hep:2*ep-m=0\/2*ep-m=1) (hdl:2*ep-2<=k)
  (hsc:(2*m<=th/\XC<=2)\/(th<=2*m/\XC<=2*m-th+2))
  (hpe:(ep<=th-m/\ep-1<=a+2*R)\/th-m-1-a=2*R)
  (hmp:g-1-R-pb<=P)
  (hpb:(th-ep-h-1<=0/\pb=0)\/(0<=th-ep-h-1/\2*pb-(th-ep-h-1)=0)\/(0<=th-ep-h-1/\2*pb-(th-ep-h-1)=1))
  (hcf:P=e2+2*wp)
  (hcr:(wp=g+zd/\g+zd<=g1+yd)\/(wp=g1+yd/\g1+yd<=g+zd)\/(g+zd=g1+yd/\g+zd<=wp))
  (Clg:fw=wp+(R-g1)) (Ln:k=2*kr)
  (CMi:XC= -(o+2*fw)) (LP:x=e2+wp) (Lg:Vv=kr-2*x)
  (LR:sc=k+R-g1)
  (Bv9: -11<=a+zz+4*sc)
  (chg H az:ℤ) (hH:16<=H) (DeP:0<=chg) (Lx:g1-H<=chg)
  (Bur:4*az=zd+4*x+3*Vv-sc-zz)
  (MT:(g1=0/\zz=0)\/(g1=H/\zd=0/\zz=1)\/(2*H<=g1/\zd=0/\zz=1))
  (Mc:16*az<=5*H\/6*H<=16*az):
  11*(g1-R)<=3*k+30*x+6*zz+3*chg+(30):=by
 suffices BDu:11*(g1-R)-(3*k+30*x+6*zz+3*chg)<=30 by linarith only[BDu]
 have N0:0<=yy:=by rcases hyy with h | h<;>omega
 have MZ:yy<=1:=by rcases hyy with h | h<;>omega
 have DeS:0<=2*ep-m:=by rcases hep with h | h<;>omega
 have DeT:2*ep-m<=1:=by rcases hep with h | h<;>omega
 by_contra! _bad
 let K3:=_W (KB _hU 74 0x62805ed81bc3c043c78009c274600400d)
 let K2:=_W (MH _hX 167 0x17 66 0x982046004f)
 let K4:=_W (MH oK 196 0x40000001 22 0x1)
 let K5:=_W (KB _hV 80 0x1)
 let K6:=_W (MH _hV 191 0xb 66 0xa0d2b8a40b000400f)
 let K8:=_W (KB _hU 88 0x1)
 let K9:=_W (MH AV6 181 0x1801 75 0xf)
 let L5:=_W (MH oJ 128 0x1c00003 34 0x1)
 let L6:=_W (KB _hW 68 0x1)
 let L7:=_W (KB _hX 72 0x1)
 let Kj:=_W (KB AXp 48 0xf)
 let L8:=_W (KB (O5 Aes 7 218 0x1) 0 0x5fa2c4d91980df927ab9)
 let K7:=_W (KB _hY 99 0x1)
 let L9:=_W (KB _hY 82 0x2b50423c138ada621136b672d4000000000020037)
 let LC:=_W 0x9117280c021c993252c6414a270065185c22e227c4651
 let LI:=_W 0x5a9258f0c824258edc96568a2e4d5819172aac02a0509eee39
 let LL:=_W (KB (Qt _hW 15 183 0x1) 3 0x4e96a8513ab2e1ef)
 exact AMY 24 6 [H,P,R,Vv,a,az,chg,e2,ep,fw,g,g1,h,k,kr,XC,m,o,pb,sc,th,wp,x,yd,yy,zd,zz] [(LF Aqy (_a SQ ATe)),(LF (_a SQ ATe) Aqy),(LF (_n 16) OX),(_p OB),(LF AW1 (_s (_a ADV Os) Xw)),(LF (_s (_a ADV Os) Xw) AW1),(LF OK (_s AKP (_m 2 Aqy))),(LF (_s AKP (_m 2 Aqy)) OK),(_p QN),(LF OB (_a SQ (_m 2 ATe))),(LF (_a SQ (_m 2 ATe)) OB),(_p QX),(LF (_s Xw OX) QX),(OM (oG (oG (LF ATe (_a Xr AZ3)) (LF (_a Xr AZ3) ATe)) (LF (_a Xr AZ3) (_a Xw AhZ))) (OM (oG (oG (LF ATe (_a Xw AhZ)) (LF (_a Xw AhZ) ATe)) (LF (_a Xw AhZ) (_a Xr AZ3))) (oG (oG (LF (_a Xr AZ3) (_a Xw AhZ)) (LF (_a Xw AhZ) (_a Xr AZ3))) (LF (_a Xr AZ3) ATe)))),(LF ADV (_m 2 AKP)),(LF (_m 2 AKP) ADV),(LF (_s (_m 2 Rw) (_n 2)) ADV),(_p (_s (_m 2 Rw) AIy)),(LF (_s (_m 2 Rw) AIy) (_n 1)),(LF (_a QN lA) (_a (_m 2 AMz) A2W)),(LF (_a (_m 2 AMz) A2W) (_a QN lA)),(_p Xw),(OM (oG (oG (LF Xw (_n 0)) (LF (_n 0) Xw)) (oG (LF Aqg (_n 0)) (LF (_n 0) Aqg))) (OM (oG (oG (LF Xw OX) (LF OX Xw)) (oG (oG (LF AZ3 (_n 0)) (LF (_n 0) AZ3)) (oG (LF Aqg (_n 1)) (LF (_n 1) Aqg)))) (oG (LF (_m 2 OX) Xw) (oG (oG (LF AZ3 (_n 0)) (LF (_n 0) AZ3)) (oG (LF Aqg (_n 1)) (LF (_n 1) Aqg)))))),(LF (_n (-1)) lA),(LF AHv (_g (_a AMz (_m 2 UC)))),(LF (_g (_a AMz (_m 2 UC))) AHv),(_p AIy),(LF AIy (_m 2 ANL)),(LF (_s (_s (_s Xr (_n 1)) Os) ANp) OB),(LF (_n (-1)) AMz),(OM (oG (LF (_s (_s (_s ANL Rw) lA) (_n 1)) (_n 0)) (oG (LF ANp (_n 0)) (LF (_n 0) ANp))) (OM (oG (_p (_s (_s (_s ANL Rw) lA) (_n 1))) (oG (LF (_s (_m 2 ANp) (_s (_s (_s ANL Rw) lA) (_n 1))) (_n 0)) (LF (_n 0) (_s (_m 2 ANp) (_s (_s (_s ANL Rw) lA) (_n 1)))))) (oG (_p (_s (_s (_s ANL Rw) lA) (_n 1))) (oG (LF (_s (_m 2 ANp) (_s (_s (_s ANL Rw) lA) (_n 1))) (_n 1)) (LF (_n 1) (_s (_m 2 ANp) (_s (_s (_s ANL Rw) lA) (_n 1)))))))),(OM (oG (LF Rw (_s ANL AIy)) (LF (_s Rw (_n 1)) (_a QN (_m 2 Os)))) (oG (LF (_s (_s (_s ANL AIy) (_n 1)) QN) (_m 2 Os)) (LF (_m 2 Os) (_s (_s (_s ANL AIy) (_n 1)) QN)))),(LF UC (_a ATe (_s Os Xw))),(LF (_a ATe (_s Os Xw)) UC),(LF (_m 4 Qh) (_s (_s (_a (_a AZ3 (_m 4 Aqy)) (_m 3 OK)) AW1) Aqg)),(LF (_s (_s (_a (_a AZ3 (_m 4 Aqy)) (_m 3 OK)) AW1) Aqg) (_m 4 Qh)),(LF (_n (-11)) (_a (_a QN Aqg) (_m 4 AW1))),(OM (LF (_m 16 Qh) (_m 5 OX)) (LF (_m 6 OX) (_m 16 Qh))),(OM (oG (LF (_m 2 AIy) ANL) (LF AHv (_n 2))) (oG (LF ANL (_m 2 AIy)) (LF AHv (_a (_s (_m 2 AIy) ANL) (_n 2))))),(LF AMz (_a (_m 2 SQ) Aqg)),(LF (_a (_m 2 SQ) Aqg) AMz),(_p ATe),(LF ANL (_a AMz (_m 2 Xr))),(LF (_a AMz (_m 2 Xr)) ANL),(_p AhZ),(LF A2W (_n 1)),(_p AZ3),(_lt (_n 30) (_s (_m 11 (_s Xw Os)) (_a (_a (_a (_m 3 ADV) (_m 30 Aqy)) (_m 6 Aqg)) (_m 3 QX)))),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0)),(_p (_n 0))] (_J 38 (_J 31 (_J 30 (_J 13 (_J 22 K2 (_J 22 (_W 0xf507eae381a2e568c7d5e397244c2682b8f5c8a709a93465c70e525c723be59) L6)) (_J 13 (_J 22 K2 (_J 22 (_W (MH _hu 187 0x1 38 0x30000600000001)) (_W (KB _hZ 90 0x1)))) (_J 22 K2 (_J 22 (_W (MH _hu 187 0x1e5a2043dfcadcc2183b0000000001 38 0x30000600000001)) (_W (MH _hZ 248 0xf2d7cadcc2183b 90 0x1)))))) (_J 30 (_J 13 (_J 22 L7 (_J 22 LI L6)) (_J 13 (_J 22 L7 (_J 22 (_W (KB AWq 86 0x7)) (_W (KB AVL 86 0x1)))) (_J 22 L7 (_J 22 (_W (MH AWq 178 0x5d82962480020001 86 0x7)) (_W (MH AVL 195 0x2ec5cb120001 86 0x1)))))) (_J 13 (_J 22 LL (_J 22 LI L6)) (_J 13 (_J 22 L9 (_J 22 (_W (KB AdG 85 0x7)) (_W (KB AVM 85 0x1)))) (_J 22 L9 (_J 22 (_W (MH AdG 183 0x5a8275a4f0020001 85 0x7)) (_W (MH AVM 200 0x2d45cad20001 85 0x1)))))))) (_J 30 (_J 13 (_J 22 K5 (_J 22 K9 L5)) (_J 13 (_J 22 K5 (_J 22 (_W (MH _hw 211 0x1 42 0x400000018000000001)) (_W (MH _hx 232 0x1 42 0x80000018000000001)))) (_J 22 K5 (_J 22 (_W (MH _hw 211 0x69800010000000001 42 0x400000018000000001)) (_W (MH _hx 232 0x69800010000000001 42 0x80000018000000001)))))) (_J 30 (_J 13 (_J 22 K6 (_J 22 K9 L5)) (_J 13 (_J 22 K6 (_J 22 (_W 0x16a096394b1e19049260963ccad154281912664c4280540a44d52c70ee39) (_W (KB _hR 28 0x800000000700000000007002000d)))) (_J 22 K6 (_J 22 (_W (KB AV6 75 0xf)) (_W (MH _hR 208 0x2d453ad20007 28 0x800000000700000000007002000d)))))) (_J 13 (_J 22 LL (_J 22 K9 L5)) (_J 13 (_J 22 K7 (_J 22 (_W (MH _ht 191 0x1 34 0xe000000200000001)) (_W (MH _hz 212 0x1 38 0x2000000200000001)))) (_J 22 K7 (_J 22 (_W (O5 _hM 7 0 0x31942cea1290e6bc91fa061549ec2b9)) (_W (O5 _hK 7 0 0x63284417d8e21290e684e0f81ed9645ec2b9))))))))) (_J 31 (_J 30 (_J 13 (_J 22 K2 (_J 22 Kj (_W (Qt _hW 3 1 0x42d44e6812f57a0b2d6a375a79ff)))) (_J 13 (_J 22 K2 (_J 22 (_W (KB AbW 84 0x3)) (_W (KB Adl 88 0x1)))) (_J 22 K2 (_J 22 (_W (MH AbW 235 0x1a93e95b018dcc5180b 84 0x3)) (_W (MH Adl 260 0xd49818dcc5180b 88 0x1)))))) (_J 30 (_J 13 (_J 22 K3 (_J 22 Kj LC)) (_J 13 (_J 22 K3 (_J 22 (_W (KB AbX 89 0x7)) (_W (MH _hL 223 0x365b01dc92da3 128 0x1)))) (_J 22 K3 (_J 22 (_W (MH AbX 206 0x6cb5d92c51dc92da3 89 0x7)) (_W (KB _hL 128 0x1)))))) (_J 13 (_J 22 (_W (MH AXp 160 0x1 48 0xf)) (_J 22 Kj LC)) (_J 13 (_J 22 (_W (MH jY 125 0xc00000003 20 0x1)) (_J 22 (_W (KB _hJ 137 0x7)) (_W 0x5a8bb8ecc8a4a90771e650ce6c9482b8e9489b00a614f368c70ee39))) (_J 22 (_W (MH Abk 146 0x807 45 0x3)) (_J 22 (_W 0x2ec15c72de386f1d0504849160de3cca457948442524598b18d0ac1455c70ee39) (_W 0x1762de386f1d0504849160de3cca45794844252458318e858c60507e146ec70ee39))))))) (_J 30 (_J 13 (_J 22 K8 (_J 22 (_J 37 K4 (_W (Qt Afu 7 0 0x1b348308f19f941a959d5d5))) (_W (KB AhW 69 0x1)))) (_J 13 (_J 22 K8 (_J 22 (_W (MH _hE 137 0x1 25 0x3800010000f)) (_W (MH _hF 154 0x1 31 0x8000100001)))) (_J 22 K8 (_J 22 (_W 0x9107a011a432a04830d203520fc18f4b58330631119111de8651) (_W (MH yF 119 0x4811461deb142282c69d52a9 31 0x1)))))) (_J 30 (_J 13 (_J 22 K3 (_J 22 (_J 37 K4 (_W (KB Afu 87 0x5293adcf194a59b3378e774b68330cf04d605521a051e89427))) L8)) (_J 13 (_J 22 K3 (_J 22 (_W (KB Abl 89 0x7)) (_W (KB AhX 93 0x1)))) (_J 22 K3 (_J 22 (_W (MH Abl 205 0x7e8487a5f0020007 89 0x7)) (_W (MH AhX 226 0x3f47b3d20007 93 0x1)))))) (_J 13 (_J 22 (_W (KB Aes 65 0x1)) (_J 22 (_J 37 K4 (_W (MH _he 148 0xa7b2898bd0a1743615169571480e25db03c0f95 25 0x3))) L8)) (_J 13 (_J 22 (_W 0x7ea8464e33eb1cbb8f9220999109c60a63ac62740ea1d21edde39) (_J 22 (_W (KB _hN 97 0x3)) (_W (KB _hO 70 0x1946f0000000007)))) (_J 22 (_W 0x4898110a192648097163a0648a80f10a2b43691914e0750e8b58f55c73de39) (_J 22 (_W (MH _hN 185 0x5aaf39dd517c9ed67 97 0x3)) (_W (MH _hO 202 0x2d57817c9ed67 70 0x1946f0000000007)))))))))) 48 ⟨(LP).le,(LP).ge,hH,hP,(LR).le,(LR).ge,(Lg).le,(Lg).ge,ha,(hcf).le,(hcf).ge,DeP,Lx,(hcr).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩) (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,(_x).2⟩)),(Ln).le,(Ln).ge,hdl,DeS,DeT,(hff).le,(hff).ge,Mo,(MT).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨⟨((_x).1).le,((_x).1).ge⟩,⟨⟨(((_x).2).1).le,(((_x).2).1).ge⟩,⟨(((_x).2).2).le,(((_x).2).2).ge⟩⟩⟩) (fun _x=>⟨(_x).1,⟨⟨(((_x).2).1).le,(((_x).2).1).ge⟩,⟨(((_x).2).2).le,(((_x).2).2).ge⟩⟩⟩)),hh,(CMi).le,(CMi).ge,hm,Md,hmp,ho,(hpb).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>(_x).imp (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩) (fun _x=>⟨(_x).1,⟨((_x).2).le,((_x).2).ge⟩⟩)),(hpe).imp (fun _x=>_x) (fun _x=>⟨(_x).le,(_x).ge⟩),(Clg).le,(Clg).ge,(Bur).le,(Bur).ge,Bv9,Mc,hsc,(hsf).le,(hsf).ge,hwp,(hwr).le,(hwr).ge,hyd,MZ,hzd,_bad,(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ)),(le_refl (0:ℤ))⟩
   (by decide+kernel)
private theorem N6 {k:ZR} {n:lI}
  (data:AIk k n):
  (n.ABa=n.Ajb+n.kU/\
   n.Ajb+n.kU<=n.Np+n.AOs) \/
  (n.ABa=n.Np+n.AOs/\
   n.Np+n.AOs<=n.Ajb+n.kU) \/
  (n.Ajb+n.kU=n.Np+n.AOs/\
   n.Ajb+n.kU<=n.ABa):=by
 have h1:=data.DZf
 have h2:=data.DO0
 have h3:=data.LEB
 omega
private theorem N7 (n:lI):
  2*n.ATJ-n.AGU=0\/2*n.ATJ-n.AGU=1:=by
 unfold lI.ATJ;omega
private theorem P6 {k:ZR} {n:lI}
  (data:AIk k n):
  (2*n.AGU<=n.AI5/\n.Bra<=2*k.lowAllowance) \/
  (n.AI5<=2*n.AGU/\
   n.Bra<=2*n.AGU-n.AI5+2*k.lowAllowance):=by
 have h:=data.CLx
 rcases le_total (2*n.AGU) n.AI5 with hle | hle
 .left;exact ⟨hle,by rw[max_eq_left (by omega)] at h;omega⟩
 .right;exact ⟨hle,by rw[max_eq_right (by omega)] at h;omega⟩
private theorem P5 {k:ZR} {n:lI}
  (data:AIk k n):
  (n.ATJ<=n.AI5-n.AGU/\
   n.ATJ-k.lowAllowance<=n.leading+2*n.W4) \/
  n.AI5-n.AGU-k.lowAllowance-n.leading=2*n.W4:=by
 by_cases h:n.ATJ>n.AI5-n.AGU
 .exact Or.inr (data.EGZ h)
 .left
  have hle:n.ATJ<=n.AI5-n.AGU:=le_of_not_gt h
  have hp:=data.AEc
  rw[min_eq_left hle] at hp
  exact ⟨hle,hp⟩
private theorem On {k:ZR} {n:lI}:
  let rem:=n.AI5-n.ATJ-n.middle-k.lowAllowance
  (rem<=0/\n.AXk k.lowAllowance=0) \/
  (0<=rem/\2*n.AXk k.lowAllowance-rem=0) \/
  (0<=rem/\2*n.AXk k.lowAllowance-rem=1):=by
 dsimp only[lI.AXk]
 set rem:=n.AI5-n.ATJ-n.middle-k.lowAllowance
 rcases le_total rem 0 with hle | hle
 .left;exact ⟨hle,by rw[max_eq_left hle];decide⟩
 .right
  rw[max_eq_right hle]
  omega
theorem AIk.uCV3 {k:ZR} {n:lI}
  (data:AIk k n) (az orderH charge:ℤ) (hH:16<=orderH)
  (N4:4*az=n.kU+4*n.Xq+
   3*n.BmC-n.Akp-n.RE)
  (N1:0<=charge) (N2:n.Np-orderH<=charge)
  (Nz:n.Np<=0\/orderH<=n.Np)
  (O0:n.Np<=orderH\/2*orderH<=n.Np)
  (N5:16*az<=5*orderH\/6*orderH<=16*az):
  11*(n.Np-n.W4)<=3*n.oA+30*n.Xq+6*n.RE+3*charge+k.u4o:=by
 have hsc:=P6 data
 have hpe:=P5 data
 have hpb:=On (k:=k) (n:=n)
 have O2:k.isNode=0 ->
   (n.Np=0/\n.RE=0)\/(n.Np=0/\n.RE=1) \/
   (n.Np=orderH/\n.kU=0/\n.RE=0) \/
   (2*orderH<=n.Np/\n.kU=0/\n.RE=0):=by
  intro hk
  have hg0:=data.Awx
  rcases Nz with h0 | h1
  .have h0':n.Np=0:=by omega
   rcases data.A7M with hz | hz
   .exact Or.inl ⟨h0',hz⟩
   .exact Or.inr (Or.inl ⟨h0',hz⟩)
  .have hzd:n.kU=0:=by rcases data.A3N with h | h<;>omega
   have Mp:=data.EV3 hk (by omega)
   rcases O0 with hle | hge
   .exact Or.inr (Or.inr (Or.inl ⟨by omega,hzd,Mp⟩))
   .exact Or.inr (Or.inr (Or.inr ⟨hge,hzd,Mp⟩))
 have N8:k.isNode=1 ->
   (n.Np=0/\n.RE=0) \/
   (n.Np=orderH/\n.kU=0/\n.RE=1) \/
   (2*orderH<=n.Np/\n.kU=0/\n.RE=1):=by
  intro hk
  have hg0:=data.Awx
  have Mp:=data.BO2 hk
  rcases Nz with h0 | h1
  .have h0':n.Np=0:=by omega
   rw[h0'] at Mp;simp at Mp;exact Or.inl ⟨h0',Mp⟩
  .have hzd:n.kU=0:=by rcases data.A3N with h | h<;>omega
   rw[if_pos (by omega)] at Mp
   rcases O0 with hle | hge
   .exact Or.inr (Or.inl ⟨by omega,hzd,Mp⟩)
   .exact Or.inr (Or.inr ⟨hge,hzd,Mp⟩)
 cases k with
 | Apr=>
  simp only[ZR.lowAllowance,ZR.u4o,mul_zero,add_zero,sub_zero] at hsc hpe hpb ⊢
  have BDu:=PL
   n.leading n.middle n.AVK n.Ajb n.Np
   n.AOs n.kU n.BW7 n.ABa n.AGU
   n.AUI n.RE n.Aiw n.AI5 n.oA
   n.tE n.Bra n.W4 n.BYk n.Xq
   n.BmC n.Akp n.ATJ (n.AXk 0)
   data.BL8 (by simpa [ZR.lowAllowance] using data.Avg)
   (by simpa [ZR.lowAllowance] using data.uiX)
   data.BmB data.Awx
   data.AmB data.BFv
   data.EVr data.A1b data.Bxn data.CQ7
   data.A1c data.A0I data.Zd data.tX
   (N7 n) (by simpa [ZR.lowAllowance] using data.CcU)
   hsc hpe (by simpa [ZR.lowAllowance] using data.B84) hpb
   data.umD (N6 data)
   data.BJv data.det_eq data.XC data.AmH data.CNO data.BTx
   charge orderH az hH N1 N2 N4 (O2 rfl) N5
  simpa [lI.FlJ] using BDu
 | high=>
  simp only[ZR.lowAllowance,ZR.u4o,mul_zero,add_zero,sub_zero] at hsc hpe hpb ⊢
  have BDu:=PR
   n.leading n.middle n.AVK n.Ajb n.Np
   n.AOs n.kU n.BW7 n.ABa n.AGU
   n.AUI n.RE n.Aiw n.AI5 n.oA
   n.tE n.Bra n.W4 n.BYk n.Xq
   n.BmC n.Akp n.ATJ (n.AXk 0)
   (data.FkX rfl) (by simpa [ZR.lowAllowance] using data.Avg)
   (by simpa [ZR.lowAllowance] using data.uiX)
   data.BmB data.Awx
   data.AmB data.BFv
   data.EVr data.A1b data.Bxn data.CQ7
   data.A1c data.A0I data.Zd data.tX
   (N7 n) (by simpa [ZR.lowAllowance] using data.CcU)
   hsc hpe (by simpa [ZR.lowAllowance] using data.B84) hpb
   data.umD (N6 data)
   data.BJv data.det_eq data.XC data.AmH data.CNO data.BTx
   (by have:=data.IaA rfl (Or.inl rfl);omega)
   charge orderH az hH N1 N2 N4 (N8 rfl) N5
  simpa [lI.FlJ] using BDu
 | exception=>
  simp only[ZR.lowAllowance,ZR.u4o,mul_zero,add_zero,sub_zero] at hsc hpe hpb ⊢
  have BDu:=P9
   n.leading n.middle n.AVK n.Ajb n.Np
   n.AOs n.kU n.BW7 n.ABa n.AGU
   n.AUI n.RE n.Aiw n.AI5 n.oA
   n.tE n.Bra n.W4 n.BYk n.Xq
   n.BmC n.Akp n.ATJ (n.AXk 0)
   (data.GRP rfl) (by simpa [ZR.lowAllowance] using data.Avg)
   (by simpa [ZR.lowAllowance] using data.uiX)
   data.BmB data.Awx
   data.AmB data.BFv
   data.EVr data.A1b data.Bxn data.CQ7
   data.A1c data.A0I data.Zd data.tX
   (N7 n) (by simpa [ZR.lowAllowance] using data.CcU)
   hsc hpe (by simpa [ZR.lowAllowance] using data.B84) hpb
   data.umD (N6 data)
   data.BJv data.det_eq data.XC data.AmH data.CNO data.BTx
   (by have:=data.IaA rfl (Or.inr (Or.inl rfl));omega)
   charge orderH az hH N1 N2 N4 (N8 rfl) N5
  simpa [lI.FlJ] using BDu
 | three=>
  simp only[ZR.lowAllowance,ZR.u4o,mul_zero,add_zero,sub_zero] at hsc hpe hpb ⊢
  have BDu:=P7
   n.leading n.middle n.AVK n.Ajb n.Np
   n.AOs n.kU n.BW7 n.ABa n.AGU
   n.AUI n.RE n.Aiw n.AI5 n.oA
   n.tE n.Bra n.W4 n.BYk n.Xq
   n.BmC n.Akp n.ATJ (n.AXk 0)
   (data.CWL rfl) (data.DPA rfl)
   (by simpa [ZR.lowAllowance] using data.uiX)
   data.BmB data.Awx
   data.AmB data.BFv
   data.EVr data.A1b data.Bxn data.CQ7
   data.A1c data.A0I data.Zd data.tX
   (N7 n) (by simpa [ZR.lowAllowance] using data.CcU)
   hsc hpe (by simpa [ZR.lowAllowance] using data.B84) hpb
   data.umD (N6 data)
   data.BJv data.det_eq data.XC data.AmH data.CNO data.BTx
   (by have:=data.GRj rfl;omega)
   charge orderH az hH N1 N2 N4 (N8 rfl) N5
  simpa [lI.FlJ] using BDu
 | one=>
  simp only[ZR.lowAllowance,ZR.u4o,mul_one] at hsc hpe hpb ⊢
  have BDu:=Pe
   n.leading n.middle n.AVK n.Ajb n.Np
   n.AOs n.kU n.BW7 n.ABa n.AGU
   n.AUI n.RE n.Aiw n.AI5 n.oA
   n.tE n.Bra n.W4 n.BYk n.Xq
   n.BmC n.Akp n.ATJ (n.AXk 1)
   data.BL8 (by simpa [ZR.lowAllowance] using data.Avg)
   (by simpa [ZR.lowAllowance] using data.uiX)
   data.BmB data.Awx
   data.AmB data.BFv
   data.EVr data.A1b data.Bxn data.CQ7
   data.A1c data.A0I data.Zd data.tX
   (N7 n) (by simpa [ZR.lowAllowance] using data.CcU)
   hsc hpe (by simpa [ZR.lowAllowance] using data.B84) hpb
   data.umD (N6 data)
   data.BJv data.det_eq data.XC data.AmH data.CNO data.BTx
   (by have:=data.GR4 rfl;omega)
   charge orderH az hH N1 N2 N4 (N8 rfl) N5
  simpa [lI.FlJ] using BDu
 | zero=>
  simp only[ZR.lowAllowance,ZR.u4o,mul_one] at hsc hpe hpb ⊢
  have BDu:=P8
   n.leading n.middle n.AVK n.Ajb n.Np
   n.AOs n.kU n.BW7 n.ABa n.AGU
   n.AUI n.RE n.Aiw n.AI5 n.oA
   n.tE n.Bra n.W4 n.BYk n.Xq
   n.BmC n.Akp n.ATJ (n.AXk 1)
   data.BL8 (by simpa [ZR.lowAllowance] using data.Avg)
   (by simpa [ZR.lowAllowance] using data.uiX)
   data.BmB data.Awx
   data.AmB data.BFv
   data.EVr data.A1b data.Bxn data.CQ7
   data.A1c data.A0I data.Zd data.tX
   (N7 n) (by simpa [ZR.lowAllowance] using data.CcU)
   hsc hpe (by simpa [ZR.lowAllowance] using data.B84) hpb
   data.umD (N6 data)
   data.BJv data.det_eq data.XC data.AmH data.CNO data.BTx
   (by have:=data.FkH rfl;omega)
   charge orderH az hH N1 N2 N4 (N8 rfl) N5
  simpa [lI.FlJ] using BDu
