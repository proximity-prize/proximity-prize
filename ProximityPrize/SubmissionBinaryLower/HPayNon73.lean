import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.FlatPoint74
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.ThinSite69
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsHPayNon73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
private abbrev JA:=(jI 3224592 0x56c583e10f700578fdc67e27ee33f439cd0639cd0162e58b98f70054c395b8726ee07f713ee734407fd5153af23f719fbe909e9a3c67f838f)
private abbrev JB:=(jI 3159054 0x11a1b292f1221eaf836d2fff8d37abe269bd5f023edb4bff3b685d7c97196fdc0fdf3f1bc13f861197c5fffed2e34deafb061197842f)
private abbrev JC:=(nNo 0x201fe22c1f407652ef2a4bbf154977e48f72b4409a22b48eda191eb47f293d5fdbff9a26ed347b95aa09a22cca8927825f2a4bbf6136b7e653683838f)
private abbrev JD:=(jI 3159054 0x11a1b292f1221eaf836d2fff8d37abe269bd5f023edb4bff3b685d7c97196fdbff861197c6f9f8de0a7dfffed2e34deafb061197842f)
private abbrev JE:=(nGG 0x34c1ef08aa04f72a4bbe154977c536b7904dadf96e2b70e52af1d785ef0d4015ee0ff36b7b219b02a54977ad36b7276977f071f)
private abbrev JF:=(nDU 0x68307be455027f2a4bbe2a92efe89b5bee252afca4f57e2e3067b8bf2a813c0ef80cd82e54977d84dadf3b4bbf838f)
private abbrev JG:=(nCT 0x21e623860cd802922e7e0aa4bbe0aa4bbe6cdade0fcc4707eb47878fd0bc1d9bbbdc5fe78f47a648b9fbe9b5b89da5dff8)
private abbrev JH:=(jI 2962446 0xd183de2aa04e6066c072a4bbe254977f6be997ba52af1b6977f524f57eea7e97c27cd49775936b74d5027038f)
private abbrev JI:=(nDU 0x68307be455027b00cd82ea92ef8aa4bbfa26d6fb894abeee30678ddb71edf7f6977fd2a4bbc19f84dadf255027838f)
private abbrev JJ:=(nB8 0xb2a637bfec79a5439d38)
private abbrev JK:=(nG 0x83a884)
private abbrev JL:=(nNU 0x1a183df25502781ef26d6f9aa813c5c60ce24a55f51150f991295dd5f819b05c73aee3525df9136b7842f)
private abbrev JM:=(nJ8 0x103cc47980cd82548b9fc49b5be33cc4785e3d1e13d68f94bc57e12db87852267eebfe9173f2d4977d226d6f085f)
private abbrev JN:=(nAs 0xc0421d8c0ee211c08)
private abbrev JO:=(nDU 0x68307be455027b00cd82ea92ef8aa4bbfa26d6fb894abeee30678ddb71edf7f6977fd2a4bbc19f84dadf255027838f)
private abbrev JP:=(nNn 0xd08ec1e236977c13808ff1525df12a4bbfa136b7cd3808f9c2364f924f57ee07e1baa7829f5abf42e2a4bbec136b7842f)
private abbrev JQ:=(nNn 0x684760f11b4bbe09c047d96afd0b9525df12a4bbfa136b7cd3808f9c2364f924f57ee2fc54977821f86ea9e047c136b7842f)
private abbrev JR:=(nNW 0x1e48b9f01e623cc066c1b936b7c67988f0aa4bbce5e2bf0a90abc322a7f6b7f3d68f859fd4977d226d6f085f)
private abbrev JS:=(nI 0x832836c22)
private abbrev JT:=(nG 0x81ac14)
private abbrev JU:=(nG 0x82ec1e)
private abbrev JV:=(nDo 0x208879bfe)
private abbrev JW:=(nDP 0xf01d6f1014f)
private abbrev JX:=(nG 0x836c24)
private abbrev JY:=(nKp 0x218654d4149460f9d6fad90a050f)
private abbrev JZ:=(WD 27 JX (nKz 0x1785190783fcebcc9b))
private abbrev Ja:=(jI 2491922 0x445df88e18df884b8b07a0c6a1c36350e03400709a00383c583c1a16ce0bfb87168fca8342d9dc5fe215fa9df88e1993e715a0039a37e236)
private abbrev Jb:=(nE7 0x5854faff57abe006d05a8211af86846be29b4168291e5e0afc81ea6704160a91713f9a8e9c431c414faff367d7133ebb6)
private abbrev Jc:=(nE7 0xb0a9f5fe184fafa3d5f003682d4108d7c34235f14da0b4148f2f057e40f533820b0548b89fcd474e218e20a7d7fab3ebb8)
private abbrev Jd:=(nG 0x836878)
private abbrev Je:=(nK 0x1c0c42c706b09c864)
private abbrev Jf:=(nP 0x3844864c3061310b9c16)
private abbrev Jg:=(nK 0x1c0c42e706b09c866)
private abbrev Jh:=(nDg 0x5c28218ecfcfcb98fc)
private abbrev Ji:=(nG 0xc24836)
private abbrev Jj:=(nG 0x860828)
private abbrev Jk:=(nK 0x1c0ce0d61390c8858)
private abbrev Jl:=(nDg 0x5c28218f47cedb98fc)
private abbrev Jm:=(nDP 0xf01d6f1014f)
private abbrev Jn:=(nQY 0x17fbf9ff7012fbd871fdff0a9f9153f1bd863af8c59e94d5075f1badfd596bce47611dca9feff7036f)
private abbrev Jo:=(nDc 0x110b8a4a3070dd7c421f93a04af)
private abbrev Jp:=(jI 2549263 0x16153ebfd5eaf801b416909f5fe89b4168291e5e0afc81ea6704160a91713f9a8e9c431c434235f2e7d7133ebb6)
private abbrev Jq:=(jI 2549263 0x2c2a7d7f8613ebe8f57c00da0b484faff44da0b4148f2f057e40f533820b0548b89fcd474e218e21a11afa73ebb8)
set_option maxRecDepth 22000
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsHPayNon73
section ProofsZhPayLst73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem uDyO {i b v k r e w g a z u n D remU remA remT height c y stepD remN:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q3:0 <= v)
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
 (q17:0 <= g-1\/0 <= -g-1\/0 <= -r\/0 <= r-2\/0 <= -w\/0 <= w-2)
 (q21:0 <= remT)
 (q22:0 <= 1-remT)
 (q23:g <= 0/\0 <= g)
 (q24:0 <= r+i-w)
 (q26:0 <= -v\/0 <= r-2)
 (q27:0 <= -v\/0 <= -w)
 (q29:0 <= D+k-r+w\/0 <= D-k+r-w)
 (q30:0 <= -v\/0 <= k-1+2*w\/0 <= 2*k-2-r+2*w)
 (q43:0 <= z-e-u-1\/0 <= y+e+u-z)
 (q44:0 <= e+u-z\/0 <= y-e-u+z+2)
 (q47:0 <= -1-(55100*i-54813*v+24900*k+20400*r-9100*e-4400*w-23200*g+11300*D+13600*y))
 (extra48:0 <= (-4)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(0))
 (extra50:0 <= (2)-(r-e)\/0 <= (r-e)-(4))
 (uiW:0 <= (-8)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(-4))
 (uey:0 <= (-6)-(u-z-remU)\/0 <= (u-z-remU)-(-4))
 (extra54:0 <= (0)-(v)\/0 <= (v)-(1))
 (extra55:0 <= (0)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(4))
 (extra56:0 <= (-2)-(r-e)\/0 <= (r-e)-(0)):False:=by
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D remU remA remT height c y stepD remN)
  jNg
  (WD 24 (WD 14 (WD 27 (WD 28 (jI 132362 0x4554418e09e6fe1e5c) (WD 23 (WD 29 (WD 25 (nI 0x83283ac22) (jI 2360591 0x1dc659c88d47f3ac23e15847c13ebf89d01c0b5872117c38ab08f95ac391aac44f17e6a3f9da8ffaba039c)) (WD 25 (nI 0x836c22832) (WD 30 (jI 2229519 0x29a007cb08d70a11ac0a3ab121fbc29fc36a7f0c6a667787f423585003e125b1953ebe301a3450fdfc) (jI 1967374 0x7b6af5ac23008fb111f70ac233d8472ac231d2cf787f584638d6656a3e34b19123efc)))) (WD 23 (WD 31 (WD 25 (nI 0x836c22832) (jI 1971213 0x3fed4fe5611c5611c1a8fd1a7bdd611d5a7bcdc29de0f823ca9a8fab51f9ac7382ef)) (WD 25 JS (jI 1967118 0x1ff6a7c4d47bac231584613ebd1d23bac235748e6a18de0f93027351e6d47cde3182ef))) (WD 25 JS (jI 2368526 0x401fe87efc57da3b908d71211ae10e81d07273bb64bf12e21a63939cde6debc9f5f68e64fafcd2df382ef))))) (nI 0xc20836830)) (WD 27 (WD 25 JS (jI 2368782 0x47a1fbf0afb473908d70908d7043a0720e4e73b64bf09710d18e4e71bcdbd793f5f68e327d7f54b7cfc)) (nI 0xc20836830))) (WD 32 (WD 33 (nN 0x3c9043) (WD 22 (WD 20 (WD 15 (nG 0x81ec24) (WD 15 (jI 2417549 0x4c846bce8aea3583cb456cd158a5caf3bdcd5ab8d15c01f93ebf24235cc334d887efc07f) (WD 15 (jI 2102666 0xce4e702d4fcc6a3f53263cef7d62ae8351f84b08e1d61c9068aef) (WD 15 (nRA 0x47c3f7e17273d4458790e4e769c9ce3972bddefc4a370b939ef4fafc6846b8d710d4c235fe) (WD 15 (jI 2102666 0xcb08f02d4fcc6a3f53f79cef7d62ae8351f84b08e1d61c9068aef) (nRA 0x46c235e187efc2fde7a8bd0f21fbced3f79de0fc18370bf79ef4fafc6846b8d0d0d4cb95fe)))))) (nRA 0x23e1fbf0b939ea22c3c87273944a371ae21a33939c7e6debbffb939ef4fafc6846b8e5be7051f)) (WD 20 (jI 1971339 0x1ed4fd9a8fc4d15c11f7d4d15c7263cef7d8abc351f8ac238ed6c814f) (jI 2237069 0x1003f0fdf804c47df047df13ebf4e4e7a14075710d4e4e77cdbd3cfa7d7e981eecb7ce053)))) (WD 20 (WD 33 (nN 0x3c9043) (jI 2102158 0xce4e70b53f2584745847058470c28788c9f6c98f0c98f3bfcf9fe0b08e01f9a8fdeb0e40a7)) (WD 21 (jI 2102158 0xce4e70b53f2584745847058470c2879099f6c98f0c98f3c1cb08e01f9a8fd6b0e41f3fc0a7) (jI 2286734 0xe5a9f8d8462b08c161180c28744267c5ac391d6ac435ab13c1f6119f51f11c9ce0b0f3814f)))))
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q5⟩,⟨q6,q7⟩⟩⟩,⟨⟨⟨q8,q9⟩,⟨q10,q12⟩⟩,⟨⟨q13,q15⟩,⟨q16,⟨q17,q21⟩⟩⟩⟩⟩,⟨⟨⟨⟨q22,q23⟩,⟨q24,q26⟩⟩,⟨⟨q27,q29⟩,⟨q30,q43⟩⟩⟩,⟨⟨⟨q44,q47⟩,⟨extra48,extra50⟩⟩,⟨⟨uiW,uey⟩,⟨extra54,⟨extra55,extra56⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyP {i b v k r e w g a z u n D remU remA remT height c y stepD remN:ℤ}
 (q0:0 <= i)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q13:0 <= D+remU)
 (q15:0 <= 1-remU)
 (q16:0 <= k-a-2*g+2*w\/0 <= 2*k-r+2*w)
 (q22:0 <= 1-remT)
 (q23:0 <= g-16)
 (q26:0 <= r-g)
 (q27:0 <= w+r-2*g\/0 <= r+i-2*g)
 (q33:0 <= -g\/0 <= g-height)
 (q39:0 <= height-8*stepD)
 (q41:0 <= y+stepD+remT)
 (q45:0 <= -1-(55100*i-54813*v+24900*k+20400*r-9100*e-4400*w-23200*g+11300*D+13600*y)):False:=by
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D remU remA remT height c y stepD remN)
  jNh
  (WD 12 (WD 13 JT (jI 1966735 0x6a3e06a3981e837746a3eac231611ac284471613941850963a8f961a8c3ee2033)) (WD 8 (WD 13 JT (jI 1966992 0x6a3e0351bae861a8f95846161181926152b84716165e054ae1aa01f2e1a8c4faf6324c047)) (WD 13 JT (jI 2282383 0x204fafc4facdf26f09f5f94235c211ae4e4e706aa385c4341c9ce1b0b93e5e7d610e81bfb88047))))
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,q6⟩⟩,⟨⟨q9,q10⟩,⟨q13,q15⟩⟩⟩,⟨⟨⟨q16,q22⟩,⟨q23,q26⟩⟩,⟨⟨q27,q33⟩,⟨q39,⟨q41,q45⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyQ {i b v k r e w g a z u n D remU remA remT height c y stepD remN:ℤ}
 (q0:0 <= i)
 (q2:0 <= b)
 (q3:0 <= v)
 (q4:0 <= 1-i-v)
 (q5:0 <= e)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q11:0 <= z)
 (q12:u <= z+k-r+w/\z+k-r+w <= u)
 (q13:0 <= D+remU)
 (q15:0 <= 1-remU)
 (q21:0 <= remT)
 (q22:0 <= 1-remT)
 (q23:0 <= g-16)
 (q24:z <= 0/\0 <= z)
 (q25:0 <= -v\/0 <= e-1)
 (q26:k <= r-w/\r-w <= k)
 (q27:0 <= r+i+D-g)
 (q28:0 <= n-1)
 (q29:0 <= n-a-2*g+w+r\/0 <= 2*n-2*g+r+i)
 (q31:0 <= -v\/0 <= r-2)
 (q33:0 <= -g\/0 <= g-height)
 (q37:0 <= 1-remN)
 (q39:0 <= height-8*stepD)
 (q42:0 <= u-1\/0 <= -u-1\/0 <= -n\/0 <= y-n+stepD+remN)
 (q45:0 <= -1-(55100*i-54813*v+24900*k+20400*r-9100*e-4400*w-23200*g+11300*D+13600*y))
 (extra46:0 <= (0)-(r-e)\/0 <= (r-e)-(2))
 (extra47:0 <= (-2)-(e+n-g-remN)\/0 <= (e+n-g-remN)-(0))
 (extra48:0 <= (0)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(4))
 (extra49:0 <= (-2)-(r-e)\/0 <= (r-e)-(0))
 (extra50:0 <= (-1)-(D+u-g)\/0 <= (D+u-g)-(0))
 (uiW:0 <= (0)-(e)\/0 <= (e)-(1))
 (ukR:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra55:0 <= (0)-(k)\/0 <= (k)-(1))
 (extra56:0 <= (2)-(r-e)\/0 <= (r-e)-(4))
 (extra57:0 <= (-4)-(e+n-g-remN)\/0 <= (e+n-g-remN)-(-2)):False:=by
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D remU remA remT height c y stepD remN)
  jNi
  (WD 21 (WD 26 (nBw 0x4a7bffa) (WD 26 (nM 0xc12834c15c25) (WD 26 (nG 0xc28834) (WD 23 JU (jI 1835665 0x23519a8f804cc1b0e739517a0072007b51f37db638b895237db238b3cbea3f0d46ea3e057))))) (WD 26 (nBw 0x4a7bffa) (WD 26 (nM 0xc12834c15c25) (WD 26 (nG 0xc28834) (WD 17 (WD 28 (WD 29 (nLZ 0x198000f27e0195) (WD 30 (WD 31 (nN 0x3cb03f) (WD 32 (WD 33 (WD 23 JU (jI 2257935 0x2184faf72e5783a33e03fd53d7254f5cce4e7b3939ddffc299e2a9ebaa7d7e38c69f5fa84faf6b886822f)) (WD 34 (WD 35 (nBm 0xb04e08eeff8181033e) (WD 23 JU (jI 2155534 0x18d46bb08d28979912f56a3e9ab17bb9f7273ba4b6144bc3a8f9751f28d46bd61c822f))) (WD 23 JU (jI 2106381 0x8627d7b846b81f71c0b7b939cd81eeee4e777bf53d75a9879cfafd67d7ea27d7bb886822f)))) (WD 23 JU (jI 2290575 0x849f5aa3ef0432e381ed703d972735e4e610a679dff81ec2140729f5fa4fafd13eb55c43408f)))) JV)) (WD 23 JU (jI 2098190 0x4627d633ebf308d607dc605bdc9ccc432ddc9cc568ede3faceb9cfafa89f59a7d7bdc43022f))) (WD 30 (WD 28 (WD 22 (WD 29 (nLZ 0x1a003c9f8060d1) (WD 31 (nN 0x3cb03f) (WD 34 (WD 35 (nBm 0xb04e08eeff81851b22) (WD 23 JU (jI 2155534 0x18d46bb08d28979912f56a3e9ab17bb9f7273ba4b6144bc3a8f9751f28d461d61c82cf))) (WD 23 JU (jI 2106381 0x8627d7b846b81f71c0b7b939cd81eeee4e777bf53d75a9879cfafd67d7ea27d71b88682cf))))) (nI 0xc0a82c838)) (WD 29 (WD 34 (WD 36 (nIs 0x4f9fc11270d1) (WD 37 (WD 23 JU (jI 2237710 0x10613eb86a61f4a11ae01f71ec72739d710d19c9ce15c755dafd675faa7d7e509f5c6a9879c9217045f)) (WD 23 JU (nRA 0x20c27d75a11ae01f71ec72738cc0f71ae21a33939c36272bb5fa7d7e154c3e69f5f9427d705df)))) (WD 23 JU (jI 2237454 0x2184fae3530fca11ae03ee3816f3939dd710d33939ddefae3ab2b3afaa7d7ea13eb9aa61ee490b822f))) (WD 23 JU (jI 2237197 0x2309f5c05f4235c0fb8e05b9c9cecc0f76b886b3939cd89caf17a7d7e5530f69f5fd09f5c177)))) JV))))))
  ⟨⟨⟨⟨⟨q0,q2⟩,⟨q3,q4⟩⟩,⟨⟨q5,q6⟩,⟨q7,⟨q9,q10⟩⟩⟩⟩,⟨⟨⟨q11,q12⟩,⟨q13,⟨q15,q21⟩⟩⟩,⟨⟨q22,q23⟩,⟨q24,⟨q25,q26⟩⟩⟩⟩⟩,⟨⟨⟨⟨q27,q28⟩,⟨q29,q31⟩⟩,⟨⟨q33,q37⟩,⟨q39,⟨q42,q45⟩⟩⟩⟩,⟨⟨⟨extra46,extra47⟩,⟨extra48,⟨extra49,extra50⟩⟩⟩,⟨⟨uiW,ukR⟩,⟨extra55,⟨extra56,extra57⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyR {i b v k r e w g a z u n D remU remA remT height c y stepD remN:ℤ}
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
 (q14:0 <= remU)
 (q15:0 <= 1-remU)
 (q19:0 <= remA)
 (q20:0 <= 1-remA)
 (q21:0 <= remT)
 (q22:0 <= 1-remT)
 (q23:0 <= g-16)
 (q24:z <= 0/\0 <= z)
 (q25:0 <= -v\/0 <= e-1)
 (q26:w <= 2*g+a-r/\2*g+a-r <= w)
 (q27:0 <= 2*r+i-4*v-w)
 (q28:0 <= 4*g+4*r-2*e+5*i+2-5*w)
 (q29:0 <= -v\/0 <= a-1)
 (q30:0 <= -v\/0 <= 1-a)
 (q31:0 <= height-16)
 (q32:0 <= -g\/0 <= g-height)
 (q33:0 <= height-g\/0 <= g-2*height)
 (q34:0 <= 2*height-g\/0 <= g-3*height)
 (q37:0 <= stepD-1)
 (q38:0 <= height-8*stepD)
 (q39:0 <= 8*stepD-height\/0 <= height-16*stepD)
 (q40:0 <= y+stepD+remT)
 (q42:0 <= g-e-u-y\/0 <= e+u+y-g-2*stepD)
 (q43:0 <= g+2*stepD-e-u-y\/0 <= e+u+y-g-4*stepD)
 (q44:0 <= -1-(55100*i-54813*v+24900*k+20400*r-9100*e-4400*w-23200*g+11300*D+13600*y))
 (extra45:0 <= (6)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(8))
 (extra46:0 <= (-1)-(D)\/0 <= (D)-(0))
 (extra47:0 <= (0)-(remT)\/0 <= (remT)-(1))
 (extra48:0 <= (4)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(6))
 (extra49:0 <= (-1)-(2*k-w)\/0 <= (2*k-w)-(0))
 (extra50:0 <= (2)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(4))
 (uiW:0 <= (0)-(i)\/0 <= (i)-(1))
 (ukR:0 <= (-4)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(0))
 (uey:0 <= (-4)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(-2))
 (extra54:0 <= (0)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(4))
 (extra55:0 <= (-2)-(D+u-g)\/0 <= (D+u-g)-(-1))
 (extra56:0 <= (0)-(e)\/0 <= (e)-(1))
 (extra57:0 <= (-12)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(-8))
 (extra58:0 <= (-4)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(-2))
 (extra59:0 <= (0)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(2))
 (uig:0 <= (-2)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(0))
 (extra61:0 <= (-1)-(r-k)\/0 <= (r-k)-(0))
 (extra62:0 <= (-2)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(0))
 (extra63:0 <= (4)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(8))
 (extra64:0 <= (0)-(a-remA)\/0 <= (a-remA)-(2))
 (extra65:0 <= (0)-(a)\/0 <= (a)-(1))
 (extra66:0 <= (0)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(2))
 (extra67:0 <= (0)-(2*k-w)\/0 <= (2*k-w)-(1))
 (extra68:0 <= (16)-(g)\/0 <= (g)-(32))
 (extra69:0 <= (0)-(r-k)\/0 <= (r-k)-(1))
 (uj4:0 <= (12)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(16))
 (uju:0 <= (0)-(D+u-g)\/0 <= (D+u-g)-(1))
 (extra72:0 <= (-8)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(-4))
 (extra73:0 <= (-1)-(3*k-2*g)\/0 <= (3*k-2*g)-(0))
 (extra74:0 <= (-6)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(-4))
 (extra75:0 <= (-16)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(-12))
 (extra76:0 <= (-1)-(D+u-g)\/0 <= (D+u-g)-(0))
 (extra78:0 <= (14)-(u-z-remU)\/0 <= (u-z-remU)-(16))
 (extra79:0 <= (2)-(D+u-g)\/0 <= (D+u-g)-(3))
 (extra80:0 <= (1)-(2*k-w)\/0 <= (2*k-w)-(2))
 (extra81:0 <= (32)-(g)\/0 <= (g)-(48))
 (extra82:0 <= (0)-(v)\/0 <= (v)-(1))
 (extra83:0 <= (1)-(D+u-g)\/0 <= (D+u-g)-(2))
 (extra84:0 <= (-24)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(-20))
 (extra85:0 <= (-1)-(3*w-4*g)\/0 <= (3*w-4*g)-(0))
 (extra86:0 <= (-2)-(y)\/0 <= (y)-(-1))
 (extra87:0 <= (1)-(stepD)\/0 <= (stepD)-(2))
 (extra88:0 <= (0)-(D)\/0 <= (D)-(1))
 (extra89:0 <= (0)-(remU)\/0 <= (remU)-(1))
 (extra90:0 <= (0)-(3*w-4*g)\/0 <= (3*w-4*g)-(1))
 (extra91:0 <= (10)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(12))
 (extra92:0 <= (8)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(10))
 (extra93:0 <= (4)-(D+u-g)\/0 <= (D+u-g)-(5))
 (extra94:0 <= (-36)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(-32))
 (extra95:0 <= (48)-(g)\/0 <= (g)-(64))
 (extra96:0 <= (14)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(16))
 (extra97:0 <= (6)-(D+u-g)\/0 <= (D+u-g)-(7))
 (extra98:0 <= (12)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(14))
 (extra99:0 <= (64)-(g)\/0 <= (g)-(80)):False:=by
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D remU remA remT height c y stepD remN)
  jNj
  (WD 37 (WD 38 (WD 39 (WD 40 (WD 32 (WD 41 (WD 43 JW (WD 34 (WD 27 JX (nAz 0x2b21ae6243404bde31d80e725611cd611c09a5c89a5c5e31c5d23c481fd498145d23dd6fa863bc86bc934be890d036f)) (WD 44 (WD 28 (jI 1967377 0x71e31c16118d611809a5889a585e3185d238481f9498105d23babf98230a8633c86b4b51f18d4738d47071f) (nAz 0x4b3ebe627d720d4716a56673c7908d6708d6073c696a5635dae2617ea721035daeeafc4d2c5e4adf650c0af86a3838f)) (WD 35 (WD 45 (WD 46 (jI 668172 0x8815eaa51514401e8b4a8e9f26005f413b) (WD 28 (jI 2417807 0x4d55d6e491e5c8846b9108d71211ae091e5ce2a4b95b6313a9f611833f30a5caf827d7e33eb8e7d701cf) (nKJ 0x505de1f844faf4258e0e47fa93973de62e7bcc3cf7980ff527379409ca7fb5d3a9f39dd816bab0a1119f04faf9427d701cf))) (WD 46 (WD 28 (jI 2622352 0x4603798d43a5045fac6a1e58d43c2822fa46c7c88d8f874f868af8356af3bc8e0405f9093a0fc7787f23bc3ec7787c0e7) (nDg 0x5c28218f6fce8b98fc)) (WD 28 (nNJ 0x4c44ab1a47972846b142358611ac091e5cc13ac3412b4eaf961181558c3d857627d7c24fae327d701cf) (nKJ 0x1417787e113ebcef0598cff5272e7bcc5cf79879ef301fea4e6113986320c13abf39dd8255bb0e7532304faf9427d701cf)))) (WD 28 (jI 1967377 0x4c6a39de2c8060d91a8fad6118d61185a8f8c60d84b0886c55979c904b08badfd8ab7b51f29a8f38d47071f) (nF0 0x8b3ebe313eb483519cc0f411d270846b1c235963a4c323ca16aa32c31c064795d6fe7f0cf3ebf50d47071f)))))) (WD 47 JY (WD 48 (WD 34 (WD 49 (jI 524809 0x200aeb2b0eb716006e4a2a13b) JZ) (WD 44 (WD 28 (nQ8 0x6073de31e64d2fc58479ac23c09a5e8f18f16b0e4ec2d45b530e87c81fee608f509811c86be5a8fe6351f71a8f838f) (nNR 0x162a7d7f8d3ebc91a8f216a57e0846be34235f073c785cf1e0ad4af85412b5344886151f95743fc2ff1d34bc539080db287ea6a3e071f)) (WD 50 (nK 0x1c1a42c70830c0864) (WD 46 (nBl 0xac74b8cd08137) (WD 51 (nK 0x86642e70830c1c1a) (WD 28 (jI 2237582 0x4c0cfcc1aaf3291e5dd08d7091e5d9a7210972bc25caf39be2c2393583fa9f5f889f5e627d781cf) (jI 2688145 0xa08ef0fe29f5e7b5d502eb2ac9fea4eeeb66707fa93b2e47b421119e1088cf39be4e777221e2fc1de1fc0ef0fe73ebe527d701cf))))))) (WD 42 (WD 34 (WD 27 JX (jI 787469 0x2e61012f8d84e5c9718ce376fe98966bcafa1036f)) (WD 52 (WD 46 (nDd 0x40d62a481c3a3fa2c5243509df) (WD 45 (WD 28 (jI 2417679 0x1bf35cee0537ed351f5d8463b08c3a8f8ca6fd9c52a35a1b4aeafc9ae1bac22dd47c66a39cd47038f) (jI 2823185 0x18b3ebf186a3c047cbc547033788d06a3eb9a7d8e69f611a8f8ccde23387faed635f89757e545cdbce77473ebf48d47d60d47038f)) (WD 53 (WD 54 (jI 262921 0x2021e928ce73fc310347) (WD 24 (WD 55 (nP 0x10dd84e43661330c1c16) (WD 57 (WD 28 (nM9 0xb9575b148f2c8846b2211ac4846b048f2de85b30a16cce3faaeb621611b3b78e491b3d13ebe213eb984fae7412b018f) (jI 2827410 0x282ef0fc227d7a52c70713fd49cb9ef3173de61e7bcc07fa93bc69fae11a7eb9c7f4b1c1c673bb33409de47f7d7d13ebe509f5c719060818f)) (WD 28 (jI 2426384 0x119812304972bc448f2e2c23585846b0708d60523cb8ed619dccfe972bc32c230ac0068e7d7c193eb8727d70f412b70) (nGF 0xa17bc3f189f5e01ffc3fd89088cf43fd49d79ef32f3de63e7bcc27fa93baed5aee67d088cf39ceecb500d811f93ebeb09f5cf19060830f)))) (WD 56 (WD 43 (nEH 0x28f6747fa464b30) (WD 28 (jI 2286736 0xe2327c751f19193e361186c2306a3e56b0e4e5f9193e5611913d2f22935c75ab18d47c26a38cd4701cf) (jI 2691986 0x18a7d7e21a8f009ead6f11a8f9ab5bc669f6334fb01a8faaed654e5f56b79139dde22b13d75acc6ef5bae7d7e8351f506a380e7))) (nBn 0xa3a3f0e06395fc3a0d1f)))) (WD 56 (WD 57 (nED 0x232ac743cec0016f) (WD 54 (nDd 0x44148a252f399fc14469520a5f) (jI 394378 0x228c9a04747c8809609026f))) (jI 263431 0xe1f39bf8542540a5f))))) (WD 24 (WD 46 (WD 28 (jI 2360208 0x4010e5e55d6350cb1a860bcab4abadc55d6cf160e72fa5be6d8d432303de485ce3bc3e4778763bc3b8a6500c7) (nF0 0x8b3ebe313eb48351a17956108d63846b2af2a864795323ca3d00172ff303d3930ac67d7ea1a8e73abe061f)) (WD 56 (WD 28 (nM9 0xb9575b148f2c8846b055d6c4846b1211ac123cb9a16cce3faaeb6691b39bb78e21611d93ebe213eb984fae7412b018f) (jI 2827410 0x282ef0fc227d7a52c70713fd49cb9ef30258e0e3cf79879ef301fea4f31a7eb9c7f4b1c1ccfefaf36813bc673bb593ebe509f5c719060818f)) (WD 58 (WD 54 (jI 525578 0x81aaa02a4547397fa0e063920a5f) (WD 28 (nRS 0x2324091c24b95e224797252e578a4235c148f2e3a4f8f72ff8c0070d2e57861611e727d7e184faf1c27d78f412b70) (nNj 0x1417bc3f0c4faf3f87fb09088cf21fea4e942233ca75b3384ff52739168dee5ff500d86844678e73bb77bc3f07bc3f1c9f5f2c27d71e320c1061f))) (WD 28 (nNE 0x2642351a372f2f86e2211ae24235c11b9790419204190a5caf38bf57bd6a59d64fafc53eb8d3eb8e71ee818f) (nRw 0xa0bbc3f089f5e773de467c12796cb0e2e7bcc3cf7980f824f2072d480e5a85088cf38bf2cc7ae6097593ebe509f5c711d88818f))))) (WD 46 (WD 28 (nF5 0x16073e299431d5f7211af3846bc0757d6a0958417e47a0958e8fca72fe2f8759f753b797eccfafe64fafb93ebef14ca030f) (nNA 0x2cb3ebf8c4faf48351e8b52be108d78e11af01cf1e239e3c7412b04c2ff3d04ac3a3f29d1fc4d2f4872103d943ea1a8f9ed4af061f)) (WD 56 (WD 53 (WD 58 (WD 55 (nBm 0x41c8ce83f05039b9db0) (WD 28 (jI 2491281 0x580dea09582db18323cbd211af0b6c60a11af2846bc48f2f605f92f947838fd6d8c01611e905a4011e9f5fc89f5f627d7c0e7) (jI 2966418 0x14cbbc3fc44fafc023a320c109fed74bfd49f5cf79e09fed74f3de78f3de783fd49f614e84ba87a74e3f4ff6ba273bbcb93bf804793ebfa84faf80e7))) (WD 28 (jI 2426256 0x66eb0e0086440ea3f8686440d84783611e06a3f860fec2d0da538bf7392050c882b08f4b51fc1351f0cd47dc) (nGE 0x6c527d7fc6d47e8976b2a01928549a8fe5934fbe3269f7c3a8fe39be0171afc4b8bf86001294e777f64faffa751fcb351f1c64a15061f))) (nA1 0x4650a4747ca050177)) (WD 58 (WD 54 (jI 525578 0x81aaa02a4547397fa0e063920a5f) (WD 25 (WD 28 (nRS 0x2324091c24b95e224797252e578a4235c148f2e3a4f8f72ff8c0070d2e57861611e727d7e184faf1c27d78b412b72) (nNj 0x1417bc3f0c4faf3f87fb09088cf21fea4e942233ca75b3384ff52739168dee5ff500d86844678e73bb77bc3f07bc3f1c9f5f2c27d716320c1065f)) (nI 0x832c1c870))) (WD 25 (WD 28 (nNE 0x2642351a372f2f86e2211ae24235c11b9790419204190a5caf38bf57bd6a59d64fafc53eb8d3eb8a71ee819f) (nRw 0xa0bbc3f089f5e773de467c12796cb0e2e7bcc3cf7980f824f2072d480e5a85088cf38bf2cc7ae6097593ebe509f5c511d88819f)) (nI 0xc1c832870)))))))) (WD 24 (WD 27 JX (WD 57 (WD 28 (WD 59 (WD 60 (nB9 0x205614e6f8810c4702a21a826f) (WD 34 (jI 787981 0x2e184946aae12e0c61c6e4ff1252c14c15c95cd0b6) (jI 2098319 0xf09a5cf51fd6c23c6c23c351fcb58713587046680e27beea531afabecfbea3f89a8f99a8f81cf))) (WD 34 (jI 2147857 0x29fdfc37f7245ec340b08e19611c0a9f0553e04bd86199e8bd73bb89fcd7c70b9c853fbf9353e35fdc2eb0e70) (nQ0 0x184d28f51f2d8461b08c1a8fa69bf6713d611531ae57d9cfa8f84d4719a8e3d61c818f))) (nF8 0xb167d7f8c4fafa5a8f1fabe01b416c211af8e11af95b416864797857e41e47978f0548babf90c712cfaffaea3e071f)) (WD 34 (nEB 0x32ff7f8c7f7e57b0f0b08f1d84780a9fc454fe3d61c0867b9f58707b530e37f7b0fd1ce7080d50ffbfd254fed1fdf06df) (WD 28 (jI 2020495 0xc4d28da8fd5611c5611c1a8fcac224b0887263ce7fe35cbf673b51f8b51c6d471fdd4818f) (nJ4 0x6153ebf8da8f488c6d9351f2d34fb8d34fb8751f1539dda539dd8e3509b8df918db89511b5939ab2a7d7f4ea3e59a8e39e6a5061f))))) (WD 27 JX (WD 34 (nEB 0x32ff7f8c7f7e57b0f0b08f1d84780a9fc454fe3d61c0867b9f58707b530eafe39ce101aa1ff7fa4a9fda3fbe5bd87061f) (WD 28 (WD 25 (jI 2020495 0xc34501f0c26a3f558471584706a3f2b0892c221c98f3abf9313b51f8b51c6d4713fb8819f) (jI 2290832 0x1b7eea0219105a8ff55847c5611f06a3fcac23803fb0ec2387ac853abfce48ed47f8b51f1b51f14322019f)) (nRX 0xc54fafe6d478097918db4d47d69a7dcd34fb8ea3e54e776a79a94d39dd9e50b973fe5446ec9cd5aa7d7f9d47d66a39c8c6d830f))))))))) (WD 35 (WD 27 JX (nF2 0xd6435e05bde31ec0fae958479ac23c09a5e44d2f178c78ba47c481fea4c0b1748f9a863dd8fc86bdc9a5ea1bc090de0036f)) (WD 52 (WD 44 (nJ1 0x415669728ef0f0e2c1e0c6a18d8d4303400626800c3c5838685b30bfb865a3f28342d9b9bf993e6f2ca0d3bf119c778708df) (WD 61 (WD 46 (nAU 0x2ac283395fd1163609df) (WD 45 (jI 2966288 0xed67d7fc04fbca3c0e45d902f3dbf8b65f7c81a8f9d2c37ad2c379d2c378ad97df6bcf6fdeb0d8f75fdb133c7213f404f93ebf8237) (WD 54 (WD 24 (WD 59 (nNJ 0x427f7f4c0918dc36780153852407942358611ac0e1b3ce67beed863aed917ae063eb48fefaa8256818f) (WD 27 JX (jI 2557073 0x408ef0ff6f2ac013ea16bcf131a87898d4385e559fc88dc3c88dce2f9575ba42359f0d3c04b7cf83bc241de1178704818f))) (jI 2966799 0xec59f5ff4de51e01c8bb202e6acf980d47c9cd5ef0e961bc9e0111ee47eb65f7da1a8fe1a83c9bccfaff8e4fafeadcd59f061f)) (jI 2811024 0x1d893ebff916d8c41917652b65f7c351f35139be16cbef9cd6e3bcf6fc2f3dbf395e6c4cfc069c86a9f5ff827d7fe427d7f823f)))) (WD 45 (WD 46 (jI 668172 0x8815eaa51514401e8b4a8e9f26005f413b) (jI 2966671 0x1d8a7d7fd2f28f00c8bb215cd59f00351f0c3ee9f2a586f0d2c3782e6acf9eb0d8f391ebcf6ffba91bc094aba927d7f023f)) (WD 43 (jI 533643 0x428b0a044ae10e27c61380882bf) (jI 2360208 0x2d3fbfe037b682c00a9f908d79846bc3682ca825600bf23a0958e278a65007f45e540cdb828fca664b431fdfc11f))))) (WD 44 (WD 60 (nKF 0xb2e7d7ff08a6510846bc3846bc01d5f421d5f418a6501a0958105f90751221868fca389f93ebe78be1c79f7524de5fa3cfafe08df) (nNQ 0xb14feffec8a6523eafa6211af8d08d7c1d5f44453290a825684bf20f44886151f95713f153e7df0e3e8d492bcbf67fefe08df)) (WD 50 (WD 20 (WD 57 (nM8 0x221fdfed575b148f2c002a71980cca60331211ac123cb9a16cce37aaeb6891b3893d2ea7a9dc03fbfd412b014f) (jI 2139409 0x857f7fd9883e39ec2a9c9a6c78e11ae09ec69323a64c8e3cc47b8dfb107d25c57185b9eafeff38feffa6b8d051f)) (WD 24 (nM8 0x825f9ff4bcab001fdd18d4316350c0bcab255d6d1575b1e2c1ce5fa5be6e0f81a242e662fcfd453286c6a1814f) (nHo 0x2c57f7ff68a6523eafa10a9f2706ad8e11af83abe8d412b4286714f412b4747e55cbfef870746a557f7fe7fefeac5329061f))) (WD 46 (jI 2286480 0x447f7f80aee276a6aeec054ed408186aeed4dec7a36089bd865caf39bcd5ab7715b4280e1782b4fef811f) (jI 2696080 0xb97f7fe015e29942da0b40153f4fce54508d7e3682d2b6c612db181972bf9cbf1795881fda65ee5b3853667f7f811f))))))) (WD 27 JX (WD 20 (WD 60 (nM3 0x20a9f5f869f5922f2ad04235c34235c52f2ac148f2c398542d879e0b4006e27f1a8d3e07a053ebf5d3eb1bd5f28) (WD 28 (WD 32 (WD 34 Ja (jI 2691983 0x980672191013a9452133fe9b967c9b967c2133fd6e59c3fb8e73320f0fbf3f3b1ef0eaa84cff3099f384cf80e7)) Jb) Jc)) (WD 24 (WD 60 (nM3 0x20a9f5f869f5922f2ad04235c34235c52f2ac148f2c9b0f3c16800dc4fe351a7c0f40a7d7eba7d617abe0f30aa8) (WD 28 (WD 32 (WD 34 Ja (jI 2691983 0x980672191013a9452133fe9b967c9b967c2133fd6e59c3fb8e73320f0fbf3f3b1ef0eaa84cff3099f384cf80e7)) Jb) Jc)) (WD 34 (jI 2016530 0x2bfbf8dfdd25ec382c238d611c153e154f86d7c6133d146a81d6af0b565bb1fb9c82fefe9a9f35fdc55ec3061f) (WD 28 (WD 32 (nJu 0x309a51ea3e5b08c36118351f12c2227dd48fc57438a72763df672ea3e1351c66a39d8d7014f) (nRk 0x6293ebf816f8c6d21a8fac9a7dcc9a7dc4d47ca4e776be6a438c4751650b9763f39aa127d7f9351f186a3a4351cb18da7a88d028f)) (nRk 0x6293ebf98d478097c63690d47d64d3ee64d3ee26a3e5273bb5f3521c623a8b285cbb1f9cd5093ebfc9a8fac351cf18da7a88d028f))))))) (WD 32 (WD 43 (WD 62 (nBI 0x10ce2b8a902430b624e1fd412fc5a04af) (WD 42 (WD 34 (WD 63 (jI 525070 0x230809ead42a53048f5b24e17a827f0502a7) (WD 48 (WD 27 JX (nIR 0x1718528c6b8840aec5c9184b3de12dd1fe34c614debb4206df)) (WD 49 (WD 60 (nP 0x10f1860c26218b84587e) (WD 27 Jd (nFH 0x2e1849461ae22e62e2460960c62de096e2ff1218c14cf5cd0b6))) (WD 27 JX (nKz 0x1785190783fcebcc9b))))) (WD 52 (WD 44 (nBI 0x110b8a4a302430b624e6fd007f88c056f) (WD 45 (nBs 0x30ba856b043c0c616ac2b) (WD 48 (jI 263431 0x342773bf0f240adf) (WD 50 Je (WD 46 Jf (WD 24 (WD 51 Jg (WD 55 (nP 0x10ddc22c3061310cdc16) (WD 28 (nJ6 0x2622558d23cbac2358611ac091e5cc13ac6972bc12e579c9f2c234aab19611ac93ebe127d7193eb8e8256818f) (nRw 0x505de1f844faf3bc16633fd49d79ef30f3de603fd49cc22731a1119e0844679c9f9ceed32add979ef3213ebe509f5c719060818f)))) (nEH 0x28f6747fa464b30))))))) (WD 64 (WD 28 (jI 1967121 0x39ef18e2435bac233584604d2c89a58bc631748e240fd49810ba47350c6dffcc1183bf6a3e6351dc6a3838f) (WD 35 (jI 787472 0x173224688cd745f1748c4b18d6f12dd6fc629eafa3838f) (WD 29 (jI 1967121 0x39ef18e2435bac233584604d2c89a58bc631748e240fd49810ba47350c6dffcc11839f6a3ea6a3d46a383af) (nAz 0x4b3ebe627d7227d716a56673c69b286f08d6708d6073c696a5635dae2617ea721035dae6f256dffc4d2c22f86a383af)))) (WD 35 (WD 65 (nDf 0x910a1dc21c0f802c444e027f) (WD 66 (WD 24 (WD 28 (jI 2286991 0x4835e62c235e14235c0d79844e83909d070e689e6f7f611811f79858abc53ebf0cfae1cfae1d211b8) Jh) (WD 28 (jI 2557456 0x2ce22994a1412b61a11af80eafa09d5f41a825682c2b8a3a825686a3f2adefffba936be1c8d3ebfc39f5f0f3ebe1d14ca70) Jh)) (WD 58 (WD 44 (nB7 0x145b40890a717e0469037e6d04cf) (WD 54 (WD 48 (nK 0x1c1a42c21b309d860) (WD 50 Je (WD 46 Jf (nK 0x1c0c42e706b09c86c)))) (WD 46 (WD 28 (jI 2368655 0x4d55d6e491e5c5a5dfac5497048f2ed6d8c492e579c5f0cfce65c61dc8c9fbb4bbf327d7e213ebcc27d781cf) (nDg 0x5c28218f6fce8b98fc)) (WD 20 (WD 28 (nNJ 0x4c44ab1a47975846b0c2358123cb98275952e579cbf5563296119a11ac93ebe127d7193eb9e8256814f) (nKJ 0x1417787e113ebcef0598cff5275e7bcc3cf7980ff5273089cca844679cbf956ecb39dd9b9ef3213ebe509f5cf19060814f)) (WD 51 Jg (WD 25 (WD 28 (jI 2422157 0x11912ac348f2e7211ae048f2e94b95e72ff558c05846813ebf0a7d70d3eb85412b49fdfd4) (nKJ 0x505de1f844faf3bc16633fd49c7bc3f29d6cce07fa93ca1119e72fe55bb04e776cef0fc64faf9427d714641828738bf814f)) (WD 28 (jI 2508174 0x2cd504ad02db18864797ce846be091e5f4f94789cbfa0b48805847e09f5fe113ebf189f5f896d8c487e72b4) (jI 2966673 0x298bbc3fc227d7e846418209fed745fea4f8f787f95d6ccf83fd49f9d43d3a72ff93bf8139ddecef0ff193ebf9427d7c49fed751cc58c814f)))))))) (WD 20 (WD 54 (WD 28 (jI 2360719 0x2205e5596aeb70b1a8602f2ac4abad846bcf12aeb61e2c1ce2fd2df318c0f737787c23bc38c77873c53294) (nDg 0x5c28218ecfcfcb98fc)) (WD 28 (jI 2422157 0x11912ac348f2e7211ae048f2e4fefe225caf38bfaac61ac234c9f5f853eb869f5c7a095b4) (nDg 0x5c28218ecfcfcb98fc))) (WD 25 (WD 28 (jI 2020751 0x6269436a3f2ac2385611c0d47e2b088961107263ce2ffecebb51f85a8e1b51c2fba92635d4) (jI 2823569 0x7c12cd2fe1778796528b3856697f19e491e156e6dc0528b3892c7072258e0e1c669bcdefe31b63a106af7ef0f8a778709e46252389dbf4)) (WD 28 (jI 2508174 0x2cd504ad02db18864797ce846be091e5f4f94789bdf8b08f9d05a46e9f5fe113ebf189f5f896d8c487e72b4) (nDg 0x5c28218ecfcfcb98fc))))))) (WD 28 (jI 2491792 0x1349099f10432202752814267f2b72cf0b72cf04267f11b96701fdc719b9670fdf9f397f2f0eb084cfe24267e32133fc) (WD 65 (nDf 0x910a1dc21c0f802c444e027f) (WD 20 (WD 58 (WD 44 (WD 66 (WD 29 (jI 2422287 0x496741874235e1908d7019c782671e4685b3b7bfd61181e4e665f3f8f3456449f5f8b3ebc2a7d723412b68) (nRY 0x4149f5f869f5894fac889d071d08d7864235c0ce3c1671e4685b3b7bfec23023939c16bccbfcfeb4d4723412b68)) (nB7 0x145b40890a717e0469037e6d04cf)) (WD 54 (WD 56 (jI 2413714 0x1089f5f8cfac86a322aeb7148f2e6abadc660338908d7048f2f342d9ce3faaeb7127a5e291b3dcffdba4c067a6a39e8256814f) (jI 2147347 0x1167d7e627d796a343a97cfcec93ebf5752f8c9d3ce11ae1e7669983cccc1cee49ee3fdd4be6a263238b82ffd4700ff1c46828f)) (jI 2278544 0x849f5f884fae8d4621067c16697291e5c53ebf591e5c247976256c4a5caf393e61438ed5b53ebf9d4701cf))) (jI 2413457 0x104b34bf3bc18bcab9485ced8d4396350e0bcaba55d6e58d43a55d6e78b079bff70b54b7ce05b8ef0f4ef000bf14ca40a7)) (WD 24 (WD 44 (WD 29 (jI 2426383 0x24ba5de1e11ac1c23580338f04671e4685b3b7dfdc9ccc9f3f8f464f233ebe153ebc293eb89a095a3c235a8) (jI 2413966 0x4113ebf0cfac49f584a4f149f5f8c846b84846baa52239bef8c2876083dfb351c4a095a31bf2f4)) (jI 2417553 0x827787e7bc344fad8bcab9485ced8d4396350e0bcaba55d6f1575b9e2c1e72fa5be700ffee300ff3eb9c53296c6a1c0a7)) (WD 44 (WD 29 (jI 2491921 0x2ee570562381940f08d7c3846be02082809041407412b41299ec3d04ad0e8fcab7dfc2f87529598919f5fe2a7d7f149f5f935c15b0) (jI 2491410 0xbacfaff313ebf227d7e2b82b4703287846be708d7c104141208283a095a2533d9e82569d1f956fbe17c3814f8ad6203be1a8fe6b82b030f)) (WD 56 (WD 50 (nK 0x1c0cc2721610c9c1a) (jI 2491538 0x1649f5fc427d7a01a8f3504ac0b6c60647978a7d7f15b630723cbc24797cf947838feb6c60d05a409850fb4faff20d47de3ba5014f)) (nHm 0x2cb3ebfcc4fafcb51e7eaf80da0b627d7fab682d1846be708d7de47978afc8791e5e782a45c7fb682d7218e20bff51f038f))))))))))) (WD 48 (WD 40 (WD 34 (WD 67 (nBI 0x110b8a4a3024f624df7c412fc4c2a050f) (WD 59 (WD 57 (nOM 0x20561520e0f8b90c7212827f) (WD 27 JX (nIR 0x1718528c6b8840aec5cc59ef096e47f1c634c654d6bb4206df))) (WD 65 (nP 0x2105c2bc3b70430c0850) (WD 49 (nCS 0x8443205019c6ff0f8061ed0) (WD 27 JX (nKz 0x1785190783fcebcc9b)))))) (WD 28 (jI 2561167 0x26c2191013a944a133fd5b967c5b967c2133fcb72ce4dcb387efcfce7fff71cb78753c267f8c267c7099f01cf) (WD 35 (jI 2692114 0x2f2de5fbcfddf8979a9222994f1797ef7846bf9c235fc3abee2eafb862994e3412b79a095b9d1f95dcff97e4d77c3b6f57ddb7127038f) (nBj 0x654faff46a33dc4802e1e5351f1a7d7eeb08f9ac23e3a8f8cb879153fbe54fef39b715cff8fecbf9c9ba8f946a3040f)))) (WD 20 (WD 56 (WD 57 (WD 28 (WD 59 (WD 68 (jI 668943 0x230e1f0285c1442875c28deffcb2dc2944e438095f) (WD 60 (nCU 0x402a4289c703f51c402061040566) (WD 34 (WD 27 Jd (nIR 0x1718528d0bb1712e18c259ef096e2fe25e34c6b4cabb4206df)) (jI 1967503 0x6068a00f861351f2ac230ac230351f137a91c6a6037a938df432f2326256a3e11a8e31a8fc)))) (WD 27 Ji (WD 60 (jI 2426384 0x4167d7c189f5925e55113ebe1e11ac1c235855e550a4c2a1685b38342d9dc4fe0d460647952981e9913eb1b412b68) (WD 34 (jI 787725 0xb8c294685d8b8970c6e5fe204bac754cabb4206df) (jI 2561552 0x6325c61047c370973df1734fb0734fb0373df067c3717052e60c14b9b8bfd34fa95229e2ee7be0cb9ee1cb9ee3eed6568))))) (nHf 0x10a9f5f8d3eb246a320bcab427d7e74235c6846b94bcab0a4796398545b0f3c2d001bb1fe07ab9a8e7f57c051f)) (WD 63 (jI 525326 0x10c32a6a0a4a64f624e17d6e008ff4c5a04af) (WD 28 (WD 59 (WD 60 (jI 525195 0x20ab88b38e2f54209400fe854137) (WD 34 (WD 27 Jd (nIR 0x1718528d0bb1712e32cf784b717f10b1c634c6b4cabb4206df)) (nQQ 0x184d28f51f2d8461b08c1a8f8b7a90b1ae122281bd49c6fc32f27d9cba8f84d4719a8fc))) (WD 27 JX (WD 34 (jI 2147602 0x53fbf8dfdd22f61a0fefe72c238cb08e0a9f0aa7cdd73b875ceee2fe6be3197b0e267a7b9c9753e6bfb9bac39051f) (jI 2155919 0x184d287a8f8b6118361181a8f88c6b854dfb0537ece2fd61149f671751f04d470cd471f58734)))) (nEC 0x58a9f5fe309f5f4b51e3f57c01b416a13ebfce846be34235f3a4797a6a67042c1522e3fe6d05b15f90f10c71bea3e071f)))) (WD 27 JX (WD 34 (jI 2016531 0x57f7f1bfba4bd8687f7f2af6185611c6b08e0a9f0aa7c36be338d503ad5e16acb723f5ec3799e9ee725d4f9afee06df) (WD 28 (nFw 0xc134a6d47d56118ac2306a3e458444c6b97ad90c98e763cfb3ab51f11a8e6351dfeea014f) (jI 2418195 0x60a9f5fc36a3c9118db1351f069f5fc5231b60a69f70d34fb83a8f854e77619511b176ee7831a84dc8fe4636df273565ea3e2cd471e79a968))))) Jj)) (WD 24 (WD 56 (WD 57 (WD 28 (WD 69 (nW 0x31c0fc65a7) (WD 68 (WD 59 (WD 60 (nB9 0x225414e27ac3810c472a1a826f) (jI 525326 0x835c5350548121e5b126f7ea03fc410fc5a04af)) (WD 40 (jI 525067 0x8021d5b854e61f381e25c08f204bd0287) (WD 27 (jI 1797 0x838bfe068b6) (jI 2143762 0x5351f87a8c914b3c3d4610d47e39963c332c781a8c214b3c37ce1f5cee0eb9ddbcffa8c899f9e50a8bb3a8c2eb0e70)))) (WD 60 (WD 27 Ji (nM9 0x889f5f104fae5575b148f2c49f5f648f2de85b30a16ccde7a4796e33f392aeb717fc9aa46ce64fafd027d65412b018f)) (WD 34 (WD 70 (nON 0x44146a0512860241e2d849bbfd662087f0b4095f) (WD 40 (WD 27 Jd (nFH 0x2e18494642e62e12e0c60960c62de096e2ff1218c54cb5cd0b6)) (WD 71 (WD 72 (nB9 0x205614e0f88102e4473a0a826f) (WD 27 (nG 0x836890) (nFH 0x2e1849461ae22e62e2460960c62de096dcff1398cb4c55cd0b6))) (WD 27 Jd (jI 2147345 0x53fbf9bfb809797b0cea7c87f7f72c2399611c2a7c85ec3333d5eb9ddb8f9af8c1efb9caea7dafee5d61c830f))))) (nFw 0xc134a6d47d56118ac2306a3e458453d6c864c73a1e635d4fb3bb51f11a8e6351cfeea018f))))) (nJw 0x8a9f5f9a7d691a8d05e55c27d7ee846b9a11aea5e558a4797361e78b4006e87e6155e07a037e6a39fabe030f)) (WD 40 (WD 67 (jI 525580 0x210ac5128c8305b0937df8ce370540a1f) (WD 27 JX (WD 34 (jI 2413714 0x108bf3f8df9d2abadc523cb9aaeb71211ae24235c123cbcd0b67379e35f1e9575bbbb78f548d9e44235d3fbe6bf38a8256818f) (WD 28 (nM9 0xb9575b148f2cd575b1211ac4846b048f2e685b3379e1611d2aeb6eede3aa46ce44235a13ebe213eb984fae7412b018f) (jI 2827410 0x282ef0fc227d7a52c70713fd49cd2c7071e7bcc3cf7980ff52798d3f5cde7ce776a4b1c1dda04ef53fbebcb9ef3213ebe509f5c719060818f))))) (WD 27 Ji (WD 68 (nQo 0xad47e1ea324a59e4351f8ecb1e1b2c781a8c16a306cfce0be70fbd4e0bb5fb79ff519552cf84545d9d46172630) (WD 28 (WD 60 (jI 2360466 0x2227d7c413eb955d6c523cb127d7c5575b448f2de85b30a16ccde7a4796e33f39aaeb6f7fc9ba46ce24fafd027d65412b018f) (WD 34 (nIR 0x1718528d0bb1712e32c3196f096e2fe2163dc6b4cabb4206df) (jI 2560911 0x26019c864409d4a2a133feb72cf96e59f1099feb72ce1fdc73dcb38fdf9f9d7f7875584cff3099f384cf80e7))) (nE7 0xb0a9f5fe184faf92d4787eaf801b416909f5fe3a11af86846be3a479782bf207a99c10582a45c7fe6d05b088638afa8fb8)))))) (WD 27 JX (WD 34 (jI 2016531 0x57f7f1bfba4bd8687f7f2af6185611c6b08e0a9f0aa7c36be3099e8a3540eb5785ab2dc8fd7b0f6e727d4f9afee06df) (WD 28 (nFw 0xc134a6d47d56118ac2306a3e458453d6c864c73a1e635d4fb3bb51f11a8e6351cfeea018f) (jI 2417939 0x6153ebf8da8f488c6d9351f0d3ebf948c6d8534fb8d34fb8751f1539dda76ee7863509b91f918db79511b5939ab7ea3e59a8e39e6a5061f))))) (WD 56 (WD 40 (WD 67 (jI 525836 0x410a6284a190302d824df7f1be0547e30) (WD 59 (nB9 0x2054e114e378b9143c2a12827f) (WD 34 (WD 49 (nOP 0x101a88a62910e57f24c5147e30) JZ) (WD 28 (jI 2286737 0x7607a1d47c781e86c230d8460d47c4b0888fba915844312da9c7fc0f4e5c61af8b27d47c26a38cd4701cf) (jI 2417680 0x5967d7f989f5f96a3cfd5f01b416c4faff7846be708d7de47978afc8791e5e782a45d5f90c71037fa8f9db416830f))))) (WD 27 JX (WD 65 (WD 73 (WD 68 (nQo 0xad47e1ea324a59e4351f8ecb1e1b2c781a8c16a306cfce0be70fbd4e0bb5fb6fff2609d46dc545d9d46154b3f0) (WD 28 (WD 60 (jI 2360466 0x2227d7c413eb955d6c523cb127d7c5575b448f2de85b30a16ccdbfd04ac891e5b8cfce6abadbdff26e91b3893ebf409f581bf) (WD 34 (nFH 0x2e18494642e62e12e1960c62de096e2ff1218cb4c55cd0858f0) (jI 2410000 0x107338c23bc3f2d8d4386c6a1c17787e2d0b671e8fca8342d9dc0fe9505e16017e7b14472dde1f863bc3c71de1e3e71b0))) (jI 2553360 0xb0a9f5fe1cfaf126a3c41b416909f5fe3a11af86846be3a825693448860a8fcab7ffd394a1bb303c56b1576a3e1cda0b70))) (jI 665097 0x2390181a21c6e3fd27adc3330)) (WD 73 (WD 34 (jI 2413843 0x214bf3f8efce9cebc72fcfe39d7864235c64235c1fdf0bfbe6d0b670d0b676dffa095af1af8f19d79e4c0dde25cfd7fdf36fce06df) (WD 28 (jI 2426001 0x13b4bbc33ebe3d2ef0c2358611ac13ebe7a16ce142d9cdbfd04ad72c23469779d575bbe58f967d7c24fae327d701cf) (jI 2827411 0x282ef0fc227d7a6084f093ebe1ef0fc30427879ef30f3de6027d7cf1a7eb8469fae6dfe320c179ceed104279cb4e877c417ca4faf9427d701cf))) (WD 63 (nK0 0x88c44d074050541a02e868868dc7fa53ace19470) (WD 28 (WD 49 (WD 34 (WD 60 (nP 0x10f187ec2661810c5c22) (jI 656909 0x2e1892b91732e15c5bb89fce492d78b73442df0)) (jI 2557072 0x13b4bbc33ebe3d2ef0c2358611ac13ebe5504ad3a101537de58468d2ef39575bbe58f967d7c24fae327d701cf)) (WD 34 (jI 2561170 0x425f9f842fce9abad8647963abad8508d6142358247965504ad3a101538ff575b31af8c1dbc73c8d9c0846b207f7cc17e701bf) (jI 2561169 0x13aaeb6191e58eaeb6142358508d6091e595412b4e84054e3fd5d6cc2c23076f1cf23670211ac89f5f089f5c627d701cf))) (jI 2417680 0x5967d7f989f5f96a3cfd5f01b416c4faff7846be708d7de47978afc8791e5e782a45d7f90c7102ffa8f9db416830f))))))) (WD 27 JX (WD 34 (jI 2016531 0x57f7f1bfba4bd8687f7f2af6185611c6b08e0a9f0aa7c36be3099e8a3540eb5785ab2dc8fd7b0f6e727d4f9afee06df) (WD 28 (WD 25 (nFw 0xc0d1403e189a8faac23158460d47c8b08a7ad90c98e75bcc98bb51f11a8e6351c9fdc019f) (nJ6 0xdafba8043220ea3f96c23c3611e0d47f12c23801fd87174541d6429d6f73923ea3f84d47c66a3e24322019f)) (jI 2557203 0xc293ebf8c6a3d28c6d10d47c327d7f2c636824d3ee3269f709a8f8a4e7765f3520e311d42ca172e47f18da7d4469739aa79a8f961a8e071f))))))))) (WD 42 (WD 47 (nKy 0x458a68e828a85114174d11a451d2fd4c054f) (WD 48 (WD 74 (nKy 0x22c534741454288a2a2348a36ffa067eedc054f) (WD 34 (WD 49 (WD 60 (nP 0x10f1894431702b84584c) (WD 27 Jd (jI 939280 0xb862491c7712e65c4470ac5470d3856717f22e8eb99f734406df))) (WD 27 JX (nKz 0x1785190783fcebcc9b))) (WD 28 (jI 1967376 0x6de2c8060d91a8fad6118d61185a8f8c60d84b089f9c904b08ba3fd8ab4d8ab8b51f18d4738d47071f) (WD 35 (nAz 0x2b21ae6378121f5d0f18e64d2e921aeeb08e6b08e04d2e8f18e2e91ee4c0a2e91ee8fc81fe5431c07f934be8adb838f) (nAQ 0x2cfafa0d43b64a1355a1a8e73ebbd846761189a8e73558d3faff390d3fae8ff0d39f86c07f9a8ea0d4040f))))) (WD 58 (WD 34 (WD 63 (nKy 0x458a68e828a85114174d11a451c2fd4c074f) (WD 49 (WD 60 (nP 0x10f187ec30218b84584c) (WD 27 Jd (nIW 0x17062248e1dc25c65c22382b028e1a3834e0ace2ff2039afb8d136))) (WD 27 JX (nKz 0x1785190783fcebcc9b)))) (WD 44 (WD 28 (jI 1967377 0x71e318c9a5924359d6118d611809a591e3185d238481f9498105d23babf98230a8638b51f18d4738d47071f) (WD 35 (nAz 0x2b21ae6378121f5d0f18f121aeeb08e6b08e04d2e44d2e2f18e2e91e240fea4c0a2e91eeb7d431c07f934be8adb838f) (WD 29 (jI 1966865 0xe778c6c9a5c90d601fac236b08c134b8f18cba47240fe93022e91dd5f3046543180fed47e9a8fa351c1d7) (nAz 0x4b3ebe627d7227d716a571b286f08d6708d6073c6473c636a5635dae2617ea721035daeeafc4d2c5e4ac0df86a383af)))) (WD 50 (nK 0x1c1a42c703309c864) (WD 46 (nP 0x30c086442e705b84584c) (WD 28 (jI 2229135 0x2019c33f21aaf2a4797508d6508d624796eb4f69a7207538b08d4b95da11ae27d7c89f5d89f5c0e7) (jI 2687888 0x2847787f29f5e00fed7541759569fea4f4e7bce4e7bce1fea4ee5e58e9723da753939ddd42233d9cf79e4fafa93eb80e7)))))) (WD 57 (WD 28 (WD 60 (WD 27 Ji (nGB 0x1093ebe109f5a6aeb6191e5853ebe691e595412b4e3f99f9c32367055d6d0bfe4e123cb1d080aa27d7d413eb01bf)) (WD 34 (WD 27 Jd (nIW 0x17062248e45c65c15c0a382b028e1a3834e0ace2ff22398fb8d136)) (jI 2290832 0x1b7eea0219105a8ff55847c5611f06a3fcac23803fb0ec238e3ff392043226f590b0d47f8b51f1b51f01cf))) (nF8 0xb167d7f8c4fafa5a8f1fabe01b416a27d7f9e11af8e11af95b416864797857e41e4797b8ff90c71ee0a91eea3e071f)) (WD 27 JX (WD 34 (nD0 0xbfdf8c7f795ec28fefcf6118ec230153e22a7c7af88433d283541d7c5c7fc7390dec3bd596254fb47f706df) (WD 28 (nJu 0xc26947a8f96c230d8460d47c4b0889f7522b088e3fbece9635c9c5398d47c26a38cd4701cf) (nJ4 0x6153ebf8da8f488c6d9351f0d3ebf9d34fb8d34fb8751f1539dd94f3528d39ddb8ff939ab0918db89511b4e50b98ea3e59a8e071f)))))))) (WD 27 JX (WD 68 (nQo 0xad47e1ea324a59e4351f8ecb1e1b2c781a8c16a302a59e0b3f382f9c1e4c06cfcedeffd46c60d64115177751b6) (WD 60 (jI 2561425 0x405de1f0477865af2ac1ef0f86d09705a12e02f2ac2abad82927be0453290d5d6c6f7ebcab1ca59e85b49c825be670ef0db) (WD 28 (WD 40 (WD 70 (nGX 0x22043d3a14a8a250bad134946efe809f204fe0287) (WD 34 (WD 48 (jI 939280 0xb862491d1732e15c1470ac5470d3856717f22e8ef997734406df) (WD 57 (WD 72 (nGB 0x1093ebe109f5a6aeb6191e5853ebe691e595412b4ddf99f9c323cb655d6d0bfe4e94202a123671a7d7d413eb01bf) (jI 939024 0x2e310097a3c5d9715c28e2b0a39a38d38acdcfc807ff35dda2036f)) (jI 2557457 0x405a16cf0e85b0938b079142d9e61a003846800e1a85b382e0fe1547e54150b676eff98d43a6222c15c583e1c9f316cb51e6d0b636))) (jI 2561167 0x26c2191013a944a133fd5b967c5b967c2133fcb72ce0fee38f72ce3adff7e7e178753c267f8c267c7099f01cf))) (WD 48 (WD 75 (nAq 0x118aca2a14451511a451b6f9035f440afc04af) (WD 34 (jI 2560913 0x2091edfc91edc02faf2ac642e678d431c6a182f2acaaeb638d430453293575b1b6e5ec301ff6d272a5be6a5f9f623db80df) (jI 2155407 0x19c9a53d47d6c231b08c351f2584458d707dd49584475bf14e53eceba8f89a8e66a380e7))) (WD 72 (nM3 0x20a9f5f869f5922f2ac84fafc74235c34235c52f2ac148f2c5eaf81a4796dcff1a8d7cc2a2615811703d329f5b6) (WD 34 (jI 939024 0x2e310097a3c5d9715c28e2b0a39a38d38acdcfc808bf32dda2036f) (jI 2560911 0x26019c864409d4a2a133feb72cf96e59f1099feb72ce1fdc73dcb38eb7fbf3f57875584cff3099f384cf80e7))))) (nRY 0x16167d7f8627d7d1eaf803682d227d7f8f08d7c3846be2b682d06479782bf20791e5ee2ff351d0e0a91048638b73ebb8))))))) (WD 40 (WD 41 (WD 43 JW (WD 34 (WD 27 JX (nHe 0x6590d7d9e31e60caa06435e758478d611e02697889a5e178c785d23e1207f9498161748fbadfa863e24d2f1848692121a06df)) (WD 52 (WD 35 (WD 64 (nAq 0x23159454288a0a2688d228e0fc80bfc068f) (WD 27 JX (nOh 0x5f730e8ffdcbe28121b))) (WD 44 (WD 45 (nAq 0x462b28a85114144d11a451d4fc09058f) (WD 66 (WD 64 (jI 2360081 0x1156697a3bc3810fc583b6800e6fc4601fb1a86d8d430d001ce2c1cd0b665fdc3b47e51a16cdc1f2ca0c0bf327cc10f1de1c237) (WD 48 (nK 0x1860c277069100884) (nGB 0x8159a5c4778752f2ac321731e350c38d4302f2ac5575b1229948d5d6c707c2e1601ff8d4314b7cc36d272e7787023f))) (nCp 0x857787149f5cfd001012e57a2e94fae49ef952e578647947c1522191e537ffe1a7b73f867e84b96e2c1ca4fae08df))) (WD 50 (nK 0x864c2770310b1c1a) (jI 2290575 0x117f7f009e67e41aaf3523cb8054e1fdfd607d7123cbbad1e4d3909d0f5a8da5caf9fdfc8fef811f)))) (WD 64 (WD 76 (WD 48 (WD 27 (jI 2561553 0x80b3ebf2cdb23e227d7c1cfafc3e350c1e350c0a7d7c1b6c8f8366010beefc07660136bfe2b12dfbe9626a709514faf8d06a3b6) (jI 2418194 0x3054fafeb4c5df1351f069f5fc74d3ee1a69f70751f073177c14e77629e6a50d39ddb6bfc9cd5ee96f9c9ca1728ea3e0cd47126a3b6)) (WD 27 (jI 2561297 0x2059f5fac2bf1113ebe1cfafc7c6a1878d43053ebe18afc41b3008beefc0ecc02737f8ac48f615126a709629f5f341a8e06df) (nJ4 0x6153ebfd88c6d9351f0d3ebf9d34fb8d34fb8751f0c8c6d8539dd94f3528d39ddb9bf939ab39511b4e50b98ea3e19a8e49a8e06df))) (WD 27 (jI 2561552 0x202cfafcfcab4f8f8d43078d4300b34be12cd2f86c71261e350c0f0f040eade482c7126daffe276979217bb4faf8d06a3b6) (jI 2680337 0x5029de1fdfae50f8e73de70ce7bce0344b7c26896f86e84030ce7bce0a0f0cc1f95c082e84036d7fa106ad7262eff613ebf0e7d7133ebb6))) (WD 27 JX (jI 2561169 0x40bbc3ed5e558013ea090b98f1a861c6a18179562abad871a860453291abad8e0f8fb8d72df345b49cd0778481de101bf)))))) (WD 47 JY (WD 48 (WD 34 (WD 67 (nDc 0x110b8a4a30e27c412fc690a050f) (WD 27 JX (WS 17 6 0x306d8044404306100d8498442))) (WD 42 (WD 35 (WD 77 (WD 64 (WD 60 (nAh 0x43c489a3088d1084404c22) (WD 27 Jd (jI 918797 0x17da38d7917b17923b97f86bc75a70975af28848806df))) (WD 27 JX (nOh 0x5f730e8ffdcbe28121b))) (WD 27 JX (jI 2156049 0x4e3c63c39a5c121c825611e1ac23c09a5c23c63c1748f8f30281c55782a18f6cffc86bf981fcccd2e144d21226936))) (WD 58 (WD 44 (nDd 0x42158a250c39bfa4e0e2520a5f) (nNE 0x42fefea55d6e491e5c015390846b8908d7048f2ed6d8c412e57825caf38decfcd31525ceb5190846b99fdf023f)) (WD 20 (WD 44 (WD 61 (jI 2155792 0x167d714d4765193e7b08c3b08c044bc244bc79e97975cee1d73bb87fb939cbd7db6513a26a3bbac39051f) (WD 60 (nNJ 0x19751ffd6a3f96c23c3611e0d47f16b0e11b0b586d4c0e1fb03df0351f09837a7457cc86445d47f023f) (WD 78 (nNQ 0x58a9f5ff64532942f2fd9d08d7c6846be0eafa1757d0514ca42a095a9a24430a8fcab65fa7d7f823fb51f0ef87265f9074e520b1f) (WD 72 (nNJ 0xc043f51fcb611e1b08f06a3f8b58708d85ac36a606cbf51ffa9a8fa981ef91837a7457cc86445d47f023f) (nNQ 0xb14feffec4d25a4fefe19fdff9d08d7c6846be1fefe19349685412b5344886151f956e3f153ea8f4fd94585c665f919fefe08df))))) (nGB 0x40acd2e23bc3a97956190b98f1a861c6a18179562abad871a8629c4c707160f38df2df3685c2d07787722994814f)) Jj))) (WD 20 (WD 60 (nRP 0x102a7d7eb057e2213ebe1a7d7e3b1a861b1a86093ebe1857e20acc021ac2a22acc021ebe2ae1ff0351e345624f27d7db7bbf28) (WD 27 Jd (jI 2098704 0x10b3ebeb2f2a913ebe3c2358708d62af2a8323ca1930a8b23ca1e800b87fc0d463303d4c27d4909f534eafa8))) Jj))) (WD 42 (WD 34 (WD 27 JX (jI 918541 0x5e05be3b0c15f8bc978c738eedfd3897d5e60a41036f)) (WD 58 (WD 35 (WD 64 (nDc 0x106a8b8a9070e2fc6d010f9052f) (WD 27 JX (nOh 0x5f730e8ffdcbe28121b))) (WD 52 (WD 44 (nDd 0x42158a250c0e1d1fd1e2520a5f) (WD 45 (jI 3097616 0x7659f5ff013f794780e45d901b0a43d09f5fc206a3e19f5ff3d2c378e961bc24fafe36c290f3a7f8df763e75c416f44e6eb27d7f046f) (WD 24 (WD 50 Je (WD 46 (nP 0x3844864c2661810b9c16) (nNE 0x42fefe98956348f2e00a9c9fdfc24235c123cbba5caf04b95e73bc0d18ea7f82ab197fbf8cfefaa8256818f))) (WD 54 (nOP 0x101a98a2291ce7ff10d1528630) (nSB 0xec59f5ff4de51e01c8bb20179edf916cbef840d47c19f5ff2d44e6f856cbef9e13857b9ffb626787909fadcfaff8a4fafeaaf3dbf061f))))) (WD 24 (WD 44 (WD 65 (WD 64 (nDc 0x110b8a4a3070e2fc6d010f9052f) (nNZ 0xa2391f016543027f)) (WD 57 (nNE 0x85de1c49f5d16d9c29f5c3de1c64235c4846b827d74d0b6737df4fecf6d9c9edbc66fe9f13ebaa8256818f) (nBW 0x1226428b389f8d43640b1f))) (WD 50 Jk (WD 27 JX (jI 2409616 0x844fafe444ab9a47970351013ebf548f2e091e5e52e579cbf1558e230a1c51edfc93ebf59f524fa8a8256818f)))) (WD 44 (nOP 0x104298a128b0e5ff46c4528630) (WD 56 (WD 50 Jk (WD 46 (nP 0x384584cc30217382c864) (jI 2540689 0x1623fbffa504ad05b631191e5f0a9f12db1889f9ca8a11af848f2fcf94789c7f5b63134169117f6195298b1f9ca987f7f823f))) (WD 27 JX (jI 2819089 0xecac737f813f182a44424b750bcf6fd9099c2c737fade7b7e2a586f9a961beeb65f78d671deeb65f7b8ff3385ecef3dbf05ff8e6e9c737036f))))))) (WD 24 (WD 49 (WD 60 (nM8 0x85ef0fe8bcab1485ccd8d4316350c0bcab255d6d1575b1e2c1ce1f8ef0e296f9c0c0f60c6a1ebbc3f314ca018f) (WD 35 (WD 27 Jd (jI 919053 0x5eb470d788bcc5e2470e3b93fc3469c12e5af14412236)) (nHo 0x58afeffed14ca47d5f44bcbf67846be3846be0eafa2453290d04ad097e41e82568e8fcab87f8a9f0ef872346a5bfefe08df))) (WD 60 (jI 2409616 0x8127d7fd2f2ae290b9cd8d438b1a8702f2ae4abadd1575b8f160f387fa8e14b7cf138606350fa4fafe62994818f) (WD 27 Jd (jI 2413969 0x2027787ed2f2ae1485ce36350e16350e02f2ae255d6e455d6e1e2c1e70fe9f5052df3a03ee3818d43bfbc22778428a6538)))) (WD 56 (WD 64 (WD 60 (jI 2692625 0x230a9f5ff599f2fa1d81e4246c7cc76350f86c6a1f02c0f219e1c12091eb83bc382437af60b7ffe93fa1c6a3e0e3a58bc9f5fe9b3e5f70) (WD 27 Jd (nJ5 0xb2cfaff02df14ca4fabe92f2fdbc235f3846be1d5f4d412b44bf21e82569d1f956ffe9ca4e351c77c380cfd3eba53eb962994830f))) (WD 35 (WD 27 JX (nOh 0x5f730e8ffdcbe28121b)) (WD 44 (WD 73 (nM8 0x8259a5c87787a2f2ac5217336350c58d4302f2ac9575b455d6c78b0736df14ca402e16a96f9cb1a8783bc3823f) (nRP 0x102acd2e28ef0e87160e1b400626fc463b1a861b1a86034006350b660bfb863d0b66dc7fa3f2b92ca0c3327ccd1de1d5e2c1f0)) (jI 2491537 0x2c8ef0f909f5f7504ac0b6c60647979adb1814235e2846bc247979817e45f28f0717d05a40adb18b29fde8846bcc4faf823f)))) (WD 27 JX (nHm 0x1659f5fe057fabe03682d6351c33ebfd5b4168c235f3846bef23cbc57e43c8f2f3c1522e2fc86389b682d05ff3eba67d7036f)))))) (WD 24 (WD 27 JX (WD 60 (jI 2426001 0x409de1fede5585de1f9e84b87425c17956255d6e8abadc78b079c3f34ed5c93df0bcab225be791de120ef08a2994818f) (nF0 0x8b3ebf65e5544faf9e11ac708d655e550c8f2a647947a002e1fe06a3726155981ecc27d5213ea53abe061f))) (WD 27 JX (nHf 0x10a9f5fd8bcab306a20a7d7e74235c6846b9d23cb2f57c1a4796385605cffe6152f03d4c9f5249f514bcab061f))))))) (WD 20 (WD 27 JX (nHf 0x10a9f5fd8bcab306a20a7d7e74235c6846b94bcab0a4796398545b0f3c2d001bb1fe07a793ea493ea6f57c051f)) (WD 27 JX (nHf 0x10a9f5fd8bcab306a20a7d7e74235c6846b94bcab0a47965eaf83ce53430ac0bb1fe07a793ea493ea6cc2a051f)))))) (WD 40 (WD 68 (WD 27 JX (nRP 0x102bbc3e18778697160e30ed7e0bbc3e6340061340060f160e0d0b660f3b8e2d1f940d0b66deff6800f7327cc3cb51d50ef0f6)) (WD 42 (WD 49 (WD 32 (WD 43 (WD 74 (jI 525325 0x106a43ca90243cb624dbfd41efc0a3a84cf) (WD 79 (WD 28 (WD 34 (WD 48 (nBI 0x20d517152049ec49d0f88c4c0a054f) (WD 60 (nP 0x10f1c22431618313d894) (WD 27 Jd (nFH 0x2e18494642e62e12e0c60960c62de096e2ff1218c14cf5cd0b6)))) (jI 1967376 0x71e318c9a592435b09a591e3185d238481f9498105d238d431b9df9823aac233b51f18d4738d47071f)) (nHc 0x2167d7e34fac91a8c8b52b8f9e313650ece78c4b52b86bb5e1c2fc5e4201aed78de4aee77e9a5ab08d799a8e071f)) (WD 58 (nBI 0x110b8a4a302430b624e3fd008f8dc056f) (WD 48 (nBI 0x221714946049ec49d0f88c4c0a054f) (WD 27 JX (WD 24 (WD 60 (jI 2098703 0x42cfaf8627d692f2a913ebe8af2a8323ca4c8f287a002d87f846b941a8c3303d4c9856913eb14eafb0) (WD 28 (WD 34 (nFH 0x2e18494642e62e12e0c60960c62de096e2ff1218c14cf5cd0b6) (jI 2360848 0x10e7160e46fc466340061340060f160e0d0b660bfb862d1f940d0b66d97f6350fb4a82cd327ccf7787c31de1c71de1f8)) (jI 2418191 0xb0b3ebfc313ebe8f57c01b416913ebfd16d05a0c8f2f057e40f23cbc3c1522d87f846bf29a8e0c8638f73ebb8))) (nBI 0x110b8a4a6430b624e87c6e05011fc030f))))))) (WD 58 (WD 74 (jI 668429 0x47100ef4a8a250bad134946dfe80ff804fe8267) (WD 27 JX (WD 79 (WD 28 (WD 60 (jI 656654 0x108730a22850111501a044d97e84a362192240c5f) (WD 34 (nIW 0x17062248e45c65c15c0a382b028e1a3834e0ace2ff2039afb8d136) (nJ0 0x8e7160e8df88d8d00189a0030f160e1a16cc2fee1968fca0d0b66e3fe64f9c52a0bab1a8677787c63bc39c7787071f))) (nJ1 0x415de1f187786904fad1c583a37e2363400626800c3c5838685b30bfb865a3f28342d9b8ff993e7122aaeac6a1cc27d7071f)) (WD 34 (jI 2020881 0x2bfbf867f724f18e4486b9934b0534b02f18e0ba478303f0b30202e91ed97f5847ec5c62d431d154f8d3fbb6) (WD 28 (jI 1967632 0x71e319121acc26961134b05e3182e91c1207e2930205d23b65fd611f6608cb50c68b51f0c6a38e351f8) (jI 2229777 0xc2cfafc30d47a5a6bb23f5e6621c4c2438983a6bb072fee09c6fc5428a0397f76cbfcd3efb1f5d971abb446a3e58351f8)))))) (WD 27 JX (WD 34 (nMZ 0x2ff7f1ff74af618ca9f93fbfb0a9f92f61875f1859e8a6a81d7c6e3ffce5dd5969b08e72a7edfee06df) (WD 28 (jI 2561423 0x420bcab0642e632f2ac2abad838d430114ca43575b1c7fcb7cc8303d8b6d2724c6a187de1f04ef0e19de1dc) (nE5 0x6153ebf8da8f488c6d9351f0d3ebfb751f0c8c6d8539dd8ca88d84f3528d39ddb8ff939abee50b94a69f73ea3e59a8e071f)))))) (WD 27 JX (nHc 0x2167d7f6b52b8f9e30835107650ece78c4b52b86bb5e1c2fc5e4201aed78de4aee77e9a5ab08d7593ea493ea06df))) (WD 34 (WD 27 JX (nKz 0x1785190783fcebcc9b)) (WD 58 (WD 32 (WD 52 (WD 44 (WD 28 (nJ0 0x8e7160e8df88d8d00189a0030f160e1a16cc2fee1968fca0d0b66e6fe64f9bd2a0b5b1a8677787c63bc39c7787071f) (WD 35 (nDg 0x5c28218f47cedb98fc) (WD 29 (nJ0 0x8e7160e8df88d8d00189a0030f160e1a16cc2fee1968fca0d0b66e6fe64f9bd2a0b5b1a8657787ca7787947787075f) (nJ1 0x415de1f18778690ef0d1c583a37e2363400626800c3c5838685b30bfb865a3f28342d9b9bf993e6f22aad6c6a1c427d7075f)))) (WD 35 (WD 50 (WD 45 (WD 28 (jI 2286863 0x1b4a82c064c79351f4751f0cc98f0ac220d8abe5eb2142b089d4fcb1576d8463ea3e19a8e39a8e071f) (nDg 0x5c28218f6fce8b98fc)) (WD 61 (WD 46 (WD 39 (nAU 0x2ac283395fd1163609df) (nK 0x1c0cc2770690c8858)) (nK 0x1c0ce1070690c885c)) (WD 28 (jI 2409871 0x1083d60716718af581c542d9c0fee1c547e54142d9ce27f8b07bc64638112c56350e37787e11de1e31de1fc) (nDg 0x5c28218f6fce8b98fc)))) (WD 46 (WD 61 (WD 48 (nCv 0x341c0cb9df8750c1f) (WD 54 (WD 39 (nAU 0x2ac283395fd1163609df) (WD 80 (nK 0x1c0c43661390b18a0) (nK 0x1c22c5021710c9860))) (WD 45 (nAU 0x21c4991272bfba040b5f) (WD 53 (nHt 0x2392c9274bf09605cf) (WD 59 (nIN 0x2123239afc472b1180a0b5f) (jI 533385 0x215c89873bc90442a8177)))))) (WD 28 (jI 1967631 0x36400c018362351f45a8f86306c184ce0d8ab179c903099dc4ff62aed58463b51f0c6a38e351f8) (nDg 0x5c28218f6fce8b98fc))) (WD 51 (WD 45 (WD 28 (jI 2561039 0x201bf50b670972b92479654235ae47963972b8edaa9d7ca3c5d4f8b08c3624b6a11ace9f5f189f5ce27d7038f) (jI 2958352 0xa17bc3f189f5e023e8d3f5c084467a0ff5275e7bcd63fd49cc844679cfea975d43d3aea7e73bb0936027de7bcce4fafac27d7038f)) (WD 48 (jI 262789 0x2a3b39480bb) (WD 24 (WD 56 (WD 53 (WD 28 (jI 2151439 0x5be8c9f48978a25edd73b8eb9ddcbfb939ceede55847a9d7df4b08ee6a3f36a39da8e7d61c830f) (jI 2552849 0x18a4fafe66a3c08fcf617d3c278bc27b6f151c6f151dcbfb212b98a40faa69f79ea3f099ce3e934fbbb51f58d473ddaca830f)) (WD 57 (nED 0x232ac743cec0016f) (WD 43 (nBs 0x61a0c2ea1ca856b0afc0c) (WD 28 (nGB 0x4eabad8647962423582aeb6491e595412b4e5fd5d6cfdbc708b08c123670d080aa211ac69f5f089f5c627d701cf) (jI 2962577 0x2827787e109f5e9258e0e3fea4c4e7bcc04b1c1d3fd4995190609cbf258e0ee6813bc539dd83fbeb863384ca39ef3189f5f2827d701cf))))) (nBn 0xa3a3f0e06395fc3a0d1f)) (WD 56 (WD 43 (nEH 0x28f6747fa464b30) (WD 28 (nGB 0x4eabad8647962423582aeb6491e595412b4e5fd5d6cfdbc708b08c123670d080aa211ac69f5f089f5c627d701cf) (jI 2962577 0x2827787e109f5e9258e0e3fea4c4e7bcc04b1c1d3fd4995190609cbf258e0ee6813bc539dd83fbeb863384ca39ef3189f5f2827d701cf))) (nBn 0xa3a3f0e06395fc3a0d1f))))) (WD 48 (nCv 0x341c0cb9df8750c1f) (WD 45 (WD 28 (jI 2561039 0x201bf50b670972b924796d42358e47963972b8e9873d7ca3c5cff8b08d7624b6a11ace9f5f189f5ce27d7038f) (jI 2958353 0x50bde1f8c4faf011f469fae042233d07fa93ef3de631fea4e642233ce45657aea1e9d73fe9a7da53ebf0936027de7bcce4fafac27d7038f)) (WD 24 (WD 39 (WD 55 (nK 0x86ec30219b83184e) (WD 28 (jI 2421903 0x1322558d23cb9108d7548f2e613ac6972bc12e579c9f58469aac66211ae64fafc53eb8d3eb8e8256818f) (nKJ 0xa0bbc3f089f5e7782cc67fa93973de653fd49cc22731a1119e0844679c9f9ceed32add9b9ef3193ebe509f5c719060818f))) (WD 57 (WD 28 (nM8 0x2e55d6c523cb848f2de85b30a16cce3faaeb70ede3885846091b3a908d604235993ebe213eb984fae7412b018f) (nRw 0x505de1f844faf4a58e0e27fa93c1fea4ef1a7eb8469fae71fd2c70786813bc673bb01fdf5ebcf79839ef3193ebe509f5c719060818f)) (WD 28 (nNL 0x266048c24b95e448f2f148f2e76b0cee67e972bd2c006596119b08d60c2358f3ebe193eb8e4fae3d04ad061f) (nGG 0x505ef0fc313ebcfe1fec242233c87fa93c4ff5273aed5aee67e84467a6a01b2e73bb379ef3079ef31c9f5f2c27d71e320c1061f)))) (WD 56 (WD 43 (nEH 0x28f6747fa464b30) (WD 28 (jI 2560912 0x803bd5d6c647967575b242358c8f2d5412b4e5fabada0b08c93019d48d9c684056211acd3ebe227d7313eb80e7) (jI 2958226 0xa17787e227d7804f258e0e47fa93b258e0eb9ef311fea4f5190609cbe4b1c1e269f64850b5ca7d7e03fbebcc670999cf79993ebea13eb80e7))) (nBn 0xa3a3f0e06395fc3a0d1f)))))))) (WD 28 (nJ0 0xb993ebe51ce482bcbf01787524faff19f5fc6bc3a8508d70e81d274235c7a074bb3fc235e59f5fca9f5f9c9f5f071f) (WD 50 (WD 45 (nRl 0x859f5f0c4fac906a31cdf88c04b95e49f5f467d7c325caf0a11a830a03e5b05910a11a9d4fc8501c26a3e5c235a61a8e071f) (WD 61 (WD 24 (jI 2413841 0x4293ebf1cfac935190846be0ede3c89e33c49e33c2846bdf42d9dc2fe6033d49e97a458ab84351fac846bcda8e3d04ad061f) (nFA 0x48424142ce47f910333b0)) (jI 2622864 0x1d8b1cdfc231cde4084cf1064b40f1cdfd18e6fe2c8bb202fcab8f22ec831bfd270bfd7deaf4696102133f96961bd22133fc))) (WD 46 (WD 45 (nE7 0x10513ebf0d3eb123518750b6700972bc4247973c4235c1247970c972bc3a61cf17ca3c5d0ff611892c4970751f3e6a3b8) (WD 54 (WD 61 (WD 48 (nSJ 0x762e39bf8631cde4842678af28f00e45d900b9ab3f0c737f2573567dcafcb65f7da84cfe1941e4d9e0fd23ce84cfe5d2c37a62133e071f) (WD 24 (nF6 0x4113ebf0cfac435184a4f149f5fc252239c2fa479763272f1146673108d74b51c3a095b8) (nBm 0x4446414e5ff910b2bb0))) (jI 2622864 0x1d8b1cdfc231cde4084cf1064b40f1cdfd18e6fe2c8bb202fcab8f22ec831bfd270bfd7deaf4696102133f96961bd22133fc)) (WD 48 (nRl 0x859f5f0c4fac906a31cdf88c04b95e49f5f467d7c325caf0a11a8f60b221423539bf90a039e1407ce6a3e5c235a61a8e071f) (WD 24 (WD 57 (jI 2417810 0x844fafc53eb20d46455d6e291e5d8846b8a47977a16ce142d9ce3faaeb72b08cb3019c9236786a3e5211af26a38e8256818f) (nNu 0x3b14c737f8cc737922133c560a900925ba0179edfa220ff7a559c77a4b65f7a4b65f7b91faf3dbf2f34270f385e97cd09cf2961bf32133e071f)) (nNu 0x3b14c737f8cc737922133c560a900925ba0179edfa220ff7a559c77a4b65f7a4b65f7b97ff34270f385e97cd09cf2961bf32133e3af3dbf061f))))) (nJ1 0x5967d7f189f5e906a3ca39c905797e02f0ea49f5fe33ebf8d78750a11ae1d03a4e846b8f40e9747f351fdf08d7cc351f071f)))))) (WD 46 (WD 56 (WD 20 (WD 81 (WD 28 (jI 2291086 0x23611a849f5fa13ebf142351211a837cdb9aef9a2b72c559a846b8d3ebf0a7d70d3eb8fc2994) (WD 35 Jl (WD 29 (jI 2291086 0x23611a849f5fa13ebf142351211a837cdb9aef9a2b72c559a846b893ebf14faf093eb91c2994) (jI 2422031 0x162cfaff1cfaf267d78eeaf806d05a89f5ff16d05a191e5e12fc83c8f2f1e0a9172ff218e3b846bf16a3e075f)))) (WD 57 (nK 0x1c0ac39228b854868) (WD 48 (WD 28 (jI 2286863 0x1b4a82c064c79351f4751f156111fac850ac2271ff2c55c264c7c6c55f9d8463ea3e19a8e39a8e071f) (jI 2549009 0x30a4fafe36a3d146a1302c1779351f0c9f5fdba8f8a4e7767fc1a90939ddb8ff998338560bbe37da3f3269f73ea3e59a8e071f)) (nP 0x383d86045170a90d1870)))) (WD 24 (WD 28 (jI 2155664 0x1d81e8751f1e07a4d47c4b08916110ca82ce3fe07a3f165b6118f51f09a8e3351c6fba935c61814f) (WD 35 Jl (jI 2413712 0x10259a5ecef03179571485cec5e55c9575ba2aeb71e2c1e72fd2df395c2d4c6a1c8778793bc0f14ca4d8d43814f))) (WD 54 (WD 80 (WD 28 (jI 2360848 0x16e45328a8eafa10eafa1d04ac0e15c43d04ac1d1f94d7ffbcbf733eea4317c39b846bc79f5fc327d7c727d7c78a6530) (nHo 0xb167d7f8e7d7926a3c88a6528bcbf6ceafa1757d0e825684bf20f412b4747e55cbfef87169ca4f846bf36a3e3c5329061f)) (WD 50 (WD 28 (nJ0 0xbe453290bcbf483abe88757d1d04ac1c2b88f412b0e8fca72ff17c3867dd4de11af3cfafe327d7ce4faf9e2994061f) (nHo 0xb167d7f8e7d7926a3c88a6528bcbf6ceafa1757d0e825684bf20f412b4747e55cbfef87169ca4f846bf36a3e3c5329061f)) (nK 0x1c2242e2193141828))) (WD 73 (WD 28 (jI 2360720 0x4e55d6c291e58d575b1108d6148f2d342d99b6fd04ad055d6c216118523676908d6327d7c213eb8c27d73cc0674) (jI 2827666 0xa05de1f8227d7929638384ff5270f787e0a58e0e23ad99c27fa93a634fd736df8c83060963838673bb04fefaf6f3de6193ebe284fae3d176af4)) (nID 0x1e506375ff2748630))))) (WD 28 (nJ1 0x4738b0746fc465e2c1ccd00189a0031d0b6617f70cb47e50685b371ff327cc7c583cd2a0b7b1a8677787c63bc39c7787071f) (jI 2753810 0x7c559a5f8c1de1f2c669ba30e5f65c669b996c03625b00d8e34fd616f82d963dd1818d3f5b8ff9616ac78cd37991a84deadcdb387787d607787071f))) (WD 20 (WD 28 (jI 2421902 0x2644ab1a47972211aea91e5cc275952e579cbfaac6558467211ae64fafc53eb8d3eb9e8256814f) (jI 2827407 0x282ef0fc227d79de0b319fea4e5cf7994ff5273089cca844679cbf956ecb39dd9f9ef3193ebe509f5cf19060814f)) (WD 24 (WD 28 (jI 2421902 0x2644ab1a47972211aea91e5cc275952e579cbfaac6558467211ae64fafc53eb8d3eb8e8256818f) (jI 2827407 0x282ef0fc227d79de0b319fea4e5cf7994ff5273089cca844679cbf956ecb39dd9f9ef3193ebe509f5c719060818f)) (WD 56 (WD 73 (WD 28 (jI 2360720 0x4e55d6c291e588846b02aeb6448f2d342d99b6fd04ad055d6c691b3942c233908d6327d7c213eb8c27d73bb78f4) (jI 2827665 0x140bbc3f044faf252c70709fea4e2e7bcc04b1c1c87fa93a634fd736df8c83060963838cfefaf2ce7763f3de6193ebe284fae3b409df4)) (nID 0x1e506375ff2748630)) (WD 25 (WD 28 (nCp 0x266048c24b95e448f2e5846b0d2e579d23cb9dac33b97fb00186972be658467c2358f3ebe193eb8e4fae2d04ad065f) (nHx 0x282f787e189f5e7f0ff6121119e43fd49cbcf7986844679cff5273aed5aee5ff500d8684467ce73bb3f9ef31c9f5f2c27d716320c1065f)) (nI 0x832870c1c))))))) (WD 35 (WD 64 (WD 41 (WD 52 (nAq 0x23159454288a0a2688d228e0fc80bfc068f) (WD 27 (jI 2422032 0x102a7d7fb31a8744549764c2b0a61582c6a1c342d9cf47e54342d9dc1fe741af44fd52a7ae56350e727d7ed1a8e06df) (nHx 0x1f0ab34bfd95b9b743ca04ec854cc2854cc156e6dc31a7eb9e3dd190c69faee0fea88daf1c5faa4a573955b9b73bbc3e18ef0e48ef0e06df))) (nDc 0x110b8a4a3070e2fc6d010f9052f)) (WD 27 JX (nOh 0x5f730e8ffdcbe28121b))) (WD 44 (WD 52 (WD 43 (nBI 0x110b8a4a302430b624e6fd007f88c056f) (nMc 0x153eba8d47021ef18e2435e134b226962f18c5d238903f526042e91dd5f8adb150c72b08d46a3846f)) (WD 20 (WD 65 (WD 61 (nE6 0x4287787967d73d42d9c09488e813ebf8a5223a7ca3c5c1fcf38dcfb647f18e2cf351cb108d72cfae08df) (WD 64 (jI 2360336 0x215669751de1c087f160e6d001a6fc478d001a7160e342d98bfb86b47e50d0b66e0fcb283b327cc13fb1a86a3bc3846f) (nF0 0x8aef0e527d780225927d7e33ebe3044b0eb9d9f6a603ae76e07e7146127d72c00fc562af708d6527d708df))) (WD 48 (nBW 0x1226428338df8d671c0b1f) (nE4 0x2147787967d764d2efb338f0b38f4685b3b7df8e4e7cfcfe3908d73bcee5908d72cfaeed04ad051f))) (WD 24 (jI 2360463 0x209669721de1e8bcab1485cd8bcab255d6d1575b1e2c1ce5fa5be640b85d31a8643bc3d453286c6a1814f) (jI 2422032 0x162bbc3f293ebf84532945e5fb6757d0babe87412b425f907a095a3a3f2ae5ff7c38fb8925c235f293ebfac5329061f)))) (WD 52 (WD 46 (WD 50 (WD 61 (WD 24 (nJ0 0x228feff684b6cc0153a6e5cb248cd62919ac3096d8d0a035d0b66e17fb51bd4f7435854feb211aca0fefd68256061f) (nFA 0x48424142ce47f910333b0)) (nHf 0x853fbfeb80581229889f5f842a73d3ebf1c8a60b1cde18501cb5ab8858e6f713f8501c10fea7f2d08d72bfbe08df)) (WD 61 (WD 48 (jI 2557199 0x857f7f5542d9c06cb0e49f5f040a9cf9f5f0cd961d3e51e2e2ff08d6898e6f9edaa9ce54fe5c2358a3fbe08df) (WD 45 (nAU 0x21c4991272bfba040b5f) (WD 24 (WD 54 (WD 80 (jI 2418062 0x410feff4949e2054e8ca44735ff27d7f248f2e6d47c53d0de228cce0a9fc5211ae27f7caa095b8) (nK 0x1c2243261810b98a0)) (WD 59 (jI 2548878 0x1083fbfe44091d02a70123cba8846b9cdfb902714a4474b08cb73a8e3b6180c86de5fdf528256818f) (WD 27 JX (jI 2544784 0x1023bc3fd1795704fa81575bd4c6a1c05e55e7c88dce279575ba0846bab1a87884587812df3e77849de1178704818f)))) (nBm 0x41c2464e6bf910b2bb0)))) (jI 2286736 0x847f7fd12d2a4d5dd8054e6d9f40d5dd92f88a10a03968d820be229c4f972be92292d4fe526f6c9fdf023f))) (WD 27 JX (jI 2684176 0x118aef0ff9905a442f0e0900d390c9b5b1f0a7d70d8d43ebdad8f8c69c863e96adaf213f6e8fe91e5f7b1a87d7de1c9ef0e06df))) (WD 20 (jI 2290831 0x42fefe9274005d2824fafc01539d3ebf2846a4846a1972bce5fcb953aa7f2a11ae47f7dcbf2a814f) (WD 24 (jI 2290831 0x42fefe939e234fafc01539d3ebf2846a4846a1972bce5fde373aa7f2a11ae47f7d5797e9ca87014f) (WD 73 (jI 2291087 0x417f7f24e78869f5f801538e9f5f8a11a8908d41972bcdb7ef2fda5e371d53f8a846b88fef9d2a1d4) (jI 2557200 0x215fdfd537e23012e57927d7c102a73e7d7c54235061407ce846a6e3fb0591e90a03eca9fcb846b147f7d525caf061f)))))))) (WD 20 (WD 28 (WD 66 (WD 60 (jI 2409615 0x1024faffa5e55c52173b17957255d6e2c6a1c9575b8f160f387fa8e14b7cf1386a6350e64faff62994814f) (WD 32 (nM3 0x47158f098418b376dc5c20c1ab1e04f34724f3470e318f6f7fc9e63cb1579d08d71d3ebf0e7d70f3eb8f4de368) (WD 27 Jd (jI 2147855 0x20b3ebf59795644fafd15e558323cb0c98562c8f2c3d001b87fcd441981ee7846b973ea267d469d5f68)))) (WD 32 (jI 2020750 0x3134a1b51fa1a8fc5611071ae158441c98f38bffb3a6b08e36a3f0b51c36a38ff7534) (WD 27 (jI 2413968 0x2024fafed2f2ae14fafe5ea5805e55c4abadc2d547c4abadc3c583cdefd3863a5be79adfef193ebf3351c68a6534) (jI 2823569 0x7c12cd2fed29459c2b34bf9469527014a2ce24b1c1c2e276f892c7070e334de6f7f18db1d0835799e491e3ef0f82778710ef0e33c8c4b4)))) (jI 2417808 0x813bc3f1ef0c89f598bcab8a42e762f2ae4abadc58d4392aeb71e2c1e717d2df3c7dc6a6350f33eb9e2994814f)) (WD 24 (WD 28 (WD 32 (jI 2020750 0x3134a1b51fa1a8fc561112c220e4c79c5ffd9d358471b51f85a8e1b51c3fba91e35d4) (WD 27 (jI 2409615 0x1024faffa5e55c52173b17957255d6e8abadc78b079c5f4b7cf1386a6350e64fafdb51c514ca4d8d43814f) (jI 2823312 0x7c259a5ff4a516713f515d8a516724b1c1d12c7071c669bce2fa106af118db52b736e7de1f09de1c8778713c8c4a6adcdb814f))) (jI 2823312 0x7c259a5fc5de1eb29459c4fd457629459c92c70744b1c1c719a6f38be841abc4636d4adcdb9f787ca77871bc8c4a6adcdb814f)) (WD 32 (WD 28 (jI 2561422 0x133086440275288a133fd1099fe2dcb381fdc70f72ce0fdf9f9c5fde1d536e59f1c267f86133e1c267dc) (jI 2418191 0xb0b3ebfc313ebe4b51e1fabe00da0b489f5fe9c8f2f057e40f23cbc3c1522e2ff218e33c235f4f51f0eda0b70)) (WD 27 JX (jI 2418191 0xb0b3ebfd5eaf803682d18d47033ebfd391e5e0afc81e47978782a45c5fe431c67846be5cfae267d70ada0b70)))))))) (WD 39 (WD 27 JX (WD 34 (nMZ 0x2ff7f1ff74af61d4a9f88a9f86f61875f1859e8a6a81d7c63d596eaffce45fefe1b08e72a7edfee06df) (WD 28 (WD 32 (nQ0 0x60d1403e185a8fa351f12c222fee02b08869202757d9311d8463d47c26a38cd4701cf) (nRl 0xa0aef0ff5a88d0126ebc93ebe8cfaf869375e175b3329be006eb6663c5ca1757f25be72bbc3f85cf79cf3ebe193eb924fae06df)) (nRl 0xa0aef0fe34faf46a234049baf24fafa33ebe1a4dd785d6ccca6f801bad998f17285d5fc96f9caef0fe173de73cfaf964fae071f)))) (WD 32 (WD 48 (WD 43 (WD 67 (nBI 0x110b8a4a3024f624df7c412fc4c2a050f) (WD 20 (WD 57 (WD 27 JX (WD 34 (jI 2413712 0x422fcfe37e74aaeb7148f2f091e5d1dbc7a50b67379e35f1e5575bf246cf2211ae04235cffbe6bf39a8256814f) (WD 28 (jI 2368655 0x4e55d6e291e5e123cba3b78f4a16ce6f3c2c23caaeb7e48d9e44235c0846b993ebf109f5e613ebde8256814f) (nKJ 0x1417787e113ebd29638389fea4f07fa93a3409de91a7eb9bcf9ceed296383f1fdf5e5cf79839ef3193ebe509f5cf19060814f)))) (WD 27 JX (WD 34 (nHo 0x8163dbf8e3dba4c6a1d11525d930ac298561bb78f4bb78f1bfb876f3f0cf69b1a87ed13f1d8d439efcf9b1edcd2fc8051f) (WD 28 (jI 2020494 0xc4d28da8fe1a8fcac221c6b8ac221c98f3abff671ac239b51f8b51c6d473fdd4814f) (nE5 0x6153ebf8da8f488c6d9351f0d3ebfb751f1539dd8ca88d9539dd8e3509b8df918dbe939ab3a69f73ea3e59a8e79e6a5051f))))) Jj)) (WD 27 JX (WD 34 (nQY 0x17fbf9ff7012fbd871fdff0a9f9153f1bd863af8dcd5075f1ba3f67a9d5963ce4f611dca9feff7036f) (WD 28 (nQu 0x3134a3351fc1a8fcac221c6b81f75236111d6fe29c87d9c658473351f8b51c6d4701cf) (nHm 0x18a9f5fcda8f012f231b69a8f8d3ebfeea3e3231b629ceecca88d89e6a534e776eb7f285c8939ab74d3eefa8facd47038f))))) (WD 24 (WD 57 (WD 27 JX (WD 79 (WD 28 (WD 59 (WD 60 (nB9 0x205614dd7ad2b8810c472a02af) (WD 43 (WD 34 (nFH 0x2e18494642e62e12e0c60960c62de096e2ff1218c54cb5cd0b6) (jI 1836174 0xc2694f51f8d47cb7a93222837a938df0cbd31aeafb39d8467a8f89a8e66a381cf)) (WD 34 (nQY 0x17fbf9ff7012fbd871fdff0a9f9153f1bd863af8c59e94d5075f1badfd5963ce4f611dca9feff7036f) (nQu 0x3134a3351fc1a8fcac2227dd48d844747f1ae4e29c87d9c658473351f8b51c6d4701cf)))) (WD 34 (jI 2147856 0x53fbf86fee48bd8641fdfcca9f0553e04bd86199e8bd73bb89fcd7c70b9c872c238f53e35fdc2eb0e70) (nQz 0x309a51ea3e8d47d34dfb389eb08a98d72bece3b08c7a8f84d4719a8e3d61c818f))) (nJ3 0xb167d7f8c4fafa5a8f1fabe01b416a27d7fc5b416864797857e41e47978f0548babf90c713c235f9ea3e071f)) (WD 34 (nMZ 0x17fbf8ffba57b0d1fdfd854fc454fc37b0c3af8c2cf453540ebe31eacb6c3fb08e127fce4f2a7edfee06df) (WD 28 (jI 2020750 0x3134a1b51fa1a8fc561112c220e4c79b0fac23fb1ae2fd9c76a3f0b51c36a387f7538) (jI 2418193 0x182a7d7f0da8f244636c4d47c1a7d7f3751f064636c14e7764a73bb0e3509b61fd34fbfa5446cb273567ea3e2cd470e79a970))))) (WD 27 JX (WD 34 (nMZ 0x2ff7f1ff74af61a3fbfb0a9f88a9f8f5f1859e8a6a81d7c63d596e37f7b0fbce47b08e72a7edfee06df) (WD 28 (jI 2020494 0xc4d28da8fe1a8fcac224b0887263ce7fe35cbf671ac239b51f8b51c6d471fdd4818f) (nE5 0x6153ebf8da8f488c6d9351f0d3ebfb751f1539dda539dd8e3509b8df918db89511b5939ab3a69f73ea3e59a8e39e6a5061f))))) (WD 27 JX (WD 34 (nQY 0x17fbf9ff7012fbd871fdff0a9f9153f3d7c62cf4a6a83af8cf565babfe727b08ee54ff7fb96f61830f) (WD 28 (nQ0 0x60d1403e185a8fa351f12c222fee02b08869202757d9311d8463d47c26a38cd4701cf) (nHm 0x18a9f5fcda8f012f231b69a8f8d3ebfeea3e54e776a79a94d39dd9e50b973fe5446ec9cd5ba69f77d47d66a39c8c6d830f)))))) (WD 27 JX (nJ3 0xb167d7fd7abe01b41698d47067d7fc5b416864797857e41e47978f0548babf90c713c235f5cfae4cfae06df)))))) (WD 27 JX (WD 20 (WD 60 (jI 2287119 0x20a9f5f869f5922f2ac84fafd12f2ac148f2c398542d879e0b4006e27f1a8d3e07a0d08d7553eb1bd5f28) (WD 28 (WD 32 (WD 41 (WD 48 (WD 34 (jI 2491665 0x8977e238c6fc44b8b07a37e23b1a00389a003878b078685b39e8fca8685b3b8bf8857ebbfb879b1a870993e72b400768df8806df) (jI 2753807 0x39e4ae5b4109ebc00d3f4e4c093fc7024fe334fd386e079e9b81e7bb1fb40e9c29c2bd1d0013cf8127f198127ce6049f071f)) (WD 43 Jm (WD 34 Jn (nQu 0x3134a3351fc1a8fcac2227dd48d844747f1ae4e29c97d9c258473351f8b51c6d4701cf)))) (WD 75 Jo (WD 34 (WD 48 (jI 787725 0xb8c294685d8b8970c6e5fe25e369674cabb4206df) (jI 2561423 0x10123dbf848f6e5af2ac190b98cbcab27c88dcda7cbd86d6350c6abad812df3071a86197e7c623db8de1c134)) (jI 2692238 0x4d84322013a9449099ff084cff2dcb383fb8e39990783efcfcec7de1d426e59f34267f8c267c7099f01cf)))) Jp) Jq)) (WD 24 (WD 60 (jI 2287119 0x20a9f5f869f5922f2ac84fafd12f2ac148f2c9b0f3c16800dc4fe351a7c0f41a11aeaa7d617abe0f30aa8) (WD 28 (WD 32 (WD 41 (WD 43 Jm (WD 34 Jn (nQu 0x3134a3351fc1a8fcac2227dd48d84475bf8a725f6709611ccd47e2d471b51cf8d7014f))) (WD 75 Jo (WD 34 (jI 2560912 0x4123dbf923db805f5e558c85cd979565575b49c4c70e2c1e6d797b0c08bcb7cc71a8665f9f623db922994bc6a180a7) (jI 1967246 0x182694da8fc351f22c229eb6432639d8f3ece2b08cda8f88d4731a8e7f750cc6b814f)))) Jp) Jq)) (WD 34 (nQp 0xafefe6fee025ebd870feff953e2a9f1b5f1899e946a83ad5e2d596ec7dce46b08ef53ed7f72af61830f) (WD 28 (WD 32 (nQ0 0x6134a3d47d1a8f8961113eea47e2ba1c5393b1efb386c231ea3e1351c66a39d8d7014f) (nRj 0x6293ebf816f8c6d21a8f8c9f5ff4d47ca4e776be6a438c4751650b9763f39aa3269f77351f186a3a4351cb18da7a88d028f)) (nRj 0x6293ebf98d478097c63690d47c64faffa6a3e5273bb5f3521c623a8b285cbb1f9cd51934fbb9a8fac351cf18da7a88d028f)))))))) (WD 48 (WD 62 (WD 27 JX (jI 1967633 0x2b51f0c351a4f18c62f060c86b1d61186b08c0269623c6305d238e4c081748e1a863707f934b6c81fd21a8f6)) (WD 20 (WD 28 (WD 39 (WD 27 Ji (WD 34 (jI 2016530 0x2bfbf8dfdd25ec382c238d611c153e154f82bd8616be338d503ad5e16acb743f33d45fdfc6e722d4f9afee06df) (WD 32 (nFw 0xc134a6d47d56118ac2306a3e458444c6b97ad90c98e76fcfb39351f11a8e6351dfeea014f) (nRX 0xc54fafe05bc8c6da6a3eb4d3ee69a7dc751f1918db14e77665446d76ee78c6a13767e9f5fcc9cd5aea3e3351d26a3b4f352828f)))) (WD 57 (WD 38 (WD 32 (WD 59 (WD 60 (nOR 0x105289071bf505c02061150525) (WD 63 (WD 27 Jd (jI 2098706 0x10b3ebe189f5a56a5644faf8f7c9e1df278073c611cf1836a560eb9d8fb5300eb9db85fce78c50ca704a18d56aa3a44faf6)) (WD 82 (WD 41 (WD 43 (nDP 0xf01d6f1014f) (WD 27 Jd (WD 34 (nAQ 0x2ff7e63fb812fbd863fbf7b08cec2302a7c8a9f1bd8475f1706a875f1747e19eceacb639ca953fa3fb836f) (jI 2155407 0x19c9a53d47d6c231b08c351f2584458d707dd49584475bf14e6bece5a8f89a8e66a380e7)))) (WD 74 (nDe 0x11051a8144a186d7f47aec6fcd20a5f) (WD 83 (WD 75 (nOT 0x20428c504a061b4ff41e2d606952) (nOR 0x100a90a241b9fc4f2061150525)) (WD 72 (nCU 0x402a4289c6c7f421411308184966) (WD 34 (WD 27 (nG 0x836890) (jI 787981 0x2e18494642e62e12e0c6daff4d312f8cd2cd5cd0b6)) (nQQ 0x184d28f51f2d8461b08c1a8f8b7a90b1ae122281bd49aefbecf7865f1a8f84d4719a8fc)))))) (WD 27 (jI 525706 0x101542938d97d24a320c49543b) (WD 85 (WD 86 (jI 2098706 0x10b3ebe189f5a56a5646ca18f08d61c2358073c611cf1836a560eb9d8fb5300eb9db57fc1a8c1134bcca18d530bfa44faf6) (WD 87 (WD 34 (nNN 0x44bbf11c637e225c583d1bf11cec6a1c6c6a1c0d001c4d001c3c583c342d9cf47e54342d9daafcc9f38442bf04bfbfb87db400768df8806df) (jI 2491920 0x1464130a84d4b1c88b73e3b9ef30dcf798ad4b1c1b46523cfc4606d194b59fcb9ef8a37dbed34bbf8c5b9f0c8b738e45b9f8)) (WD 34 (nQw 0x20b7e7f0efce4a389645f9fc7846b8708d703fbe0bfbe0638960eb9dc7da9883ae776abfd6b5b9ab2d54dc9bfef8dbf3b6) (jI 2098704 0x138bcaa44faf8f08d61c2358abcaa0eb9d864c2a1ed4c03ae76d57f303d0cd47f34555c67d7c327d71c9f5f8)))) (nOR 0x100a90a241affc424588184567)))))) (WD 27 Ji (WD 34 (jI 2147602 0x53fbf8dfdd22f61a0fefe72c238cb08e0a9f0aa7c12f61af5cee1d73bb8bf9af8ea67aab9c8b53e6bfb9bac39051f) (jI 2155919 0x184d287a8f8b6118361181a8f88c6b854dfb0537ece2fd61155f670b51f04d470cd471f58734)))) (WD 27 Ji (jI 2278417 0x656a3fc0b79e3330d12dbac23e6b08f89a88cf1991606f4c6f855ed98c634a570be6a2063e4316cea3a751da54f7828f))) (WD 27 Ji (WD 72 (jI 2286863 0x10a9f5f8d3eb48bcab427d7f12f2ac291e58e61516c3cf0b4006dc7e351821fd08d70e07a9a7d66f57c051f) (WD 34 (jI 2156049 0x42c86bc3486893c63c890d79934b829a5c0bc63c1748f8f30281c55782a18f6e3f8738be07f26b08f1e6971a90d36) (WD 32 (jI 2020494 0xc4d28da8fe1a8fcac221c6b8ac221c98f3b3eb08e1f671351f8b51c6d473fdd4814f) (nHm 0x18a9f5fc0b7918db4d47c69f5ff751f1918db14e77665446d539dd9c6a13767e9a7dc49cd5aea3e3351d26a3b4f352828f)))))) (WD 27 Ji (WD 60 (nM3 0x20a9f5f869f5922f2ac84fafc74235c34235c748f2c398542d879e0b4006e27f1a8c2979573e07a4d3eb1bd5f28) (WD 34 (nEB 0x12c86b8c486a4f18e890d73ac238d611c04d2e226971ba479c981438aae150c7713f039c2bc63c481ff64d2ed121a06df) (WD 32 (jI 2020495 0xc4d28da8fd5611c5611c1a8fcac221c6b8ac221c98f3b5ff671351f8b51c6d473fdd4814f) (nRX 0x62a7d7f02de4636d351f1a7d7f74d3ee69a7dc751f2a73bb32a236a9ceece3509b8df231b609fc9cd5aea3e3351d26a3b4f352828f))))))) (jI 2270737 0x30ad47f861a8fa478cc90d12d8eb08f86b08f83a8833c6641606f431be145ed98c18d295c2ffa8b1218b5106a3cf2a7be8)) Jj)) (WD 27 JX (WD 24 (WD 60 (nF0 0x8b3ebe313eb92f2aa27d7cf08d63846b2af2a864795323ca3d00170ff06a3b930ad4c0f6627d653abe061f) (WD 28 (WD 68 (nD0 0x5d47c6351cbc6346a3e7fdbc7fb78134b126961f18c3d238638b2a6041e91c7431b77fa696f10dc20fc6a306df) (WD 32 (WD 38 (WD 83 (WD 43 (WD 63 (jI 525070 0x10043ab50a94c123d6c935de809fad1043e02b7) (WD 56 (WD 57 (WD 59 (WD 72 (nB9 0x205614e0f8c2990c474a82025f) (WD 34 (nFH 0x2e18494642e62e12e0c60960c62de096d77f4d51398d15cd0b6) (jI 1836175 0x309a53d47d6c231b08c351f2dea4c88a0dea4e37c32f4c6bd3ece5a8f89a8e66a381cf))) (WD 34 (jI 2147346 0xa7f7f37f7012f2f61c1fdfdcb08e658470a9f154f84bd86667a7d73b8eb9ddc5f9af8c15fb9c96a7dafee5d61c830f) (nJu 0x309a51ea3e5b08c36118351f3d37ec29bf6717d611531aea7d9c5a8f84d4719a8e3d61c818f))) (WD 72 (nHf 0x10a9f5f8d3eb48bcab427d7e74235c6846b9d23cb4d879e16800db8fc6a374bcab8cc2aae07a9a7d62f57c061f) (WD 34 (nIR 0x1718528d0bb1712e32c3196f096d77e9d44ec7b8e2bb4206df) (jI 2290577 0x300dff75021910b51fee1910ac23e5611f0d47fab08e01fd8ec238f590a71fc322012fce489a8ff2d47cda8f80e7)))) (WD 34 (jI 2016275 0x57f7f37f7012f5ec387f7f55ec315847358470a9f154f8daf8c4cf4a3541d6af16acb723ebd86097dce4b53ed7f7036f) (nFw 0xc134a6d47d56118ac2306a3e458453d6c864c73a1e635e8fb39351f11a8e6351cfeea018f)))) (WD 34 (nAQ 0x2ff7e63fb812fbd863fbf7b08cec2302a7c8a9f1bd8475f110cf541aa1d7c5d6feacb639ca953fa3fb836f) (jI 2155407 0x19c9a53d47d6c231b08c351f258449f75256111d1ec6ba714e6bece5a8f89a8e66a380e7))) (WD 57 (WD 59 (WD 72 (nB9 0x205614db7a509ac10c474a826f) (WD 70 (nEB 0x1167d7c627d72b52b44faf9ef93c77c9e039e311cf186d4ac3ae7616aa32ed4c075cedb9fc329c673c75286307ff13eb06df) (WD 82 (WD 43 (WD 84 (jI 525070 0x10043ab50a94c123d6c935bead009f1073e02b7) (WD 34 (WD 86 (nCU 0x402a429b3fc415011720608e2566) (nIR 0xb8c294685d8b8970c612c3196f096d5fe21d309bf8e2bb4206df)) (jI 2229648 0x9c90b90a7d7ca846b0a11ac09f5f135cec6da98035cecd77d6a1b74a8285217288a92b53ebe113eb8c4fafc))) (WD 34 (nD0 0x5fefc63fbcaf6147f7e7b08c761180a9f1153e1bd843af88433d283541d7c5aefc73909ffd596254fb47f706df) (nJu 0x6134a3d47cb61186c2306a3e258444fba9158446bbdf67022f635c9c5398d47c26a38cd4701cf))) (WD 86 (nB9 0x205614d9f89a5ad10c474a826f) (WD 87 (WD 41 (WD 43 (nDP 0xf01d6f1014f) (WD 34 (nD0 0x5fefc63fbcaf6147f7e7b08c761180a9f1153e1bd843af88433d283541d7c5affc73909bfd596254fb47f706df) (nJu 0x6134a3d47cb61186c2306a3e258444fba9158446bfdf67021f635c9c5398d47c26a38cd4701cf))) (WD 88 (jI 525067 0x10043ab50a94c3e6b7d4a110b3c8297) (WD 34 (WD 89 (jI 918542 0x3b98e025f1e3be2f25e31daefa718e6002cf9758efdf47036f) (WD 90 (nCU 0x402a429affc404015c20608e2566) (jI 787469 0x17308097c66ba2f8ba4671b57f11530b7e5eafa1036f))) (nQQ 0x184d28f51f2d8461b08c1a8f8b7a9191140dea4d7fdf67b432ea635dba8f84d4719a8fc)))) (WD 34 (nQw 0x20b7e7f0efce4a389645f9fc7846b8708d703fbe0bfbe0638960eb9dc14dc85da9883ae776abfd6b5b9ab2f1fef8dbf3b6) (nQQ 0x184d28f51f2d8461b08c1a8f8b7a9191140dea4d57df67dc32ea635dba8f84d4719a8fc))))))) (WD 34 (jI 2147858 0x14fefe1bfb922f61907f7f1cb08e19611c0a9f0553e04bd86199e87d73b83ae776b7fb9caf35f1e353e35fdc2eb0e70) (jI 2155919 0x184d287a8f8b6118361181a8f8f4dfb0537ecd6fdf675d611298d73751f04d470cd470f58738))) (WD 34 (jI 2016786 0xafefe1bfb925ec321fdfc758470d611c0a9f0553e0daf8c133d0a354075abc16acb6b7fb9cb35ec3b6a7c6bfbb6) (nFw 0x609a536a3eab08c56118351f22c229eb6432639adf3ece08bcc6beb51f11a8e6351cfeea018f)))) (WD 72 (jI 2287119 0x20a9f5f869f5922f2ac84fafd12f2ac148f2c9b0f3c16800db8fe351af98549a11ae0e07a4d3eb0bd5f30) (WD 83 (WD 34 (jI 2491665 0x44bbf11c637e225c583d1bf11d8d001c4d001c3c583c342d9c2fee1cb47e54342d9daefcc9f3d442bf043fb1a873b400768df8806df) (jI 2561166 0x26c2191013a944a133fe2133fcb72ce0fee38f72ce1fbf3f3b3edcb3e1787514267f8c267c7099f01cf)) (WD 34 (nQp 0x57f7f37f7012f5ec387f7fca9f154f857b0c5af8c4cf4a3541d6af16acb6b7ee720b3eb08ef53ed7f7036f) (jI 1967246 0xc134a6d47e1a8f916114f5b21931cd6f9f67045e635e56119b51f11a8e6351cfeea018f))))) (nE7 0x5854faff57abe006d05a427d7f8e846be1a11af8a6d05a0a479782bf207a99c10582a45c4fe6a3ad10c71267d7133ebb6))) (nRY 0x16167d7f8627d7d1eaf803682d227d7f8f08d7c3846be2b682d06479782bf20791e5e1e0a9170ff9a8eb48638a33ebb8))) (WD 60 (nHf 0x10a9f5f8d3eb48bcab427d7e74235c6846b9d23cb2f57c1a4796385605c3fc6a35e6155703d4d3eb14bcab061f) (WD 73 (WD 72 (jI 2098704 0x10b3ebe189f5a4bcaa44faf8f08d61c2358f23ca4c8f287a002db7f3abe041a8ef261554c0f5313eb1579570) (WD 28 (WD 34 (nAz 0x1590d73121a025ef18f121aeeb08e6b08e04d2e44d2e6e91e240fea4c0a2e91e6a18edbfc0e7025f934be890d2bc63830f) (WD 32 (jI 1967503 0x609a51b51f2ac230ac230351f1161127ad9064c736fffba9831aea3ece26a3e11a8e31a8fc) (jI 2418194 0x3054fafeb118db1351f069f5fc74d3ee1a69f70751f0a9ceec9dbb9e0c6a136dff9e6a5c4a88daa4e6ac5d47c19a8e24d470a4636f0))) (nF8 0x58b3ebfc627d7e3d5f00da0b513ebfcf08d7c708d7cf23cbc2bf20f23cbc782a45b7fcd47045f90c718cfae3b682d061f))) (WD 28 (WD 34 (jI 2098706 0x8b21ae1890d24f18e4486b8eb08e1ac23804d2e1134b86e91e0903f8ee91e1a863b6dfc98159039ccc9a5cd121a15e31f0) (WD 32 (nJu 0x309a51ea3e5b08c36118351f12c2227dd48fc57438a72743d8d753ece2d47c26a38cd4701cf) (nNR 0x30a4faff68c6d10d47c327d7f3934fb8c9a7dc26a3e2939dd97cd4838c4750b285cba1fd446ab39aa29a8f861a8e486a38b18da061f))) (nRY 0x16167d7f8627d7d1eaf803682d227d7f8f08d7c3846be3c8f2f057e40f23cbc3c1522e1ff351d690c71467d70eda0b70))))))))
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q5,⟨q6,q9⟩⟩,⟨q10,⟨q11,q12⟩⟩⟩⟩,⟨⟨⟨q13,q14⟩,⟨q15,⟨q19,q20⟩⟩⟩,⟨⟨q21,⟨q22,q23⟩⟩,⟨q24,⟨q25,q26⟩⟩⟩⟩⟩,⟨⟨⟨⟨q27,q28⟩,⟨q29,⟨q30,q31⟩⟩⟩,⟨⟨q32,⟨q33,q34⟩⟩,⟨q37,⟨q38,q39⟩⟩⟩⟩,⟨⟨⟨q40,⟨q42,q43⟩⟩,⟨q44,⟨extra45,extra46⟩⟩⟩,⟨⟨extra47,⟨extra48,extra49⟩⟩,⟨extra50,⟨uiW,ukR⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨uey,extra54⟩,⟨extra55,⟨extra56,extra57⟩⟩⟩,⟨⟨extra58,⟨extra59,uig⟩⟩,⟨extra61,⟨extra62,extra63⟩⟩⟩⟩,⟨⟨⟨extra64,⟨extra65,extra66⟩⟩,⟨extra67,⟨extra68,extra69⟩⟩⟩,⟨⟨uj4,⟨uju,extra72⟩⟩,⟨extra73,⟨extra74,extra75⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra76,extra78⟩,⟨extra79,⟨extra80,extra81⟩⟩⟩,⟨⟨extra82,⟨extra83,extra84⟩⟩,⟨extra85,⟨extra86,extra87⟩⟩⟩⟩,⟨⟨⟨extra88,⟨extra89,extra90⟩⟩,⟨extra91,⟨extra92,extra93⟩⟩⟩,⟨⟨extra94,⟨extra95,extra96⟩⟩,⟨extra97,⟨extra98,extra99⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem uBSs {j:ℕ} {i b v k r e w g a z u n D:ℤ} {height c y:ℤ} {stepD:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4<=j) (mid:Middle69 i v k r e w g a)
 (tw:(e+u)%4<=1)
 (hb:16<=height) (hd:16∣height) (lower:g<=0\/height<=g) (upper:g<=height\/2*height<=g)
 (gt3:g<=2*height\/3*height<=g) (cd:g<=height\/3*height<=g\/g<=c) (cn:0<=c) (cg:g-height<=c)
 (ep:1<=stepD) (es:8*stepD=height\/16*stepD<=height)
 (yl: -stepD-(e+u)%2<=y) (ny0:u=0->0<n->n-stepD-(n+e)%2<=y)
 (zy0:g=0->(0<=e+u-z→-(e+u-z)<=y)/\(e+u-z<0->e+u-z-2<=y))
 (roundG:e+u+y<=g\/g+2*stepD<=e+u+y) (round2:e+u+y<=g+2*stepD\/g+4*stepD<=e+u+y):
 0<=55100*i-54813*v+24900*k+20400*r-9100*e-4400*w-23200*g+11300*D+13600*y:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine uDyO (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) (y:=y) (stepD:=stepD) (remN:=((e+n)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bi;omega
  ·clear*-bn;omega
  ·clear*-vn;omega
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
  ·clear*-mz;by_contra! nope;have:=mz (by omega) (by omega) (by omega);omega
  ·clear*-tw;omega
  ·clear*-tw;omega
  ·clear*-g0;omega
  ·clear*-wi;omega
  ·clear*-z3 vn iv ii;omega
  ·clear*-z3 vn iv ii;omega
  ·clear*-zl;omega
  ·clear*-mt g0 iv ii vn;by_contra! nope;have:=mt g0 (by omega);omega
  ·clear*-zy0 g0;have zy:=zy0 g0;omega
  ·clear*-zy0 g0;have zy:=zy0 g0;omega
  ·clear*-bd73;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
 ·refine uDyP (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) (y:=y) (stepD:=stepD) (remN:=((e+n)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bn;omega
  ·clear*-iv;omega
  ·clear*-eu;omega
  ·clear*-so;omega
  ·clear*-an;omega
  ·clear*-lo;omega
  ·clear*-;omega
  ·clear*-ms;omega
  ·clear*-tw;omega
  ·clear*-ge gd;omega
  ·clear*-far;omega
  ·clear*-far;omega
  ·clear*-lower;omega
  ·clear*-es ep;omega
  ·clear*-yl tw;omega
  ·clear*-bd73;omega
 ·refine uDyQ (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) (y:=y) (stepD:=stepD) (remN:=((e+n)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bn;omega
  ·clear*-vn;omega
  ·clear*-iv;omega
  ·clear*-en;omega
  ·clear*-eu;omega
  ·clear*-rn;omega
  ·clear*-so;omega
  ·clear*-an;omega
  ·clear*-zn;omega
  ·clear*-ord;omega
  ·clear*-lo;omega
  ·clear*-;omega
  ·clear*-tw;omega
  ·clear*-tw;omega
  ·clear*-ge gd;omega
  ·clear*-zz;omega
  ·clear*-ve iv ii;omega
  ·clear*-near;omega
  ·clear*-near;omega
  ·clear*-near;omega
  ·clear*-near;omega
  ·clear*-near iv ii;omega
  ·clear*-lower;omega
  ·clear*-;omega
  ·clear*-es ep;omega
  ·clear*-ny0;by_contra! nope;have:=ny0 (by omega) (by omega);omega
  ·clear*-bd73;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
 ·refine uDyR (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) (y:=y) (stepD:=stepD) (remN:=((e+n)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  ·clear*-;omega
  ·clear*-tw;omega
  ·clear*-tw;omega
  ·clear*-ge gd;omega
  ·clear*-zz;omega
  ·clear*-ve iv ii;omega
  ·clear*-high;omega
  ·clear*-high;omega
  ·clear*-high;omega
  ·clear*-high iv ii;omega
  ·clear*-high iv ii;omega
  ·clear*-hb;omega
  ·clear*-lower;omega
  ·clear*-upper;omega
  ·clear*-gt3;omega
  ·clear*-ep;omega
  ·clear*-es ep;omega
  ·clear*-es ep;omega
  ·clear*-yl tw;omega
  ·clear*-roundG;omega
  ·clear*-round2;omega
  ·clear*-bd73;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
  ·clear*-er gd zd hd;omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZhPayLst73
