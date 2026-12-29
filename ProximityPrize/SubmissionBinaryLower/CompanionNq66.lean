import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CompanionNq64
import ProximityPrize.SubmissionBinaryLower.CompanionEightF64
set_option Elab.async false
set_option linter.all false
private abbrev _zz8 {a b c d e f g h:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g) (r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun i=>[jGXw,jGNX,jGNY,jGNZ,jGNa,jGFt,jG2X,jG2Y,jG2Z,jGXx,jGDw,jG2a,jG2b,jGXy,jGFu,jGc,jGId,jGIe,jG2c,jG2d,jG2e,jG2f,jGNb,jG2g,jGXz,jGCt,jG2h,jG2i,jGCu,jGX0,jGB7,jGIf,jG2j,jG2k,jG2l,jG2m,jGX1,jGBV,jGBW,jGBX,jG2n,jGX2,jGX3,jG2o,jG2p,jGX4,jG2q,jG2r,jG2s,jGNc,jG2t,jG2u,jGX5,jGNd,jGNe,jGNf,jGX6,jGX7,jGX8,jG2v,jG2w,jG2y,jG2z,jGX9,jG20,jGYA,jGB8,jGYB,jG21,jG22,jG23,jG24,jG25,jG26,jG27,jG2x,jGYC,jG28,jG29,jGYD,jGIg,jGNg,jG3A,jG3B].getD i jGXw) (fun i=>[(wEo),(wCt),(wBt),(wKH),(wRz),(wLI),(wJf),(wEr),(wCD),(wDM),(wEb),((fun t=>jD (t%268435456) (t >>> 28))),(wDi),(wFt),(wDm),(wHl),(wM1),(wEa),(wGl),(wDT),(wD1),(wEG),(wC2),(wEu),(wU6),(wLj),(wDJ),(wNG),(wCN),(wa9),(wWb),(wMJ),(wHq),(wIa),(wG5),(wDA),(wC),(wG3),(wFm),(wI1),(wMF),(wF2),(wX),(wCG),(wMy),(wAO),(wHU),(wUu),(wTY),(wM),(wC0),(wCn),(wBT),(wGo),(wV1),(wBI),(wAz),(wJ7),(wNz),(wFT),(wNn),(wO3),(wAV),(wDb),(wGv),(wAP),(wA1),(wHn),(wDR),(wCp),(wM5),(wCs),(wS2),(wDe),(wA3),(wbJ),(wWU),(wEE),(wCZ),(wNt),(wAY),(wBv),(wCe),(wBf),(wBO),(wDU),(wW),(wFS),(wYU),(wT),(wG1),(wSq),(wBp),(wA),(wBS),(wbz),(wHN),(wWi),(wM4),(wAj),(wUD),(wKo),(wCB)].getD i (wEo)) (wEo) 6 7 7
set_option maxHeartbeats 140000000 in
private theorem uDkc {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (b2:0<= a)
 (d9:0<= a-z)
 (a0:0<= z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:0<= 2*o+4*g-m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (h9:0<= y)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:0<= -a+2*o+i+y)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (b0:0<= i+R-g+P\/0<= 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (r:0<= k+3*i+T)
 (b8:0<= 1+4*T+π₀)
 (a8:0<= a+3*i+2*m-π₀\/0<= 4*i-e+4*m-π₀)
 (t:0<= -2*l+4*i+3*m)
 (c1:0<= 2*a+2*i+4*R+m)
 (c:0<= -s\/0<= -s-R-zd\/0<= -s-T-g₁)
 (c0:0<= a+d-o+R-g+2*g₁\/0<= 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0<= -g\/0<= a+2*d-i+e-m+4*g₁)
 (b1:0<= -k+2*a+4*R-4*H+2*xr)
 (a7:0<= k-2*a-4*R+4*H-2*xr)
 (n:0<= -l-2*a+o-4*R+2*g-2*yr)
 (b3:0<= a-o+2*R-T-2*g+uu)
 (E:0<= a-o-yy+R-g+zz)
 (C:0<= yr-uu\/0<= yr-zz)
 (M:0<= 1+w)
 (Xh:0<= 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:0<= w+yr+rB\/0<= w+yr-zz+rC)
 (g4:0<= -a+z\/0<= -2+a-z)
 (L5:0<= -s\/0<= -1+s)
 (w8:0<= -xr+4*g₁-rB\/0<= -2+xr-4*g₁+rB)
 (V1:0<= -k+2*d+2*P\/0<= -2+k-2*d-2*P)
 (U4:0<= -4-k+2*a+4*g₁+2*rB\/0<= k-2*a-4*g₁-2*rB)
 (old62:0<= 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0<= 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (ubc:0<= a+e-i-m\/0<= -m\/0<= (k+2*i-m+z+e-i)-2\/0<= 0-(k+2*i-m+z+e-i))
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ucX:0<= -e\/0<= -g\/0<= y-1)
 (ubk:0<= -e\/0<= -g₁\/0<= o-2*d-1)
 (plusboost63:0<= b-2\/0<= -b\/0<= -m\/0<= k+2*i-m-1)
 (plusex0:0<= exc)
 (plusex1:0<= -e\/0<= i-1\/0<= H-1\/0<= -a\/0<= exc-1)
 (plusintD:0<= -d-1\/0<= d)
 (plusn64:0<= e-1/\0<= -i/\0<= -H/\0<= a-1\/0<= 8*k-3*l-8*s+2*a+2*d+o-2*z+28*i+4*P-2*R+2*w)
 (plusn65:0<= 7*k-3*l-6*s+a+3*d-z+25*i-b+3*P-2*R+2*w)
 (plusnpar:0<= -2-(8*k-3*l-8*s+2*a+2*d+o-2*z+28*i+4*P-2*R+2*w)\/0<= 8*k-3*l-8*s+2*a+2*d+o-2*z+28*i+4*P-2*R+2*w)
 (plusnpole:0<= -e\/0<= i-1\/0<= -a\/0<= a-2\/0<= o-1\/0<= -o-1\/0<= -y\/0<= 1-m)
 (pluspolar62:0<= 2*o+4*g-3*m\/0<= o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R):
 0<=16*k-6*l-16*s+4*a+6*d+1*o-4*z+57*i-1*b+8*P-4*R+1*H+4*w+1*exc:=by
 have plusn64:0<= e-1-i-H/\0<= a-1\/0<= 8*k-3*l-8*s+2*a+2*d+o-2*z+28*i+4*P-2*R+2*w:=by
  clear * - plusn64
  rcases plusn64 with ⟨he,hi,hH,ha⟩ | hp
  .left;exact ⟨by omega,ha⟩
  .right;exact hp
 by_contra! bad62
 exact IntSum67.sumFalse
  (ebg k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc)
   jFA5
  (jP 47 (jP 59 (jP 58 jGXw (jP 57 jGNX (jP 57 jGNY (jP 57 jGNZ (jP 57 jGNa (jP 63 (bKA 0x165670e194826d40efaddbb71248a411e8b443559784e4f238a3000e37e6abbc5641f01d1b820f23c2571708e28e3fdb77a805bc2015c2acbd3871ab56eddba40ce7350d09e4b0ec2d4485b0ed4be74e0c1c5f931f81dc19c63c4e598d66d9e7ca42180b789227d41afe167f606bc498bd81f82ea3c09771f6a6bcf5f0bc387e3c3658b5e1ec0d78ecefac78c1ecafcfaf978019f1644724914823d5c6bcd778408c2780730e45c77814387f0c2b8570ae33ca5caf10590dc3f1c8d42ae1c6cd92063507012f702f470782d040ce2bc5d4bcdf839171c1f30d85f838fcd6370397cf7c88067c450dc5ab0770612c634081070fe4308cc461cf81005e2912cc20001041000e17e82e02813885c3865524151e96c31c0de970ad020638a78dd4de240b8839890707c63790b82a9d90e579f7c842780b78960f87645667b7077f4f0da0818e27e3ea5f180cc8458c0e0f98e443c05726e8e5f3ef9108bc0b788e0bd1b2c0efd7c16820671f678403241d880e0f98e08aa6c8e5f3df221380b7878078661b820f88f338003820c1851c7fdcf2bd82101c2a45) (bKA 0x32ace1c2c904dddbb71617c4c4b8546331a211b61470fe8d91019dd8c99777cb0880b78685790d565c0385c9eb041c5f8182eb97788c84253dfcf2c4b81708275c7111b60a9c3f2cd91021f1a65ddf24480b78684f8f58cd66777802d2e431b828e1fcc7613498ddde2013d82b25c4696284ac5ccc240cc008e37cb43bf01f23c2b22e6cd8e1c0c4ba592a8a6c3870514315650b45e62c4b8d102210e2fd10ca82f80d75fc0a88730cd58049f46944008e379a23c1678363fdcd9b1c38b428e040780988ce3fecb20905d60d0eeb356ab0be2625c2a0827ea34c30e1fd1a20f8014032b1932eef9111016f0d86f44d1c0e72b4499d88926a0742eea2142703b3b882b889e7d282f8580878f512980b7110671cfa79f155360e14707fb8d00062602b1b8a0bf60030b0885a2f974b25514b87051f43512854423d))))))) (jP 63 (jP 58 (bKA 0x3870f1948ccccc04b98d8aa8900273636323236ce260838fc427815f6aa2bd000cf0e8bfa83366c03bb561c2804741395cb1a347b7160870f9321f80fed7ad1bd2019e0146732218be9c8cad898938178807e27ce86849b70101021c3f649e03fd953af0bf28033e1f16e71369a4ca0d) (jP 22 (bKA 0x121c381ccc0cdcd83608c8f4674539444f5459c674a6dd1c41c5cce27829db04ed08d4ebf1a8b816f12cdf3a996a3870cb76edcfcefcc1c024d041749041cc16917448d8c114f3dd1ab0dd1c2f383980822905d71209799e172ba033e291ae792a5d52ce7f00bd3c1e0f4100ae23f1f29e505e6a9121c2f31ccc3c4297b2797ce5f22019f124cf1e9c4ea6570e196eddb8703000ae5e0a8a264e2066101a385e4f1b9232f3be544c05bc322bcf33974e407f9be2e3f006f04049c7ce7ca07e69c890e1798e4b3365c47413d7ce8f91084f02de2598e3d389d4ca21) (bKA 0x5c70e195479214bcb972e47fe73f81c9e0f07a1008e27e3e54f4f0b85fc0870fcc7be2ff264f2f95c2be48033e2202e459e2c6b62053c28105a4283fc18482f048b161630ac8b0c584bc70bcfc79c085020b98201e0e14bfe782e45e033e2ea6e7f77f673f81c9e0f07a1008e27e3e54f4f0b88870fcc7be2ff264f2f95c2be48033e2202ea92f75ece7f02f4f0783d040ae2fc7d4bcd78ff09e707cc6fc3c1e66c9e5f3df22019f1103750c852d679bb76e3831795e0b859e246200a18703c3fef0657ae1f92c8016f0bd2f3cf2e5cb927703a15a1c80949d3295c99321007e403ff53e0b809f7c90a48831d444c9c2e560943fb0753f78bfa405b8788ffe007fd4f05808e5bc9311f61c27038ad911fd86a7dc5f45a005b86a8ba459d99a39783a100f890513411b0b306e71fe0b33130e5e5a15e484405bc3a2dc7aa1ddbb767c7825272c49c0bc1923f85cf099385f8f1cf71e7832a777e4640cf870879e7972e5c93b174407faebc1500138b3104330a22070bc0df0e0a145d91979df202002de1e20e994ae4c99071e9102480a9c84f002d385f0604e10851430015277f02d3fc67c03fd5cb123817c189179e8c73c69e703c2d5b4724f90f9e01754777f2312405bc443dd228d1e9c5125970e196eddb91a3492978f468438df479c011c4641d3bcf258d0d6f50c9c44359c8fcc78e0023b80f9ce3d38d8ac85409f4ca55))) (jP 58 (bKA 0x3870c9e2cddbb7485e00fcbc0478385f8a27312c74376489ca273ca37638ed6e25e393f53ab3e04ba27b76377d5d90a00b714d4fe061c6560b0cca222cc606002470bd53cbc097da98f9310816f0cd473cab47a31b1b03ff0069266160070fe46c0f643c404ec1327e6d389a4ca13) (bKA 0x245c70e162949c8c82a9f2e15c6990bf15c5752201e32389fc8bd7074aefface05bc381bd1259b0e1c3a8ce38da81c8b16c4d9ac5316e603c618c4738dfc8375052db41781cf00a14970fc5f3266c8d936557c850312065b31b4281c220a405f892164ce27ae3a34103bbd281b1de0ef81cf1318facb10a21b8ee08f338003821c28eafe7795ec0f80e81309f6a3870c9d2cddbb713e79f191881cf020b10848a0414609244f8a0430213143f8e7c37e385ea23f60408a04bac1204b4660f03c729f10c00b78c4c39e6a5d52ce7f00bd3c1e0f4100ae3e1f2380d282f354890e17b8e6605f214bd93cbe72f9108c05bc4d5fc7a3e1903f8c29e502a1005283705c83c11b19432b330fc1ac70bf11adc25514494bb98d04dc8f15602de292eeb17fdd7fd88e797816e10f8a5e06781fe827019dc65e19790ce5ab8d7fc49c11b0e07c1c747e0b3f45b24bcacf34fc0fbe44e10cc05bc05a52707217d6a71b0b13e995c3864ead2c28fbd47cebc5968a95ac982d011477a13550aa8123948a1ac8edc27d0112a21157afb0ca3cb54b266fd045fca84554059f01675191a45f6971ed86d2e64d2167c4662690eb201a9247646d07bc33cb385fa10ea9d72809a5bf1403d712c8450f614d6fddbb72c1c18054b5c1223020a8c0c385e0c0629ba44b9de508016f0bd6728e8e92aa9581041aa99b8531a385f47071ba09112b3ce5449816f0d86f3cace5c97a95c8b924731e4d346cd1440170ed9b1e4376166e0be2448715aa29926df8a0065f00c451510c5f94678e579ef005d2e930706508385fc3ec6a9f49f1011f60bd5f1eacb95861d8362ceeacf04dc601a7533a2095130381c2f4980ff18d26067567b2fc33e5816405bc4855f76edcc13cf2e4bd4ae45ca347a61ccff361cc6721409811e060f87f121c5871f1c2f1fce09c20cc5881840e5e033e0248928250beb538d8589f4ca5d)))) (jP 28 (wC0 0x11a1938d34b0b1420063c7ffc) (jP 28 (wLI 0x11a193843592b170f212420063a1f32fc) (jP 29 (jP 25 (bKA 0x163d5466b3dd9ec1a8b2328b84874bfa2ed2b0080679a94e17d8f5911e1cd9982fe5700cf882cfb258a07) (jP 44 jGNc (jP 63 (jP 59 (bKA 0x1cb972e521fba074d53c6ef0d5fc75f44ac0a4b8d6e0c9c157f1d0c1abf0d0d17b86961dc55c0fce6321b80ac18fd3a9aaafede782ebe52b0197c05a54687217ea7a78f974fcf9f3e7c7abc78b45e3b5a2dd6cb57d6eddb9e0ae023ee0b0a505b0a9e9c0f05441875c495d6083c940cf85edbba48a411ebcf9f3e7cf9f3e395f0af180ee57cad5e2a157703f60b0584d864f2df5f0783f960197c028d4503d17dc2f82f101b93fbc484f9c0f60e06d64e57d78383f28033e16b5fe4f05a1809cbcee37240a79c0f30780db6472f97c0e07e4c033e1a34edd6cb55a211068240a39) (bKA 0x2417e7bf30ba5ec2fe153e34e82602c31ff0a9f15302db05344b86fc24c1d81c0f331a4fb3d1229d4fb67821591300cf8bc9bd47973264c921e5cb9721ff33f2f07074201f136041ca9d28685f82151c0f23de2ffb979685792019f0f9df8e8fddfb33f2f07074201f136041ca9d286890a8e0791ef17fdcbcb42bc900cf87cefaa63309e5cb972ffb3e5c2a010f1cabd30e17e10b1c4fe62fd93eb423c8019f0c5d78afeefdb3e5c2a010f1cabd30e2858e27f317ec9f5a11e400cf862ebaa6230d7ebce5cb972ddba0a9d1edcddba0b932649d015fc126e28164140860e381e0e1a449044b95020781cf0c12f13a02bf8244240b62281659381e0e0b452348225ca8103ca019f0d1678489d015fc12213e0b50a02cb5381e0e09a290d20069a5ca8101e500cf870e78f4ecfd9855023fc1b21004ec931abe710320ec010e1f9e35adac0807697f2a60b414f240067c4a71f76e82a647a73b8dd9e4f05a1809cbdae070382070fcc761bf36472f97c0e07e4c033e1d81fbb76e80bedce47e0eadf88c820dfb9f80afbe0bc406e3c1dbc3c779c0f635c5079d9395f5e0e0fca00cf870578f5fa43)) (bKA 0xb2e48fcefcc1d3dc23be2afe257f198082e2afe2afe265e22be5fca3de2fc398301a703c93c07fbb0157cabfb24f83af966173016f19607edbb76e60979cbcc0abb31598164cac12f5936bd27067125b909784bd670beccf85182b78c32deccd660b29917ac0cf8acffa2788087fc2312c05418c350c11044260c69c0fc8d0ce277a9664f0788c2080b7882fb8f4781c32fc6c52e1a8e3592856c3e3eb703f666460cb9fa976cf09f2e148167c3e7bc46864e10dc00d4cb060000ce07dbc80c38388642779d6a0f)))) (jP 25 (bKA 0xb1eaa33640e6996d339ac153ec27c34c2a51d847b46984a027181419c1437227344c85119c2f403af554cc300f0cbb00cf8b30b970638770c154106cc0cd13459c909a23a90c37026433c70bd15d32262166566618084ca680cf89b07b258a09) (jP 44 jGNc (jP 63 (jP 30 (jP 59 jGX8 jGX9) (jP 59 (bKA 0xe5cb972f5d244d6a3e776edc6bdd8a705e1922c13b42589a709c0fc3860e1edd2659d531fc99033e1c49e45208f403f3e7cf9f1eb5244c5e322636a394c5270d825efc1fcf675b8aca5f7703f30cc2302feee1af94cb275f825e13f2e0197c4791d66ad5b363e0bc406e5dbc584f9c0f206066606564e57d571fca0880b78631f8c03bf0e25903e9f00fd9b1e3b8e4fe70bb0e33cff1165d7aae6f480678751b8a65a391603be978f71816b20c1eb7cf7ce3d78c61c2b077ce0fd18db8a380c7a91832d75a5f77c747ab22cf02cf01274181705fd9b3264c8308e47e4640545f5aa4894bb644a510a040239113021d2e7038230611680b2b3d1033c0180e503017e15b0421f00949ea1dc0a25cf0c14029c1fac10424338a91c4642589de8ee20189d6e480b82ce0fcc0e671988e0e1f11642987e4a296eb65aa11068240a45) (jP 42 (bKA 0x1228bbb76e2746bb14e0bc3258172021809a2860b6703f3f6e932cea98fe4c819f0e1cfa0acb9ab564c9927bcb972e49dcec057f82a28880b631606cb3381e0742d8b09136448cbcb42f9510016f0ed074ca54cec057f82a28880adb16163cce0781d0b62c244d91232f2d0be544005bc3b41e13cb972e49d9ca652a26cf3660b4a330091b3819d0e627905ab5a43363fa6713fdc2a0cccc52e2c00390d9cace54762b9c9cc43202de2d52ea72808f948b4504d20f2a500cd1020051741a2703e09b755817ceebd0040a72a08402de23d1f932649ee00fd80afe14023d22054ab658b3cce07074d8b69b451af5a2faa4005b8751bc245cf7010f2f8046f03d1216804dd686e3b39c4f279ac25922097c131bcaf29340603b948067c4ba1f264c93d67c03fd2bc17083e48f4ac71a381e0d67911008795ea8007c9019f0da7f84a9b236a604789f87804760a7d7e0279f9531038fdcdda17a702b7ebec617e980678853bf2e5cb9277264c90d0d570227e2cc81c041870be0610d10222e2e0dcaac164de33e02be7c0bc172404f638e05e55ce07c3c2bc72372c83d4fa93000fc8b9602de20ccf09b9395b77607f80bde8f39b0471ff93270d9811fe800cf0a65f4ca5786e1babe0590c047179be0b87e381f30cc1824c4717c5f06f89827583895c7a43) (bKA 0x17376edd228ad7bb5ec2cfec44c5ec0fc1751e048d82d07b56b0870b5e2303e0703c78ecb3a3f3d95f975875f2f0033e2a1af419145c9932487972e5c93b1d4ca563309e5cb9724ec553295888f61a23)))) (jP 30 (bKA 0x1eb264c9218c34a210076ce2358304f024170029c1f9a169494db00809f81a57e9e37869f0080501e6503e96821470a7896060703fd05bd4aa2020ee05014e2a3220d6e20e0e40b761426e9802c1038e27e29f14126f7c5b21555e2c3b0ed056e90002b0e4a6c1b0da9c0fd83652b150485abc0a05114b21cd4ecf473b405f1339cec341b381c2570339c1f9d859da68678380cf16b21c53e09) (jP 59 (bKA 0x3972e5cbd74913559bb76eb6bc6560b0d26a2223074703d464481c147c097da98f9310816f0d147229047b5c5d316c154481f84c381c9c0ff21884a030634d9a20f8a42bd80100c281d8be01f9f3e7cf9f3e39756a86a87c01aefa48e5c322637166ad558e1e2bc178c0deba209f381eb83033f2b1f35eab8fe584c05bc328ff66ca99502774ae8370548501132740eaa909e250348e0fb60e81519a036a74bb9690d3c9411a02de25dce7c2e023c0dc087e589f381d8306dc3ab4eafd5cfea13016e185bf023f0d767428c0b383f04d778ac389c8033e125ae29a48e716c154595d34c3a1d4b81fb31884ac14cfa766883e2b0b3c167c03114483b17d15612c40cea55c348670ff28c1004e69ada05e50197c02054483317f66c90ba59e37857e37a1205614f81e05fd23d140dfce17abc2f33bdb352fd7f01608f924033e23d9eb0624a8282160a94258e07a0401931aaac7912005bc29b1d8ac0a8207b8c6c30381f9048042c418d9841e2213d82b25e4a296eb65aa11068240a43) (bKA 0x24516a2ce97356ae5cb9721ff33f2f07074201f1e1e53e94342fc10a8e07b1ef02e0fcdab97968579211016f00c349b1245f1f77d89f9781704e182b1e1ec4c5f04254e07d1e611861d311f2aeb83b9312016f00a349b1245f1fbbf667e5e0e0e8403e3c3ca7d286890a8e07b1ef02e0fcdab97968579211016f00c349b1245f73f1f530a7360e0a88062606c60a0e02270fd8cd8db36526046cbca6c4f9411016f00c349c1285f1fbbf60ee7c5b99f05e09e0b03b13e27f138bf3fe703cb9e701e080cba9b00e67d57ab71de45885816f00e049c1685f8f723faf1162bc2ba29125e3784b17a78c2478f6195ce0799e67787e467d8ef3bd6580e029e548a4016f153371bddbd867d857c062d81e0aa1c05f148220d90e7d85bcefce079c776a82b726caf2af8df93843016f00e549c1605f8690e474c237c062980e06a2629866129a251452ab3c06640800d6321c1f1930bd06f4994e5126223ca62080b780a2a4e0be2f95b3ed580efc8170e1c023e0a6b072241969567139d6bc087ebd4a821ed625605b88597dc59bb76e1c3008fbc170b608a25538001bce07cfb790eaf558fc965016f0cf27a0ead5d3972e5c93b93264a688795c0889188601a2d9c0f81a4080d0c0a1344088b8b02f1410b00412cb8782fc24478057f04885080d430092dce0783244d188890034d2e50000f28067c3973d32952cebabc0b4101b81c2b1ece07c63980e03056139464395e5587e22087600a05961045f56a89e8808f8f21f437120ed946186bc05c1444341599c0faa341d60f53e0fe37eb8e00e06fc9b89900b78a78fe4c9929a3007ec057f0a011eb024ac982cf1381c9d362da6d146bd68bea91016e1ce2f09b1f68740889322c164091aea1ec3c3b80fcc41396622e85a0301dcb91866e2b321070f1e9c060b62f02914a3a6602b000498549c0fab81f1b178c403e2a14fb06f7beeddbb831794f02e0bb25702002988381e9e78c794f640f916067c30c1e83689ee9e03fcad70401379442c801188bb9c0f073a69f0809c92e61500f28067c3ebfe53a5a9f0170b18015d274dc06045081c2fb0e18d2a381c2e29f3bf10643abdc7a43))))))))))
  (_zz8 (_zz8 L V F c2 j b2 d9 a0) (_zz8 h3 e2 a9 h p e7 h9 I) (_zz8 a5 A a1 G q x b0 r) (_zz8 b8 a8 t c1 c c0 D b1) (_zz8 a7 n b3 E C M Xh e5) (_zz8 W U v g4 L5 w8 V1 U4) (_zz8 old62 score62 ubc ubT ubU ucX ubk plusboost63) (_zz8 plusex0 plusex1 plusintD plusn64 plusn65 plusnpar plusnpole ⟨pluspolar62,bad62⟩))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66nq (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v)
 (pole66:e=1→i=0→a=1->h=0→m<=1)
 (exc:ℤ) (exc0:0<=exc) (exc1:e=1→i=0->H=0->0<a->1<=exc):
 0<=16*k-6*l-16*s+4*a+6*d+1*o-4*(a%2)+57*i-1*b+8*P-4*R+1*H+4*w+1*exc:=by
 have old62:=row_q r pr
 simp only[grade] at old62
 have score62:=row62q r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 have at64:(0<= e-1/\0<= -i/\0<= -H/\0<= a-1)\/0<=8*k-3*l-8*s+2*a+2*d+o-2*(a%2)+28*i+4*P-2*R+2*w:=by
  by_cases ex₀:e=1/\i=0/\H=0/\0<a
  .left;clear * - ex₀;omega
  right
  have nb:=r64nq r pr 0 (by decide) (fun hn hi hh ha=>False.elim (ex₀ ⟨hn,hi,hh,ha⟩))
  clear * - nb;omega
 have at65:=r65nq r pr exc exc0 exc1
 refine uDkc (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r3;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r5;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r15 r18;omega
 .clear * - r13;omega
 .clear * - r13;omega
 .clear * - r28;omega
 .clear * - r6 r7;omega
 .clear * - r17;omega
 .clear * - yr0;omega
 .clear * - r43;omega
 .clear * - r44;omega
 .clear * - r46 r7 r8;omega
 .clear * - r38;omega
 .clear * - r24;omega
 .clear * - r23 r6 r7 r9;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r18 r25;omega
 .clear * - r18 r19 r41 r8;omega
 .clear * - r18 r19 r42;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - tw;omega
 .clear * - nb;omega
 .clear * - nonzero;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - nd;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r32 r45;omega
 .clear * - ex;omega
 .clear * - old62;omega
 .clear * - score62;omega
 .clear * - r26 r32 r0 r11;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r0 r29;omega
 .clear * - r0 r29 r18;omega
 .clear * - r33 r0 r3 r5 r11;omega
 .clear * - exc0;omega
 .clear * - exc1 r0 r3 r34;omega
 .clear * - ;omega
 .clear * - at64;omega
 .clear * - at65;omega
 .clear * - r30 r15 r18;omega
 .clear * - pole66 r0 r7 r13;omega
 .clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
