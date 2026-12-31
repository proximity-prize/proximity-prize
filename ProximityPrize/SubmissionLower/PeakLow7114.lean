import ProximityPrize.SubmissionLower.FundTax103b
import ProximityPrize.SubmissionLower.Funded5
import ProximityPrize.SubmissionLower.Funded6
import ProximityPrize.SubmissionLower.Funded7
import ProximityPrize.SubmissionLower.Funded8
import ProximityPrize.SubmissionLower.Funded9
import ProximityPrize.SubmissionLower.Funded10
import ProximityPrize.SubmissionLower.Funded11
import ProximityPrize.SubmissionLower.Arc180
import ProximityPrize.SubmissionLower.BevelRetries
import ProximityPrize.SubmissionLower.Arc005
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
noncomputable section
namespace Aster71.Tests
open Layers
def nfs3:Trial:=⟨1296,12,12,107,[2]⟩
def nB7W:List (List Window):=[r103 2 0x8201220375d15900e622c6020801d07615f0dc03701703,r103 2 0x8202d8a543e959035222d5822004f3f69733480d205502] ++ arcRows 139 54 2 0x8a7d2a86f7b8229e656483cb08a760dc793e8229ca4cdfc6b08a6f25f2e580229af181dd1b08a687383e12022994b9d684108a5f105d33182296fe706fb708a58f07e310c22957d272a9f08a530626446c22940948bfb40884d5199ad082212a2e3f83c08847d309d41022114a0293b3088428a928d84220ffea888d10883d7836da30220ec0d32444088389bdd1638220d9077ffd908833f54a7e70220c6d83ccab0882f841df6e0220b57d8eae10882b47c9fd7c2209a1121e0208824a18add9c2208b2d11360088210152d3ac2207d0e405ce0881d91d1084c2206faf962a60821a51981ccc208630ab5f7b082173ee451002085717d302c08214579023a42084bcd828c7082119908e57820841208ef7c0880815fb6e782081d6f34cb108206a8f4df0420817f426e6c082055797c04c20812e07c81f082041e13b4fc2080e237187d08202f7d1e8cc22009a8f0056
def nB7V:List (List Window):=arcBlanks 119 (arcRows 119 2 25 0x8818d198924c2205e918bbd5) 25 0
theorem nB7X:Trimmed nfs3 139 58:=trimTest.sound (M:=nB7W) (N:=nB7V) Kq
end Aster71.Tests
namespace Aster71.Biv
def nrN6:List TwinStep:=[⟨2492109,1245,491,1007,6,127,2,1,1073,104725483846⟩,⟨2891864,1288,524,1064,7,148,3,1,734,121485258113⟩,⟨3432700,1252,545,1018,5,139,2,1,1621,149387745197⟩,⟨4215596,1278,605,1056,5,145,2,1,2249,207847107925⟩,⟨4279080,1278,605,1027,3,117,2,1,3,173548636284⟩]
theorem nrN5:Contact.TwinPlan 12 12 28320000000000000 139 58:=twinTest.sound (xs:=nrN6) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers
def nfs4:Trial:=⟨1296,13,12,109,[1]⟩
def nB7Z:List (List Window):=[r103 2 0x8201220375d15900b422c4c2080198c45620aa02a81202,r103 2 0x8202d8a543e959037a22d682200511cbdd53700dc05902] ++ arcRows 139 54 2 0x8a7d2a86f7b8229e656483cb08a760dc793e8229ca4cdfc6b08a6f25f2e580229af181dd1b08a687383e12022994b9d684108a5f105d33182296fe706fb708a58f07e310c22957d272a9f08a530626446c22940948bfb40884d5199ad082212a2e3f83c08847d309d41022114a0293b3088428a928d84220ffea888d10883d7836da30220ec0d32444088389bdd1638220d9077ffd908833f54a7e70220c6d83ccab0882f841df6e0220b57d8eae10882b47c9fd7c2209a1121e0208824a18add9c2208b2d11360088210152d3ac2207d0e405ce0881d91d1084c2206faf962a60821a51981ccc208630ab5f7b082173ee451002085717d302c08214579023a42084bcd828c7082119908e57820841208ef7c0820815fb6e782081d6f34cb108206a8f4df0420817f426e6c082055797c04c20812e07c81f082041e13b4fc2080e237187d08202f7d1e8cc22009a8f0056
def nB7Y:List (List Window):=arcBlanks 119 (arcRows 119 2 25 0x8818d198924c2205e918bbd5) 25 0
theorem nB70:Trimmed nfs4 139 58:=trimTest.sound (M:=nB7Z) (N:=nB7Y) Kq
end Aster71.Tests
namespace Aster71.Biv
def nrN8:List TwinStep:=[⟨2483675,1193,463,954,5,128,2,1,960,87564005540⟩,⟨2928855,1173,485,947,5,134,2,1,1027,96958435469⟩,⟨3361038,1173,485,958,5,140,2,1,968,100690293766⟩,⟨3887408,1199,543,1011,6,165,3,1,779,127786542849⟩,⟨4457375,1199,543,1032,6,169,3,1,766,134356908781⟩]
theorem nrN7:Contact.TwinPlan 13 12 28320000000000000 139 58:=twinTest.sound (xs:=nrN8) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers
def nfs5:Trial:=⟨1343,14,12,111,[]⟩
def nB72:List (List Window):=[r103 2 0x82011fa141c947808221038208015e5e53507801e00d01,r103 2 0x8202d29c2c314783ac2117c220054e047de3a20e885e02] ++ arcRows 132 52 2 0x8a717241ad40229b89a18ecd08a6ae71a2be02299ed0323fb08a648d6bae9422985cd13eb408a5b8e4c2c9c229627f8e38f08a55bddd54c02214ba10e157088501f1f18082213589df99a0884ab254991c221203aea4ef0884577addedc2210bb4c4421088406f45329c220f7f7a69d10883b991c0b08220e5036052f08836f51772f0220d2d7469a90883282fbdb80220c17222f440882e42684920220b0d21e7cb0882a32d0ccbc2209630d694808823bce0d1dc22087e45d4b60882040b814e42207a4e778a20821cf19f1c882086d6a35c0708219ce358b1420861317b3b408216d4cb02b4208559cd81b4082140355884c2084aa362e070821157680594208403a9377808207f2b4b3302081cf78c82b082068fd1247020817a07134d0820546581f3c20812a8369c60820412bb09742080dff4ba7b08202f0bb3ef4220099329853
def nB71:List (List Window):=firstRun 118 ([]) 26 3
theorem nB73:Trimmed nfs5 132 56:=trimTest.sound (M:=nB72) (N:=nB71) Kq
end Aster71.Tests
namespace Aster71.Biv
def nrO0:List TwinStep:=[⟨2500703,1336,550,1088,7,123,2,1,1750,149051724040⟩,⟨2919281,1336,550,1084,6,129,2,1,1923,159264181514⟩,⟨3347988,1204,528,980,5,135,2,1,1569,126991186531⟩,⟨3957304,1201,587,993,5,139,2,1,2143,167568448757⟩,⟨4635670,1204,528,989,4,145,2,1,1709,143577706414⟩]
theorem nrN9:Contact.TwinPlan 14 12 28320000000000000 132 56:=twinTest.sound (xs:=nrO0) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers
def nfs6:Trial:=⟨1709,15,12,113,[]⟩
def nB75:List (List Window):=[r103 2 0x820123d4d3210901221ac7820802592c3c711804601d01,r103 1 0x220066293baa42410906b02] ++ arcRows 107 40 2 0x824367628df020904d36f94b0823f0b4b6550208f3aacaa0e0823ad311c93c208e3119d47d08236beb02608208d3079db7708232ce068034208c38c132b20822f00d7b9c4208b49dca7900822b56c693b8208a63b0992508227cf526dd02088d921a9c908221cf8f0ecc208810add3c50821ebde2fb982087503caa680821bcbc3cecc2086978c27ef08218f80fef002085e64d433908216416fa80420853c22ebd908213a65135ec208498a115f80821124e522402083fb4bdefd08207c5e22e282081c78ff194082067b3a0abc208177220b3d0820541db9fbc20812ab7f88308204173a2f4c2080e1a239f708202f86240f420809b144019
def nB74:List (List Window):=firstRun 118 ([]) 20 3
theorem nB76:Trimmed nfs6 107 44:=trimTest.sound (M:=nB75) (N:=nB74) Kq
end Aster71.Tests
namespace Aster71.Biv
def nrO2:List TwinStep:=[⟨2252210,1362,523,1151,11,129,4,1,452,114077494634⟩,⟨2388298,1235,484,1036,9,120,3,1,750,83755554000⟩,⟨2467404,1248,492,1050,9,123,3,1,797,89645311161⟩,⟨2529610,1248,492,1054,9,123,3,1,792,90389003897⟩,⟨2601923,1255,500,1062,9,124,3,1,855,95209732706⟩,⟨2660358,1247,503,1060,9,125,3,1,863,96031581878⟩,⟨2707373,1254,506,1067,9,126,3,1,878,98787065924⟩,⟨2760685,1250,507,1067,9,126,3,1,877,99129654390⟩,⟨2785435,1318,535,1135,10,143,4,1,631,120864781383⟩,⟨2824448,1320,539,1138,10,144,4,1,651,123560477757⟩,⟨2853145,1320,539,1140,10,144,4,1,650,124059255703⟩,⟨2884586,1322,538,1143,10,145,4,1,627,124363809927⟩,⟨2917692,1322,538,1145,10,145,4,1,624,124851136601⟩,⟨2941621,1322,538,1147,10,145,4,1,625,125364894799⟩,⟨2964124,1297,547,1129,10,147,4,1,642,124962559938⟩,⟨2999379,1297,547,1131,10,147,4,1,637,125449293385⟩,⟨3036501,1297,547,1133,10,147,4,1,634,125948566224⟩,⟨3057026,1297,547,1134,10,147,4,1,631,126189962623⟩,⟨3092692,1297,547,1136,10,147,4,1,623,126662025273⟩,⟨3159658,1197,512,1047,9,152,4,1,512,95556164134⟩,⟨3267723,1197,512,1052,9,152,4,1,510,96601655845⟩,⟨3446256,1140,494,998,8,136,3,1,765,84911756186⟩,⟨3685443,1120,513,992,8,139,3,1,816,90667822910⟩,⟨4073040,1148,550,1027,8,145,3,1,1124,115090808149⟩,⟨4640495,1173,569,1040,7,129,2,1,2419,142763168297⟩,⟨4813965,1173,569,1051,7,129,2,1,1624,141888127430⟩]
theorem nrO1:Contact.TwinPlan 15 12 28320000000000000 107 44:=twinTest.sound (xs:=nrO2) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers
def nfs7:Trial:=⟨1274,16,12,115,[]⟩
def nB78:List (List Window):=[r103 2 0x8201219f6dd95e015e23490220023bb07c715405502301,r103 2 0x8202d7af9e895e03de23590220054dfcd4f3d40f506302] ++ arcRows 141 55 2 0x22a0898c83a308a7e761bb2f8229eb4d9dc5b08a773e266550229ced9a41bb08a703c3f22f4229b33edf44208a6970e169a8229987f25ec208a5ff367da4022973461bd1e08a59bd45aa5c2295adab902108853bdc9f704221434a83de70884df53a42682212c966e62d0884863c9660c22116bf1a9c7088430994ce9022101c4ce9d60883de6a13488220eda76639c08838fad6bcbc220da664235e0883445fc68c8220c8003484b0882fc7b2c004220b673693940882b7f6d99882209ad98ddc108824ce821c482208bcd801450882124db3cc42207d8b355c80881dad0b1aa4220700d909b30821a65a29714208634e2a8d0082174cda3dd8208574522c7e08214608641a42084be8ef193082119e0a54f8208412e2b9f7082081a3541942081d7b45a2708206aaf39a9c20817f8c587e08205581491c420812e06ad19082041db480582080e2114c0408202f72155e022009a62feda
def nB77:List (List Window):=arcBlanks 117 (arcRows 117 2 25 0x8818659e4ec42205cf692d9e) 25 0
theorem nB79:Trimmed nfs7 141 59:=trimTest.sound (M:=nB78) (N:=nB77) Kq
end Aster71.Tests
namespace Aster71.Biv
def nrO4:List TwinStep:=[⟨2727818,1182,488,948,5,134,2,1,1008,98552147152⟩,⟨3198943,1182,488,962,5,138,2,1,980,102579954867⟩,⟨3633105,804,343,653,3,144,2,1,232,24488816017⟩,⟨4456142,850,397,699,3,149,2,2,793,80117648500⟩,⟨4992260,850,397,715,3,151,2,1,399,42117427299⟩]
theorem nrO3:Contact.TwinPlan 16 12 28320000000000000 141 59:=twinTest.sound (xs:=nrO4) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers
def nfs8:Trial:=⟨1274,17,12,118,[]⟩
def nB8b:List (List Window):=[r103 2 0x8201209609a55b819a230a8220026bdbc6c19006402901,r103 2 0x8202d5142e455b83f223198220055bcb1d03e80fa06502] ++ arcRows 140 55 2 0x22a053d0633b08a7da678dd78229e82bbd69008a767cb62d9c229cbef7779308a6f887646f8229b08a3a33a08a68ca3515d422995fdddf3908a5f5cca620022971037c33f08a5932719cc822958c631862088533e38a6cc2214161fa87c0884d80655ec42212ad7caaa908847f92afd8c22115284585208842a8a756542210053b2da10883d8edf9510220ec59f06fa08838abbc6634220d93a615ed08833ff0570e4220c6f3da7e80882f885c0c40220b5848b8bc0882b4735192c2209a10e42f6088249f7607f42208b1d4e50e08820fbaff5642207cf19404e0881d8947c9dc2086f88a11610821a46d0f2c820862dc19e9c0821732874f8820856e42d3b5082144a435ed82084b976448b082118b6e4d5c20840ea73c8708208113243d02081d5b3fb3408206a3e0da9020817dfedd3d0820552aa912020812cdb38b80820419b473bc2080e1397f1608202f457b948220099d3a2e7
def nB8a:List (List Window):=arcBlanks 117 (arcRows 117 2 25 0x8818659e4ec42205cf692d9e) 25 0
theorem nB8c:Trimmed nfs8 140 59:=trimTest.sound (M:=nB8b) (N:=nB8a) Kq
end Aster71.Tests
namespace Aster71.Biv
def nrO6:List TwinStep:=[⟨2796017,1198,497,964,5,133,2,1,1119,106242821739⟩,⟨3246033,1198,497,974,5,139,2,1,1052,110066238676⟩,⟨3761085,1214,525,998,5,145,2,1,1224,133158064154⟩,⟨4614888,1009,483,841,4,152,2,1,772,84256669304⟩,⟨5170555,1009,483,891,5,150,2,1,638,85180622892⟩]
theorem nrO5:Contact.TwinPlan 17 12 28320000000000000 140 59:=twinTest.sound (xs:=nrO6) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers
def nfs9:Trial:=⟨1274,18,12,125,[]⟩
def nB8e:List (List Window):=[r103 2 0x8201219f6dd95e01ae234b0220027b1ae4a1a406902b01,r103 2 0x8202d7af9e895e03fc2359c2200562a54a93f20fc86602] ++ arcRows 141 55 2 0x22a0898c83a308a7e761bb2f8229eb4d9dc5b08a773e266550229ced9a41bb08a703c3f22f4229b33edf44208a6970e169a8229987f25ec208a5ff367da4022973461bd1e08a59bd45aa5c2295adab902108853bdc9f704221434a83de70884df53a42682212c966e62d0884863c9660c22116bf1a9c7088430994ce9022101c4ce9d60883de6a13488220eda76639c08838fad6bcbc220da664235e0883445fc68c8220c8003484b0882fc7b2c004220b673693940882b7f6d99882209ad98ddc108824ce821c482208bcd801450882124db3cc42207d8b355c80881dad0b1aa4208700d909b30821a65a29714208634e2a8d0082174cda3dd8208574522c7e08214608641a42084be8ef193082119e0a54f8208410d83e43082081a3541942081d7b45a2708206aaf39a9c20817f8c587e08205581491c420812e06ad19082041db480582080e2114c0408202f72155e022009a62feda
def nB8d:List (List Window):=arcBlanks 116 (arcRows 116 2 25 0x881840fde1c42205c6ce3458) 25 0
theorem nB8f:Trimmed nfs9 141 59:=trimTest.sound (M:=nB8e) (N:=nB8d) Kq
end Aster71.Tests
namespace Aster71.Biv
def nrO8:List TwinStep:=[⟨3132875,1172,489,959,5,136,2,1,1007,101902653831⟩,⟨3538191,1041,458,846,4,143,2,1,740,74164469843⟩,⟨4204218,1048,499,863,4,148,2,1,945,95143903866⟩,⟨5299718,1048,499,885,4,156,2,1,898,102163795511⟩,⟨5348850,1096,511,944,4,130,2,1,20,103795450329⟩]
theorem nrO7:Contact.TwinPlan 18 12 28320000000000000 141 59:=twinTest.sound (xs:=nrO8) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers
def nft0:Trial:=⟨1274,19,12,132,[]⟩
def nB8h:List (List Window):=[r103 2 0x8201209609a55b81c2230b82200289feac01b806e02d01,r103 2 0x8202d5142e455b83fc2319c2200562a54a93f20fc86602] ++ arcRows 140 55 2 0x22a053d0633b08a7da678dd78229e82bbd69008a767cb62d9c229cbef7779308a6f887646f8229b08a3a33a08a68ca3515d422995fdddf3908a5f5cca620022971037c33f08a5932719cc822158c631862088533e38a6cc2214161fa87c0884d80655ec42212ad7caaa908847f92afd8c22115284585208842a8a756542210053b2da10883d8edf9510220ec59f06fa08838abbc6634220d93a615ed08833ff0570e4220c6f3da7e80882f885c0c40220b5848b8bc0882b4735192c2209a10e42f6088249f7607f42208b1d4e50e08820fbaff5642207cf19404e0881d8947c9dc2086f88a11610821a46d0f2c820862dc19e9c0821732874f8820856e42d3b5082144a435ed82084b976448b082118b6e4d5c20840c9e820608208113243d02081d5b3fb3408206a3e0da9020817dfedd3d0820552aa912020812cdb38b80820419b473bc2080e1397f1608202f457b948220099d3a2e7
def nB8g:List (List Window):=arcBlanks 116 (arcRows 116 2 25 0x881840fde1c42085c6ce3458) 25 0
theorem nB8i:Trimmed nft0 140 59:=trimTest.sound (M:=nB8h) (N:=nB8g) Kq
end Aster71.Tests
namespace Aster71.Biv
def nrP0:List TwinStep:=[⟨3006026,963,397,781,4,135,2,1,440,44255480884⟩,⟨3334436,963,397,787,4,139,2,1,422,45358682788⟩,⟨3789359,1043,454,852,4,145,2,1,710,74121304551⟩,⟨4620306,1001,486,836,4,151,2,1,783,84077322371⟩,⟨5527145,1001,486,831,3,157,2,1,913,93387840641⟩]
theorem nrO9:Contact.TwinPlan 19 12 28320000000000000 140 59:=twinTest.sound (xs:=nrP0) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers
def nft1:Trial:=⟨1274,20,12,139,[]⟩
def nB8k:List (List Window):=[r103 2 0x8201219f6dd95e01cc234bc2200291504151c207082e01,r103 2 0x8202d7af9e895e03fc2359c2200562a54a93f20fc86602] ++ arcRows 141 55 2 0x22a0898c83a308a7e761bb2f8229eb4d9dc5b08a773e266550229ced9a41bb08a703c3f22f4229b33edf44208a6970e169a8229987f25ec208a5ff367da4022973461bd1e08a59bd45aa5c2215adab902108853bdc9f704221434a83de70884df53a42682212c966e62d0884863c9660c22116bf1a9c7088430994ce9022101c4ce9d60883de6a13488220eda76639c08838fad6bcbc220da664235e0883445fc68c8220c8003484b0882fc7b2c004220b673693940882b7f6d99882209ad98ddc108824ce821c482208bcd801450882124db3cc42207d8b355c80881dad0b1aa4208700d909b30821a65a29714208634e2a8d0082174cda3dd8208574522c7e08214608641a42084be8ef193082119e0a54f8208410d83e43082081a3541942081d7b45a2708206aaf39a9c20817f8c587e08205581491c420812e06ad19082041db480582080e2114c0408202f72155e022009a62feda
def nB8j:List (List Window):=arcBlanks 115 (arcRows 115 2 25 0x88181c53c9b02085be30c18c) 25 0
theorem nB8l:Trimmed nft1 141 59:=trimTest.sound (M:=nB8k) (N:=nB8j) Kq
end Aster71.Tests
namespace Aster71.Biv
def nrP2:List TwinStep:=[⟨3142552,988,413,803,4,137,2,1,515,51633031032⟩,⟨3642952,1018,443,832,4,143,2,1,642,66272496511⟩,⟨4264499,992,462,823,4,150,2,1,655,72252453934⟩,⟨5236118,992,462,844,4,156,2,4,2547,308653382357⟩,⟨5705440,992,462,923,6,154,2,1,279,73526836987⟩]
theorem nrP1:Contact.TwinPlan 20 12 28320000000000000 141 59:=twinTest.sound (xs:=nrP2) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers
def nft2:Trial:=⟨1274,21,12,146,[]⟩
def nB8n:List (List Window):=[r103 2 0x82020633c2095e01ea234c822002a6cc1dd1e007803101,r103 2 0x8202d7af9e895e0406235a0220056976ffa3fc0ff06702] ++ arcRows 141 55 2 0x22a0898c83a308a7e761bb2f8229eb4d9dc5b08a773e266550229ced9a41bb08a703c3f22f4229b33edf44208a6970e169a8229987f25ec208a5ff367da4022973461bd1e08a59bd45aa5c2215adab902108853bdc9f704221434a83de70884df53a42682212c966e62d0884863c9660c22116bf1a9c7088430994ce9022101c4ce9d60883de6a13488220eda76639c08838fad6bcbc220da664235e0883445fc68c8220c8003484b0882fc7b2c004220b673693940882b7f6d99882209ad98ddc108824ce821c482208bcd801450882124db3cc42207d8b355c80881dad0b1aa4208700d909b30821a65a29714208634e2a8d0082174cda3dd8208574522c7e08214608641a42084be8ef193082119e0a54f8208410d83e43082081a3541942081d7b45a2708206aaf39a9c20817f8c587e08205581491c420812e06ad19082041db480582080e2114c0408202f72155e022009a62feda
def nB8m:List (List Window):=arcBlanks 115 (arcRows 115 2 25 0x88181c53c9b02085be30c18c) 25 0
theorem nB8o:Trimmed nft2 141 59:=trimTest.sound (M:=nB8n) (N:=nB8m) Kq
end Aster71.Tests
namespace Aster71.Biv
def nrP4:List TwinStep:=[⟨3152947,1024,417,848,5,139,2,1,438,54478633678⟩,⟨3558444,994,428,814,4,142,2,1,556,58282672500⟩,⟨4055248,994,428,825,4,146,2,1,542,60512749538⟩,⟨5096708,877,436,725,3,156,2,1,520,54569766442⟩,⟨5883735,877,436,777,4,156,2,1,400,55311383833⟩]
theorem nrP3:Contact.TwinPlan 21 12 28320000000000000 141 59:=twinTest.sound (xs:=nrP4) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers
def nft3:Trial:=⟨1274,22,12,153,[]⟩
def nB8q:List (List Window):=[r103 2 0x820207d76c3d5e01fe234d022002b4c02e71f407d03301,r103 2 0x8202d7af9e895e0410235a42200570405c140610186802] ++ arcRows 141 55 2 0x22a0898c83a308a7e761bb2f8229eb4d9dc5b08a773e266550229ced9a41bb08a703c3f22f4229b33edf44208a6970e169a8229987f25ec208a5ff367da4022973461bd1e08859bd45aa5c2215adab902108853bdc9f704221434a83de70884df53a42682212c966e62d0884863c9660c22116bf1a9c7088430994ce9022101c4ce9d60883de6a13488220eda76639c08838fad6bcbc220da664235e0883445fc68c8220c8003484b0882fc7b2c004220b673693940882b7f6d99882209ad98ddc108824ce821c482208bcd801450882124db3cc42207d8b355c80881dad0b1aa4208700d909b30821a65a29714208634e2a8d0082174cda3dd8208574522c7e08214608641a42084be8ef193082119e0a54f8208410d83e43082081a3541942081d7b45a2708206aaf39a9c20817f8c587e08205581491c420812e06ad19082041db480582080e2114c0408202f72155e022009a62feda
def nB8p:List (List Window):=arcBlanks 114 (arcRows 114 2 25 0x8817f79fda2c2085b2d75eed) 25 0
theorem nB8r:Trimmed nft3 141 59:=trimTest.sound (M:=nB8q) (N:=nB8p) Kq
end Aster71.Tests
namespace Aster71.Biv
def nrP6:List TwinStep:=[⟨3052843,788,329,636,3,139,2,8,1641,166492897893⟩,⟨3336208,788,329,639,3,141,2,1,201,21099303319⟩,⟨3637107,801,352,652,3,144,2,4,1005,103573215812⟩,⟨4185886,801,352,659,3,150,2,1,238,26850449174⟩,⟨5179154,522,258,439,2,156,2,4,209,25539755100⟩,⟨6062030,522,258,455,2,158,2,1,53,6887886377⟩]
theorem nrP5:Contact.TwinPlan 22 12 28320000000000000 141 59:=twinTest.sound (xs:=nrP6) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers
def nft4:Trial:=⟨1274,23,12,160,[]⟩
def nB8t:List (List Window):=[r103 2 0x820207d76c3d5e0208234d422002bb9f9101fe07f83401,r103 2 0x8202d7af9e895e0410235a42200570405c140610186802] ++ arcRows 141 55 2 0x22a0898c83a308a7e761bb2f8229eb4d9dc5b08a773e266550229ced9a41bb08a703c3f22f4229b33edf44208a6970e169a8229987f25ec208a5ff367da4022973461bd1e08859bd45aa5c2215adab902108853bdc9f704221434a83de70884df53a42682212c966e62d0884863c9660c22116bf1a9c7088430994ce9022101c4ce9d60883de6a13488220eda76639c08838fad6bcbc220da664235e0883445fc68c8220c8003484b0882fc7b2c004220b673693940882b7f6d99882209ad98ddc108824ce821c482208bcd801450882124db3cc42207d8b355c80821dad0b1aa4208700d909b30821a65a29714208634e2a8d0082174cda3dd8208574522c7e08214608641a42084be8ef193082119e0a54f8208410d83e43082081a3541942081d7b45a2708206aaf39a9c20817f8c587e08205581491c420812e06ad19082041db480582080e2114c0408202f72155e022009a62feda
def nB8s:List (List Window):=arcBlanks 114 (arcRows 114 2 25 0x8817f79fda2c2085b2d75eed) 25 0
theorem nB8u:Trimmed nft4 141 59:=trimTest.sound (M:=nB8t) (N:=nB8s) Kq
end Aster71.Tests
namespace Aster71.Biv
def nrP8:List TwinStep:=[⟨3215176,783,329,634,3,140,2,4,803,82807622009⟩,⟨3462436,783,329,638,3,142,2,1,198,21077973199⟩,⟨3843008,809,363,660,3,147,2,1,273,28707836974⟩,⟨4615206,796,376,662,3,151,2,1,291,31564846860⟩,⟨5820290,796,376,679,3,161,2,2,535,67899784835⟩,⟨6240325,792,353,651,2,136,1,1,528,37395612545⟩]
theorem nrP7:Contact.TwinPlan 23 12 28320000000000000 141 59:=twinTest.sound (xs:=nrP8) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers
def nft5:Trial:=⟨1274,24,12,167,[]⟩
def nB8w:List (List Window):=[r103 2 0x820207d76c3d5e021c234dc22002c92b9c221208483601,r103 2 0x8202d7af9e895e0424235ac22006795ca0841a00636a02] ++ arcRows 141 55 2 0x22a0898c83a308a7e761bb2f8229eb4d9dc5b08a773e266550229ced9a41bb08a703c3f22f4229b33edf44208a6970e169a8229987f25ec208a5ff367da4022173461bd1e08859bd45aa5c2215adab902108853bdc9f704221434a83de70884df53a42682212c966e62d0884863c9660c22116bf1a9c7088430994ce9022101c4ce9d60883de6a13488220eda76639c08838fad6bcbc220da664235e0883445fc68c8220c8003484b0882fc7b2c004220b673693940882b7f6d99882209ad98ddc108824ce821c482208bcd801450882124db3cc42207d8b355c80821dad0b1aa4208700d909b30821a65a29714208634e2a8d0082174cda3dd8208574522c7e08214608641a42084be8ef193082119e0a54f8208410d83e43082081a3541942081d7b45a2708206aaf39a9c20817f8c587e08205581491c420812e06ad19082041db480582080e2114c0408202f72155e020809a62feda
def nB8v:List (List Window):=arcBlanks 113 (arcRows 113 1 26 0x2085f4b8796e) 26 0
theorem nB8x:Trimmed nft5 141 59:=trimTest.sound (M:=nB8w) (N:=nB8v) Kq
end Aster71.Tests
namespace Aster71.Biv
def nrQ0:List TwinStep:=[⟨3350039,813,351,677,4,160,3,1,131,23168670823⟩,⟨3631199,813,351,682,4,164,3,1,126,23667483063⟩,⟨4016755,803,375,659,3,147,2,1,301,30805041384⟩,⟨4890796,829,383,690,3,154,2,1,323,36260641698⟩,⟨6145448,829,383,707,3,166,2,1,290,39057214248⟩,⟨6418620,877,371,716,2,139,1,1,717,51952546831⟩]
theorem nrP9:Contact.TwinPlan 24 12 28320000000000000 141 59:=twinTest.sound (xs:=nrQ0) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers
def nft6:Trial:=⟨1274,25,12,174,[]⟩
def nB8z:List (List Window):=[r103 2 0x820207d76c3d5e0226234e022002cfd939121c08703701,r103 2 0x8202d7af9e895e0438235b422006891ab4c42e00636c02] ++ arcRows 141 55 2 0x22a0898c83a308a7e761bb2f8229eb4d9dc5b08a773e266550229ced9a41bb08a703c3f22f4229b33edf44208a6970e169a8229987f25ec208a5ff367da4022173461bd1e08859bd45aa5c2215adab902108853bdc9f704221434a83de70884df53a42682212c966e62d0884863c9660c22116bf1a9c7088430994ce9022101c4ce9d60883de6a13488220eda76639c08838fad6bcbc220da664235e0883445fc68c8220c8003484b0882fc7b2c004220b673693940882b7f6d99882209ad98ddc108824ce821c482208bcd801450882124db3cc42207d8b355c80821dad0b1aa4208700d909b30821a65a29714208634e2a8d0082174cda3dd8208574522c7e08214608641a42084be8ef193082119e0a54f8208410d83e43082081a3541942081d7b45a2708206aaf39a9c20817f8c587e08205581491c420812e06ad19082041db480582080e2114c0408202f72155e020809a62feda
def nB8y:List (List Window):=arcBlanks 113 (arcRows 113 1 26 0x2085f4b8796e) 26 0
theorem nB8A:Trimmed nft6 141 59:=trimTest.sound (M:=nB8z) (N:=nB8y) Kq
end Aster71.Tests
namespace Aster71.Biv
def nrQ2:List TwinStep:=[⟨3518104,794,345,647,3,143,2,4,937,97037436279⟩,⟨3898596,794,345,654,3,145,2,1,233,24934925011⟩,⟨4588406,771,371,644,3,151,2,2,527,57655649085⟩,⟨6027084,763,373,624,2,133,1,1,626,39360882930⟩,⟨6596915,771,371,753,5,151,2,1,34,29502317171⟩]
theorem nrQ1:Contact.TwinPlan 25 12 28320000000000000 141 59:=twinTest.sound (xs:=nrQ2) Kq
end Aster71.Biv
namespace Aster71.Tests
open Layers
def nft7:Trial:=⟨1274,26,12,181,[]⟩
def nB8C:List (List Window):=[r103 2 0x820205fb71bd5b823a230e822002dd05daf23008c03901,r103 2 0x8202d5142e455b844c231bc2200698b427144200636e02] ++ arcRows 140 55 2 0x22a053d0633b08a7da678dd78229e82bbd69008a767cb62d9c229cbef7779308a6f887646f8229b08a3a33a08a68ca3515d422195fdddf3908a5f5cca620022171037c33f0885932719cc822158c631862088533e38a6cc2214161fa87c0884d80655ec42212ad7caaa908847f92afd8c22115284585208842a8a756542210053b2da10883d8edf9510220ec59f06fa08838abbc6634220d93a615ed08833ff0570e4220c6f3da7e80882f885c0c40220b5848b8bc0882b4735192c2209a10e42f6088249f7607f42208b1d4e50e08820fbaff5642207cf19404e0821d8947c9dc2086f88a11610821a46d0f2c820862dc19e9c0821732874f8820856e42d3b5082144a435ed82084b976448b082118b6e4d5c20840c9e820608208113243d02081d5b3fb3408206a3e0da9020817dfedd3d0820552aa912020812cdb38b80820419b473bc2080e1397f1608202f457b948208099d3a2e7
def nB8B:List (List Window):=arcBlanks 112 (arcRows 112 1 26 0x2085eb866f6d) 26 0
theorem nB8D:Trimmed nft7 140 59:=trimTest.sound (M:=nB8C) (N:=nB8B) Kq
end Aster71.Tests
namespace Aster71.Biv
def nrQ4:List TwinStep:=[⟨3704629,796,346,651,3,144,2,4,945,99215301368⟩,⟨4167248,796,346,657,3,148,2,1,228,25505959603⟩,⟨4978144,739,348,625,3,155,2,1,190,23446477960⟩,⟨6183212,739,348,643,3,165,2,1,173,25265613345⟩,⟨6775210,739,348,734,5,133,2,1,4,23778252791⟩]
theorem nrQ3:Contact.TwinPlan 26 12 28320000000000000 140 59:=twinTest.sound (xs:=nrQ4) Kq
end Aster71.Biv
namespace Aster71.Tests
theorem nC5M:CompactBill 12 12 175000000000000000 28320000000000000:=by
 refine⟨nfs3,139,58,[],naa5 [],Or.inl ⟨by decide,by decide,Biv.nrN5⟩,nB7X,?_⟩
 decide+kernel
theorem nC5N:CompactBill 13 12 175000000000000000 28320000000000000:=by
 refine⟨nfs4,139,58,[],naa5 [],Or.inl ⟨by decide,by decide,Biv.nrN7⟩,nB70,?_⟩
 decide+kernel
theorem nC5O:CompactBill 14 12 175000000000000000 28320000000000000:=by
 refine⟨nfs5,132,56,[],naa5 [],Or.inl ⟨by decide,by decide,Biv.nrN9⟩,nB73,?_⟩
 decide+kernel
theorem nC5P:CompactBill 15 12 175000000000000000 28320000000000000:=by
 refine⟨nfs6,107,44,[],naa5 [],Or.inl ⟨by decide,by decide,Biv.nrO1⟩,nB76,?_⟩
 decide+kernel
theorem nC5Q:CompactBill 16 12 175000000000000000 28320000000000000:=by
 refine⟨nfs7,141,59,[],naa5 [],Or.inl ⟨by decide,by decide,Biv.nrO3⟩,nB79,?_⟩
 decide+kernel
theorem nC5R:CompactBill 17 12 175000000000000000 28320000000000000:=by
 refine⟨nfs8,140,59,[],naa5 [],Or.inl ⟨by decide,by decide,Biv.nrO5⟩,nB8c,?_⟩
 decide+kernel
theorem nC5S:CompactBill 18 12 175000000000000000 28320000000000000:=by
 refine⟨nfs9,141,59,[],naa5 [],Or.inl ⟨by decide,by decide,Biv.nrO7⟩,nB8f,?_⟩
 decide+kernel
theorem nC5T:CompactBill 19 12 175000000000000000 28320000000000000:=by
 refine⟨nft0,140,59,[],naa5 [],Or.inl ⟨by decide,by decide,Biv.nrO9⟩,nB8i,?_⟩
 decide+kernel
theorem nC5U:CompactBill 20 12 175000000000000000 28320000000000000:=by
 refine⟨nft1,141,59,[],naa5 [],Or.inl ⟨by decide,by decide,Biv.nrP1⟩,nB8l,?_⟩
 decide+kernel
theorem nC5V:CompactBill 21 12 175000000000000000 28320000000000000:=by
 refine⟨nft2,141,59,[],naa5 [],Or.inl ⟨by decide,by decide,Biv.nrP3⟩,nB8o,?_⟩
 decide+kernel
theorem nC5W:CompactBill 22 12 175000000000000000 28320000000000000:=by
 refine⟨nft3,141,59,[],naa5 [],Or.inl ⟨by decide,by decide,Biv.nrP5⟩,nB8r,?_⟩
 decide+kernel
theorem nC5X:CompactBill 23 12 175000000000000000 28320000000000000:=by
 refine⟨nft4,141,59,[],naa5 [],Or.inl ⟨by decide,by decide,Biv.nrP7⟩,nB8u,?_⟩
 decide+kernel
theorem nC5Y:CompactBill 24 12 175000000000000000 28320000000000000:=by
 refine⟨nft5,141,59,[],naa5 [],Or.inl ⟨by decide,by decide,Biv.nrP9⟩,nB8x,?_⟩
 decide+kernel
theorem nC5Z:CompactBill 25 12 175000000000000000 28320000000000000:=by
 refine⟨nft6,141,59,[],naa5 [],Or.inl ⟨by decide,by decide,Biv.nrQ1⟩,nB8A,?_⟩
 decide+kernel
theorem nC50:CompactBill 26 12 175000000000000000 28320000000000000:=by
 refine⟨nft7,140,59,[],naa5 [],Or.inl ⟨by decide,by decide,Biv.nrQ3⟩,nB8D,?_⟩
 decide+kernel
theorem nr6d:Funded 12 12:=⟨175000000000000000,Climb.step (Climb.base) nC5M,by decide+kernel⟩
theorem nr6e:Funded 13 12:=⟨175000000000000000,Climb.step (Climb.base) nC5N,by decide+kernel⟩
theorem nr6f:Funded 14 12:=⟨175000000000000000,Climb.step (Climb.base) nC5O,by decide+kernel⟩
theorem nr6g:Funded 15 12:=⟨175000000000000000,Climb.step (Climb.base) nC5P,by decide+kernel⟩
theorem nr6h:Funded 16 12:=⟨175000000000000000,Climb.step (Climb.base) nC5Q,by decide+kernel⟩
theorem nr6i:Funded 17 12:=⟨175000000000000000,Climb.step (Climb.base) nC5R,by decide+kernel⟩
theorem nr6j:Funded 18 12:=⟨175000000000000000,Climb.step (Climb.base) nC5S,by decide+kernel⟩
theorem nr6k:Funded 19 12:=⟨175000000000000000,Climb.step (Climb.base) nC5T,by decide+kernel⟩
theorem nr6l:Funded 20 12:=⟨175000000000000000,Climb.step (Climb.base) nC5U,by decide+kernel⟩
theorem nr6m:Funded 21 12:=⟨175000000000000000,Climb.step (Climb.base) nC5V,by decide+kernel⟩
theorem nr6n:Funded 22 12:=⟨175000000000000000,Climb.step (Climb.base) nC5W,by decide+kernel⟩
theorem nr6o:Funded 23 12:=⟨175000000000000000,Climb.step (Climb.base) nC5X,by decide+kernel⟩
theorem nr6p:Funded 24 12:=⟨175000000000000000,Climb.step (Climb.base) nC5Y,by decide+kernel⟩
theorem nr6q:Funded 25 12:=⟨175000000000000000,Climb.step (Climb.base) nC5Z,by decide+kernel⟩
theorem nr6r:Funded 26 12:=⟨175000000000000000,Climb.step (Climb.base) nC50,by decide+kernel⟩
theorem fund12(b:Nat)(hl:12≤b)(hh:b≤26):Funded b 12:=by
 interval_cases b
 · exact nr6d
 · exact nr6e
 · exact nr6f
 · exact nr6g
 · exact nr6h
 · exact nr6i
 · exact nr6j
 · exact nr6k
 · exact nr6l
 · exact nr6m
 · exact nr6n
 · exact nr6o
 · exact nr6p
 · exact nr6q
 · exact nr6r
end Aster71.Tests
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
variable{p q:ℕ}
variable{D:Polynomial k}{S:Banner.Axis k}
private theorem wide_funded{b u:ℕ}(hg:wideGarden b u):Funded b u:=by
 unfold wideGarden narrow at hg
 have hl:5≤u:=by omega
 have hu:u≤12:=by omega
 interval_cases u
 · exact fund5 _ (by omega) (by omega)
 · exact fund6 _ (by omega) (by omega)
 · exact fund7 _ (by omega) (by omega)
 · exact fund8 _ (by omega) (by omega)
 · exact fund9 _ (by omega) (by omega)
 · exact fund10 _ (by omega) (by omega)
 · exact fund11 _ (by omega) (by omega)
 · exact fund12 _ (by omega) (by omega)
theorem settle(src:Source ρ fam R E)(fit:Fits fam 132023)
  (τ:Swell.Trace ρ fam D S)
  (h:First fam jets R H)(pick:ShortPick fam jets R H)
  (hg:wideGarden H.totalDegree (Raw.index H)):
  ∃G,PrimeCase fam jets R G:=by
 have g:Inlet ρ fam R E:=⟨src.seed,fit,src.table⟩
 by_contra halt
 have six:∀{G:Form k} {n:ℕ},Rich fam jets R G n →
   (Raw.index G=6∧2≤G.totalDegree∧G.totalDegree≤21 ∨
    Raw.index G=5∧15≤G.totalDegree∧G.totalDegree≤19) →
   (hits fam jets G).card≤ income G.totalDegree (Raw.index G):=by
  intro G n he hcase
  by_contra! hi
  have hn:narrow G.totalDegree (Raw.index G):=by unfold narrow;omega
  have hmeta:∃n₀,((Raw.index G=5∧G.totalDegree≤14∨n₀=income G.totalDegree (Raw.index G)) ∧
    (Raw.index G=5→ graphI G.totalDegree (Raw.index G) n₀ (decide (G.totalDegree≤14))) ∧
    Below G.totalDegree (Raw.index G) (251+G.totalDegree) (109+Raw.index G) (income G.totalDegree (Raw.index G))):=by
   rcases hcase with ⟨hu6,hlo,hhi⟩|⟨hu5,hlo,hhi⟩
   · rw[hu6];obtain⟨n₀,_,h₀⟩:=fund6 _ hlo (by omega);exact⟨n₀,h₀⟩
   · rw[hu5];obtain⟨n₀,_,h₀⟩:=fund5 G.totalDegree (by omega) (by omega);exact⟨n₀,h₀⟩
  obtain⟨n₀,rule₀,gr₀,hp⟩:=hmeta
  have hh:Rich fam jets R G (income G.totalDegree (Raw.index G)):=⟨he.toAtom,he.full,hi⟩
  refine halt ⟨G,hh,⟨Or.inl hn,by omega⟩,?_,hp.sound⟩
  intro hfive
  by_contra hm
  have heq:n₀=income G.totalDegree (Raw.index G):=rule₀.resolve_left (by omega)
  have hgr:=gr₀ hfive
  rw[decide_eq_false (by omega:¬G.totalDegree≤14),heq] at hgr
  obtain⟨q⟩:=src.table
  exact hi.not_ge (hh.graph q src.seed (graph_sound hgr) (fun h=>(hm h).elim))
 have hmain:∃n,Rich fam jets R H n ∧
   (Raw.index H=5∧H.totalDegree≤14∨n=income H.totalDegree (Raw.index H)) ∧
   (Raw.index H=5→ graphI H.totalDegree (Raw.index H) n (decide (H.totalDegree≤14))) ∧
   Below H.totalDegree (Raw.index H) (251+H.totalDegree) (109+Raw.index H) (income H.totalDegree (Raw.index H)):=by
  obtain⟨n,bill,rule,gr,ht⟩:=wide_funded hg
  exact⟨n,climbRich src fit τ h.toRich pick (fun hx=>g.nb21 hx) (fun hx=>six hx) bill,rule,gr,ht⟩
 obtain⟨n,hr,rule,gr,ht⟩:=hmain
 obtain⟨q⟩:=src.table
 have htall:Raw.index H=5→15≤H.totalDegree:=by
  intro hu
  by_contra! hs
  have hv:=gr hu
  rw[decide_eq_true (by omega:H.totalDegree≤14)] at hv
  exact hr.reject q src.seed (graph_sound hv)
 have he:n=income H.totalDegree (Raw.index H):=rule.resolve_left (by omega)
 have hm:Raw.index H=5→mixedLead E H:=by
  intro hu
  by_contra hx
  exact hr.large.not_ge (hr.graph q src.seed (graph_sound (gr hu)) (fun he=>(hx he).elim))
 rw[he] at hr
 exact halt ⟨H,hr,⟨hg,htall⟩,hm,ht.sound⟩
end Aster71.Contact
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Aster71.Tests
open Layers
def taxBox7:Trial:=⟨1500,27,10,74,[6,3,1]⟩
def taxBox7H:List (List Window):=[r103 2 0x8202380a15c56304b023de42200486cb7914a600f07807,r103 1 0x220076b65ced58c00788f04,r103 1 0x2080a87e25e458c00a58f02,r103 1 0x2080ceec7ec358c00e78f02,r103 1 0x2080f631fc1c58c01298f03,r103 1 0x20811e7c577b58c016b8f03,r103 1 0x208147f5254758c01ad8f03,r103 1 0x208172c2a38758c01ef8f04,r103 1 0x20819f080b3d58c02318f04,r103 1 0x2081cce5b89458c02738f04,r103 1 0x20836af79e4558c02b58f05,r103 1 0x2083bce80f5158c02f78f05,r103 1 0x20846810387258c03398f05,r103 1 0x2084c1fb7f0258c037b8f06,r103 1 0x20851e3cac2f58c03bd8f06,r103 1 0x20857cedc9ea58c03ff8f06,r103 1 0x2085de27093358c04418f07,r103 1 0x208641fed20858c04838f07,r103 1 0x2086a889d4c358c04c58f07,r103 1 0x208711db1c8058c05078f08,r103 1 0x20877e04225958c05498f08,r103 1 0x2087ed14e11958c058b8f08,r103 1 0x20885f1be92f58c05cd8f09,r103 1 0x2088d426749658c060f8f09,r103 1 0x20894c407a8358c06518f09,r103 1 0x2089c774c2a858c06938f0a,r103 1 0x220a45ccf7eb58c06d58f0a,r103 1 0x208b8bb72a4f58c07178f0a,r103 1 0x220c17d07dcc58c07598f0b,r103 1 0x220ca73aae0458c079b8f0b,r103 1 0x220d39fc6c6758c07dd8f0b,r103 1 0x220dd01b95ee58c081f8f0c,r103 1 0x220e699d40e258c08618f0c,r103 1 0x220f0685c9da58c08a38f0c,r103 1 0x220fa6d8dffd58c08e58f0d,r103 1 0x22104a99907a58c09278f0d,r103 1 0x2210f1ca514f58c09698f0d,r103 1 0x22119c6d0b5658c09ab8f0e,r103 1 0x22124a8323a858c09ed8f0e,r103 1 0x2212fc0d845658c0a2f8f0e,r103 1 0x2213b10ca48e58c0a718f0f,r103 1 0x22146980901e58c0ab38f0f,r103 1 0x22152568ee7c58c0af58f0f,r103 1 0x2215e4c5093a58c0b378f10,r103 1 0x2216a793d20b58c0b798f10,r103 1 0x22176dd3e84f58c0bbb8f10,r103 1 0x221837839e3658c0bfd8f11,r103 1 0x221904a0fd7b58c0c3f8f11,r103 1 0x221aa19394ef58c0c818f11,r103 1 0x221b7abe711f58c0cc38f12,r103 1 0x221c575ffc1958c0d058f12,r103 1 0x221d37755a0258c0d478f12,r103 1 0x221e1afb767858c0d898f13,r103 1 0x221f01ef07a258c0dcb8f13,r103 1 0x221fec4c910358c0e0d8f13,r103 1 0x2220da10661558c0e4f8f14]
def taxBox7F:List (List Window):=[r103 1 0x7001,r103 1 0x7002,r103 1 0x7002,r103 1 0x7002,r103 1 0x7003,r103 1 0x7003,r103 1 0x7003,r103 1 0x7004,r103 1 0x7004,r103 1 0x7004,r103 1 0x7005,r103 1 0x7005,r103 1 0x7005,r103 1 0x7006,r103 1 0x7006,r103 1 0x7006,r103 1 0x7007,r103 1 0x7007,r103 1 0x7007,r103 1 0x7008,r103 1 0x7008,r103 1 0x7008,r103 1 0x7009,r103 1 0x7009,r103 1 0x7009,r103 1 0x700a,r103 1 0x700a,r103 1 0x700a,r103 1 0x2086d8d60db84560759700b,r103 1 0x208727137a1e456079b700b,r103 1 0x208776f7fe0645607dd700b,r103 1 0x2087c8864508456081f700c,r103 1 0x20881bc08e234560861700c,r103 1 0x208870a8b1d045608a3700c,r103 1 0x2088c74027ce45608e5700d,r103 1 0x20891f880c9f4560927700d,r103 1 0x2089798126b44560969700d,r103 1 0x2089d52beb5645609ab700e,r103 1 0x208a3288833d45609ed700e,r103 1 0x208a9196cee44560a2f700e,r103 1 0x208af2566a984560a71700f,r103 1 0x208b54c6b2424560ab3700f,r103 1 0x208bb8e6c4f44560af5700f,r103 1 0x208c1eb5883b4560b377010,r103 1 0x208c8631ab304560b797010,r103 1 0x208cef59a95d4560bbb7010,r103 1 0x208d5a2bcd694560bfd7011]
theorem taxBox7Valid:Taxed taxBox7 143 58:=taxTest.sound (M:=taxBox7H) (N:=taxBox7F) Kq
end Aster71.Tests
end
section
set_option linter.all false
set_option Elab.async false
section BevelChordProof
/-! Pass a chord to a split divisor of degree exactly equal to the gap. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
open Koala73.Slices Koala73.Slices.Orbit
variable{B V:Polynomial K}{F:Decoders}{w₀:K}
theorem nm8P[IsAlgClosed k](ρ:K →+* k)
  (h:Chord fam.r fam.g fam.labels B V F a w₀)
  (lo:a+1≤B.natDegree)(hi:B.natDegree≤a+952):
  ∃D:Polynomial k,D.natDegree=B.natDegree-a∧Trace ρ fam D (axis ρ F V w₀):=by
 have ht:B.natDegree-a≤(B.map ρ).natDegree:=by
  rw[Polynomial.natDegree_map]
  exact Nat.sub_le ..
 obtain⟨D,hD,he⟩:=split_factor ht
 refine⟨D,he,by omega,by omega,?_,?_,?_,?_⟩
 · intro z hz
   exact(h.degree z hz).trans (by omega)
 · intro i
   apply IsCoprime.of_isCoprime_of_dvd_left _ hD
   apply IsCoprime.symm
   refine(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
   intro hx
   have hv:(B.map ρ).eval (grid ρ i)=0:=Polynomial.dvd_iff_isRoot.mp hx
   rw[grid,Polynomial.eval_map_apply] at hv
   exact(h.sites i) (ρ.injective (hv.trans (map_zero ρ).symm))
 · have ha:=(Polynomial.isCoprime_map ρ).mpr (h.clean w₀ h.anchor)
   rw[h.affine w₀,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ha
   exact IsCoprime.of_isCoprime_of_dvd_left
    (((Polynomial.isCoprime_map ρ).mpr h.slope).mul_right ha) hD
 · intro z hz
   have ht:=(Polynomial.map_dvd_map' ρ).mpr (h.residue z hz)
   rw[h.affine z,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_sub ρ,
    Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ht
   unfold Axis.residue Axis.factorAt axis
   dsimp only
   apply hD.trans
   convert dvd_neg.mpr ht using 1
   rw[map_sub]
   ring
end Aster71.Swell
end
end BevelChordProof
end
noncomputable section
namespace Peak7114Low
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK
set_option maxHeartbeats 12000000
def InnerBelow(m:ℕ):Prop:=
 ∃(fam:Family) (D:Polynomial baseK) (S:Banner.Axis baseK)
  (R H:Form baseK),D.natDegree≤ m∧Swell.Trace embedK fam D S ∧
  Source embedK fam R extK∧Fits fam 132023 ∧
  First fam (sitesK fam) R H∧ShortPick fam (sitesK fam) R H ∧
  5≤Raw.index H∧Raw.index H≤12∧wideGarden H.totalDegree (Raw.index H)
private theorem taxBox7_small{e v:ℕ}(h:possible taxBox7 e v):
  graphI e v (taxBox7.price v) true:=
 of_decide_eq_true (limits_sound
  (by decide+kernel:limits taxBox7 (fun e v=>decide (graphI e v (taxBox7.price v) true))=true) h)
private theorem reject_boostedBox{k E:Type} [Field k][Field E]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  [CharP k 2130706433][CharP E 2130706433][Infinite E]
  {ρ:K →+* k}{f:Family}{R H:Form k}
  (src:Source ρ f R E)(fit:Fits f 132023)
  (rich:Rich f (fieldJet E ρ f) R H (primary.price (Raw.index H)))
  (hb:boostedBox H.totalDegree (Raw.index H)):False:=by
 have inlet:Inlet ρ f R E:=⟨src.seed,fit,src.table⟩
 obtain⟨q⟩:=src.table
 rcases hb with ⟨hu7,hb25⟩ | ⟨hu12,hlo8,hhi11⟩
 · have hrich66:Rich f (fieldJet E ρ f) R H 66000000000000000:=by
    refine⟨rich.toAtom,rich.full,lt_of_not_ge fun hn₀=> ?_⟩
    have htw:TwinPlan H.totalDegree (Raw.index H) (primary.price (Raw.index H)) 145 61:=by
     rw[hu7,hb25];exact Biv.nCP0
    obtain⟨F,hF,hbF,huF⟩:=htw.seed src rich fit
    have hnF:=right_ne_zero_of_mul hF.ne
    have hx:(H*F).totalDegree≤145+H.totalDegree:=by
     rw[MvPolynomial.totalDegree_mul_of_isDomain rich.prime.ne_zero hnF,add_comm]
     exact Nat.add_le_add_right hbF _
    have hy:Raw.index (H*F)≤61+Raw.index H:=by
     rw[index_mul rich.prime.ne_zero hnF,add_comm]
     exact Nat.add_le_add_right huF _
    have h':Rich f (fieldJet E ρ f) (H*F) H (primary.price (Raw.index H)):=
     ⟨⟨rich.prime,dvd_mul_right ..,rich.positive⟩,rich.full,rich.large⟩
    have hre:boxTry7.r≤H.totalDegree:=by rw[hb25];decide
    have hte:boxTry7.t≤Raw.index H:=by rw[hu7];decide
    have hah:Ahead H.totalDegree (Raw.index H) (primary.price (Raw.index H)) boxTry7.z:=by
     rw[hu7,hb25];decide+kernel
    have hbd:66000000000000000+251+boxTry7.price 61<target:=by decide+kernel
    obtain⟨G,hG⟩:=hF.retry_cap (W:=boxTry7) q.toSetup h'.divides hy
     (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
    obtain⟨hg,hk⟩:=hG.focus q hF PassboxTry7.valid (h'.reserve q.toSetup hre hte hah.sound)
    by_cases hgr0:graphI G.totalDegree (Raw.index G) (boxTry7.price (Raw.index G)) true
    · exact hg.reject q hF (graph_sound hgr0)
    have hposG:=hg.possible hF hk
    have hsmall:=box_small_7 hposG
    have hG_info:(Raw.index G=3∧10≤G.totalDegree∧G.totalDegree≤14) ∨
      (Raw.index G=4∧5≤G.totalDegree∧G.totalDegree≤10) ∨
      (Raw.index G=5∧2≤G.totalDegree∧G.totalDegree≤5 ∧
       graphI G.totalDegree 5 35394125282057695 true):=by
     rcases hsmall with hgr | ⟨hv4,he14⟩ | h5
     · exact(hgr0 hgr).elim
     · have hv3:=hg.full.low
       have hpos_lim:=hposG.2.2.2
       have hpos_lo:=hposG.2.2.1
       generalize G.totalDegree=e at hgr0 hv4 he14 hpos_lim hpos_lo ⊢
       generalize Raw.index G=v at hgr0 hv4 hv3 hpos_lim hpos_lo ⊢
       interval_cases v
       · have:1≤e:=by omega
         by_contra! hc
         have:e≤9:=by omega
         interval_cases e<;>exact hgr0 Kq
       · have hlim4:boxTry7.limit 4=10:=by decide+kernel
         rw[hlim4] at hpos_lim
         have:2≤e:=by omega
         by_contra! hc
         have:e≤4:=by omega
         interval_cases e<;>exact hgr0 Kq
     · exact Or.inr (Or.inr h5)
    have hG_card:(hits f (fieldJet E ρ f) G).card≤51174305140272288:=by
     rcases hG_info with ⟨hv,_,he⟩ | ⟨hv,_,he⟩ | ⟨hv,_,_,hgr5⟩
     · have h1:=Inlet.nb21 ⟨hF,fit,src.table⟩ hg (by omega) (by omega)
       rw[hv] at h1;exact h1.trans Kq
     · have h1:=Inlet.nb21 ⟨hF,fit,src.table⟩ hg (by omega) (by omega)
       rw[hv] at h1;exact h1.trans Kq
     · have h1:=hg.graph q hF (graph_sound (by rwa[hv])) (fun _=>rfl)
       exact h1.trans Kq
    have hd1:taxBox7.r≤H.totalDegree+G.totalDegree:=by
     rcases hG_info with ⟨_,hl,_⟩ | ⟨_,hl,_⟩ | ⟨_,hl,_,_⟩<;>rw[hb25]<;>change 27≤_<;>omega
    have hd2:taxBox7.t≤Raw.index H+Raw.index G:=by
     rcases hG_info with ⟨hv,_,_⟩ | ⟨hv,_,_⟩ | ⟨hv,_,_,_⟩<;>rw[hu7,hv]<;>decide
    have hf1:Ahead H.totalDegree (Raw.index H) (primary.price (Raw.index H)) taxBox7.z:=by
     rw[hu7,hb25];decide+kernel
    have hf2:Ahead G.totalDegree (Raw.index G) (boxTry7.price (Raw.index G)) taxBox7.z:=by
     rcases hG_info with ⟨hv,hl,hr⟩ | ⟨hv,hl,hr⟩ | ⟨hv,hl,hr,_⟩ <;>
      (rw[hv];generalize G.totalDegree=e at hl hr ⊢;interval_cases e<;>decide+kernel)
    have hp:Reserve f (fieldJet E ρ f) (H*F) (H*G) taxBox7:=
     hG.reserve q.toSetup h' hg hd1 hd2 hf1.sound hf2.sound
    have hu':Raw.index (H*F)≤61-Raw.index G+Raw.index (H*G):=by
     rw[index_mul rich.prime.ne_zero hg.prime.ne_zero]
     have:Raw.index G≤5:=by rcases hG_info with ⟨hv,_,_⟩|⟨hv,_,_⟩|⟨hv,_,_,_⟩<;>omega
     omega
    have hc:(hits f (fieldJet E ρ f) (H*G)).card+251+taxBox7.price (61-Raw.index G)<target:=by
     rw[hits,locus_mul]
     have hsum:=(Finset.card_union_le (hits f (fieldJet E ρ f) H) (hits f (fieldJet E ρ f) G)).trans
      (Nat.add_le_add hn₀ hG_card)
     unfold hits at hsum
     have hpr:taxBox7.price (61-Raw.index G)≤87000000000000000:=by
      rcases hG_info with ⟨hv,_,_⟩|⟨hv,_,_⟩|⟨hv,_,_,_⟩<;>rw[hv]<;>decide+kernel
     unfold target;omega
    obtain⟨Q,hQ⟩:=hF.retry_cap (W:=taxBox7) q.toSetup hG.joint hu' hc
    obtain⟨hq,hq'⟩:=hQ.focus_tax q hF taxBox7Valid (by decide) (by decide)
     (by
      rw[limitA,if_neg (by decide:¬143=0),
        MvPolynomial.totalDegree_mul_of_isDomain rich.prime.ne_zero hg.prime.ne_zero]
      have:2≤G.totalDegree:=by rcases hG_info with ⟨_,hl,_⟩|⟨_,hl,_⟩|⟨_,hl,_,_⟩<;>omega
      omega)
     (by
      rw[limitU,if_neg (by decide:¬58=0),index_mul rich.prime.ne_zero hg.prime.ne_zero]
      have:3≤Raw.index G:=hg.full.low
      omega)
     hp
    exact hq.reject q hF (graph_sound (taxBox7_small (hq.possible hF hq')))
   exact inlet.grid_reject hrich66 (by rw[hu7,hb25];exact Biv.nh94) le_rfl fit
 · have hrich145:Rich f (fieldJet E ρ f) R H 145000000000000000:=by
    refine⟨rich.toAtom,rich.full,lt_of_not_ge fun hn₀=> ?_⟩
    have htw:TwinPlan H.totalDegree (Raw.index H) (primary.price (Raw.index H)) 151 63:=by
     rw[hu12]
     generalize H.totalDegree=b at hlo8 hhi11 ⊢
     interval_cases b
     · exact Biv.nCN6
     · exact Biv.nCN7
     · exact Biv.nCN2
     · exact Biv.nCN3
    obtain⟨F,hF,_,huF⟩:=htw.seed src rich fit
    have hnF:=right_ne_zero_of_mul hF.ne
    have hy:Raw.index (H*F)≤63+Raw.index H:=by
     rw[index_mul rich.prime.ne_zero hnF,add_comm]
     exact Nat.add_le_add_right huF _
    have h':Rich f (fieldJet E ρ f) (H*F) H (primary.price (Raw.index H)):=
     ⟨⟨rich.prime,dvd_mul_right ..,rich.positive⟩,rich.full,rich.large⟩
    have hre:nap9.r≤H.totalDegree:=by change 8≤_;omega
    have hte:nap9.t≤Raw.index H:=by rw[hu12];decide
    have hah:Ahead H.totalDegree (Raw.index H) (primary.price (Raw.index H)) nap9.z:=by
     rw[hu12];generalize H.totalDegree=b at hlo8 hhi11 ⊢;interval_cases b<;>decide+kernel
    have hbd:145000000000000000+251+nap9.price 63<target:=by decide+kernel
    obtain⟨G,hG⟩:=hF.retry_cap (W:=nap9) q.toSetup h'.divides hy
     (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
    obtain⟨hg,hk⟩:=hG.focus q hF PassboxTry12.valid (h'.reserve q.toSetup hre hte hah.sound)
    exact hg.reject q hF (graph_sound (nid0 (hg.possible hF hk)))
   have hcert:GridCertificate 132023 H.totalDegree (Raw.index H) 145000000000000000:=by
    rw[hu12]
    generalize H.totalDegree=b at hlo8 hhi11 ⊢
    interval_cases b
    · exact Biv.nh9s
    · exact Biv.nh9t
    · exact Biv.nh9m
    · exact Biv.nh9n
   exact inlet.grid_reject hrich145 hcert le_rfl fit
theorem lowBelow{m:ℕ}(hm₀:m≤952)(move:LightTransfer embedK extK)
  (inside:¬ InnerBelow m):
  GoalPacket7101.ExcludeAt 264940000000000000 1 m:=by
 intro r g t B V F a w h hn hm lo hi
 have hd:131071+B.natDegree-a≤132023:=by omega
 let fam:Family:=⟨r,g,t,by rw[←hn];decide,hm,fun {_} hz=>
  (h.degree _ hz).trans (hd.trans (by decide)),h.inj⟩
 let k:=AlgebraicClosure K
 let ρ:=algebraMap K k
 let E:=FractionRing (Polynomial k)
 let _:CharP k 2130706433:=charP_of_injective_ringHom ρ.injective 2130706433
 let _:CharP E 2130706433:=
  charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
 let _:Infinite E:=Infinite.of_injective (algebraMap (Polynomial k) E)
  (IsFractionRing.injective ..)
 obtain⟨D,hD,τ⟩:=Swell.nm8P (fam:=fam) ρ h lo (by omega)
 have hs:Fits fam 132023:=fun z hz=>(h.degree z hz).trans hd
 obtain⟨R,src,hit⟩:=entryPoint (E:=E) ρ fam hs hn.symm τ move
 let f:=fam
 have fit:=hs
 have τ':=τ
 have inlet:Inlet ρ f R E:=⟨src.seed,fit,src.table⟩
 obtain⟨q⟩:=src.table
 obtain⟨H,rich,cap,high,pick⟩:=src.seed.start_max q hit
 rcases routes cap high with hg|hg|hg|hg
 · have hlo:5≤Raw.index H:=by
    by_cases h5:5≤Raw.index H
    · exact h5
    exfalso
    have hdegH:H.totalDegree≤17:=by unfold garden at hg;omega
    have h5':=Inlet.beyond_four src fit rich pick (fun {S₀ Q} hS₀ hQ h5Q h12Q hlimQ=>by
     have safeQ:=of_decide_eq_true (limits_sound entryGuard (hQ.possible (W:=broad) hS₀ hlimQ))
     have hQR:Excess f (fieldJet E ρ f) R 1 Q primary:=
      (show Excess f (fieldJet E ρ f) S₀ 1 Q primary from
       ⟨hQ.toAtom,by simpa using hQ.divides,by rw[sites_one];exact hQ.large⟩).return_to
       src.seed (one_dvd _) q.toSetup hQ safeQ
     exact hQ.large.not_ge (pick.1 Q hQR.toAtom ⟨h12Q,hlimQ⟩ (by unfold priority;omega))) hg
    omega
   have hh:First f (fieldJet E ρ f) R H:=⟨rich,cap,fun h=>False.elim (by omega)⟩
   exact inside ⟨f,D,_,R,H,by omega,τ',src,fit,hh,pick,hlo,high,reduce_pairs hg hlo⟩
 · exact rich.reject q src.seed (graph_sound hg)
 · exact inlet.grid_reject rich hg le_rfl fit
 · exact reject_boostedBox src fit rich hg
def PrimeExclusion:Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:Banner.Axis baseK} {R G:Form baseK},
  Swell.Trace embedK f D S→Inlet embedK f R extK→ PrimeCase f (sitesK f) R G→False
abbrev Transfer:=LightTransfer embedK extK
def PrimeBelow(m:ℕ):Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:Banner.Axis baseK} {R G:Form baseK},
  D.natDegree≤ m→ Swell.Trace embedK f D S→Inlet embedK f R extK →
   PrimeCase f (sitesK f) R G→False
theorem lowerBelow{m:ℕ}(hm₀:m≤952)(move:Transfer)(close:PrimeBelow m):
  GoalPacket7101.ExcludeAt 264940000000000000 1 m:=by
 apply lowBelow hm₀ move
 rintro ⟨f,D,S,R,H,hd,τ,src,fit,first,pick,lo,hi,hg⟩
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 obtain⟨G,hh⟩:=settle src fit τ first pick hg
 have g:Inlet embedK f R extK:=⟨src.seed,fit,src.table⟩
 exact close hd τ g hh
theorem lower(move:Transfer)(close:PrimeExclusion):
  GoalPacket7101.ExcludeAt 264940000000000000 1 952:=
 lowerBelow le_rfl move (fun _ τ g hh=>close τ g hh)
end Peak7114Low
end
end
