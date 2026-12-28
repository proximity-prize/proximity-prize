import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85AnyGAux70
import ProximityPrize.SubmissionBinaryLower.Rates85LLPrice69
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_big_01
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_range_01
import ProximityPrize.SubmissionBinaryLower.Rates85LocalJointG256Price72D
import ProximityPrize.SubmissionBinaryLower.Rates85LocalJointG256Price72E
import ProximityPrize.SubmissionBinaryLower.Rates85LongDueArc70
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreJoin60
import ProximityPrize.SubmissionBinaryLower.Rates85StationaryE256Bound64
import ProximityPrize.SubmissionBinaryLower.Rates85TEdgeCost4x70
import ProximityPrize.SubmissionBinaryLower.Rates85TLongLow69
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower
open W75
open Lean (RArray)
noncomputable section
namespace uga.Frame
open FQ RationalRows
open ube.ubf
private theorem _l0 {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false false=true) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0 hc h
private theorem _lC {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false false=true) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfC hc h
private abbrev T0 (g:ℤ) (z:wb9) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem XjK (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):F943 z:=
 let d:Line53:=⟨0x34981ecc05449c,0x7d0a667ae65a8,-0x7d0a667ae65a80,8675854391027740,8922049285817636,-0x3e85333d732d40,-5714229980198796,0,822823355635462,0x2edc8cdba5c178,0,0x3ebfffd0f8310,-0xf1a6347a4e5de,0,0x976627389331,324481758394654,435305513273248⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAYc (P:=512) (by decide))⟩)
theorem Vnp (z:wb9) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0<=T0 1024 z d):VtT z:=
 let d:Line53:=⟨0x34981ecc05449c,0x7d0a667ae65a8,-0x7d0a667ae65a80,8675854391027740,8922049285817636,-0x3e85333d732d40,-5714229980198796,0,822823355635462,0x2edc8cdba5c178,0,0x3ebfffd0f8310,-0xf1a6347a4e5de,0,0x976627389331,324481758394654,435305513273248⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAYc (P:=1024) (by decide))⟩)
theorem VVQ (z:wb9) (pay:∀ (d:Line53),ub6 .p 2048 d -> 0<=T0 2048 z d):F945 z:=
 let d:Line53:=⟨0x34981ecc05449c,0x7d0a667ae65a8,-0x7d0a667ae65a80,8675854391027740,8922049285817636,-0x3e85333d732d40,-5714229980198796,0,822823355635462,0x2edc8cdba5c178,0,0x3ebfffd0f8310,-0xf1a6347a4e5de,0,0x976627389331,324481758394654,435305513273248⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAYc (P:=2048) (by decide))⟩)
theorem VMb (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C -> 0<=T0 64 z d+C*z.mix):F946 z:=
 let d:Line53:=⟨0x8ef501d5788f80,0x8294955cb97900,-0xb9aa2df7394100,0x29905042d58eb8,0x5702072e2535a8,-0x80925770fac460,-8420269020854536,0,0x530d75c975bbe,0xb9aa2df7394100,536635443226304,781621189047008,-0x2e20daeaa8e1d8,0,0x46bef0dff2f87,0,0⟩
 _lC 4 d 0x4bd851dc75b4a (by decide +kernel) (pay d 0x4bd851dc75b4a ⟨by decide,by decide,by decide,uBRo⟩)
theorem XiO (z:wb9) (pay:∀ (d:Line53),ub6 .p 16 d -> 0<=T0 16 z d):F947 z:=
 let d:Line53:=⟨0x3ce32ca084b880,0x3ce32ca084b880,-0x7c3a37a8dadf20,8836134430600312,9516582896591376,-0x4133b2fcf34e88,-6563618171424280,0,0x6d016c80b9b10,0x4584395961e490,0,0,-0xf8af788791f5a,0,0xca7682561a45,488367496711020,336562757531819⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBSf⟩)
theorem uyu (z:wb9) (pay:∀ (d:Line53),ub6 .g 512 d -> 0<=T0 512 z d):F948 z:=
 let d:Line53:=⟨0x17e03f0901b9000,0,-0x42e5d26dc39e800,0xec7706078a9208,84081360998916600,-0x2172e936e1cf400,-0x918cea8890fdf8,0,0x996e9acd2966b,74777351141520384,0,0x4c95516f00b200,-0x9e03ac27adaec6,0,0xf606159aff08a,0,0xabf978bfaa98c⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBR9⟩)
theorem zUX (z:wb9) (pay:∀ (d:Line53),ub6 .g 1024 d -> 0<=T0 1024 z d):zM4 z:=
 let d:Line53:=⟨0x1d12b16f66bcb800,0x1d12b16f66bcb800,-0x51db202b8b5d7800,0x11f65f4417a29734,0x16f730d1ae0c24cc,-0x28ed9015c5aebc00,-0xb1c522b4f1a20cc,0,0xc1572fc7e34c58,0x12c7851f1ffa7800,0,0,-0xc23377d9bc5d43c,0,83740001551829165,0,0xd505aea3faf748⟩
 _l0 4 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBRw⟩)
theorem uAzH (z:wb9) (pay:∀ (d:Line53),ub6 .a 256 d -> 0<=T0 256 z d):F950 z:=
 let d:Line53:=⟨0x12734975b9b1c800,0,-0x3d42f96142f15a00,0xf75a4eb3c2fba10,0xf2bd7c56548f2f0,-0xc80571364a6b900,-0x2fda48a7d820df0,0,0x9746ac17f308b41,0,0,0x617199d73e37280,-0xe69dceb5cd2ae62,0x489f4451fd85c5c,0xc45318996ca9d4,0,0xc1a8b62ff964ba⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBQk⟩)
theorem uwz (z:wb9) (pay:∀ (d:Line53),ub6 .g 1024 d -> 0<=T0 1024 z d):F951 z:=
 let d:Line53:=⟨0x19faaaf40790d800,0,-0x48e0fc32a9905800,0x101149e59988beb0,0x145f3433bb3f6d50,-0x24707e1954c82c00,-0x9e9610e6e081950,0,0xa92e262af7553d,0x10fc1e14972b7800,0,0x53ae992a69baa00,-0xac36b19b339bed0,0,73755347806292022,0,0xbdf2ed63c630d0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBRv⟩)
theorem jUo (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0<=T0 32 z d+C*z.mix):xIR z:=
 let d:Line53:=⟨0xaa7c87478c183539cef9e80,0xaa7c87478c183539cef9e80,-0x130ef7def07d06b6a9b24580,0x1ef6854f122e59487db2b10,0x798139a871b9dc6ccfdf7b0,-0x9877bef783e835b54d922c0,-0x26c1a379795723e257197b0,0,0x113a3cf0e0ad503645f30d0,0x130ef7def07d06b6a9b24580,0x4232de8bf9e893a1fa3800,0x61865eb75b98ebc7c53280,-0x391784818cf7edf3a2481e0,0,0x474bbd3b590f5a6bdb8e68,0x26a4f3d52885ee4e3a917,0x450127b77ea0ed6dc85de3⟩
 _lC 2 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBRk⟩)
theorem uAzI (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):F953 z:=
 let d:Line53:=⟨0x15f5729e68d8c94c9f2f4e00,0x1ad864dbdd8a956c5b8e8660,-0x7290074610306e51facddc00,0x157034739939a3032d82480c,0x23d7cf2f6ede9425cfe4a5f4,-0x394803a308183728fd66ee00,-0x853e2acf9f264971ad05f4,0,0xfe92289779a1a7828c545a0,0x7c4d536e1a00c01e19d7400,0x15334ff9e43f151f8d92a80,0x3446a4d56abf45271408780,-0x2104c16e7a9536ed855c3da0,0x7fec4584830ab9337b59aac,0x22383dec355f2078d95f3d3,0x17ded0792ebeb4a6bea23e2,0x15520b9615d71edde9e4472⟩
 _l0 4 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBQg⟩)
theorem xUM (z:wb9) (pay:∀ (d:Line53),ub6 .g 1024 d -> 0<=T0 1024 z d):F954 z:=
 let d:Line53:=⟨0x1fc664c5018dde42d3724c000,0x1fc664c5018dde42d3724c000,-0x3d08b1958a3c9c71a1da84000,-0x2a34f285b4daab6ddd038190,0x310ada55a132e8111876a0190,-0x2e678b2d45e53d5a3aa668000,-0x2a34f285b4daab6ddd038190,0,0x222dd0919ab0e358dc975447,-0x4a4e92401295e7f4b0000,0x25b3250fb24729056a864000,0x382b170837db390c2384b000,-0x1a7f7a649bb32b3359e81cb54,0,0x2a6c8e706667949825bfab78,0x1b8f16f01e75276461791eb6,0x1310e819000dfda922f7f402⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBRg⟩)
theorem uAzJ (z:wb9) (pay:∀ (d:Line53),ub6 .g 256 d -> 0<=T0 256 z d):F955 z:=
 let d:Line53:=⟨0x7c47d03fdd028c7b20fa21800,0x7c47d03fdd028c7b20fa21800,-0xcdb11db83fd972d427231a400,0x36c3351499e9292b179c80008,0x5e8281231308ebf97caef31f8,-0x9545b637acf21524944b73200,-0x23ec3cd6dc9db4901ca1e4ff8,0,0x61a016b679137c32f0ae273dc,0x12a8b6c6f59e42a492896e6400,0x1156e65d1c1ecdce69ab3800,0x19cf53f4868c03436e354c00,-0x32a919ae2a496ce31cc7434ee,0,0x4c9b59b7286cf03f60c40434,0x33f6fea0f8d753237d16205,0x36eee079c23f689fbca8e357⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBRj⟩)
theorem uAzK (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):F956 z:=
 let d:Line53:=⟨0x1a2d9cce86681a0b5a015b0a00,0x1a2d9cce86681a0b5a015b0a00,-0x2dee81c823272ea273b93c5600,0xd0dcae3705edb1c9746f63214,0x9e97600a134bc34a295a7f8ec,-0x16f740e41193975139dc9e2b00,-0xd1fd1eb16093eeec2ba64d7ec,0x32af1538dd995d610499fb6a18,0x339922ef50b39c06e3ca45383,-0x2ed47c3af8d8107a90b800,0,-0x63c2fc7c80c87964f9219864b0,0x9e089e70c7d06b795193902,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBRJ⟩⟩)
theorem uCL8 (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):F957 z:=
 let d:Line53:=⟨0x127954e58b74e44344ca3427200,0x127954e58b74e44344ca3427200,-0x205cf5e457570d12ce76c7be000,0x93493354ca49c5e5db17c61a08,0x6f9e7bcdf06ea2b0989e77d5f8,-0x102e7af22bab8689673b63df000,-0x944c1b03ed047e4e718b7c57f8,0x1191937b08467fa0e1cff1c69b4,0x24632ec8d0a4a08089f87a2235,-0x1046b8ebfb2708012c79600,0,-0x13d9545d86ac93907057d1b7f20,0xde3b14584ce23f691adc0104,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBRI⟩⟩)
theorem uAzL (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):F958 z:=
 let d:Line53:=⟨0x2ef7a848aca794154e400ee73810,0x15450f6858d059194a4f50201000,-0x2533de7737018465e7b7bc705800,0xaa1de2b4111f36ccd289ff77ff8,0x7f811105a6ecec626b33e40ac08,-0x1299ef3b9b80c232f3dbde382c00,-0xaa3313d17be65ac7d26b0289008,0x5840e23fe26ff52422373b3a5656,0x2a6799c92625d90e979fbd84126,-0x517019649380f1fc60533c00,0,-0xab8e55180cf0769f98454173ca06,0x3fbc81fbde56fb363d93328e1,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBRH⟩⟩)
theorem uAgu (z:wb9) (pay:∀ (d:Line53),ub6 .a 256 d -> 0<=T0 256 z d):F959 z:=
 let d:Line53:=⟨0x73961bbb08e7183de7c7e3b13be00,0x73961bbb08e7183de7c7e3b13be00,-0x2eaa3821b4c06e24f9c3381ca8ec00,0x73961bbb08e7183de7c7e3b13be00,0x101bba5529d1c58e9e651dd340b800,-0x17551c10da6037127ce19c0e547600,0,0,0x335c883d0011f08738523b3bea00d,-0x7fa44fb4d56ed269f6bda04800,0xce2fb7754a7d13ee51db175cd600,0x13547932fefbb9de57ac8a30b4100,-0xe1c08f15d5fe8f1d8752644422724,0x239df1a8ebbd69962571bd626bf12,0x121bd9665c0b848734ec8515576cc,0x19741e9e05803c142b24aa3e2d980,0x525af3c20ff17478e858056e4776⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBQe⟩)
theorem xSu (z:wb9) (pay:∀ (d:Line53),ub6 .g 512 d -> 0<=T0 512 z d):jgb z:=
 let d:Line53:=⟨0x4a2057a2e98c891c56aa6c4e82c3800,0,-0xb14db2d4b8d521b8257d7d443f483000,-0x1df41b2e3861dc5b9203fa9e4594278,0x5a861b1d3ff0aea1cbdefe4c03fd5a78,-0x58a6d96a5c6a90dc12bebea21fa41800,-0x681472d121ee6577e8ae66ecc857a78,0,0xfb5006bab32ab169a47a10f64f9d1c34,0x11e872cc027990c7f239e02b0a0fda000,0x43370ff357db06a1d776797dc5f9800,0x6487900ad660839802a0737981c5e80,-0x310789461601dab44c5e928889a9f782,0,0x4eff45927f4b109ab9b80fef5245170,0x2f4628cd6bcea5a08d25d99d6c50521,0x244bab137547b7ff229f0a37732d927⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBRl⟩)
theorem uAgw (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C -> 0<=T0 64 z d+C*z.mix):F961 z:=
 let d:Line53:=⟨0x1086166aa122453535a827d8806b68440,0x1086166aa122453535a827d8806b68440,-0x17bea9f41b024313478432eab95cef540,0x4059cc6194c5c4bc2a063067eff45c4c,0xabdbb0721ba84708c7c3af9662fd30b4,-0xec357cd3b06e0bc4f1c9dffe52f18d00,0x78fe91969a9c5805cb744a190c709cc,0,0x4cfd4ac8fca1e7b2c1234dd6d822e55d,0x19fa1165f35c0184e1644d43646b5c780,0x65a14e0593cadac453c77c7097ea880,0x9406c51e6264adf16ee556a3fea9140,-0x997e17d42e8b451498f7ae839713ba66,0x27df361ae8b2ac43b5823ed138f9d80c,0x8e537b0ec1566371a0b7c985b3c9205,0,0x20693c1780d389e1a1ce702914c8994⟩
 _lC 2 d 0x6a533af26c8720b48eb0a783429a402 (by decide +kernel) (pay d 0x6a533af26c8720b48eb0a783429a402 ⟨by decide,by decide,by decide,uBRm⟩)
theorem jPX (z:wb9) (pay:∀ (d:Line53),ub6 .g 128 d -> 0<=T0 128 z d):jve z:=
 let d:Line53:=⟨0xd9be1978eb97a3cdf254616f01f0b570ef000,0xd9be1978eb97a3cdf254616f01f0b570ef000,-0xeee97864ad29f02ca2c7403d5b048e313f200,-0xa0ef2787a4b87e123e9c621c893419490698,0x8183aeaad0e07ff7754d6640761588ad2ff98,-0x7774bc325694f8165163a01ead8247189f900,-0xa0ef2787a4b87e123e9c621c893419490698,0,0x17f94ae34c662677ca2ef606da3e117750c4c,0xfb0240eb64eb4062be769afc69590a0cdaa00,0x60c64435be0a81b0dd7ad5f872a3dedcdc00,0x8f831c6cc9d27d6aa58911ac12bbbd678640,-0x40e609242cf41f5919694e00598dfd3f39da6,0,0x6855c189f0e353d2aec86eafdb98ac461d30,0x2e2a68aad84e3acced8a509e90dc7bb47d9f,0x359d9758476bc5fc73deb06129c468dc3001⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBRh⟩)
theorem uAzM (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=T0 256 z d+C*z.mix):F963 z:=
 let d:Line53:=⟨0xdf2e8e3a10777b18ca82438069314b6bf735b800,0xdf2e8e3a10777b18ca82438069314b6bf735b800,-0x2eb1a08d3625d6f8dd59a1860a6ec386e5e136000,0x72fb42e1e7725792384090ef3be3b85a6fc14410,0x10291c187c9bc6034b28c7b41179263dcbf486bf0,-0x1758d0469b12eb7c6eacd0c3053761c372f09b000,-0x120081b91f83ea9cccc2457244b385e8c28a3f0,0,0x343242c459f7a7e2621c97dfd74607bd62d8f91d,0x39af55a010ebc5ba5ef35286476cfa39f9c821e00,0xcdf4945693034e08b7cd1254c29f55fe8f4ca00,0x172b83e356f05f2dc7e0aba9891853463cebd200,-0xe345ec7d6280fc0f3ff4176403f11a0a94169218,0x234419d2cd982871648f35717f7e4c4dc54b583a,0x118a3253b2f207ca7e9451befef1fd0be5bb2d94,0x18ba7e7ae8170b08924044a407f2c03d0607f5da,0x6ed84bd97698cd7d10379b6ff8412eec82bb9a⟩
 _lC 2 d 0x544cdabf2c08eb469277866bbc5c6085fa1b130 (by decide +kernel) (pay d 0x544cdabf2c08eb469277866bbc5c6085fa1b130 ⟨by decide,by decide,by decide,uBRi⟩)
end uga.Frame
section
namespace ube.ubf
theorem zVS:Rules53 .p 64 ⟨24457023,24387787,-31596487,6087181,18032100,-24119141,-6382109,0,2127470,35769100,584934,948075,-8229111,0,349460,367137,954997⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,U,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.he.1
  have D:=h.q.hL
  have E:=h.q.hX
  have I:=h.limit
  have J:=h.q.hv.2
  have K:=h.bi
  have M:=h.q.hr
  have S:=h.pay.pos
  have f:=h.q.hi
  have YB:=h.q.he.2
  have YC:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,m,P,kz,YH,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨F,G,n,s⟩|⟨F,G,n,s,YI⟩|⟨F,G⟩|⟨F,G,n⟩|⟨F,G⟩|⟨F,G,n⟩|⟨F,G,n⟩|⟨F,G⟩:=cost
  obtain ⟨V,x⟩|⟨V,x⟩|⟨V,x,YE,YG⟩|⟨V,x,YE,YG⟩|⟨V,x,YE,YG⟩|⟨V,x,YE,YG⟩|⟨V,x,YE,YG⟩:=h.ucJ;exact Zju 24 YH F P m ue K G n S s V B f l;obtain O|O:=step53 i (0);obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zju 20 h.so F P m G n S U s B A K h.b0 l;exact Zbh 8 I R ya F P m G n S U s B A K h.b0 l;obtain R|R:=step53 k (-1);exact Zju 25 G n S YC s B h.so h.b0 uk o A M O R;exact ZfA 0 K G n S s B o J U F V M R O;exact Zlv 21 YE x F P K G n S s B o YB U V f
  exact Zlv 21 YE x F P K G n S s B o YB U V f;exact Zlv 21 YE x F P K G n S s B o YB U V f;exact Zlv 22 YE YG x F P K o S G n s B A U V;exact Zlv 23 YE YG h.so x F P o S G n s B U V A;exact Zju 26 kz F P m ue K G n S YC YI B f l;obtain V|⟨V,x⟩|V:=h.noGPay;exact Zbm 20 az V F P K D E S U G B um o C A;obtain O|⟨O,j⟩:=h.cash67;exact yk 6 V O;exact Zdq 27 K j D E h.pay.floor G av B m F P M J C A;obtain ⟨O,j⟩|⟨O,j⟩|⟨O,j,g,W⟩|⟨O,j,g,W⟩|⟨O,j,g,W⟩|⟨O,j,g,W⟩|⟨O,j,g,W⟩:=h.ucJ;obtain R|⟨R,YA⟩:=h.cash67
  exact yk 6 O R;exact Zbm 22 az YA V av m F P K D E G B C J A;exact Zlv 16 F V j K D E U G B I m o f uv l;obtain R|R|R|R|⟨R,YA⟩|R|R|R:=h.ucM;exact yk 8 O R;exact gk 0 j R;exact Zlv 24 P K W F hz.hw g m D E U G B A R l;obtain Q|Q:=ubS h.q.hp (by decide) (5);obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (10);exact Zbh 5 R F P I N ay K D E G B U O J C A;exact Zlv 25 R I F P Q K D E G B U O o C A;exact Zdq 12 K D E h.pay.floor az G B F P Q C U O J A;exact Zlv 17 o R K YA I P F D E G B C U O M
  exact Zdq 13 K D E R G F g P M B U O o C A;exact Zbm 2 R K D E G I B F P M U O o C A;exact Zbm 11 R K D E I G B F P M U O o C A;obtain R|R|R|⟨R,YA⟩|R|R|R:=h.zero67;exact yk 8 O R;exact gk 0 j R;obtain Q|Q|Q|Q|⟨Q,YD⟩|Q|Q|Q:=h.ucM;exact yk 8 O Q;exact gk 0 j Q;exact Zdq 10 W K R F P D E A C G B U O Q M;exact Zdq 8 W Q I F P K D E G B U O o C A;exact Zdq 15 K D E YD G B I F P M U O o C A;exact Zdq 7 W Q K D E G B U F P o O C A M;exact Zbm 2 Q K D E G I B F P M U O o C A
  exact Zbm 11 Q K D E I G B F P M U O o C A;obtain Q|Q|Q|Q|⟨Q,YD⟩|Q|Q|Q:=h.ucM;exact yk 8 O Q;exact gk 0 j Q;exact Zbm 1 R K YA F P D E m C G U O B Q M;exact Zdq 8 W Q I F P K D E G B U O o C A;exact Zdq 17 K D E Q U G B F P I J m A M l;exact Zlv 26 R Q K D E G B F P C J U O A M;exact Zbm 3 Q K D E G I B F P C M U O J A;exact Zbm 12 Q K D E I G B F P C M U O J A;exact Zdq 9 W R K D E G B F P C J U O A M;obtain Q|Q|Q|Q|⟨Q,YD⟩|Q|Q|Q:=h.ucM;exact yk 8 O Q;exact gk 0 j Q
  exact Zbm 10 R K W F P D E G m U O B re Q M;exact Zdq 8 W Q I F P K D E G B U O o C A;exact Zdq 17 K D E Q U G B F P I J m A M l;exact Zdq 6 W Q K D E G B F P C J U O A M;exact Zbm 3 Q K D E G I B F P C M U O J A;exact Zbm 12 Q K D E I G B F P C M U O J A;exact Zbm 14 R K D E I U G F P m l B C J A;obtain R|⟨R,YA⟩:=h.neg hz;exact Zdq 22 K D E W G F g P M B o C U O A;exact Zbh 6 K D E W U G B F m YB A f yn ya l R;obtain R|⟨R,YA,YJ,YQ,YP,YO⟩:=h.vCases;obtain Q|Q|Q|⟨Q,YD⟩|Q|Q|Q:=h.zero67;exact yk 8 O Q
  exact gk 0 j Q;obtain N|N|N|N|⟨N,d⟩|N|N|N:=h.ucM;exact yk 8 O N;exact gk 0 j N;exact Zbm 27 W K Q F P D E G B A U O C N M;obtain YF|YF:=ubS h.q.hp (by decide) (0);exact Zdq 18 K D E N G B I U F O P J A YF M;exact Zbm 24 W N I F P K D E G B U O J C A;exact Zdq 14 K D E d G B F P C I M U O J A;exact Zbm 23 W N K D E G B F P M U O C J A;exact Zbm 3 N K D E G I B F P C M U O J A;exact Zbm 12 N K D E I G B F P C M U O J A;obtain N|N|N|N|⟨N,d⟩|N|N|N:=h.ucM;exact yk 8 O N;exact gk 0 j N
  exact Zbm 26 W K YD F P D E G B re U O R N M;exact Zbm 0 Q N I F P K D E G B U O J C A;exact Zdq 14 K D E d G B F P C I M U O J A;exact Zbm 23 W N K D E G B F P M U O C J A;exact Zbm 3 N K D E G I B F P C M U O J A;exact Zbm 12 N K D E I G B F P C M U O J A;exact Zbm 25 W Q K D E G B F P M U O C J A;obtain N|N|N|N|⟨N,d⟩|N|N|N:=h.ucM;exact yk 8 O N;exact gk 0 j N;exact Zbm 8 Q K W F P D E G B re U O N M R;obtain YF|YF:=ubS h.q.hp (by decide) (0);exact Zdq 18 K D E N G B I U F O P J A YF M
  exact Zbm 6 Q K D E G I B U F O P YF C J A;exact Zdq 14 K D E d G B F P C I M U O J A;exact Zbm 23 W N K D E G B F P M U O C J A;exact Zbm 3 N K D E G I B F P C M U O J A;exact Zbm 12 N K D E I G B F P C M U O J A;obtain N|N:=step53 i (0);exact ZfC 0 re Q I F P hz.hw K D E G B U O R N;exact Zbm 13 Q K D E I G B F P C M U O J A;exact Zbm 17 V W F K D E YC G B f m C YA l R;obtain R|⟨R,YA⟩:=h.neg hz;obtain Q|Q|Q|⟨Q,YD⟩|Q|Q|Q:=h.zero67;exact yk 8 O Q;exact gk 0 j Q;obtain N|N|N|N|⟨N,d⟩|N|N|N:=h.ucM
  exact yk 8 O N;exact gk 0 j N;exact Zdq 5 W K Q F P D E G B A C U O N M;exact Zdq 2 W N I F P K D E G B U O J C A;exact Zlv 18 J N K d I P F D E G B re M U O;exact Zdq 0 W N K D E G B F P M U O o C A;exact Zbm 2 N K D E G I B F P M U O o C A;exact Zbm 11 N K D E I G B F P M U O o C A;obtain N|N|N|N|⟨N,d⟩|N|N|N:=h.ucM;exact yk 8 O N;exact gk 0 j N;exact Zdq 4 W K YD F P D E G B m re U O N M;exact Zlv 27 Q N I F P K D E G B U O o C A;exact Zdq 16 K D E d U G I F P m l B C J A
  exact Zdq 1 W N K D E U G B F P m l J C A;exact Zbm 4 N K D E U G I F P m l B C J A;exact Zbm 12 N K D E I G B F P C M U O J A;exact Zdq 3 W Q K D E U G B F P m l J C A;obtain N|N|N|N|⟨N,d⟩|N|N|N:=h.ucM;exact yk 8 O N;exact gk 0 j N;exact Zbm 9 Q K W F P D E m U O G B re N M;exact Zbm 5 Q N I F P K D E G B U O o C A;exact Zdq 16 K D E d U G I F P m l B C J A;exact Zdq 1 W N K D E U G B F P m l J C A;exact Zbm 4 N K D E U G I F P m l B C J A;exact Zbm 12 N K D E I G B F P C M U O J A
  exact Zbm 13 Q K D E I G B F P C M U O J A;obtain Q|⟨Q,YD,YN,YM,YL,YK⟩:=h.vCases;obtain N|N|N|⟨N,d⟩|N|N|N:=h.zero67;exact yk 8 O N;exact gk 0 j N;exact Zdq 20 K D E N G B I U F O re f M R Q;exact Zdq 19 K D E d I ue U O G B re F M R Q;exact Zbh 7 K N ue U O D E G B f F M yn ya R Q;exact Zbm 7 N K D E I ue U O G B re F M R Q;exact Zbm 15 N K D E I U G ue l B re F M R Q;exact Zdq 23 K D E W YC G F R B f m C YD Q l;obtain V|⟨V,x⟩|V:=h.noGPay;exact Zbm 21 az V F P K D E S U n B um o C A
  exact Zdq 11 K x D E h.pay.floor av n B m F P M o C A;exact Zlv 20 av V U az m F P K D E n B o C A;obtain V|⟨V,x⟩|V:=h.noGPay;exact Zaq 8 C F V az h.so hz.hw h.b0 J A;obtain O|⟨O,j⟩:=h.cash67;exact yk 6 V O;exact Zdq 26 K j D E h.pay.floor G av B m F P M J C A;obtain ⟨O,j⟩|⟨O,j⟩|⟨O,j,g,W⟩|⟨O,j,g,W⟩|⟨O,j,g,W⟩|⟨O,j,g,W⟩|⟨O,j,g,W⟩:=h.ucJ;exact Zlv 19 av j V az m F P K D E G B o C A;exact Zbm 16 F V j K D E U G B I m o f uv l;exact Zbm 19 V W I F P K D E G B U O o C A
  exact Zdq 25 K D E W U G F P I o m YB B A l;exact Zdq 21 K D E W G F g P M B o C U O A;exact Zbm 18 V W F K D E U G B I m o uv l f;exact Zdq 24 K D E W U F P G B I m o uv f l;obtain V|V:=ubS h.q.hp (by decide) (7);exact Zad 8 A F YH o V;exact Zju 23 uv U F uk kz o V K D S G n B f;exact Zju 22 uv U F uk YH kz o K D E S n B f;obtain V|V:=ubS h.q.hp (by decide) (15);exact Zai 7 A F YH o V;obtain O|⟨O,j⟩:=h.cash67;exact Zju 27 F G h.so kz o V D E S h.b0 B U O f;obtain R|⟨R,YA,YJ⟩:=h.fix;exact yk 6 O R
  exact Zju 21 h.so G F uk D h.b0 E S O B V YB f YA
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M P hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,m,n,W,Q,R,f,j,o,U,V,d,N,x⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hX
  have K:=h.q.he.1
  have O:=h.q.hL
  have S:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨E,A⟩|⟨E,A,J⟩|⟨E,A,J⟩|⟨E,A⟩:=ucN cost hp
  obtain D|D:=hf;exact Zmq 19 O I C B A h.so P Q f h.q.hK S N D F M;exact Ztq 4 E A h.so D O I C B R h.q.hv.1 N F S U V K M;obtain D|D:=hf;exact Zmq 20 A h.so O I C W J Q P D F S N K M;exact Ztq 5 A h.so D O I C B J R h.q.hv.1 N F S U V K M;obtain D|D:=hf;exact Zmq 15 E h.so I A C W J Q P D F S N K M;exact Zod 27 E R ef D A I C B J N P K S gr M F;exact Zhn 22 h.bi O I B h.pay.floor R A N E gr hw her Q P h.q.hv.2 F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S Q hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,U,W,f,s,o,ue,n,V,ay,x,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have N:=h.bi
  have R:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,K⟩|⟨F,K,O,P⟩|⟨F,K,O,P⟩|⟨F,K,O⟩:=eqn;obtain E|E:=nu;exact Ztp 11 E hk hs N hL hX A C K I f R D F n V B S;exact Zhn 27 N hL hX A U K hk hs W Q E D I B F S;obtain E|E:=nu;exact Ztp 12 E hk hs N K O A C P I f R D F n V B S;exact Ztr 0 N K O A U P hk hs W Q E D I B F S;obtain E|E:=nu;exact Ztp 13 E hk hs N K O A C P I f R D F n V B S;exact Ztr 1 N K O A U P hk hs W Q E D I B F S;obtain E|E:=nu
  exact Ztq 3 o lmu xmu E f s h.q.hs hs rv N A C O I J D B;obtain m|⟨m,d⟩:=uca nuq;exact Ztr 2 N F K A U O hk hs W Q E D I B m J;obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zmq 21 N F A K C s o hs rv Q O I B D J;exact Ztq 10 N F K A U O hk hs Q rv I o h.limit j V J D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact Ztp 14 F hk hs N lmu y xmu hX A C f R x D n V B J;obtain E|⟨E,g⟩:=uca nuq;exact Ztr 4 N lmu xmu A U y hk hs W Q F D x B E J;exact Zhn 20 h.q.hs xmu y s o hs F rv Q N E A C x J D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,l,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pos
  have C:=h.q.hv.1
  have D:=h.q.he.1
  have E:=h.q.hc
  have F:=h.q.hX
  have I:=h.q.hL
  have M:=h.q.hi
  have R:=high.w2
  have S:=h.bi
  have U:=h.b0
  have j:=h.so
  have n:=h.q.he.2
  have s:=h.q.hv.2
  have d:=h.pay.pole.1
  have YM:=high.w5
  have YQ:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,YA⟩|⟨J,YA⟩|⟨J,YA⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨K,N,V,YG⟩|⟨K,N,V⟩|⟨K,N,V⟩|⟨K,N⟩|⟨K,N,V,YG⟩|⟨K,N,V⟩|⟨K,N,V,_⟩|⟨K,N⟩:=one;exact Zaa 7 C YQ K A j s hw U hg;exact Zaa 14 C YQ K A j s hw U hg;exact Zhn 6 la l ie j av K A hw N F B V E U hg C;obtain P|P:=ubS h.q.hp (by decide) (28);exact Zou 0 K la A P I F B d N E av s U un C hg;exact Zou 1 K l av A j I F B J N E U ie P D M;obtain P|P:=ubS h.q.hp (by decide) (25);exact Zou 4 K la ie A P N V B d YG E av un C U hg
  obtain O|⟨O,x,YJ,YF,YO,YS⟩:=h.vCases;obtain ⟨Q,W⟩|Q|⟨Q,W,YB,g⟩|⟨Q,W,YB,g⟩:=h.ueM high;obtain f|⟨f,YN,Yf,Ys,Yo⟩:=h.uCases;obtain m|m:=ubS h.modT (by decide) (0);exact Zac 2 Q m f;exact Zmq 16 K j N V B YG m E U J M P O f D;exact Zou 3 K j A N V B YG Q E M O D U um hg Yf;obtain f|⟨f,YN⟩:=h.cash67;exact Zhn 25 S N V B YG K E l f A Q M J O P D;obtain m|⟨m,YW,YU,YP,Z64⟩:=h.uCases;exact Zhn 26 S N V B YG f K E A Q m M J O P D;exact yk 9 Q YU;exact Zou 2 K j A N V B YG E M O l Q D U hg W
  exact Zou 14 A h.pay.floor YB K j N V YG E l Q s U n C hg;exact Zhn 24 S N V B d YG K E A P ie O x YS J M;obtain P|P:=ubS h.q.hp (by decide) (22);obtain O|⟨O,x⟩:=h.cash67;obtain Q|Q:=step53 i (0);exact Zou 6 K la A P I N B l V E av C U un Q hg;obtain f|f:=ubS h.q.hp (by decide) (21);exact Zah 23 n K j U A f s YQ C hg;exact Zmq 17 K j I N B V E U l J O f ie C Q;obtain Q|Q:=ubS h.modT (by decide) (0);exact Zue 1 n K j U A P s av hg Q O C;obtain f|f:=ubS h.q.hp (by decide) (21)
  exact Zah 23 n K j U A f s YQ C hg;obtain m|m:=step53 i (0);exact Zou 5 K la A P I N B V Q E av C U un m hg;exact Zou 7 K Q av A j I N B J V E U f ie C m;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain Q|⟨Q,W⟩:=h.cash67;exact Ztq 7 S I N B V K E l Q A ie P D O ay J M;exact Ztq 9 S I W B N V E av K ie A P D O ay M J;obtain Q|⟨Q,W⟩:=h.cash67;exact Ztq 0 K j A I N B V E ie M l Q D U O ya hg;obtain f|⟨f,YN,Yf,Ys,Yo⟩:=h.uCases;obtain m|m:=ubS h.modT (by decide) (0)
  exact Zac 2 Q m f;exact Zmq 18 K j I N B V m E U J ie P D f M;obtain m|m:=ubS h.q.hp (by decide) (23);exact Zhn 3 ie j K A m I N B V Q E U uv Yf C hg;exact Zou 8 K W A j I B N V E M uv C U J m D;obtain P|⟨P,YE⟩:=h.cash67;obtain O|⟨O,x,YJ,YF,YO,YS⟩:=h.vCases;obtain ⟨Q,W⟩|⟨Q,W,YB,g⟩|⟨Q,W,YB,g⟩|⟨Q,W,YB,g,YR⟩|⟨Q,W,YB,g,YR⟩:=h.ubv high;exact yk 8 P Q;obtain f|f:=ubS h.q.hp (by decide) (21);exact Zhn 10 W S g A K R ie f F N V E l P C J;exact Zou 20 A g K W S F N V E l P M f D O J
  exact Zhn 13 YM g K A lm S N F V E W n l P J O;exact Zhn 16 W g K A lm S N F V E l P ie D C J;exact Zhn 16 W g K A lm S N F V E l P ie D C J;exact Zou 13 A h.pay.floor K R S N F d V E ie M x J YS O;obtain O|O:=ubS h.q.hp (by decide) (21);exact Zou 26 lm S YE h.pay.floor av K A R ie O N F V E J C;exact Zhn 5 uv YE h.pay.floor av K A lm O ie S F N V E M J;obtain ⟨P,YE⟩|P:=se J K;simp only at YE;obtain O|⟨O,x,YJ,YF,YO,YS⟩:=h.vCases
  obtain ⟨Q,W⟩|⟨Q,W,YB,g⟩|⟨Q,W,YB,g⟩|⟨Q,W,YB,g,YR⟩|⟨Q,W,YB,g,YR⟩:=h.ubv high;obtain f|⟨f,YN⟩:=h.cash67;exact yk 6 Q f;obtain m|m:=ubS h.q.hp (by decide) (21);exact Zou 27 lm S YN h.pay.floor av K A R ie m I F N E J C;obtain YC|⟨YC,Yq,Ym,Yl,Yg⟩:=h.uCases;exact Ztr 3 S YN I F h.pay.floor N E K A lm ie m YC D J O;obtain YH|YH:=ubS h.q.hp (by decide) (22);obtain YI|YI:=ubS h.modT (by decide) (53);exact Zhn 4 ie S YN K lm YH A I F N YI E um Ym J O
  exact Zou 25 lm S h.pay.floor ie YH K A I F N YI E Ym um J O;exact Zhn 23 S I F YN h.pay.floor A N E K YM ie um YH D J O;obtain f|f:=ubS h.q.hp (by decide) (20);exact Zaj 6 n lm f s C YQ hg;obtain m|m:=step53 i (0);obtain YC|YC:=ubS h.q.hp (by decide) (21);exact Ztq 2 A g K YB YC S I F N E l Q C hg yn ya m;exact Zou 21 A g K W I F N E l Q S U YC D O J;obtain YC|YC:=step53 p (478);exact Zou 22 A g K W S I F N E l Q YC n s C J;exact Zou 18 A K W S I F N YC E f ie s l Q J m
  obtain f|f:=ubS h.q.hp (by decide) (21);obtain m|m:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YC|YC:=ubS h.q.hp (by decide) (20);exact Zaj 25 n s W lm YC YQ hg;obtain YH|YH:=step53 i (0);obtain YI|YI:=step53 e (0);exact Zap 0 M lm YB R W hg f YI;obtain YT|YT:=step53 k (69);exact Zak 4 A K lm YI J YH YT;exact Zhn 21 g A P f n I F N E J l Q S U YT O;exact gk 8 n W O YH;exact ZaB 19 n lm W O f m ya hg;obtain ⟨m,YW⟩|m|⟨m,YW,YU,YP⟩|⟨m,YW,YU,YP⟩:=h.ueM high;exact yk 8 Q m
  exact ZaC 12 M W YB A f J O m;exact Zou 19 A YP K YU S I F N E l Q f W M J O;obtain YC|YC:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Ztq 8 S I F YP N E l K Q A YC ay f W O M J;obtain YH|YH:=step53 i (0);obtain YI|YI:=ubS h.q.hp (by decide) (22);exact Ztq 6 YM YP K A YI S I F N E l Q YC ya J O YH;exact Zhn 7 I F YP N E A K YM YI W S U l Q J O;exact gk 8 n W O YH;exact Zhn 17 W g K A lm S I F N E l Q ie D C J;exact Zhn 17 W g K A lm S I F N E l Q ie D C J
  obtain ⟨Q,W⟩|⟨Q,W,YB,g⟩|⟨Q,W,YB,g⟩|⟨Q,W,YB,g,YR⟩|⟨Q,W,YB,g,YR⟩:=h.ubv high;exact yk 8 YO Q;exact Zou 23 A g K R S I F d N E x ie M YS J O;exact Zag 9 n YB R M x O;exact Zad 0 ie R W x O;exact Zad 0 ie R W x O;obtain ⟨O,x⟩|⟨O,x,YJ,YF⟩|⟨O,x,YJ,YF⟩|⟨O,x,YJ,YF,YO⟩|⟨O,x,YJ,YF,YO⟩:=h.ubv high;exact Ztr 5 R x h.pay.floor av P A lm S I F ie M N E D J;exact Zhn 8 x YF P A R S I F M N E l O D C J;exact Ztr 7 R YF A P YM S I F N E ie M uv l O J;exact Zhn 18 x YF P A lm S I F N E l O ie D C J
  exact Zhn 18 x YF P A lm S I F N E l O ie D C J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain o|⟨o,YD⟩|o:=hb2 J;exact Zhn 2 j o la A l av I F B y YA ie C D U J;exact Zhn 0 j o la A l av F YD B y YA ie C D U J;obtain ⟨P,YE⟩|⟨P,YE,YV,YL⟩|⟨P,YE,YV,YL⟩|⟨P,YE,YV,YL,Yn⟩|⟨P,YE,YV,YL,Yn⟩:=h.ubv high;exact Ztr 6 R YE h.pay.floor av o A lm S I F ie M y D YA J;exact Zhn 9 YE YL o A R S I F M y YA l P D C J;exact Ztr 8 R YL A o YM S I F y ie M YA uv l P J;exact Zhn 19 YE YL o A lm S I F y YA l P ie D C J
  exact Zhn 19 YE YL o A lm S I F y YA l P ie D C J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain o|⟨o,YD,YK⟩|o:=hb3 J;obtain P|P:=ubS h.q.hp (by decide) (67);exact Zhn 11 o la ie A P I F B l y cm av un C U J;exact Zhn 12 o l av A j I F cm J B y U ie P D M;obtain P|⟨P,YE⟩:=h.cash67;obtain ⟨O,x⟩|⟨O,x,YJ,YF⟩|⟨O,x,YJ,YF⟩|⟨O,x,YJ,YF,YO⟩|⟨O,x,YJ,YF,YO⟩:=h.ubv high;exact yk 8 P O;exact Zou 17 A x o R S YD B YK y cm l P J D M C;exact Zou 11 o YJ A la j x YD YK B y M cm l P U J;exact Zou 12 A lm x o j ie YD YK B y cm l P U J C
  exact Zou 12 A lm x o j ie YD YK B y cm l P U J C;obtain O|O:=ubS h.modT (by decide) (0);exact Zou 9 o j A YD YK B y M cm D av C U J O P;exact Zou 10 o j R lm av YD YK B cm J y O U M un D;exact Ztr 9 R S h.pay.floor o A lm av ie l I F d y D cm J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain ⟨o,YD⟩|⟨o,YD,YK,Yj⟩|⟨o,YD,YK,Yj⟩|⟨o,YD,YK,Yj,Yd⟩|⟨o,YD,YK,Yj,Yd⟩:=h.ubv high;exact Zhn 1 j la av R A lm I F B cm y o YA M U D;obtain P|⟨P,YE,YV,YL,Yn,Yx⟩:=h.vCases;exact Ztq 1 A j R I F B cm y YA U yn ya M l o D C;exact Zou 15 A j R I F B d cm y YA U YE ie Yx M P;exact Zou 16 A la R lm av YD I F B cm YA y l o U M;exact Zhn 14 YD j A lm I F B cm y ie M YA U l o D;obtain P|P:=ubV hb0 (by decide) (26)
  exact Zou 24 lm A YD P j I F ie M B y U YA l o D;exact Zhn 15 YD P j A lm cm I F B y U ie M l o D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zTM (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):qiT z:=by
 have h:=pay ⟨24457023,24387787,-31596487,6087181,18032100,-24119141,-6382109,0,2127470,35769100,584934,948075,-8229111,0,349460,367137,954997⟩ ⟨by decide,by decide,by decide,zVS⟩
 dsimp only [qiT,holds,coords,qke,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zrS:JRulesB72 .d .psi 128 ⟨97895237,97895237,-95070155,23249651,53943446,-77192957,-14188745,0,2108343,140025908,1409826,19877320,-31763082,0,3022263,57921,1000774⟩ 1748902 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have C:=h.q.hc
  have E:=h.q.hL
  have F:=h.q.hX
  have I:=h.q.hi
  have J:=h.q.he.1
  have K:=h.limit
  have M:=h.q.hr
  have R:=h.pay.pos
  have U:=h.q.he.2
  have l:=h.pay.pole.1
  have YG:=h.so
  have YH:=h.b0
  have YI:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,V,O,kz,YF,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨D,G,s,o⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩:=cost
  obtain ⟨g,N,YC,YB⟩|⟨g,N,YC,YB,YJ⟩:=uqn (mix) D (by decide);obtain ⟨Q,n⟩|⟨Q,n⟩|⟨Q,n,YA,YE⟩|⟨Q,n,YA,YE⟩|⟨Q,n,YA,YE⟩|⟨Q,n,YA,YE⟩|⟨Q,n,YA,YE⟩:=h.ucJ;exact Zqb 0 YH YG D O V ue s o R YB C G x I Q A;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zqb 5 h.q.hK D O V s o R YB C G m A I B x;exact Zgj 2 K S ya D O V s o R YB C G m A I B x;obtain S|S:=ubS h.q.hp (by decide) (0);exact Zab 21 U YA S D n;exact Zqh 26 YG Q m D kz ez S s o C R YB G YH A I
  exact Zdy 24 D Q m n YA O s o R YB C G ez U A I;exact Zdy 24 D Q m n YA O s o R YB C G ez U A I;exact Zho 19 Q YA m YE n D O s o YB C G B I U A;exact Zho 20 Q YA m YE n D O s o YB C G U I B A;obtain Q|⟨Q,n⟩|Q:=h.noGPay;exact Zqh 27 YF D O V ue s o R YJ C G x I l A;exact Zqb 1 YH YG D O V ue s o R YJ C G x I Q A;exact Zqb 6 h.q.hs D O V s o R YJ C G l A I B x;obtain ⟨g,N⟩|⟨g,N,YC⟩:=uhz (mix) D (by decide);obtain Q|⟨Q,n⟩|Q:=h.noGPay;exact Zae 8 J D Q az YG hz.hw YH YI B
  exact Zdy 27 ez n h.pay.floor av V D O hz.hw F G N C E M A B;obtain ⟨S,j⟩|⟨S,j⟩|⟨S,j,d,f⟩|⟨S,j,d,f⟩|⟨S,j,d,f⟩|⟨S,j,d,f⟩|⟨S,j,d,f⟩:=h.ucJ;exact Zho 2 O j Q az D hz.hw ez V F G C N E A B x;exact Zdy 25 D Q j F G N C E K V ez U m A I x;obtain P|P|P|⟨P,YD⟩|P|P|P:=h.zero67;exact yk 8 S P;exact gk 0 j P;exact Zho 27 S m F G f N C E D O J K I M A B;exact Zho 11 F G YD N C E K D O V I m x B M A;exact Zho 21 S P f m F G N C E D O J I M A B;exact Zho 23 S m F P G N C E D O re B K I M A
  exact Zho 24 S m F P G N C E D O J K I B M A;obtain P|P|P|⟨P,YD⟩|P|P|P:=h.zero67;exact yk 8 S P;exact gk 0 j P;exact Zho 26 S m F G P N C E K D O I M A J B;exact Zho 13 F G YD N C E K D O I V J m A B x;exact Zho 17 f P F G N C E D O I V J m A x B;obtain W|W:=step53 p (598);exact Zho 7 P K D O F W G C N E m A V J B x;exact Zqb 3 J D O V F G N W C E m A I B x;exact Zho 24 S m F P G N C E D O J K I B M A;exact Zgj 0 yn ya f D d O ue re F G N C E m x B A;obtain P|⟨P,YD,YO,YN,YM,YL⟩:=h.vCases
  obtain W|W|W|⟨W,YK⟩|W|W|W:=h.zero67;exact yk 8 S W;exact gk 0 j W;exact Zho 26 S m F G W N C E K D O I M A J B;exact Zho 4 ue YK K O hz.hw D F G N C E P M m x A;exact Zho 6 ue f W D O hz.hw F G N C E M m x P A;exact Zho 5 ue W K O hz.hw D F G N C E P M m x A;exact Zho 24 S m F W G N C E D O J K I B M A;exact Zho 15 Q f D F G N C E l A V J YD I x P;obtain P|P|P|⟨P,YD⟩|P|P|P:=h.zero67;exact yk 8 S P;exact gk 0 j P;exact Zho 26 S m F G P N C E K D O I M A J B;exact Zho 12 F G YD N C E K D O ue I B m x M A
  obtain W|W:=step53 a (0);exact Zho 14 F G f N C E D O ue re m A M av W x;exact Zqc 0 S f m P D O F G C E N M W J A B;exact Zho 8 F P G N C E D O ue m x K I B M A;obtain W|W:=step53 p (601);exact Zho 22 S P m K D O F W G C N E J A B M;exact Zqb 2 M D O V ue F G N W C E I m A x;obtain Q|⟨Q,n⟩|Q:=h.noGPay;exact Zae 8 J D Q az YG hz.hw YH YI B;exact Zho 0 ez n h.pay.floor av V D O hz.hw F G YC C E M A B;exact Zho 18 hz.hw Q az D O ez V F G YC C E x l A B
  obtain ⟨g,N⟩:=ugc (mix) D (by decide);obtain Q|⟨Q,n⟩|Q:=h.noGPay;exact Zae 13 J D Q az YG hz.hw YH YI B;exact Zho 1 ez n h.pay.floor av V D O hz.hw F G N C E M A B;obtain ⟨S,j⟩|⟨S,j⟩|⟨S,j,d,f⟩|⟨S,j,d,f⟩|⟨S,j,d,f⟩|⟨S,j,d,f⟩|⟨S,j,d,f⟩:=h.ucJ;exact Zho 3 O j Q az D hz.hw ez V F G C N E A B x;exact Zdy 26 D Q j F G N C E K V ez U m A I x;exact Zho 25 S m F G f N C E D O J K I M A B;exact Zho 10 F G f N C E D K O V U I B m A x;exact Zgj 1 yn ya f D d O ue re F G N C E m x B A
  exact Zho 16 Q f D F G N C E K V ez U m A x I;exact Zho 9 F G f N C E D O K V ez U m A I x
  obtain ⟨g,N⟩:=ugT (mix) D (by decide);exact Zqb 4 J rb D O V F G N C E m um A YI B;obtain ⟨g,N,YC⟩|⟨g,N,YC⟩|⟨g,N⟩:=uqo (mix) D (by decide);obtain Q|Q:=ubS h.q.hp (by decide) (15);exact Zai 1 B D YF ez Q;exact Zqb 7 uk g m G YG kz ez Q N R YC C E YH A I;exact Zqb 8 uk m F G R YC C E D YF kz ez A U I;obtain Q|Q:=ubS h.q.hp (by decide) (31);exact Zai 8 B g YF ez Q;exact Zqh 25 YG uk m G N YF kz ez Q F R C E YH A I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 m V hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,d,U,l,j,uk,ur,ue,s,x,ay,S,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have D:=h.q.hi
  have E:=h.q.hX
  have F:=h.q.hL
  have K:=h.pay.pole.1
  have M:=h.q.he.1
  have W:=h.so
  have f:=h.b0
  have n:=h.q.hv.2
  have g:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside m hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨C,I⟩|⟨C,I⟩|⟨C,I,P⟩|⟨C,I,P⟩|⟨C,I⟩:=cost
  obtain ⟨R,N⟩|⟨R,N,O⟩:=ulh (ucN mix hp) C (by decide);obtain J|J:=hf;exact Zqk 18 E I N h.pay.floor B j U K F S V h.q.he.2 A h.q.hK J m D;obtain Q|Q:=ubS h.q.hp (by decide) (76);exact Zov 4 j V U I N W C J Q E B S F A f g s x m;exact Zov 6 j U E I B S N F W V J Q f m A s x M D;obtain J|J:=hf;exact ZhW 24 d R I W U E B S O F V M f A J D m;exact Zov 7 C I W J E B F S O j g f K s x A D m M
  obtain ⟨R,N,O⟩:=uet (ucN mix hp) C (by decide);obtain J|J:=hf;exact ZhW 22 l C W U E I B S O F V M f A J D m;obtain Q|Q:=h.far1 m more C;obtain o|o:=ubS h.q.hp (by decide) (70);exact Zov 5 j V U W C J o Q I B S O F A f g s x m;exact Zov 2 j C U S W J Q I B O F f s x A V o M D;exact Zov 1 j C U W J E I B S O F V A D f s x Q M;obtain ⟨R,N,O⟩|⟨R,N⟩:=umh (ucN mix hp) C (by decide);obtain J|J:=hf;exact ZhW 25 d C P W U E B S O N V M f A J D m;exact Zqk 14 j C J P W U E B O S N f V M gr m A D
  exact Zqk 22 E P h.pay.floor j N F U K S R gr hw her V n A D
  obtain ⟨R,N⟩:=uqh (ucN mix hp) C (by decide);obtain J|J:=ubS h.q.hp (by decide) (77);exact Zqk 20 E P h.pay.floor j N F U K S C gr hw her V n A D;exact Zqk 21 E P h.pay.floor j N F U K S C gr hw J V n A D
  obtain ⟨R,N⟩:=uqi (ucN mix hp) C (by decide);exact Zqk 19 E I h.pay.floor j N F U K S C gr hw her V n A D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev Q S hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,x,m,V,s,j,g,n,d,W,f,ay,o,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have D:=h.pay.pole.1
  have F:=h.q.hi
  have I:=h.q.hc
  have K:=h.so
  have N:=h.b0
  have O:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain J|J:=h.step Q
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 J;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain E|E:=nu;obtain P|P:=ubS h.q.hp (by decide) (66);exact Zud 2 h.q.he.2 wx0 E hs P h.q.hv.2 h.q.ha O Q;exact Zqe 0 j E K hs V hX wx1 I B wx3 S hL wx0 N A F W f Q C;exact Zhp 1 m V hX K hs wx1 I B wx3 hL S C N A E wx0 F Q
  obtain E|E:=nu;exact Zqe 1 hs K E wx2 B wx3 I wx1 wx7 j O N wx0 D W f A F Q C;exact Zhp 2 m V wx2 K hs wx3 I B wx7 wx1 S C N A E wx0 F Q;obtain E|E:=nu;exact Zqe 2 hs K E wx2 B wx3 I wx1 wx7 j O N wx0 D W f A F Q C;obtain P|P:=step53 k (21);exact Zhp 0 m hk V K S E wx2 wx3 B wx7 I wx1 N A wx0 P O Q;exact Zqk 16 s V wx2 wx3 B wx7 I wx1 S K N hk P E wx0 A Q F;obtain E|E:=nu;exact Zqj 27 hk xmu lmu E K wx2 I B wx5 J N D W f A S C n x F;exact ZhW 23 wx1 K hs wx2 I B wx5 wx0 S C N D n A h.q.hr J F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-384+3*U67<=yT:=Zaf 10 y um67
  have w71:-256+2*U67<=yW:=Zaf 12 y2 ur67;obtain U|U:=nu;exact Zqe 3 U hk K hX B y71 w71 lmu o hL j O N D W f A F J C;exact Zqk 3 hk K xmu y71 B o w71 lmu U d V J N D A S C F
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hX
  have D:=h.q.he.1
  have E:=h.q.hv.1
  have F:=h.q.hc
  have K:=h.q.hi
  have M:=h.q.hL
  have N:=h.pay.pos
  have P:=h.pay.pole.1
  have U:=high.w2
  have o:=h.b0
  have YE:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have d:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,s⟩|⟨J,s⟩|⟨J,s⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY J;simp only[Main,ubq,psiSpec] at extra;obtain ⟨I,O,S,YI⟩|⟨I,O,S⟩|⟨I,O,S⟩|⟨I,O⟩|⟨I,O,S,YI⟩|⟨I,O,S⟩|⟨I,O,S,_⟩|⟨I,O⟩:=one
  obtain ⟨n,W,f,YB⟩:=wcn (extra) I (by decide);exact Zaa 8 E h.q.ha I B YE h.q.hv.2 hw o hg
  obtain ⟨n,W,f⟩:=wco (extra) I (by decide);exact Zaa 15 E h.q.ha I B YE h.q.hv.2 hw o hg
  obtain ⟨n,W,f⟩:=uqj (extra) I (by decide);exact Zqk 8 YE av I x la B hw d C S F N f O A hg o E
  have ineq:=ex rfl rfl J I
  obtain ⟨n,W⟩:=uqk (extra) I (by decide);obtain R|R:=ubS h.q.hp (by decide) (57);exact ZmN 25 I la d B R C O N ineq F M av P yn ya A E o hg;obtain ⟨Q,V⟩|Q|⟨Q,V,YA,j⟩|⟨Q,V,YA,j⟩:=h.ueM high;exact Zqk 1 I YE av B C O F N ineq M J o d Q A R D K;obtain g|g:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zqk 15 av x C O F N ineq M I A B Q d R D J K;exact Zac 4 ya g Q;exact Zqk 2 I Q x YE B C N O F M ineq d o A K hg V D;exact Zay 6 h.q.he.2 I YE YA B hw h.q.hv.2 o hg E
  obtain ⟨n,W,f,YB⟩:=uql (extra) I (by decide);obtain R|R:=ubS h.q.hp (by decide) (51);exact ZmN 26 I la d B R S YI N YB F O av P yn ya A E o hg;exact Zqk 11 av I B YE x S N YI YB F O o A d J R D K
  obtain ⟨n,W,f⟩:=uqm (extra) I (by decide);obtain R|R:=ubS h.q.hp (by decide) (44);exact Zqk 10 d YE I B R O S N f F M P A o av E hg un;obtain Q|Q:=step53 k (83);exact Zqk 12 av I B x YE R d O S F N f M A J o Q E;obtain g|⟨g,YD,YK,YG,YO,YM⟩:=h.vCases;exact Zov 3 av I x B O S F N f M hg yn ya A D Q K g;exact Zqk 17 O S N f F M I P A B YD YM J R d g K
  obtain ⟨n,W,f,_⟩:=uiO (extra) I (by decide);obtain ⟨R,m⟩|⟨R,m,YH,YF⟩|⟨R,m,YH,YF⟩|⟨R,m,YH,YF,YP⟩|⟨R,m,YH,YF,YP⟩:=h.ubv high;exact Zhp 4 U m h.pay.floor av I B lm C S F f O A d K D J;obtain Q|Q:=ubS h.q.hp (by decide) (42);exact Zov 0 d R x YF I U B Q C S f F O yn ya J A E;obtain ⟨g,YD⟩|g|⟨g,YD,YK,YG⟩|⟨g,YD,YK,YG⟩:=h.ueM high;exact yk 8 R g;obtain YC|YC:=step53 p (399);exact Zhp 19 R YF x I d B Q C S f F O A YC g E J;exact Zhp 12 R x C S f YC F O I A B g d Q D J K
  obtain YC|YC:=ubS h.q.hp (by decide) (43);exact Zqk 9 d B R x YG YH I m YC C hg S F f O A YD;exact Zhp 11 R m YH x YG I B YC d C S f F O A J K;obtain YC|⟨YC,YN,YV,YU,YT,YS⟩:=h.vCases;exact Zhp 18 R YH x YG I m B C S f F O A YD K J YC;exact yk 5 YD YN;obtain ⟨Q,V⟩|Q|⟨Q,V,YA,j⟩|⟨Q,V,YA,j⟩:=h.ueM high;exact yk 8 R Q;exact Zqk 6 lm R x YF I m U B C S f F O Q A K J;exact Zqk 5 B R m x j I YA d C S F f O A V J K;obtain g|⟨g,YD,YK,YG,YO,YM⟩:=h.vCases;exact Zhp 13 R x C j S f F O I B lm V m A K J g
  exact yk 5 V YD;exact Zhp 14 R m x YF I B lm C S F f d E O A D J;exact Zhp 14 R m x YF I B lm C S F f d E O A D J
  obtain ⟨n,W⟩:=ued (extra) I (by decide);obtain ⟨R,m⟩|R:=se J I;simp only at m;obtain ⟨Q,V⟩|⟨Q,V,YA,j⟩|⟨Q,V,YA,j⟩|⟨Q,V,YA,j,YL⟩|⟨Q,V,YA,j,YL⟩:=h.ubv high;exact Zhp 5 U V h.pay.floor av I B lm C m F W M A d K D J;exact Zhp 8 Q V x j B I U C m F W M A K D E J;exact Zqk 25 high.w5 Q V x j lm I U d C m F W M A K J;exact Zhp 15 Q V x j I B lm C m F W M d E A D J;exact Zhp 15 Q V x j I B lm C m F W M d E A D J;obtain ⟨Q,V⟩|⟨Q,V,YA,j⟩|⟨Q,V,YA,j⟩|⟨Q,V,YA,j,YL⟩|⟨Q,V,YA,j,YL⟩:=h.ubv high
  exact Zhp 6 U V h.pay.floor av R B lm C O F W M A d K D J;exact Zhp 9 Q V x j B R U C O F W M A K D E J;exact Zqk 26 high.w5 Q V x j lm R U d C O F W M A K J;exact Zhp 16 Q V x j R B lm C O F W M d E A D J;exact Zhp 16 Q V x j R B lm C O F W M d E A D J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain l|⟨l,YJ⟩|l:=hb2 J;exact Zqk 23 l la B C N y M s y2 K av E x P A o J D;obtain n|n:=ubS h.q.hp (by decide) (89);exact ZmN 27 l la d B n C y N y2 s YJ av P yn ya A E o J;exact Zqk 13 av l B YE x C N y y2 s YJ o J A d n D K;obtain ⟨n,W⟩|⟨n,W,f,YB⟩|⟨n,W,f,YB⟩|⟨n,W,f,YB,YQ⟩|⟨n,W,f,YB,YQ⟩:=h.ubv high;exact Zhp 7 U W h.pay.floor av l B lm C y s y2 M A d K D J;exact Zhp 10 n W x YB B l U C y s y2 M A K D E J
  exact Zqk 27 high.w5 n W x YB lm l U d C y s y2 M A K J;exact Zhp 17 n W x YB l B lm C y s y2 M d E A D J;exact Zhp 17 n W x YB l B lm C y s y2 M d E A D J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain l|⟨l,YJ,YR⟩|l:=hb3 J;exact Zqk 24 l la B C N y M cm y2 K av E x P A o J D;exact Zqk 7 YE l la av U lm YR y N y2 cm YJ J o P A K D;exact Zhp 3 U h.pay.floor l B lm av d C y cm y2 M x P A J D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zqk 4 B la U lm av C J y N s y2 M x P A K o D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xjG (z:wb9) (J:ℚ) (b:J+256<=(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):qxh z:=by
 have h:=pay ⟨97895237,97895237,-95070155,23249651,53943446,-77192957,-14188745,0,2108343,140025908,1409826,19877320,-31763082,0,3022263,57921,1000774⟩ (1748902) (0) ⟨by decide,by decide,by decide,zrS⟩
 dsimp only [qxh,holds,coords,quf,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
theorem xPw (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):qxh z:=by
 have h:=pay ⟨97895237,97895237,-95070155,23249651,53943446,-77192957,-14188745,0,2108343,140025908,1409826,19877320,-31763082,0,3022263,57921,1000774⟩ (1748902) (0) ⟨by decide,by decide,by decide,zrS⟩
 dsimp only [qxh,holds,coords,quf,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zZ6:Rules53 .p 128 ⟨24872438,24074017,-30750291,6023219,18815394,-24838473,-6464301,0,2142259,41823299,625414,4311041,-8536185,0,262541,659841,917770⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have E:=h.q.he.1
  have F:=h.q.hL
  have G:=h.q.hX
  have I:=h.pay.pos
  have J:=h.bi
  have K:=h.limit
  have M:=h.q.hv.2
  have O:=h.q.hr
  have Q:=h.pay.pole.1
  have S:=h.q.hi
  have n:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨g,j,R,kz,YD,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨C,D,U,o⟩|⟨C,D,U,o,YC⟩|⟨C,D⟩|⟨C,D,U⟩|⟨C,D⟩|⟨C,D,U⟩|⟨C,D,U⟩|⟨C,D⟩:=cost
  obtain P|⟨P,YB⟩:=h.cash67;obtain N|⟨N,m,d,f,YK,YJ⟩:=h.vCases;obtain ⟨V,x⟩|⟨V,x⟩|⟨V,x,l,YA⟩|⟨V,x,l,YA⟩|⟨V,x,l,YA⟩|⟨V,x,l,YA⟩|⟨V,x,l,YA⟩:=h.ucJ;exact yk 8 P V;obtain W|W:=ubS h.q.hp (by decide) (0);obtain YE|YE:=step53 i (0);exact ZfA 6 O C R re D I U o s P A N J h.b0;obtain YG|YG:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZfA 8 D h.so I U o A j g B C hz.hw O Q YE;exact ZfA 8 D h.so I U o A j g B C hz.hw O Q YE;exact ZfA 9 D I U o s P A h.so h.b0 R W n S N
  exact ZfC 3 l x C R D J I U o s P A N n S;exact ZfC 3 l x C R D J I U o s P A N n S;exact ZfC 3 l x C R D J I U o s P A N n S;exact ZfC 4 l YA x C R J g I D U o A s P B;exact ZfC 5 l YA h.so x C R g I D U o s P A B;exact ZfA 10 D J I U o A Q C j un g kz S N;exact ZfA 5 YD C R j ue D J I U o A S un P;obtain P|⟨P,YB,YO,YN,YM,YL⟩:=h.vCases;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZfA 7 O j C ue R re J D I U YC A Q P;exact Zbh 11 K j N ya C ue R re J D I U YC A Q P
  exact ZfA 11 D J I U YC A Q C j un g kz S P;obtain P|⟨P,YB⟩|P:=h.noGPay;exact Zae 8 E C P az h.so hz.hw h.b0 M B;exact Zbh 10 F YB h.pay.floor G J D j C R O yn ya A g E B;obtain ⟨N,m⟩|⟨N,m⟩|⟨N,m,d,f⟩|⟨N,m,d,f⟩|⟨N,m,d,f⟩|⟨N,m,d,f⟩|⟨N,m,d,f⟩:=h.ucJ;exact ZfC 21 az m P av j C R F G J D A g E B;exact ZfC 1 C P m F G J K j g S uv D A s un;obtain V|V|V|V|⟨V,x⟩|V|V|V:=h.ucM;exact yk 8 N V;exact gk 0 m V;exact Zes 0 f J R E F G D s N A C d B V O;exact ZfC 2 h.pay.floor V K C R F G J D A s N g E B
  exact ZfC 7 F V G J D A C R K j O M B s un;exact ZfC 6 F V G J D C d R O s N A E M B;exact ZfC 11 V F G J D A K s N C R E M O B;exact ZfC 13 V F G J K D A s N C R E M O B;exact Zes 1 f J C R K g j n F G D A s B un;exact ZfC 10 F f G J D C d R O s N A g E B;obtain V|⟨V,x,l,YA,YI,YH⟩:=h.vCases;obtain W|W|W|⟨W,YF⟩|W|W|W:=h.zero67;exact yk 8 N W;exact gk 0 m W;exact ZfC 25 f W K C R F G J D A s N M E B;exact ZfC 8 F YF G J D s N A C R E K O M B;exact ZfC 24 f W F G J D A s N C R O E M B
  exact ZfC 12 W F G J D A K s N C R E M O B;exact ZfC 14 W F G J K D A s N C R E M O B;exact ZfC 16 P f C F G J D A Q S j E x un V;obtain V|⟨V,x,l,YA,YI,YH⟩:=h.vCases;obtain W|W|W|⟨W,YF⟩|W|W|W:=h.zero67;exact yk 8 N W;exact gk 0 m W;exact ZfC 27 f W K C R F G J D A s N M E B;exact ZfC 8 F YF G J D s N A C R E K O M B;exact ZfC 26 f W F G J D A s N C R O E M B;exact ZfC 12 W F G J D A K s N C R E M O B;exact ZfC 14 W F G J K D A s N C R E M O B;exact ZfC 18 P f C F G J D A Q S j E x un V
  exact ZfC 23 rb h.pay.floor az F G J U A C R j um g E B;obtain P|⟨P,YB⟩|P:=h.noGPay;exact Zaq 9 E C P az h.so hz.hw h.b0 M B;exact Zbh 9 F YB h.pay.floor G J D j C R O yn ya A g E B;obtain ⟨N,m⟩|⟨N,m⟩|⟨N,m,d,f⟩|⟨N,m,d,f⟩|⟨N,m,d,f⟩|⟨N,m,d,f⟩|⟨N,m,d,f⟩:=h.ucJ;exact ZfC 22 az m P av j C R F G J D A g E B;exact ZfC 15 C P m F G J K j g S uv D A s un;exact ZfC 20 P f K C R F G J D A s N E M B;exact Zes 2 f J C R K g j n F G D A s B un;exact ZfC 9 F f G J D C d R O s N A g E B
  exact ZfC 17 P f C F G J K j g uv D A s S un;exact ZfC 19 P f C F G J D K j g uv A S s un;exact ZfA 4 F J I D U A s uk C YD kz g n S;exact ZfA 3 F G J I U A s uk C YD kz g n S;obtain P|⟨P,YB⟩:=h.neg hz;exact ZfA 1 g J D C kz uk F G I s A Q P n;obtain N|N:=ubS h.q.hp (by decide) (32);exact ZfA 2 F G J I D A s uv C g YB YD P S;exact ZfA 12 YB D s uv kz g N F G J I A P S
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M O hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,W,m,Q,P,R,f,j,n,U,V,x,N,s⟩:=h.basics
  have C:=h.pay.pole.1
  have D:=h.pay.pos
  have I:=h.q.hi
  have J:=h.q.hX
  have K:=h.q.he.1
  have S:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩:=ucN cost hp
  obtain E|E:=hf;exact ZsU 0 S J D A h.so h.b0 O P f Q C N E I M;exact Ztq 19 B A h.so E S J D I R h.q.hv.1 N h.b0 C U V K M;exact ZsU 2 A h.so S J D F N h.b0 Q P O K gr M I;obtain E|E:=hf;exact Zmq 22 B h.so A J D F N h.b0 Q P O K E I M;exact Ztr 10 B ef E A R O J D F N I h.b0 C W M K;exact Ztr 23 S J h.bi h.pay.floor R N B gr hw her O P Q A C I
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S j hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,d,g,U,m,f,o,x,s,V,W,ay,n,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.q.hi
  have D:=h.pay.pole.1
  have I:=h.q.hc
  have O:=h.so
  have Q:=h.b0
  have R:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step S
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,J⟩|⟨F,J,N,P⟩|⟨F,J,N,P⟩|⟨F,J,N⟩:=eqn;obtain E|E:=nu;exact Ztp 17 E O hs hL A hX J I C f R Q F D V W S B;exact Ztr 25 hL A hX O hs J I Q U m j B E C F S;obtain E|E:=nu;exact Ztp 18 E O hs J A N P I C f R Q F D V W S B;exact Ztr 26 J A N O hs P I Q U m j B E C F S;obtain E|E:=nu;exact Ztp 19 E O hs J A N P I C f R Q F D V W S B;exact Ztr 27 J A N O hs P I Q U m j B E C F S;obtain E|E:=nu
  exact Ztp 15 O lmu xmu E h.q.hs U f hs rv h.bi A N I K V W C B;exact ZsU 3 F A J h.bi h.q.hs hs N I s h.q.hr j B D K C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact Ztp 16 hs O F y xmu hX hL U f R A Q n C V W B K;exact Ztr 20 O lmu xmu y hs F rv o U D Q A n K C B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have D:=h.q.hc
  have E:=h.pay.pos
  have I:=h.q.hX
  have J:=h.q.hL
  have O:=h.pay.pole.1
  have P:=high.w2
  have R:=h.q.hi
  have V:=h.bi
  have j:=h.b0
  have n:=h.so
  have YA:=h.q.he.2
  have YH:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have s:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,x⟩|⟨F,x⟩|⟨F,x⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨M,K,S,l⟩|⟨M,K,S⟩|⟨M,K,S⟩|⟨M,K⟩|⟨M,K,S,l⟩|⟨M,K,S⟩|⟨M,K,S,_⟩|⟨M,K⟩:=one;exact Zaa 8 B h.q.ha M A n h.q.hv.2 hw j hg;exact Zaa 15 B h.q.ha M A n h.q.hv.2 hw j hg;exact Ztq 16 hw s n M A K I E S D O av yn ya j hg B;exact Ztq 11 M n A J I E K D R av B j O yn ya hg C;obtain W|W:=ubS h.q.hp (by decide) (51);obtain N|N:=step53 i (0);obtain f|f:=step53 e (0);exact Zan 10 B la M A h.q.ha j hg W N f;obtain o|o:=ubS h.q.hp (by decide) (50)
  exact Zar 3 YA M la A o h.q.ha j B hg N;exact Ztr 22 av la M A K E S l o D g un N hg j f;exact Ztq 13 M n A K E S l D g av j yn ya s B hg N;obtain N|⟨N,Q⟩:=h.cash67;obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Ztq 18 K V E S l M g N D A f ay s W C F R;obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zmq 24 M n K E S l D g N j F s W C R;exact Ztq 12 M n A K E S s l D g N R j o ya hg C;obtain f|⟨f,YE,YF,YQ,YP⟩:=h.uCases;exact Zmq 23 M n K E S l D j N F s W C f R
  exact Ztr 11 M n A K E S l D R j N uv B hg YF C;obtain W|W:=ubS h.q.hp (by decide) (45);obtain N|N:=ubS h.q.hp (by decide) (44);exact Ztq 14 M n s N A J E K S D av O j yn ya B hg;obtain f|⟨f,YE⟩:=h.cash67;obtain o|⟨o,YK,YJ,YI,YO,YN⟩:=h.vCases;obtain YC|YC:=step53 k (83);exact Zmq 25 M n s N J E K S g f D F j B YC;exact ZsU 1 J V E K S M g f D F N YC C R o;exact Ztr 24 J V E K S D YI A YK O F N s o YN R;obtain o|⟨o,YK,YJ,YI,YO⟩:=h.uCases;exact Zmq 26 M n J E K S D j f F s N C o R
  exact Ztr 12 M n s W A J E K S D f j uv B hg YJ;exact Zmq 27 M n J E K S D j g uv s F W C R;obtain W|⟨W,YD,YL,Ym,YS,YR⟩:=h.vCases;obtain ⟨N,Q⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U,YB⟩|⟨N,Q,m,U,YB⟩:=h.ubv high;exact ZfD 9 P Q h.pay.floor av M A lm K I V S D s B C F;exact Ztr 15 A U M Q P V s K I S g N D C B F;exact ZfD 0 YH U M A lm V Q YA K I S g N D F W;exact ZfD 2 Q U M A lm K I V S D g N s C B F;exact ZfD 2 Q U M A lm K I V S D g N s C B F;obtain ⟨N,Q⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U,YB⟩|⟨N,Q,m,U,YB⟩:=h.ubv high
  exact yk 8 YS N;exact Ztr 16 A U M P K I V S D O YD s R YR F W;exact Zag 9 YA m P R YD W;exact Zad 0 s P Q YD W;exact Zad 0 s P Q YD W;obtain ⟨W,YD⟩|W:=se F M;simp only at YD;obtain ⟨N,Q⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U,YB⟩|⟨N,Q,m,U,YB⟩:=h.ubv high;obtain f|⟨f,YE,YF⟩:=h.fix;exact yk 6 N f;exact ZfD 10 P Q h.pay.floor av M A lm J I V K D s B C F;obtain f|f:=ubS h.q.hp (by decide) (42);exact Ztq 17 J U I V K g N D yn ya M P s F f YA B;obtain o|o:=step53 p (1039)
  obtain YC|⟨YC,YM,Yf,YW,YV,YU⟩:=h.vCases;exact Ztr 17 A U M Q V s f J I K D g N o YC F;exact Zam 5 h.q.hv.2 U o M P A YM F YC;exact Ztr 14 A m M Q s f J I V K o g N D F R;obtain f|⟨f,YE,YF,YQ,YP,Yj⟩:=h.vCases;exact ZfD 1 YH U M A lm J V Q YA I K g N D F f;exact Zag 9 YA m P R YE f;exact ZfD 3 Q U M A lm J I V K D g N s C B F;exact ZfD 3 Q U M A lm J I V K D g N s C B F;obtain ⟨N,Q⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U,YB⟩|⟨N,Q,m,U,YB⟩:=h.ubv high;exact ZfD 11 P Q h.pay.floor av W A lm J I V K D s B C F
  exact Ztr 18 A U W Q P J V s I K g N D C B F;exact ZfD 6 P lm U A W YH s J I V K g N D R F;exact ZfD 4 Q U W A lm J I V K D g N s C B F;exact ZfD 4 Q U W A lm J I V K D g N s C B F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain d|⟨d,YG⟩|d:=hb2 F;exact Ztq 20 d n A J I E y R av B x j O yn ya C F;exact Ztq 15 d n A YG I E y R av B x j O yn ya C F;obtain W|⟨W,YD,YL⟩:=h.fix;obtain ⟨N,Q⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U,YB⟩|⟨N,Q,m,U,YB⟩:=h.ubv high;exact yk 8 W N;exact Ztr 19 A U d Q P J V s I y g W x C B F;exact ZfD 7 P lm U A d YH s J I V y g W x R F;exact ZfD 5 Q U d A lm J I V y x g W s C B F;exact ZfD 5 Q U d A lm J I V y x g W s C B F
  exact ZfD 12 P YL h.pay.floor av d A lm J I V y x s B C F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain d|⟨d,YG,YT⟩|d:=hb3 F;exact Ztq 21 d n A J I E y R av B cm j O yn ya C F;exact Ztr 21 av d P A lm YG V E YT y g O cm R F C;exact ZfD 8 P h.pay.floor av d A lm J I V y s B cm C O F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Ztr 13 A n P J av g I E cm y j x O R C B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qEf (z:wb9) (pay:∀ (d:Line53),ub6 .p 128 d -> 0<=T0 128 z d):qQA z:=by
 have h:=pay ⟨24872438,24074017,-30750291,6023219,18815394,-24838473,-6464301,0,2142259,41823299,625414,4311041,-8536185,0,262541,659841,917770⟩ ⟨by decide,by decide,by decide,zZ6⟩
 dsimp only [qQA,holds,coords,qHG,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qdz:EvenRules53 32 ⟨13236588,8502592,-6895648,3629535,2744801,-5331300,-3753828,243826,1133441,4545369,79284,-376224,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,L,l,P,d,av,uk,g,ue,n,f,S,cm,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.q.he.2
  have E:=h.q.hi
  have G:=h.bi
  have K:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨m,s,J,kz,o,U,ar⟩:=h.noG hz
  obtain N|N|N:=cost
  obtain W|⟨W,x⟩:=h.cash67;obtain R|R:=ubS h.q.hp (by decide) (2);obtain ⟨O,I⟩|⟨O,I⟩|⟨O,I,V,Q⟩|⟨O,I,V,Q⟩|⟨O,I,V,Q⟩|⟨O,I,V,Q⟩|⟨O,I,V,Q⟩:=h.ucJ;exact yk 8 W O;obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);obtain M|M:=ubS h.q.hp (by decide) (0);obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zhj 20 K n N J M A P L C G E B;exact Zow 0 A P N J M h.limit j f G E L C B;exact Zow 1 M I J N K A P S L C G E B;obtain M|M:=ubS h.q.hp (by decide) (0)
  exact Zag 1 D B m h.limit F f M;exact Zhj 15 N F K A P L C M D G E B;obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zhj 24 J N I U G E A P F S L C B;exact Zhj 22 I N K A P L C F f G E D B;obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zhj 25 J I U G m D A P F S L C B;exact Zhj 21 K F I U J A P G E L C D B;obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zhj 25 J I U G m D A P F S L C B;exact Zhj 23 I K J A P F f L C D G E B
  obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zow 2 Q J N I U G A P F L S C B;exact Zhj 23 I K J A P F f L C D G E B;exact Zhj 18 N Q I K J P S G m D L C B;exact Zhj 16 N U K A P S C L B G R D E;obtain R|R:=ubS h.modT (by decide) (0);exact Zhj 17 N U K A S C G s R W D E B;exact Zhj 27 n U J N K A R S L C G E B;exact Zhj 19 h.pay.floor hz.hw U J N K G A h.pay.pole.1 S L C B;exact Zhj 26 o n N K A h.pay.pole.1 L C G E B D
 ·intro k r e w a H G c b v i p T u h lev hb0 L R hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨W,K,d,s,o,av,g,x,V,J,U,ay,cm,l⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.he.2
  have M:=h.so
  have Q:=h.bi
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain N|N:=ubV hb0 (by decide) (0)
  obtain E|E:=step53 k (0);obtain C|C:=step53 i (0);obtain I|I:=ubV hb0 (by decide) (-1);exact Zhf 6 L J B A K F I M D h.q.hv.2 Q h.q.hK E;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zhf 5 L J B A M Q V h.q.hK D h.q.hr K E S;exact Zae 24 S M I h.limit O U h.b0 E C;exact Zhf 11 N L J M B A K W R D S Q C;obtain C|⟨C,n,P,m,j,f⟩:=h.vCases;exact Zhf 7 L J B A K F N M D Q C h.q.hi E;exact Zhf 10 N L J M B A K F D P Q h.q.hi C;exact Zts 23 M L J N hw B A K D R F Q h.q.hi
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,V,um,g,uv,av,uk,ur,ue,yn,ya,d,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hi
  have C:=h.pay.pos
  have D:=h.q.hv.1
  have E:=h.q.he.2
  have I:=h.q.hc
  have J:=h.pay.pole.1
  have K:=h.bi
  have Q:=high.w5
  have R:=h.q.he.1
  have m:=h.so
  have n:=high.w2
  have s:=high.toHigh53
  have l:=h.q.ha
  have YF:=h.q.hv.2
  have YI:=h.b0
  have YN:=high.step66
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak s
  obtain o|o:=ubV hb0 (by decide) (2)
  obtain L|L:=ubS h.q.hp (by decide) (12);exact Zts 22 m yn la o A C J V L E YI cm D hg;obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain N|⟨N,f⟩|⟨N,f⟩|⟨N,f⟩:=h.bucket hg;obtain F|F:=step53 e (0);obtain O|O:=step53 k (19);obtain M|M:=ubV hb0 (by decide) (1);exact Zan 13 D l m A ie M hw YI hg F;exact ZaC 17 D M m ie YI L F O;exact Zts 11 A o C J j V d N I K ie F O B;obtain O|O:=ubV hb0 (by decide) (1);exact Zts 8 A yn la m O hw C J V YI F I hg D
  exact Zhf 2 C J m O V I A j K d B L N F;exact Zts 7 A la m o hw C J YI yn V l f N D;exact Zaa 19 D l m A YF o hw YI N;exact Zaa 20 D l m A YF o hw YI N;obtain N|N:=step53 k (19);exact Zts 25 ie L A m YI C J V j ya cm hg N D;obtain F|F:=ubS h.q.hp (by decide) (13);obtain O|⟨O,YB,YG,YL,YO,YU⟩:=h.vCases;exact Zhf 9 j C g V o F E cm hg K N O B;exact Zac 3 ya j YB;exact Zhf 3 C J d A m o F R V cm hg N K B;obtain L|⟨L,YM⟩|⟨L,YM⟩|⟨L,YM⟩:=h.bucket hg
  obtain ⟨j,U⟩|⟨j,U,YC,YE⟩|⟨j,U,YC,YE⟩|⟨j,U,YC,YE,YQ⟩|⟨j,U,YC,YE,YQ⟩:=h.ubv s;obtain N|⟨N,f⟩:=h.cash67;exact yk 6 j N;obtain F|F:=ubS h.q.hp (by decide) (11);obtain O|O:=ubS h.modT (by decide) (0);exact Zts 26 ie f o K lm F A d I av uv L O j;obtain M|⟨M,YA,YK⟩:=h.fix;exact yk 6 N M;obtain P|P:=ubS h.modT (by decide) (10);exact Zhf 17 f d P I K o A lm B V F R L YA;exact Zhf 15 f h.pay.floor o A lm F ie K P d V I L YA;obtain O|O:=ubS h.modT (by decide) (10);obtain M|⟨M,YA,YK⟩:=h.fix
  exact yk 6 j M;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact Zhf 16 f O V I o K YA B A P d F R L;exact Zts 15 A f o Q O K B P ya V I R YA L;obtain M|⟨M,YA,YK⟩:=h.fix;exact Zac 0 V O M;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact Zts 20 h.pay.floor O V I o K B A P d YA F R L;exact Zts 5 A h.pay.floor o Q O K ie R P ya V I L YA;obtain N|N:=ubS h.q.hp (by decide) (10);obtain F|F:=step53 b (0);exact Zhf 19 YC hg YE o n g yn V I l N E F D
  exact Zhf 8 hg YE g yn l V I o K n YF N E D;exact Zhf 1 U YC YE o A N ie g d V I K B L;obtain ⟨N,f⟩|N|⟨N,f,YH,x⟩|⟨N,f,YH,x⟩:=h.ueM s;exact yk 8 j N;obtain F|F:=ubS h.q.hp (by decide) (10);exact ZaB 15 E A n U lm F l hg;exact ZaC 23 B n U YC A F L N;exact Zts 24 ie U YH x o A g d I V f K B L;obtain F|⟨F,YP,Yj,Yf,YW,YV⟩:=h.vCases;obtain O|O|O:=YN (1) B R J;obtain M|M:=ubS h.q.hp (by decide) (12);obtain P|P:=ubS h.q.hp (by decide) (11);obtain S|S:=step53 p (54)
  obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain YD|YD:=ubS h.q.hp (by decide) (10);exact Zaj 16 E YF U lm YD f hg;obtain YJ|YJ:=step53 i (0);exact Zug 0 E x Q o A S W d F L YJ;exact gk 8 E U F YJ;exact ZaB 18 E lm U F P W ya hg;exact Zhf 24 x O o A lm P K S g d I V L F;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact Zhf 20 x g I V o K A P U S d B L F;obtain W|W:=step53 i (0);obtain YD|YD:=step53 k (27);exact ZbE 11 o O P U F j L YD W
  exact Zhf 22 x g S A V I Q M E L K YI YD F;exact gk 8 E U F W;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (5);obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (4);exact Zhf 21 x g I V o K A M U S d B L F;obtain W|W:=step53 i (0);exact Zhf 13 Q h.pay.floor S A M o O V I j K W L F;exact gk 8 E U F W;exact Zts 18 h.pay.floor A o Q U K C g P ya V I L F;obtain M|M:=step53 p (54);obtain P|P:=ubS h.q.hp (by decide) (11);obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
  obtain W|W:=step53 i (0);exact Zug 0 E x Q o A M S d F L W;exact gk 8 E U F W;exact ZaB 18 E lm U F P S ya hg;exact Zan 22 B x M o U A P F L O;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain S|S|S:=YN (0) B R J;obtain W|W:=ubS h.q.hp (by decide) (11);exact Zhf 24 x S o A lm W K M g d I V L F;exact Zaq 0 B U YC A W P d L F;exact yk 7 f S;exact Zac 14 d P S;obtain S|S:=ubS h.q.hp (by decide) (11);exact ZaB 18 E lm U F S P ya hg;exact ZaC 7 B U YC A S L F O
  obtain M|M:=ubS h.q.hp (by decide) (12);exact Zch 16 E Q U A M F hg O;obtain P|P|P:=YN (2) B R J;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (4);exact Zhf 21 x g I V o K A M U S d B L F;obtain W|W:=step53 i (0);exact Zhf 13 Q h.pay.floor S A M o P V I j K W L F;exact gk 8 E U F W;exact Zhf 23 x g d I V o K A M U P B L F;exact Zts 19 h.pay.floor A o Q U K C g d P V I L F;exact yk 5 f YP;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
  exact Zhf 18 YC YE ie lm o A g N I V d K B L;exact Zts 16 A YE o Q g ie R N ya V I K B L;exact Zhf 14 Q YC YE o A lm ie g d I V K B L;exact Zts 27 la yn lm A n m C J V YM L K B D;obtain j|j:=ubV hb0 (by decide) (7);exact Zts 9 A yn la j m R C J V K cm B L D;obtain ⟨N,f⟩|N|⟨N,f,YH,x⟩|⟨N,f,YH,x⟩:=h.ueM s;obtain F|F:=ubS h.modT (by decide) (0);exact Zhf 12 Q lm m A C d av cm L D F N K B;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain M|⟨M,YA,YK⟩:=h.fix;exact yk 6 N M
  exact Zhf 0 la yn lm A n m C F cm L V K B D;obtain M|M:=ubV hb0 (by decide) (8);exact Zts 13 A M m C F E V O ya cm K B L D;exact Zhf 25 n f h.pay.floor A M Q ie K B d cm uv V L;obtain F|F:=ubS h.q.hp (by decide) (31);exact Zal 25 E lm F YF D l L;obtain ⟨O,YB⟩|⟨O,YB,YG,YL⟩|⟨O,YB,YG,YL⟩|⟨O,YB,YG,YL,YO⟩|⟨O,YB,YG,YL,YO⟩:=h.ubv s;obtain M|M:=ubS h.modT (by decide) (0);exact Zuj 0 D av N M O;exact Zhf 0 la yn lm A n m C M cm L V K B D;obtain M|M:=step53 e (0);exact Zts 10 A yn YB n m C g cm L V M K B D
  exact Zhf 26 n yn j YG A C g V K B cm F L M;obtain M|⟨M,YA,YK,YT,YS,YR⟩:=h.vCases;exact Zhf 4 C g yn V cm j K A F YB N B L M;exact Zag 10 E YG n B N M;exact Zap 22 D ie lm A YB N;exact Zap 22 D ie lm A YB N;exact Zts 6 A m YH C g d cm L V R K B D f;obtain F|F:=ubV hb0 (by decide) (8);obtain O|O:=ubS h.q.hp (by decide) (32);obtain M|M:=step53 i (0);exact Zab 16 E lm O f M L;exact Zts 12 A F m C g d E V cm f K L M D;exact Zts 14 A YH O F m C g d V cm K L B D
  exact Zts 21 h.pay.floor x A F Q g ie K B d cm uv V L;exact Zts 17 lm yn A la m C J R D V cm YM K B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xNL (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):xuW z:=by
 have h:=pay ⟨13236588,8502592,-6895648,3629535,2744801,-5331300,-3753828,243826,1133441,4545369,79284,-376224,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qdz⟩⟩
 dsimp only [xuW,holds,coords,xH8,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zQN:MixRules62 .psi 32 ⟨178517453,99266268,-195633546,43035509,55045182,-10750496,-28578814,-527584,5693188,77677284,0,13760739,-28195785,19039816,3640182,453805,0⟩ 2048375:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,um,o,d,av,uk,ur,ue,yn,W,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.he.1
  have D:=h.q.hi
  have E:=h.q.hv.2
  have F:=h.limit
  have G:=h.pay.pole.1
  have I:=h.bi
  have K:=h.cz
  have O:=h.q.hL
  have Q:=h.q.hX
  have g:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,R,V,kz,l,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,J,P,YD⟩|⟨C,J⟩|⟨C,J⟩|⟨C,J⟩|⟨C,J⟩:=cost
  obtain ⟨f,N,n,U⟩|⟨f,N,n,U,YC⟩:=uqn (mix) C (by decide);obtain ⟨M,S⟩|⟨M,S⟩|⟨M,S,s,x⟩|⟨M,S,s,x⟩|⟨M,S,s,x⟩|⟨M,S,s,x⟩|⟨M,S,s,x⟩:=h.ucJ;exact ZhM 13 C g P F W R E U J A M K B I D m;obtain j|⟨j,YB,YH,YG,YF,YE⟩:=h.vCases;obtain YA|YA:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZsJ 3 M YA o P U h.q.hs V re J A I D h.q.hr K j;exact ZhM 17 C M V g o P U J A K F I D YA W j;exact ZhM 16 C S P W U J A G K I D YB R B j m;exact ZhM 15 C S g R d W P U J A K o B I D m
  exact ZhM 15 C S g R d W P U J A K o B I D m;obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZhM 23 s j S V R kz P U J A o I D K B m;exact ZhM 19 g C S P U A J o ez K I D d m j W;exact ZhM 15 C S g R d W P U J A K o B I D m;exact ZhM 15 C S g R d W P U J A K o B I D m;exact ZhM 14 C g P F W R E YC J A G U B I D m;obtain ⟨f,N⟩|⟨f,N,n⟩:=uhz (mix) C (by decide);obtain M|⟨M,S⟩|M:=h.noGPay;exact ZhM 18 M C I V h.q.ha Q W N A O R h.q.hr m K G B;exact ZhM 25 Q F W C V R E N O A M I D K m B
  exact ZhM 24 Q F W C V R E N O A G I D K m B;exact ZhM 26 Q F W C V R E n O A G I D m N B
  obtain ⟨f,N⟩:=ugc (mix) C (by decide);obtain M|⟨M,S⟩|M:=h.noGPay;exact ZsJ 2 um az o M C V Q W N O A K I B E h.q.hv.1;exact ZsJ 0 Q F W C V R E N O A M I D K m B;exact ZhM 27 Q F W C V R E N O A G I D K m B
  obtain ⟨f,N⟩:=ugT (mix) C (by decide);exact ZsJ 1 Q F W C V R E N O A G I D K m B;obtain ⟨f,N,n⟩|⟨f,N,n⟩|⟨f,N⟩:=uqo (mix) C (by decide);exact ZhM 20 d o N F W n O A ez C K l kz E I D;exact ZhM 22 d o Q F W n O A ez C l N kz E I D;exact ZhM 21 d o Q F W N O A ez f K l kz E I D
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 f O hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,j,s,U,S,m,x,o,d,n,N,ay,P,l⟩:=h.basics
  have B:=h.q.hv.2
  have D:=h.limit
  have E:=h.q.hi
  have F:=h.q.hX
  have J:=h.q.hL
  have Q:=h.cz
  have R:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside f hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨A,K⟩|⟨A,K⟩|⟨A,K,W⟩|⟨A,K,W⟩|⟨A,K⟩:=cost
  obtain ⟨I,C⟩|⟨I,C,M⟩:=ulh (ucN mix hp) A (by decide);exact Zoo 21 S U F D N C J P h.so h.q.hK gr her O B Q R E;exact Zoo 25 S A U h.so F D N M J P gr her O B Q R E
  obtain ⟨I,C,M⟩:=uet (ucN mix hp) A (by decide);obtain V|V:=hf;exact Zoo 18 S A U h.so F D N M J P O B Q R V E f;exact Zoo 9 A h.so V F N M J P h.pay.pole.1 Q m O h.q.he.1 R f E j;obtain ⟨I,C,M⟩|⟨I,C⟩:=umh (ucN mix hp) A (by decide);exact Zoo 19 S I U h.so F D N M C P gr her O B Q R E;exact Zoo 22 S U F D N C J P I gr hw her Q O B R E
  obtain ⟨I,C⟩:=uqh (ucN mix hp) A (by decide);exact Zoo 23 S U F D N C J P A gr hw her Q O B R E
  obtain ⟨I,C⟩:=uqi (ucN mix hp) A (by decide);exact Zoo 24 S U F D N C J P A gr hw her Q O B R E
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev Q P hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,W,x,j,V,U,o,n,d,s,O,ay,m,l⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.bi
  have N:=h.limit
  have f:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain E|E:=h.step Q
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain C|C:=nu;exact Ztb 20 C hk I O hX wx3 F hL A U wx0 P D f J K Q B;exact Ztb 16 hk I hX N O wx3 hL F P V W A J C wx0 K B Q;obtain C|C:=nu;exact Ztb 21 C hk I O wx2 wx7 F wx1 A U wx0 P D f J K Q B
  exact Ztb 17 hk I wx2 N O wx7 wx1 F P V W A J C wx0 K B Q;obtain C|C:=nu;exact Ztb 22 C hk I O wx2 wx7 F wx1 A U wx0 P D f J K Q B;exact Ztb 18 hk I wx2 N O wx7 wx1 F P V W A J C wx0 K B Q;exact Zoq 5 n hk j I wx1 N O rv P wx5 wx0 F J E D K B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-96+3*U67<=yT:=Zaf 16 y um67
  have w71:-64+2*U67<=yW:=Zaf 18 y2 ur67;obtain S|S:=nu;exact Ztb 19 hs S I w71 lmu hL O hX m A U P D f J E K B;exact Ztb 23 o hk j I N O xmu w71 lmu m S E J rv P D K B
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,d,uk,ur,ue,yn,f,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.q.hc
  have J:=h.q.he.1
  have K:=h.q.hX
  have M:=h.cz
  have P:=h.bi
  have R:=h.q.hL
  have S:=high.w2
  have V:=h.so
  have W:=h.q.hv.1
  have YD:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have o:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,n⟩|⟨D,n⟩|⟨D,n⟩:=h.bucket hg
  specialize one D;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY D;simp only[Main,ubq,psiSpec] at extra;obtain ⟨B,I,U,YH⟩|⟨B,I,U⟩|⟨B,I,U⟩|⟨B,I⟩|⟨B,I,U,YH⟩|⟨B,I,U⟩|⟨B,I,U,_⟩|⟨B,I⟩:=one
  obtain ⟨s,m,Q,YC⟩:=wcn (extra) B (by decide);exact Zaa 6 W YD B A V h.q.hv.2 hw h.b0 hg
  obtain ⟨s,m,Q⟩:=wco (extra) B (by decide);exact Zaa 13 W YD B A V h.q.hv.2 hw h.b0 hg
  obtain ⟨s,m,Q⟩:=uqj (extra) B (by decide);exact Zoo 13 A o V B hw K f Q h.b0 I F C M d hg W un
  obtain ⟨s,m⟩:=uqk (extra) B (by decide);exact Zoo 10 B V A K f m F R C M d o J P hg E un
  obtain ⟨s,m,Q,YC⟩:=uql (extra) B (by decide);obtain O|O:=ubS h.q.hp (by decide) (12);exact Zoo 15 V la B A O f U YC I F h.q.hv.2 M C d W un hg;obtain N|⟨N,j,YB,YA,YG,YI⟩:=h.vCases;exact Zoo 16 d B x A V U f I YC F M D P E O J N;exact Zoq 1 U f YC I F C B M YI A O o N P j D E
  obtain ⟨s,m,Q⟩:=uqm (extra) B (by decide);obtain O|O:=ubS h.q.hp (by decide) (11);obtain N|N:=step53 e (0);exact Zam 17 W B V o h.b0 A YD hg O N;exact Zoq 2 E la d B A f I Q R F h.b0 M C un O N hg;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zoo 17 d A B N x V I R Q F O o J M D P E;exact Zoo 20 uv B x V A I Q F R o J M P N f hg E
  obtain ⟨s,m,Q,_⟩:=uiO (extra) B (by decide);obtain O|⟨O,YF,YN,YM,YL,YJ⟩:=h.vCases;obtain ⟨N,j⟩|⟨N,j,YB,YA⟩|⟨N,j,YB,YA⟩|⟨N,j,YB,YA,YG⟩|⟨N,j,YB,YA,YG⟩:=h.ubv high;exact Zoq 7 S d B A l K f Q I F P E M N D J O;obtain YE|YE:=ubS h.q.hp (by decide) (10);exact Zoq 9 N x K f Q I F B P S l hg YE h.q.he.2 YD M W;exact Zoo 14 A N x B j K f Q I F M YE J P E D O;exact Zoq 8 N x K f I Q F B A l YD M D j P E O;exact Zoq 10 N j x B A l K f Q I F M P o D J O;exact Zoq 10 N j x B A l K f Q I F M P o D J O
  exact Zoo 12 A B S K f Q I F M C YF YJ P o D E O
  obtain ⟨s,m⟩:=ued (extra) B (by decide);obtain ⟨O,YF⟩|O:=se D B;simp only at YF;exact Zoo 26 uv high.w5 l x B A S o K f m R F M P D E;exact Zoo 27 uv high.w5 l x O A S o K f m R F M P D E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain g|⟨g,YK⟩|g:=hb2 D;exact Zoq 6 g V A K f y2 R n C M d o J P D E un;exact Zoo 11 g V A K f y2 n YK C M d o J P D E un;exact Zoq 0 uv high.w5 l x g A S o K f y2 R n M P D E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zoq 4 K f y2 R cm V S l D d o J C M P un E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zoq 3 K f V S l cm y2 R n d o J C M P un E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qEA (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C -> 0<=T0 32 z d+C*z.mix):qKj z:=by
 have h:=pay ⟨178517453,99266268,-195633546,43035509,55045182,-10750496,-28578814,-527584,5693188,77677284,0,13760739,-28195785,19039816,3640182,453805,0⟩ (2048375) ⟨by decide,by decide,by decide,zQN⟩
 dsimp only [qKj,holds,coords,qIv,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zY8:Rules53 .p 1024 ⟨11952678,11952678,-18357586,7074746,7563051,-14637657,-4877479,0,4000000010,42329535,1040,1343275,-3445586,4000000002,114033,326464,335031⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,V,um,j,uv,av,x,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have E:=h.pay.pos
  have F:=h.q.he.2
  have G:=h.q.hi
  have K:=h.cz
  have M:=h.q.hL
  have O:=h.q.hX
  have P:=h.pay.pole.1
  have m:=h.so
  have n:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨W,o,S,kz,s,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨D,C,I,R⟩|⟨D,C,I,R,l⟩|⟨D,C⟩|⟨D,C,I⟩|⟨D,C⟩|⟨D,C,I⟩|⟨D,C,I⟩|⟨D,C⟩:=cost
  obtain ⟨N,J⟩|⟨N,J⟩|⟨N,J,Q,U⟩|⟨N,J,Q,U⟩|⟨N,J,Q,U⟩|⟨N,J,Q,U⟩|⟨N,J,Q,U⟩:=h.ucJ;exact Zkq 17 x ue D S o d E C I R N B A K;obtain f|f:=ubS h.q.hp (by decide) (0);obtain g|g:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zkq 11 G h.q.hs V j E D S d C I R B A K;exact ZjZ 10 G h.limit V g ya j E D S d C I R B A K;exact Zkq 14 V j E C I R m S W G n f F A K;exact ZhY 7 V az j E J Q S C I R W F B A K;exact ZhY 3 V D J Q S G j E C I R F B A K;obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
  exact ZhY 3 V D J Q S G j E C I R F B A K;exact ZjZ 9 m D J E j V C I R n f ya W F B A K;exact ZhY 4 V D U j J Q S W C I R F B A K;exact ZhY 5 V D U j J Q S W C I R F B A K;exact Zkq 12 G x E D S o C I l P V B A R;obtain N|⟨N,J⟩|N:=h.noGPay;exact Zae 11 h.q.he.1 D N az m hz.hw n h.q.hv.2 B;exact ZhY 12 hz.hw J az D S W o d M O C N B A K;exact ZhY 13 hz.hw N D S W d av j P M O C B A K;exact Zkq 18 hz.hw rb D S W o M O I P V B A C;exact Zkq 19 hz.hw rb D S W o M O C P V B A K
  exact Zkq 15 E M C I P W kz D s x V G A K;exact Zkq 16 E M O I P W kz D s x V G A C;obtain ⟨N,J⟩|⟨N,J⟩|⟨N,J,Q,U⟩|⟨N,J,Q,U⟩|⟨N,J,Q,U⟩|⟨N,J,Q,U⟩|⟨N,J,Q,U⟩:=h.ucJ;exact Zkq 10 m C x D s E M O W G N n F A K;obtain f|f:=ubS h.q.hp (by decide) (255);exact Zai 11 B D s W f;exact Zkq 13 V j E M O C m kz W G n f F A K;exact ZhY 9 D h.pay.floor C Q J m j V M O n W G B A K;exact ZhY 11 D U C Q J m j V M O W G n F A K;exact ZhY 8 D h.pay.floor C Q J m j V M O W G n F A K;exact ZhY 10 D U C Q J m j V M O W G n F A K
  exact ZhY 6 V D j U C Q J m M O W G n F A K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F J hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,V,W,I,S,P,f,U,j,Q,R,o,K,n⟩:=h.basics
  have B:=h.pay.pole.1
  have E:=h.q.he.1
  have M:=h.pay.pos
  have N:=h.q.hi
  have O:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨C,A⟩|⟨C,A,D⟩|⟨C,A,D⟩|⟨C,A⟩:=ucN cost hp
  exact Zqn 7 B I M h.q.hL O A h.so h.q.hK h.b0 J N gr E h.cz K F;exact Zqn 8 B A I h.so M h.q.hL O D J N h.b0 gr E h.cz K F;exact Zqn 6 B C I ef M A O D h.b0 J N gr E h.cz K F;exact ZeY 10 h.pay.floor P I B h.q.hL O A C hw gr J E N h.cz K F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev R Q hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,o,s,S,n,j,m,W,x,U,V,l,f,g⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.1
  have E:=h.q.hv.1
  have J:=h.q.hc
  have O:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step R
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,I⟩|⟨D,I,N,P⟩|⟨D,I,N,P⟩|⟨D,I,N⟩:=eqn;obtain F|F:=nu;exact Zpy 9 F hk hs B hL hX I j D A U V Q E R C J O;exact ZeY 15 A S B hL hX I hk hs F D Q E R C J O;obtain F|F:=nu;exact Zpy 10 F hk hs S A B I N P D U V R Q E C J O;exact ZeY 16 A S B I N P hk hs F D Q E R C J O;obtain F|F:=nu;exact Zpy 11 F hk hs S A B I N P D U V R Q E C J O;exact ZeY 17 A S B I N P hk hs F D Q E R C J O;exact Zqn 9 h.q.hs h.so hs W Q rv B D I N h.b0 A K C J O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact Zpy 12 D hs h.so B lmu y xmu hX j A h.b0 U V Q E C O f K;exact ZeY 22 m lmu xmu y h.so hs W D Q B A h.q.hr h.b0 C O f K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.1
  have D:=h.q.hc
  have F:=h.pay.pole.1
  have I:=h.q.hv.1
  have J:=h.q.hX
  have K:=h.q.hL
  have M:=h.pay.pos
  have O:=h.cz
  have Q:=h.q.hi
  have R:=high.w2
  have m:=h.b0
  have o:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have j:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain N|⟨N,d⟩|⟨N,d⟩|⟨N,d⟩:=h.bucket l
  specialize one N;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,E,P,YA⟩|⟨C,E,P⟩|⟨C,E,P⟩|⟨C,E⟩|⟨C,E,P,YA⟩|⟨C,E,P⟩|⟨C,E,P,_⟩|⟨C,E⟩:=one;exact Zaa 11 I h.q.ha C A o h.q.hv.2 hw m l;exact Zaa 18 I h.q.ha C A o h.q.hv.2 hw m l;exact Zpx 10 A C M o hw j E J P F av yn ya m l I D O;exact Zpx 5 C A o M K J E av F yn ya j I m l B D O;exact Zpx 6 C A o M E P YA av F yn ya j I m l B D O;obtain U|U:=ubS h.q.hp (by decide) (358);obtain S|S:=step53 i (0);exact Zpx 8 C M la A U K E P F av yn ya I m S l D O
  exact Zpx 9 C s F o A M K E P m yn ya l j S I D O;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zpx 14 F s M K E P C A S ay j Q N U B D O;obtain f|⟨f,YF⟩:=h.cash67;exact Zpx 7 C o A M s g K E P m S ya l j I B D O;exact ZeY 9 C av A o M K E P j I N f m U B D O;obtain ⟨U,W⟩|⟨U,W,YC,x⟩|⟨U,W,YC,x⟩|⟨U,W,YC,x,YE⟩|⟨U,W,YC,x,YE⟩:=h.ubv high;obtain S|⟨S,V⟩:=h.cash67;exact yk 6 U S;exact ZeY 24 R W av C A lm E J P U N j B Q D O;exact ZeY 13 g A s x C W R E J P Q I N B D O
  exact ZeY 12 j high.w5 x lm C R W s g E J P N Q D O;exact ZeY 20 W s g x C A lm E J P N j B Q D O;exact ZeY 20 W s g x C A lm E J P N j B Q D O;obtain ⟨U,W⟩|U:=se N C;simp only at W;obtain ⟨S,V⟩|⟨S,V,YB,n⟩|⟨S,V,YB,n⟩|⟨S,V,YB,n,YD⟩|⟨S,V,YB,n,YD⟩:=h.ubv high;exact ZeY 25 R V av C A lm K J E S N j B Q D O;obtain f|f:=ubS h.q.hp (by decide) (341);exact Zpx 13 g A s n C R V f K J E l yn ya I D O;exact ZeY 14 g A s n C V K J E f j B N Q D O;obtain f|f:=ubS h.q.hp (by decide) (341)
  exact ZeY 23 R lm n C V av A f K J E s l g D O;exact ZeY 19 V n s g lm C high.w5 f j K J E N Q D O;exact ZeY 21 V s g n C A lm K J E N j B Q D O;exact ZeY 21 V s g n C A lm K J E N j B Q D O;exact ZeY 18 F R s h.pay.floor U A lm K J E j Q N B D O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zpx 11 A M o R K J y F av yn ya j m I B O d N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zpx 12 A M o R K J y F av yn ya j m I B O cm N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZeY 11 o F s M la A R K cm J y j m I B O d
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xSg (z:wb9) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0<=T0 1024 z d):xLm z:=by
 have h:=pay ⟨11952678,11952678,-18357586,7074746,7563051,-14637657,-4877479,0,4000000010,42329535,1040,1343275,-3445586,4000000002,114033,326464,335031⟩ ⟨by decide,by decide,by decide,zY8⟩
 dsimp only [xLm,holds,coords,xBe,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zYR:EvenRules53 64 ⟨75439930,54712823,-83846494,24119843,17803529,-41923232,-24059309,6523022,6227634,35727910,0,-2860750,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,Q,um,R,g,av,n,l,ue,P,d,U,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have C:=h.q.hc
  have D:=h.q.he.2
  have G:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,S,O,W,o,j,ar⟩:=h.noG hz
  obtain L|L|L:=cost
  obtain K|⟨K,N,x,s,m,V⟩:=h.vCases;obtain ⟨J,E⟩|⟨J,E⟩|⟨J,E,F,M⟩|⟨J,E,F,M⟩|⟨J,E,F,M⟩|⟨J,E,F,M⟩|⟨J,E,F,M⟩:=h.ucJ;exact ZaY 26 n K S O L j P C G B U J;obtain I|I:=ubS h.q.hp (by decide) (0);exact ZaY 23 h.q.hs P L O I C G B h.q.hv.1 R Q;exact ZaY 18 L E h.so C G R U I D Q B K;obtain I|I:=ubS h.q.hp (by decide) (0);exact Zab 21 D F I L E;exact ZaY 17 L j h.so C U G R Q I D B K;obtain I|I:=ubS h.q.hp (by decide) (0);exact Zab 21 D F I L E;exact ZaY 17 L j h.so C U G R Q I D B K
  exact ZaY 19 E F L O D K C U G B R Q;exact ZaY 19 E F L O D K C U G B R Q;obtain I|I:=ubS h.q.hp (by decide) (0);exact Zab 21 D F I L E;exact ZaY 17 L j h.so C U G R Q I D B K;obtain ⟨J,E⟩|⟨J,E⟩|⟨J,E,F,M⟩|⟨J,E,F,M⟩|⟨J,E,F,M⟩|⟨J,E,F,M⟩|⟨J,E,F,M⟩:=h.ucJ;exact yk 8 m J;exact ZaY 24 E L C P A G S h.q.he.1 B N K Q;exact ZaY 20 F L P N C V A G f W B K;exact ZaY 22 C P A F S f G W N B Q K;exact ZaY 20 F L P N C V A G f W B K;exact ZaY 20 F L P N C V A G f W B K;exact ZaY 22 C P A F S f G W N B Q K
  exact ZaY 21 h.q.he.1 h.q.hv.1 O L R j P U C G B A;exact ZaY 25 n P L h.so W R C A G B D
 ·intro k r e w a H G c b v i p T u h lev hb0 K N hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,s,x,o,n,P,S,R,U,J,m,O,g,d⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.he.2
  have D:=h.q.hi
  have E:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain Q|Q:=ubV hb0 (by decide) (-2)
  exact ZiW 12 K J E C Q h.so S h.bi A h.q.hK h.q.hv.2 D;obtain F|F:=ubV hb0 (by decide) (0);obtain I|I:=step53 k (1);obtain B|⟨B,j,M,f,W,L⟩:=h.vCases;exact ZiW 20 hw K J R V F h.so E h.bi A D B;exact ZiW 10 K J h.so D h.b0 E C L A B I M;obtain B|B:=ubS h.q.hp (by decide) (0);exact ZiW 11 K J E U A F B h.bi I N C D;exact ZiW 13 F K h.so P J O h.bi E A B N C D;exact ZiW 3 h.so K F hw P J O E C A h.bi h.q.hv.2 D
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,V,uv,g,uk,ur,ue,P,ya,d,o,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.hi
  have F:=h.q.he.2
  have I:=h.so
  have J:=h.bi
  have M:=h.q.hc
  have O:=h.q.he.1
  have R:=high.w2
  have U:=h.q.hv.1
  have W:=h.q.ha
  have j:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨m,la,lb⟩:=h.peak high.toHigh53
  obtain Q|⟨Q,s,Z2,Z3,Z4,x⟩:=h.vCases
  obtain E|E:=ubV hb0 (by decide) (2);obtain L|L:=ubS h.q.hp (by decide) (25);exact ZiW 2 I P la E B Q L F V A o j n;obtain D|⟨D,N⟩|⟨D,N⟩|⟨D,N⟩:=h.bucket n;exact ZiW 14 E B I V M J A d L O D C Q;exact ZiW 4 hw la I E B P W V A N U j D;exact Zaa 21 U W I B h.q.hv.2 E hw j D;exact Zaa 22 U W I B h.q.hv.2 E hw j D;obtain L|L:=ubV hb0 (by decide) (3);obtain D|⟨D,N⟩|⟨D,N⟩|⟨D,N⟩:=h.bucket n;obtain K|K|K:=high.step66 (0) C O A;obtain S|S:=ubS h.q.hp (by decide) (21)
  exact ZiW 18 S E m B P W M J C V A D Q;exact ZiW 15 V K M E B m J C d S O D Q;obtain S|S:=ubS h.q.hp (by decide) (21);exact ZiW 19 S E m B M J C P A D g K l;exact ZiW 9 M P A E J C B S O g D K l;exact ZiW 0 B E high.w5 V M J C A d O K D Q;exact Ztt 26 B P la L I F j V N A Q C D;exact ZiW 5 hw la I L B P W V A o U j D;exact Zaa 23 U W I B h.q.hv.2 L hw j D;obtain D|⟨D,N⟩|⟨D,N⟩|⟨D,N⟩:=h.bucket n;exact ZiW 16 V L B m P d M O J C A D Q;exact ZiW 7 la m P B R I V N D J A C Q;obtain K|K:=ubV hb0 (by decide) (7)
  exact Ztt 27 B P la K I F j V o A Q C D;exact ZiW 8 la m P B R I V o D J A C Q;exact ZiW 6 la m I B P g V o N J C A Q;obtain E|⟨E,f⟩|⟨E,f⟩|⟨E,f⟩:=h.bucket n;obtain L|L:=ubV hb0 (by decide) (2);obtain D|D:=ubS h.q.hp (by decide) (25);exact Zag 4 F Z3 L B D s n;obtain K|K:=ubV hb0 (by decide) (1);exact Zab 9 n Z3 B s K hw;exact ZiW 17 K B D ie Q M P x A J s E C;exact ZiW 1 B L R M F A P x J s C Q E;exact Ztt 23 B I R P s Q f E F x J A C;exact Ztt 24 B I R P s Q o E F x J A C
  exact Ztt 25 B I R P s o Q f F x J A C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qXz (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):xa8 z:=by
 have h:=pay ⟨75439930,54712823,-83846494,24119843,17803529,-41923232,-24059309,6523022,6227634,35727910,0,-2860750,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zYR⟩⟩
 dsimp only [xa8,holds,coords,qXQ,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zZA:EvenRules53 128 ⟨800987582,583674275,-827882745,331993641,226932402,-247944560,-319386247,-21012251,495889179,495889179,0,42024509,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,G,um,ut,l,av,U,ur,ue,g,O,m,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have C:=h.q.hv.1
  have I:=h.so
  have J:=h.bi
  have K:=h.q.hi
  have P:=h.limit
  have S:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,n,L,W,Q,j,ar⟩:=h.noG hz
  obtain E|E|E:=cost
  obtain N|⟨N,R,d,x,s,o⟩:=h.vCases;obtain F|F:=ubS h.q.hp (by decide) (0);obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZaX 0 V A D L E I J K C G B;exact ZhK 27 J A I E L P F D O C G B;obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZhK 25 A F E I j J h.b0 D m G N B;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);exact ZhK 23 E A M I C F S J h.b0 G B;exact ZhK 22 E A I J C P M K O G S B;exact ZhK 26 A O R E I J G f B W K N
  exact ZaX 1 hz.hw A P L E I O J K C G B;exact ZhK 24 A I J P E Q U O K S G B
 ·intro k r e w a H G c b v i p T u h lev hb0 E J hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,D,N,L,I,V,O,M,P,K,F,U,S,R⟩:=h.basics
  have A:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain C|C:=ubV hb0 (by decide) (0)
  obtain B|B:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zmi 13 A E B h.so h.bi C hw h.q.hr h.q.he.1 h.q.hi D h.q.hc;exact Zmi 22 C A E h.so h.bi h.q.hv.1 h.limit B h.q.hi F D h.q.he.1 h.q.hc;exact Zmi 24 C A E h.limit h.so hw F J I h.bi D h.q.hc h.q.hi
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,N,um,ut,uv,s,uk,ur,ue,o,Q,m,P,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.he.1
  have E:=h.q.hv.1
  have K:=high.w5
  have M:=h.q.hi
  have S:=h.bi
  have U:=h.so
  have V:=h.b0
  have W:=high.step66
  have n:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have O:=high.hi
  have R:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨f,la,lb⟩:=h.peak high.toHigh53
  obtain L|L:=ubV hb0 (by decide) (2)
  obtain J|J:=ubS h.q.hp (by decide) (51);obtain D|D:=step53 i (0);obtain I|I:=step53 e (0);exact Zan 6 E U V L B h.q.ha D O J I;obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zmi 10 B A L la E N F m D V P O I;exact ZaH 25 n V U L B J F Q D E O;exact Zmi 9 B A L U V Q h.q.ha N R E D P O;obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain I|I:=step53 k (77);obtain F|F:=ubV hb0 (by decide) (1);exact Zmi 8 B A R U F hw V o Q N P E O
  exact Zmi 25 F A P B U R J N D m V I E;exact Zmi 21 J A D L U R S N I M P O;obtain I|I:=ubS h.q.hp (by decide) (52);exact Zmi 11 R A U L B I V N D Q E P O;exact Zmi 23 L A B U V Q M E I N C P O;obtain J|J:=ubS h.q.hp (by decide) (43);obtain D|D|D:=W (0) M C A;exact Zmi 12 R D high.w2 L B f J S M Q N P O;exact Zmi 16 O A L B f P Q S R C s D N;exact Zmi 14 A Q N L K S R f P O D J n;obtain D|⟨D,j,l,g,d,x⟩:=h.vCases;obtain I|I|I:=W (10) M C A;exact Zmi 17 O J I B L K P Q S R N C D
  obtain F|F|F:=W (1) M C A;exact Zmi 17 O J F B L K P Q S R N C D;exact Zmi 20 J F A B L K P Q S R N C D;exact Zmi 15 O F A B L K P Q S R N C D;obtain F|F:=ubS h.q.hp (by decide) (54);exact Zch 24 n K B F h.q.hv.2 E O I;exact Zmi 18 O F A B L K P Q S R N C D;exact Zmi 19 J A P B L high.w2 Q S N R M j D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qEc (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):qKM z:=by
 have h:=pay ⟨800987582,583674275,-827882745,331993641,226932402,-247944560,-319386247,-21012251,495889179,495889179,0,42024509,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zZA⟩⟩
 dsimp only [qKM,holds,coords,qFS,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zXR:Rules53 .a 64 ⟨164225535,88312786,-239063375,43737467,84986484,-81704495,-32820038,-11754827,29754040,110361251,0,37838021,-39366060,10071070,3650443,0,1663204⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,U,um,f,n,av,uk,ur,ue,yn,S,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have E:=h.q.hi
  have F:=h.limit
  have G:=h.q.hL
  have I:=h.bi
  have J:=h.q.he.1
  have M:=h.cz
  have x:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,N,P,kz,g,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨D,C,R,Q⟩|⟨D,C,R,Q,m⟩|⟨D,C⟩|⟨D,C,R⟩|⟨D,C⟩|⟨D,C,R⟩|⟨D,C,R⟩|⟨D,C⟩:=cost
  obtain O|⟨O,s,YE,YD,YC,YB⟩:=h.vCases;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZbY 8 h.q.hs K h.so P N Q C M A O B I E U;obtain V|V:=ubS h.q.hp (by decide) (0);obtain l|l:=step53 i (0);exact ZbY 1 Q C M A N D P V F K I l B S O;exact ZaK 21 D h.so Q C M A S N ar B d x h.q.hr I l;exact ZbY 11 um D f h.so Q C M F S B V h.q.he.2 I E O;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZbY 10 K Q C M A B D N d I kz E O U;exact Zac 3 S K s
  obtain O|⟨O,s,YE,YD,YC,YB⟩:=h.vCases;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZbY 9 h.q.hs K h.so P N m C A Q O B I E U;exact ZaK 24 h.so D P N F I m C K A Q B U S O;exact ZbY 4 m C A S Q s B D N d I kz E O U;obtain O|⟨O,s⟩|O:=h.noGPay;exact ZbY 12 um az f O D P C G M S B I J x h.q.hv.1;exact ZaK 27 E F D I P C G M S O B N J n U;obtain ⟨K,W⟩|⟨K,W⟩|⟨K,W,j,o⟩|⟨K,W,j,o⟩|⟨K,W,j,o⟩|⟨K,W,j,o⟩|⟨K,W,j,o⟩:=h.ucJ;exact ZbY 6 C G M F S D K B P N J x I E U
  exact ZaK 22 D W C G M f S B F N d I E n U;exact ZaK 26 E F D I P C G M f S B N J n U;exact ZaK 26 E F D I P C G M f S B N J n U;exact ZaK 26 E F D I P C G M f S B N J n U;obtain V|⟨V,YA,YI,YH,YG,YF⟩:=h.vCases;exact ZaK 25 E re K f F D P hz.hw I C G M S B V;exact ZbY 5 C G M A S D B j N J I E V YA U;exact ZaK 26 E F D I P C G M f S B N J n U;exact ZbY 2 R G A F S D C B P N J x I E U;exact ZbY 0 E F D I P C G M A S B N J n U;exact ZbY 7 R G F D g d kz n f A M S B I E;exact ZbY 3 R G F D g d kz n f A S C B I E
  exact ZaK 23 C G F D g d kz n f A M S B I E
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 O I hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,Q,V,N,M,R,W,U,f,S,F,n,J,m⟩:=h.basics
  have C:=h.q.hv.2
  have K:=h.limit
  have P:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside O hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,D⟩|⟨B,A,D⟩|⟨B,A⟩:=ucN cost hp
  exact Zox 5 M B N h.so A P h.cz J gr K F her I C h.bi h.q.hi;obtain E|E:=hf;exact Zox 6 M A N h.so D P h.cz K F J I h.bi E C h.q.hi O;exact Zox 10 A h.so E D P R I C h.cz F h.pay.pole.1 h.bi h.q.hi J Q O;exact Zox 3 M B N h.so D A h.cz J gr K F her I C h.bi h.b0;exact Zox 4 M N A P h.cz K F J gr B hw her I C h.bi h.b0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev W Q hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,g,o,V,j,l,s,x,d,P,ay,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.q.hc
  have J:=h.so
  have K:=h.cz
  have N:=h.bi
  have O:=h.limit
  have U:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain D|D:=h.step W
  specialize eqn D;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,I⟩|⟨C,I,S,R⟩|⟨C,I,S,R⟩|⟨C,I,S⟩:=eqn;obtain B|B:=nu;exact Ztk 4 B J hs I hL K j Q V P C N E A F f W;exact Ztk 1 I J hs O Q B N U hL K A P F C V f W;obtain B|B:=nu;exact Ztk 5 B J hs R I K j Q V P C N E A F f W;exact Ztk 2 R J hs O Q B N U I K A P F C V f W;obtain B|B:=nu;exact Ztk 6 B J hs R I K j Q V P C N E A F f W;exact Ztk 7 R J hs O Q B N U I K A P F C V f W;obtain B|B:=nu;exact Ztk 0 j lmu B J hs x rv Q h.q.ha S K D A P F N E
  exact Zox 0 J hs O Q rv s o A S C K P F D N E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact Zpm 27 J x y lmu C hk j Q rv h.q.ha K A P N m E D;obtain B|⟨B,n⟩:=uca nuq;exact Zpm 26 y J hs lmu K A O P C B m D V Q U N E;exact Ztk 3 s o J hs O Q rv C y B n K P m D N E
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,V,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have D:=h.q.hc
  have F:=h.q.hi
  have J:=h.cz
  have K:=h.q.hL
  have O:=h.bi
  have P:=high.w2
  have U:=h.q.he.1
  have W:=h.q.hv.2
  have m:=h.so
  have o:=h.q.ha
  have x:=h.q.hv.1
  have YB:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have f:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,n⟩|⟨E,n⟩|⟨E,n⟩:=h.bucket l
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,I,N,YC⟩|⟨C,I,N⟩|⟨C,I,N⟩|⟨C,I⟩|⟨C,I,N,YC⟩|⟨C,I,N⟩|⟨C,I,N,_⟩|⟨C,I⟩:=one;exact Zaa 7 x o C A m W hw h.b0 l;exact Zaa 14 x o C A m W hw h.b0 l;exact Zox 7 hw la m f C A N I J B av V D o x l;exact Zoy 18 C m A I K J av f uv V B D O F un l;obtain Q|Q:=ubS h.q.hp (by decide) (25);exact Zoy 26 m la f C Q A YC I av o J B V D un l;exact Zoy 19 C A m YC I Q f uv un J B V E D O F;obtain Q|⟨Q,g,YH,YF,YG,YE⟩:=h.vCases
  obtain M|M:=ubS h.q.hp (by decide) (22);obtain S|S:=step53 i (0);exact Zox 2 av C d la M A N K Q J V D o h.b0 S l;exact Zoy 27 m B la C A av d N K f W J V D l S;exact Zox 1 av C d A m N K J V D O F E M U Q;obtain M|M:=ubS h.q.hp (by decide) (22);exact Zal 2 h.q.he.2 C YF A M g l;exact Zox 9 N K C A M f W J B V D YE O g E F;obtain Q|⟨Q,g,YH,YF,YG,YE⟩:=h.vCases;obtain ⟨M,R⟩|⟨M,R,j,s⟩|⟨M,R,j,s⟩|⟨M,R,j,s,YD⟩|⟨M,R,j,s,YD⟩:=h.ubv high;exact Zox 16 P av C A lm N I J V O f M D U E Q
  obtain S|S:=ubS h.q.hp (by decide) (20);exact Zaj 6 h.q.he.2 lm S W x o l;exact Zoy 25 A M d C R P N I U J V D O F E Q;obtain S|S:=ubS h.q.hp (by decide) (21);exact Zox 17 M R d C O lm S A N I J V o D E Q;exact Zox 18 M d N I J V A C YB D S R O F E Q;exact Zox 19 M R d C A lm N I J V D O f U E Q;obtain S|S:=ubS h.q.hp (by decide) (21);exact Zak 22 x A R lm S f W l;exact Zox 8 F M d C O lm A N I J V D S U E Q;exact Zoy 21 A C P N I J B V D f g YE O F E Q;obtain ⟨Q,g⟩|Q:=se E C;simp only at g
  obtain ⟨M,R⟩|⟨M,R,j,s⟩|⟨M,R,j,s⟩|⟨M,R,j,s,YD⟩|⟨M,R,j,s,YD⟩:=h.ubv high;exact Zox 12 YB A C P I K f uv un J V M D O F E;exact Zoy 24 A M R d C j P f I K J V D O F E;exact Zox 13 YB A C P I K J d V D f O F uv un E;exact Zox 20 M R j d C A lm f I K J V D E O F;exact Zox 20 M R j d C A lm f I K J V D E O F;exact Zox 14 YB A Q P I K f uv un J B V D O F E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YA|⟨YA,YI⟩|YA:=hb2 E;exact Zox 11 YA m A y K J av f uv V B O F n un E;exact Zoy 20 YA m A y YI J av f uv V B O F n un E;exact Zox 15 YB A YA P y K f uv un J B V n E O F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zoy 22 A m P av d y K J f U B V O F cm E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zoy 23 A m P av d E y K J f U B V O F n
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zLZ (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):zXC z:=by
 have h:=pay ⟨164225535,88312786,-239063375,43737467,84986484,-81704495,-32820038,-11754827,29754040,110361251,0,37838021,-39366060,10071070,3650443,0,1663204⟩ ⟨by decide,by decide,by decide,zXR⟩
 dsimp only [zXC,holds,coords,qbk,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zQg:Rules53 .f 256 ⟨48682247,48682247,-42217066,12131717,22332791,-34464369,-3859191,0,10218027,40883985,347801,9236769,-16292086,0,1125548,0,393000⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,m,um,f,uv,av,uk,ur,ue,yn,x,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have D:=h.q.hi
  have F:=h.q.hL
  have G:=h.limit
  have M:=h.q.hr
  have N:=h.pay.pos
  have Q:=h.pay.pole.1
  have V:=h.q.he.2
  have W:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,O,K,kz,g,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨E,C,YB,U⟩|⟨E,C⟩|⟨tn71,C⟩:=cost
  obtain P|P:=ubS h.q.hp (by decide) (0);obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zfk 14 h.q.hs O E K d N U C B A Q D;obtain I|I:=step53 i (0);obtain n|n:=step53 e (0);exact Zab 14 G J x I P n;obtain s|s:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zfk 11 n O E K d N U C A B Q h.bi h.b0;exact Zag 0 V A o G s x P;exact Zfk 13 N U O o A C B E hz.hw M Q I;obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact Zfk 12 W E K O P N U C f Q B D
  exact ZeT 26 O f N U C E K o P G J x B D;obtain P|⟨P,YA⟩|P:=h.noGPay;exact Zaq 5 W E P az h.so hz.hw h.b0 h.q.hv.2 A;exact Zcl 27 C YA F av E K W P ur D M B A;obtain ⟨J,S⟩|⟨J,S⟩|⟨J,S,j,R⟩|⟨J,S,j,R⟩|⟨J,S,j,R⟩|⟨J,S,j,R⟩|⟨J,S,j,R⟩:=h.ucJ;exact Zcl 27 C S F av E K W J ur D M B A;exact Zcl 26 E P C S F B G O o V f D m;exact Zcc 4 J f R C F G E K A d M B D;exact Zcc 2 R C F E G K O V B f D A m;exact ZeT 27 yn x R C E j K ue A F D B f m;obtain I|I|I|⟨I,l⟩|I|I|I:=h.zero67;exact yk 8 J I;exact gk 0 S I
  exact Zcc 3 J f I C E K W F G A B M D;exact Zcl 23 l C F G E K O M B A f D m;exact Zcc 0 R I C E K O F B ue M f m D;exact Zcl 24 I C F G E B K O M f D A m;exact Zcl 25 I G C F E B K O M f D A m;exact Zcc 1 R C F E G K O A B V f D m
  have tf:4*(k-r+w)<= -256:=(by omega);exact Zfk 15 uk f N C F tf B g kz o V D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K N hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,j,n,P,O,Q,o,m,s,U,V,g,M,d⟩:=h.basics
  have A:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.pay.pole.1
  have R:=h.so
  have S:=h.b0
  have W:=h.q.hv.2
  have f:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨C,B⟩|⟨C,B⟩:=cost
  obtain E|E:=hf;obtain D|D:=more (by omega);exact ZqY 14 R B D Q h.q.hv.1 A I U V E f S J M F K;exact ZkE 24 O C B D R P A I S M N W F K;obtain D|D:=more (by omega);exact ZqY 15 R B C D A I Q h.q.hv.1 f U V S J M F K;exact ZkE 24 O C B D R P A I S M N W F K;obtain E|E:=hf;exact ZkE 23 O C R P A B I S M N W E F K;exact Zkb 12 hw R E A B Q N f I S J M j K F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev j f hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,l,V,o,d,uk,s,ue,n,W,ay,x,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have E:=h.q.hc
  have J:=h.so
  have K:=h.b0
  have N:=h.q.he.1
  have R:=h.q.hv.2
  have m:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step j
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,O⟩|⟨F,O,U,Q⟩|⟨F,O,U,Q⟩|⟨F,O,U⟩:=eqn;obtain D|D:=nu;exact ZhJ 0 D hk J A O hL d m F N n W E K B j C;exact Zkb 3 o hk J V A O hL K E f R D F C j;obtain D|D:=nu;exact ZhJ 1 D hk J A Q O d m F N n W E K B j C;exact Zkb 4 o hk J V A Q O K E f R D F C j;obtain D|D:=nu;exact ZhJ 2 D hk J A Q O d m F N n W E K B j C;obtain P|P:=ubS h.q.hp (by decide) (63);obtain S|S:=step53 k (41);exact ZbE 8 m F D hk J R K j S
  exact Zkb 9 l V A Q O hk E S R D P h.q.he.2 F j;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (128);exact ZkE 26 l hk J V A Q O K E f P N I C;exact ZqY 19 o hk h.pay.floor J V Q O E K f P h.limit S W I C;obtain D|D:=nu;exact ZpS 26 hk lmu D J A U f rv s h.q.hr n W E K B I C;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZkE 25 h.q.hs hk J s rv A U F K E N B I C;exact ZqY 20 s hk J V A U F K E f rv h.limit P W I C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZhJ 3 uk y lmu F J hs d A h.q.hr N K n W B x C I;obtain D|⟨D,g⟩:=uca nuq;exact Zkb 2 o hk J V A y lmu K x f F D I R C;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZlD 19 hk y F J rv A D K N uk V B x I C;exact ZpS 27 s hk J V A y D g K f rv h.limit P W x I C
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,x,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hc
  have D:=h.q.he.1
  have E:=h.q.hi
  have F:=h.q.hv.1
  have I:=h.pay.pos
  have M:=h.pay.pole.1
  have N:=h.q.hL
  have Q:=high.w2
  have S:=h.b0
  have f:=h.q.hv.2
  have o:=h.so
  have YA:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have s:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,YB⟩|⟨J,YB⟩|⟨J,YB⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨B,O,P,g⟩|⟨B,O,P⟩|⟨B,O,P⟩|⟨B,O⟩|⟨B,O,P,g⟩|⟨B,O,P⟩|⟨B,O,P,_⟩|⟨B,O⟩:=one;exact Zaa 9 F h.q.ha B A o f hw S hg;exact Zaa 16 F h.q.ha B A o f hw S hg;exact Zkb 5 hw B A la s x j M I P O C hg S F;exact ZlD 16 B la A I O N x F j M C E hg D S;obtain R|R:=ubS h.q.hp (by decide) (102);obtain K|K:=step53 i (0);exact ZqY 12 B la R A I g O C M x yn ya K F S hg;exact ZqY 17 x B j o A I g O s F C S yn ya hg K
  obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZqY 18 x j I g O B C A s R D K ay J E;exact ZqY 16 x B j o A I g s O D C S K ya hg E;obtain R|R:=ubS h.q.hp (by decide) (88);exact Zah 24 YA B o S A R f h.q.ha F hg;obtain K|K:=ubS h.q.hp (by decide) (89);obtain V|V:=step53 i (0);exact Zar 7 YA B la A K h.q.ha S F hg V;obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZlD 23 x B A o j I P N S C R s F J V;exact ZaH 23 YA B o S A K f W ya F hg
  obtain V|V:=ubS h.q.hp (by decide) (96);obtain ⟨W,YG⟩|W|⟨W,YG,YH,YI⟩|⟨W,YG,YH,YI⟩:=h.ueM high;exact ZlD 17 B o x A I P N S s J C K D W E;obtain YC|YC:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZlD 27 x j I P N B C A s K D W J E;exact Zac 4 ya YC W;obtain YC|YC:=ubS h.q.hp (by decide) (90);exact ZlD 18 B W j YC o A I P N F C S E hg YG;exact ZkE 21 B W o j I P N S C s YC D J E;exact Zay 22 YA B V o YH A S F hg;exact ZkE 22 uv B o j I P N S C s V D J E
  obtain ⟨R,U⟩|⟨R,U,YE,d⟩|⟨R,U,YE,d⟩|⟨R,U,YE,d,YK⟩|⟨R,U,YE,d,YK⟩:=h.ubv high;exact Zkb 10 Q U x B A l P O s D R C E J;obtain K|K:=ubS h.q.hp (by decide) (85);obtain V|V:=step53 i (0);exact ZqY 13 A R j d B YE K P O C F hg yn ya V;exact Zkb 13 R U j d A B Q P O s C F J V;exact Zkb 15 R U YE j d B A K s P O C J E;obtain ⟨K,m⟩|K|⟨K,m,YD,n⟩|⟨K,m,YD,n⟩:=h.ueM high;exact yk 8 R K;obtain V|V:=ubS h.q.hp (by decide) (85);obtain W|W:=step53 i (0);exact Zkb 0 x d B Q A l V P O C h.bi S j un J
  exact gk 9 YA U f W;exact ZaC 26 E Q U YE A V J K;exact ZlD 21 A R U j n B YD s P O C m E J;exact Zkb 7 high.w5 l R n B A Q U j P O C E J;obtain K|K:=ubS h.q.hp (by decide) (85);exact Zak 24 F A U l K s f hg;exact Zkb 16 R j d P O B A l K s D C J E;obtain K|K:=ubS h.q.hp (by decide) (85);exact Zak 24 F A U l K s f hg;exact Zkb 16 R j d P O B A l K s D C J E;obtain ⟨R,U⟩|R:=se J B;simp only at U;obtain ⟨K,m⟩|⟨K,m,YD,n⟩|⟨K,m,YD,n⟩|⟨K,m,YD,n,YJ⟩|⟨K,m,YD,n,YJ⟩:=h.ubv high
  exact Zkb 11 Q m x B A l U N s D K C E J;exact Zkb 14 K m j n A B Q U N D C E F J;obtain V|V:=ubS h.q.hp (by decide) (85);exact Zkb 1 x n B Q A l V U N C E j un J;exact Zkb 8 high.w5 K n l B Q V m j U N C E J;exact Zkb 17 K m j n B A l U N C s D E J;exact Zkb 17 K m j n B A l U N C s D E J;exact ZlD 25 x h.pay.floor R Q A l O N j M C D E J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlD 20 A Q la I y N x j M YB D E F S J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YF|⟨YF,YL,YM⟩|YF:=hb3 J;exact Zkb 6 YF la A I y N x F j M E cm D S J;exact ZlD 24 x YF Q A l I y YL j cm J M D E;exact ZlD 26 x h.pay.floor YF Q A l y N j M D cm J E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlD 22 o la x Q A l I y N J S M YB D E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xSf (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):xxf z:=by
 have h:=pay ⟨48682247,48682247,-42217066,12131717,22332791,-34464369,-3859191,0,10218027,40883985,347801,9236769,-16292086,0,1125548,0,393000⟩ ⟨by decide,by decide,by decide,zQg⟩
 dsimp only [xxf,holds,coords,xE9,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zYX:Rules53 .f 256 ⟨55287657,23033224,-78644262,14722345,24599911,-26577328,-10268197,-3186195,5740642,40909009,0,15764628,-11781488,0,1086219,270339,221271⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,j,um,n,s,av,uk,ur,ue,yn,W,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have C:=h.pay.pole.1
  have E:=h.q.hv.2
  have F:=h.limit
  have G:=h.q.he.1
  have I:=h.q.hX
  have J:=h.q.hL
  have M:=h.bi
  have O:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,N,Q,kz,g,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨D,B,S,R⟩|⟨D,B⟩|⟨tn71,B⟩:=cost
  obtain P|⟨P,x,YH,YG,YF,YE⟩:=h.vCases;obtain K|K:=ubS h.q.hp (by decide) (0);obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZbH 15 D U N h.so Q re R S B A M O C P;obtain o|o:=step53 i (0);exact ZbH 16 R S B N D Q K F U A W M o C P;exact ZbH 13 D h.so S R B W N ar A C d E h.q.hr M o;exact ZbH 14 D h.so S R B F M O n C W A K h.q.he.2 P;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZbH 23 K R S B A D N d M kz O C P j;exact Zac 3 W K x
  obtain P|⟨P,x⟩|P:=h.noGPay;exact Zaq 5 G D P az h.so hz.hw h.b0 E h.q.hv.1;exact ZbH 20 B I J D F W A Q N G E M O j P;obtain ⟨K,V⟩|⟨K,V⟩|⟨K,V,f,m⟩|⟨K,V,f,m⟩|⟨K,V,f,m⟩|⟨K,V,f,m⟩|⟨K,V,f,m⟩:=h.ucJ;exact ZbH 20 B I J D F W A Q N G E M O j K;exact ZbH 17 D B V I J W A F N M d O n s j;exact ZbH 21 B I J D F W A Q N G M E s n j;obtain U|⟨U,l,YD,YC,YB,YA⟩:=h.vCases;exact ZbH 18 B I J D Q re F W A M E h.q.hr n j U;exact ZbH 19 B I J D W A C f N G M O U l j;exact ZbH 21 B I J D F W A Q N G M E s n j
  exact ZbH 21 B I J D F W A Q N G M E s n j;exact ZbH 21 B I J D F W A Q N G M E s n j
  have tf:4*(k-r+w)<= -256:=(by omega);exact ZbH 22 B I J F tf g d kz E n W A C M O
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F J hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,Q,f,P,V,S,R,W,j,U,I,o,K,n⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hv.2
  have M:=h.q.hi
  have N:=h.q.hX
  have O:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨E,B⟩|⟨E,B⟩:=cost
  obtain C|C:=hf;exact Zlb 23 B N h.so O h.limit I K A R Q C F J h.bi D M;exact Zlb 20 E B h.so C N O S J D I K A h.bi M Q F;obtain C|C:=hf;exact Zlb 24 ef h.so B N O h.limit P I A K C J D h.bi F M;exact Zlb 15 h.so C ef B N K F O P I A her J D h.bi M
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U R hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,f,d,V,s,W,g,x,n,o,Q,ay,j,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have E:=h.q.hv.2
  have I:=h.q.hc
  have K:=h.so
  have N:=h.bi
  have P:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step U
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,J⟩|⟨D,J,O,S⟩|⟨D,J,O,S⟩|⟨D,J,O⟩:=eqn;obtain B|B:=nu;exact Zsf 0 hs B K hX J hL W R E Q I D N C A f U;exact ZsG 25 hX J K hs hL V A P Q I B D U R E N C;obtain B|B:=nu;exact Zsf 1 hs B K O S J W R E Q I D N C A f U;exact ZsG 26 O S K hs J V A P Q I B D U R E N C;obtain B|B:=nu;exact Zsf 2 hs B K O S J W R E Q I D N C A f U;exact ZsG 27 O S K hs J V A P Q I B D U R E N C;obtain B|B:=nu
  exact ZsG 24 W xmu lmu B K hs n rv R O h.q.ha F Q I A N C;exact Zlb 19 J O K hs D P rv R h.q.he.1 V A Q I N C F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact Zsf 5 xmu y lmu D K hs W rv R h.q.he.1 Q N C A j f F;obtain B|⟨B,m⟩:=uca nuq;exact Zsf 3 xmu y K hs lmu V A P Q j D B F R E N C;exact Zsf 4 xmu y K hs P R rv D B m V A Q j F N C
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,n,um,x,uv,av,uk,ur,ue,yn,V,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have E:=h.q.hc
  have F:=h.q.hL
  have K:=h.q.hi
  have M:=h.q.hv.2
  have N:=h.q.hv.1
  have O:=h.so
  have P:=h.q.hX
  have Q:=h.bi
  have S:=high.w2
  have U:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have s:=high.hi
  have j:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,m⟩|⟨J,m⟩|⟨J,m⟩:=h.bucket s
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,D,I,YB⟩|⟨C,D,I⟩|⟨C,D,I⟩|⟨C,D⟩|⟨C,D,I,YB⟩|⟨C,D,I⟩|⟨C,D,I,_⟩|⟨C,D⟩:=one;exact Zaa 9 N h.q.ha C B O M hw h.b0 s;exact Zaa 16 N h.q.ha C B O M hw h.b0 s;exact Zlb 16 O hw la j C B I P D V E av A n s N;exact Zlb 4 C O B P D F av j M V E A Q K n s;exact Zlb 5 C O B I YB D av j M V E A Q K n s;obtain R|R:=ubS h.q.hp (by decide) (89);exact Zlb 17 O la C j B R I D F V E av N A n s;obtain ⟨o,l⟩|o|⟨o,l,YD,YF⟩|⟨o,l,YD,YF⟩:=h.ueM high
  exact Zlb 6 C B O D I F uv R j M V J E o Q K;exact Zlb 18 U C B R j I D F x V E A Q o J K;obtain W|⟨W,f,g,d,YE,YH⟩:=h.vCases;obtain YC|YC:=ubS h.q.hp (by decide) (90);exact Zlb 8 C O Q j YC B D I F V E x n l W s;exact Zlb 7 C B O D I F Q K V J E x n YC U W;exact yk 5 l f;obtain ⟨W,f⟩|⟨W,f,g,d⟩|⟨W,f,g,d⟩|⟨W,f,g,d,YE⟩|⟨W,f,g,d,YE⟩:=h.ubv high;exact yk 8 o W;exact Zlb 14 B YD C O I D F V E h.b0 x n K N h.q.he.2 s;exact Zlb 14 B YD C O I D F V E h.b0 x n K N h.q.he.2 s
  exact Zlb 13 B f C O I D F V E j M h.b0 x n s N;exact Zlb 13 B f C O I D F V E j M h.b0 x n s N;obtain R|⟨R,YA,YK,YJ,YI,YG⟩:=h.vCases;exact Zlb 25 S C B lm P I D x A V Q j E U J R;exact Zlb 9 B C S P I D V E A YA YG j Q K J R;obtain ⟨R,YA⟩|R:=se J C;simp only at YA;exact Zlb 21 high.w5 B C S P YA F x A V E j M J Q K;exact Zlb 22 high.w5 B R S P D F x A V E j M J Q K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zlb 10 B O S y P F av n V j U m J Q K A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zlb 11 B O S y P F av n V j U cm J Q K A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zlb 12 B O S y P J F av n V j U m Q K A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zjX (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):zwT z:=by
 have h:=pay ⟨55287657,23033224,-78644262,14722345,24599911,-26577328,-10268197,-3186195,5740642,40909009,0,15764628,-11781488,0,1086219,270339,221271⟩ ⟨by decide,by decide,by decide,zYX⟩
 dsimp only [zwT,holds,coords,zxv,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qge:JRulesB72 .e .psi 2048 ⟨4000000500,4000000500,-3999999980,1065428785,2076725697,-3142154342,-688900528,0,286597557,3509937365,33088021,225981262,-1141767241,4000000002,108898576,0,62330550⟩ 0 36299524:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  obtain ⟨re,d,um,j,uv,av,uk,ur,x,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have D:=h.q.hc
  have E:=h.q.hi
  have G:=h.q.hL
  have I:=h.cz
  have K:=h.q.hr
  have M:=h.pay.pos
  have P:=h.limit
  have Q:=h.q.he.2
  have s:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨g,m,N,kz,l,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨C,F,YE,W⟩|⟨C,F⟩|⟨C,F⟩|⟨C,F⟩|⟨C,F⟩:=cost
  ·have S:0<=yJ:=by clear*-lev jet C h;have:=h.cz;omega
   obtain ⟨o,n,YA,YD⟩|⟨o,n,YA,YD,YF⟩:=uqn (mix) C (by omega)
   ·obtain U|U:=ubS h.q.hp (by omega) (2)
    ·obtain ⟨J,R⟩|⟨J,R⟩|⟨J,R,f,V⟩|⟨J,R,f,V⟩|⟨J,R,f,V⟩|⟨J,R,f,V⟩|⟨J,R,f,V⟩:=h.ucJ
     ·exact Zkc 10 s C N m x M W S F d J D A E I
     ·obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by omega) (0)
      ·exact Zkc 11 h.q.hs C N m M W S F j D A d E B I
      ·exact ZgS 26 P O ya C N m M W S F j D A d E B I
     ·exact Zji 7 C R f N M W S F D g j J A Q E I
     ·exact Zji 7 C R f N M W S F D g j J A Q E I
     ·exact Zji 7 C R f N M W S F D g j J A Q E I
     ·exact Zji 9 f V R C N W S F B D j J A Q E I
     ·exact Zji 10 f V R C N W S F D B j J A Q E I
    ·exact Zkc 9 C h.so M S W F D j uv g U Q h.b0 A E I
   ·exact Zji 13 kz C N m x M W S F h.pay.pole.1 d D A E YD lev
  ·have S:-(2*H)<=yJ:=by clear*-lev jet C h;have:=h.cz;omega
   obtain ⟨o,n⟩|⟨o,n,YA⟩:=uhz (mix) C (by omega)
   ·obtain U|⟨U,YC⟩|U:=h.noGPay
    ·exact Zan 27 lev s U az C h.so hz.hw h.b0 h.q.hv.2 B
    ·exact Zui 2 x m YC h.pay.floor ur N C S F G lev yn ya D K A B I
    ·obtain ⟨J,R⟩|⟨J,R⟩|⟨J,R,f,V⟩|⟨J,R,f,V⟩|⟨J,R,f,V⟩|⟨J,R,f,V⟩|⟨J,R,f,V⟩:=h.ucJ
     ·exact Zui 0 m R U ur N hz.hw C S F G lev K D yn ya A B I
     ·exact ZgS 15 C U R S F G P m g Q D j lev A d E I
     ·exact ZgS 24 V F S G C lev P D N re K j J A E B I
     ·exact ZgS 25 V F S G C lev P N m Q j D A E B d I
     ·exact ZgS 20 K V f C N x F S G lev j J E D B A I
     ·obtain O|O|O|⟨O,YB⟩|O|O|O:=h.zero67
      ·exact yk 8 J O
      ·exact gk 0 R O
      ·exact ZgS 17 O F S G C lev P D N s j J A E K B I
      ·exact ZgS 16 YB F S G C lev N B P x j J D E K A I
      ·exact ZgS 22 V O S F G C lev D N x j J B K A E I
      ·exact ZgS 18 O S F G C lev N B P D x j J E K A I
      ·exact ZgS 19 O S F G C lev P D N x j J E B K A I
     ·obtain O|O|O|⟨O,YB⟩|O|O|O:=h.zero67
      ·exact yk 8 J O
      ·exact gk 0 R O
      ·exact ZgS 17 O F S G C lev P D N s j J A E K B I
      ·exact ZgS 16 YB F S G C lev N B P x j J D E K A I
      ·exact ZgS 23 V O S F G C lev D N x j J A E B K I
      ·exact ZgS 18 O S F G C lev N B P D x j J E K A I
      ·exact ZgS 19 O S F G C lev P D N x j J E B K A I
   ·exact Zui 3 rb h.pay.floor yn ya C N ur m K S d F G D A B n lev
  ·have S:-(4*H)<=yJ:=by clear*-lev jet C h;have:=h.cz;omega
   obtain ⟨o,n⟩:=ugc (mix) C (by omega)
   obtain U|⟨U,YC⟩|U:=h.noGPay
   ·exact Zam 10 s C U az h.so hz.hw h.b0 lev h.q.hv.2 B
   ·exact Zui 1 x m YC h.pay.floor ur N C S F G lev yn ya D K A B I
   ·exact ZgS 21 ur U az C N x m S F G lev D h.pay.pole.1 d A B I
  ·have S:-(4*H)<=yJ:=by clear*-lev jet C h;have:=h.cz;omega
   obtain ⟨o,n⟩:=ugT (mix) C (by omega)
   exact Zui 4 rb h.pay.floor yn ya C N ur m K S d F G lev D A B I
  ·have S:-(4*H)<=yJ:=by clear*-lev jet C h;have:=h.cz;omega
   obtain ⟨o,n,YA⟩|⟨o,n,YA⟩|⟨o,n⟩:=uqo (mix) C (by omega)
   ·obtain U|U:=ubS h.q.hp (by omega) (255)
    ·exact ZaB 6 lev C l g U B
    ·exact Zji 8 h.so F S G j C uk l kz U g M h.b0 D A E I
   ·exact Zji 11 M F S G j D C A uk l kz g Q n lev E
   ·exact Zji 12 M F S G j o lev D A uk l kz g Q E I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 W V hw hf hp cost mix jet
  norm_num[ubJ] at lev
  obtain ⟨re,un,g,U,S,f,uk,l,ue,m,n,ay,o,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.pay.pos
  have E:=h.q.hi
  have F:=h.q.hL
  have J:=h.q.hv.2
  have M:=h.q.hc
  have O:=h.cz
  have R:=h.pay.pole.1
  have s:=h.b0
  have x:=h.q.hv.1
  have d:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside W hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have Q:-(4*H)<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,P⟩|⟨B,C,P⟩|⟨B,C⟩:=cost
  obtain ⟨K,N⟩|⟨K,N,j⟩:=ulh (ucN mix hp) B (by omega);obtain I|I:=hf;exact Zjv 6 C h.pay.floor f D Q F U I W lev M V A S h.q.hK J E O;exact ZtU 4 B C h.so I D Q F M R W lev d f x A E s m n O;obtain I|I:=hf;exact ZhP 22 K C h.so D Q F M U V S J s A I E W lev O;exact ZtU 4 B C h.so I D Q F M R W lev d f x A E s m n O
  obtain ⟨K,N,j⟩:=uet (ucN mix hp) B (by omega);obtain I|I:=hf;exact ZhP 21 B h.so D Q C F M U V S J s A I E W lev O;exact ZtU 1 B lev h.so I Q C F W D M R d f x A E s m n O;obtain ⟨K,N,j⟩|⟨K,N⟩:=umh (ucN mix hp) B (by omega);exact ZhP 25 B P ef D Q N gr her lev U V S g M s A E O;exact Zjv 5 h.pay.floor f P Q F U o K gr hw her lev A S V J O E
  obtain ⟨K,N⟩:=uqh (ucN mix hp) B (by omega);exact Zjv 4 h.pay.floor f P Q F U o B gr hw her A S V lev J O E
  obtain ⟨K,N⟩:=uqi (ucN mix hp) B (by omega);exact Zjv 3 h.pay.floor f C Q F U o B gr hw her A S V lev J O E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S x hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  obtain ⟨re,un,d,f,s,j,uk,o,ue,m,n,ay,g,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have I:=h.q.he.1
  have J:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have P:=h.b0
  have U:=h.q.hv.1
  have l:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain K|K:=h.step S
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 K;simp only[ubq,psiSpec] at eqn2;specialize eqn3 K;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by omega);obtain F|F:=nu;exact ZtX 17 F N hs B Q wx1 hL J C wx0 S lev I j U P A E m n O;exact Zjv 17 B Q N hs wx1 hL J f x s l P A F E wx0 S lev O;obtain F|F:=nu;exact ZtX 16 F hk N B Q wx3 wx1 J C wx0 I j U A E P m n S lev O
  exact ZhQ 24 hk N B Q wx3 wx1 J f x s l P F wx0 S lev A E O;obtain F|F:=nu;exact ZtX 18 F N hs B Q wx3 lmu J C wx0 I j U P S lev A E m n O;obtain V|V:=ubS h.q.hp (by omega) (511);exact Zjv 19 B Q N hs wx3 lmu J f P A d l F wx0 S lev V h.q.he.2 O;exact Zjv 18 B Q N hs wx3 lmu J f s x V F wx0 S lev P A E O;obtain F|F:=nu;exact ZtU 2 hk lmu F N B wx2 Q f K lev J I j rv A o E P O un;exact ZhP 24 lev hk N Q wx2 wx0 K B J C I o rv h.q.hr P A E O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:(-3*H)+3*U67<=yT:=ZtV 1 y um67
  have w71:(-2*H)+2*U67<=yW:=ZtV 2 y2 ur67
  have Q:=rest3 (by omega);norm_num[urn,eSpec] at Q;obtain W|W:=nu;exact ZtX 15 o y71 lmu N W hs B Q C I j U P g A E m n K lev O;exact ZhQ 25 hk N Q y71 lmu g W K lev B rv o f C I P A E O
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hc
  have E:=h.q.hv.1
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.pay.pos
  have K:=h.pay.pole.1
  have N:=h.cz
  have O:=high.w2
  have P:=h.q.he.1
  have m:=h.b0
  have n:=h.so
  have YE:=h.q.hv.2
  have YK:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain M|⟨M,YF⟩|⟨M,YF⟩|⟨M,YF⟩:=h.bucket hg
  ·specialize one M
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY M
   simp only[Main,ubq,psiSpec] at extra
   specialize jm M
   simp only[Main,urn,eSpec] at jm
   obtain ⟨C,Q,S,YI⟩|⟨C,Q,S⟩|⟨C,Q,S⟩|⟨C,Q⟩|⟨C,Q,S,YI⟩|⟨C,Q,S⟩|⟨C,Q,S,_⟩|⟨C,Q⟩:=one
   ·have W:-(4*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,YC,YH,YQ⟩:=wcn (extra) C (by omega)
    exact Zan 15 E h.q.ha C B n YE hw m hg lev
   ·have W:0<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,YC,YH⟩:=wco (extra) C (by omega)
    exact Zan 16 E h.q.ha C B hg lev n YE hw m
   ·have W:-(2*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,YC,YH⟩:=uqj (extra) C (by omega)
    exact Zjv 10 l la n av C B hw J W S hg lev Q D K A m E N
   ·have W:-(2*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,YC⟩:=uqk (extra) C (by omega)
    obtain U|U:=ubS h.q.hp (by omega) (921)
    ·exact Zjv 12 la n C U B J Q W I K D A hg lev av E m N un
    ·obtain R|R:=step53 k (1126)
     ·exact ZhP 23 J W Q I M C n U l YE D g A um m N R E
     ·exact ZpP 26 C R n B Q W I hg J K D P av E A m yn ya F N
   ·have W:-(4*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,YC,YH,YQ⟩:=uql (extra) C (by omega)
    obtain U|U:=ubS h.q.hp (by omega) (819)
    ·exact ZtU 3 n la C U B J W YI Q D K hg lev av A E yn ya m N
    ·exact ZpP 27 C U n B W YI hg J Q D K P av E A F m yn ya N
   ·have W:0<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,YC,YH⟩:=uqm (extra) C (by omega)
    obtain U|U:=ubS h.q.hp (by omega) (135418)
    ·obtain R|R:=step53 k (251490)
     ·obtain V|V:=ubS h.q.hp (by omega) (135417)
      ·obtain YL|YL:=step53 k (251488)
       ·obtain YN|YN:=ubS h.q.hp (by omega) (135416)
        ·exact Zjv 21 lev C n B I hg J S W K D P A F m av E N un
        ·exact Zjv 15 J W S I g av B M C D A n l m YN P E YL N
       ·exact Zjv 11 av l la B C V I hg J W S D K A F m un YL N
      ·exact Zjv 16 J W S I g av B M C D A n l m V P E R N
     ·obtain V|V:=step53 e (0)
      ·exact ZtU 0 C I B hg J W S D g av A yn ya N l U R F V
      ·exact Zjv 7 n C R B la g av I hg J W S D F E A V m N
    ·exact Zjv 8 n C U la B av I hg J W S D F E K A P m N
   ·have W:-(2*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,YC,YH,_⟩:=uiO (extra) C (by omega)
    obtain ⟨U,f⟩|⟨U,f,YJ,YA⟩|⟨U,f,YJ,YA⟩|⟨U,f,YJ,YA,YP⟩|⟨U,f,YJ,YA,YP⟩:=h.ubv high
    ·exact ZsK 0 O f h.pay.floor C B x av uv l S W M lev Q D A F N
    ·obtain R|R:=ubS h.q.hp (by omega) (682)
     ·exact ZtU 5 YJ YA C O x R S W Q D g U A yn ya M lev E N
     ·exact Zjv 0 x R YA C f B O S W M Q D g U A F E N
    ·obtain ⟨R,o⟩|R|⟨R,o,YG,d⟩|⟨R,o,YG,d⟩:=h.ueM high
     ·exact yk 8 U R
     ·obtain V|V:=ubS h.q.hp (by omega) (682)
      ·exact ZbE 9 lev B O f x hg h.q.ha V YK
      ·exact Zjv 20 f V YA x C O B W S M Q D R g U A F N
     ·exact ZhQ 26 B f d C YG l W S M lev Q D g U A o F N
     ·exact Zjv 22 high.w5 f d x C O l W S M lev Q D g U A F N
    ·exact Zjv 25 f YA C B x W S M lev Q D l P g U A F N
    ·exact Zjv 25 f YA C B x W S M lev Q D l P g U A F N
   ·have W:-(4*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,YC⟩:=ued (extra) C (by omega)
    obtain ⟨U,f⟩|U:=se M C
    ·simp only at f
     obtain R|R:=ubS h.q.hp (by omega) (682)
     ·obtain ⟨V,j⟩|⟨V,j,YB,s⟩|⟨V,j,YB,s⟩|⟨V,j,YB,s,YM⟩|⟨V,j,YB,s,YM⟩:=h.ubv high
      ·exact Zjv 9 j h.pay.floor W I C O B hg f D A av un lev R YK N E
      ·exact ZtU 6 s C O x hg W f I D g V A yn ya lev R YK E N
      ·exact ZbE 9 lev B O j x hg h.q.ha R YK
      ·exact ZbE 10 lev B hg x j R l YE E
      ·exact ZbE 10 lev B hg x j R l YE E
     ·obtain ⟨V,j⟩|⟨V,j,YB,s⟩|⟨V,j,YB,s⟩|⟨V,j,YB,s,YM⟩|⟨V,j,YB,s,YM⟩:=h.ubv high
      ·exact ZsK 1 O j h.pay.floor C B x av uv l f W I M lev D A F N
      ·exact Zjv 1 x R s C j B O f W I M D g V A F E N
      ·exact Zjv 23 high.w5 j s x C O l W f I M lev D g V A F N
      ·exact Zjv 26 j s C B x W f I M lev D l P g V A F N
      ·exact Zjv 26 j s C B x W f I M lev D l P g V A F N
    ·obtain ⟨R,o⟩|⟨R,o,YG,d⟩|⟨R,o,YG,d⟩|⟨R,o,YG,d,YO⟩|⟨R,o,YG,d,YO⟩:=h.ubv high
     ·exact ZsK 2 O o h.pay.floor U B x av uv l Q W I M lev D A F N
     ·exact Zjv 2 x d o B U O W Q I M lev D g R A F E N
     ·exact Zjv 24 high.w5 o d x U O l W Q I M lev D g R A F N
     ·exact Zjv 27 o d U B x W Q I D M lev l P g R A F N
     ·exact Zjv 27 o d U B x W Q I D M lev l P g R A F N
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   exact Zjv 13 la n av B O J W y I YF M lev K P m A F E N
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   exact Zjv 14 la n av B O J W y I cm M lev K P m A F E N
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   exact ZhQ 27 B n O x av J M W y I K YF P m A F un lev N
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qic (z:wb9) (J:ℚ) (b:J+8192<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 2048 d C E -> 0<=d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jpq z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1065428785,2076725697,-3142154342,-688900528,0,286597557,3509937365,33088021,225981262,-1141767241,4000000002,108898576,0,62330550⟩ (0) (36299524) ⟨by decide,by decide,by decide,qge⟩
 dsimp only [jpq,holds,coords,qwW,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (145198096:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qhi:Rules53 .f 1024 ⟨27034853,27034853,-33554969,5346542,21800016,-27146418,-380420,0,10132078,10,667376,998279,-15978508,0,1071499,0,390141⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,f,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have E:=h.pay.pos
  have F:=h.q.hL
  have I:=h.q.hr
  have K:=h.q.hv.2
  have M:=h.limit
  have Q:=h.q.hi
  have R:=h.q.he.2
  have S:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,O,P,kz,YB,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨D,C,YC,V⟩|⟨D,C⟩|⟨tn71,C⟩:=cost
  obtain N|⟨N,YA⟩:=h.cash67;obtain ⟨G,U⟩|⟨G,U⟩|⟨G,U,n,s⟩|⟨G,U,n,s⟩|⟨G,U,n,s⟩|⟨G,U,n,s⟩|⟨G,U,n,s⟩:=h.ucJ;exact yk 8 N G;obtain W|W:=ubS h.q.hp (by decide) (0);obtain J|⟨J,g⟩:=h.neg hz;obtain x|x:=step53 i (0);exact Zoz 6 I D P O re V E f C l A h.bi h.b0;exact Zoz 7 V E h.pay.pole.1 C O o B D hz.hw A I x;obtain x|x:=step53 i (0);exact Zoz 5 I D O re V E f C J A l h.bi h.b0;exact Zoz 8 V E h.pay.pole.1 C O o B D J A I x;exact Zoz 4 o P kz O W V E C f N A Q;exact Zhq 3 n U D P O o V E C A f N Q
  exact Zhq 3 n U D P O o V E C A f N Q;exact Zhq 3 n U D P O o V E C A f N Q;exact Zhq 4 n s U D P V C o R A Q f N;exact Zhq 5 n s U D P V o B C R A f N;exact Zoz 9 kz D P O ue V E N C A Q l;obtain N|⟨N,YA⟩|N:=h.noGPay;exact Zaq 7 S D N az h.so hz.hw h.b0 K B;obtain G|⟨G,U⟩:=h.cash67;exact yk 6 N G;exact Zhq 14 U h.pay.floor C D P ur F av O S I A B;obtain G|⟨G,U⟩:=h.cash67;obtain ⟨W,j⟩|⟨W,j⟩|⟨W,j,d,m⟩|⟨W,j,d,m⟩|⟨W,j,d,m⟩|⟨W,j,d,m⟩|⟨W,j,d,m⟩:=h.ucJ;exact yk 8 G W;exact Zhq 10 D N C j F f M o O R B A l
  exact Zhq 2 O C m D M P hz.hw F f G K A B;exact Zhq 17 N m C D F f M O R Q A B l;exact Zhq 13 C m D d P o B F re I A f G;obtain J|J|J|⟨J,g⟩|J|J|J:=h.zero67;exact yk 8 G J;exact gk 0 j J;exact Zhq 12 C J F D M P K I A S B f G;exact Zhq 11 C g D M P o O S F f G A I;exact Zhq 18 m J C F D P K O S A f G I;exact Zhq 8 J C F D M P K O B A I f G;exact Zhq 9 J C F M D P K O B A f G I;obtain J|J|J|⟨J,g⟩|J|J|J:=h.zero67;exact yk 8 G J;exact gk 0 j J;exact Zhq 12 C J F D M P K I A S B f G
  exact Zhq 7 J g C D M hz.hw O I B f F A l;exact Zhq 19 hz.hw m J C D P K S F A f G I;exact Zhq 6 P J C D M hz.hw O F K B f A l;exact Zhq 9 J C F M D P K O B A f G I;exact Zhq 16 U N C F D P K av O I S A B
  have tf:4*(k-r+w)<= -1024:=(by omega);obtain N|⟨N,YA⟩:=h.cash67;obtain G|G:=ubS h.q.hp (by decide) (127);exact Zad 26 B tf YB o G;obtain W|⟨W,j⟩:=h.neg hz;exact Zoz 11 C E F kz h.q.hK Q G A f N R W;exact Zoz 10 C E F G j W A o R f N Q;obtain G|⟨G,U⟩:=h.neg hz;exact Zoz 12 C E N F tf uk kz o R A Q G;exact Zhq 15 YA E C F av tf U YB A um R G Q
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 J o hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,R,W,O,N,S,f,V,j,P,Q,s,K,n⟩:=h.basics
  have B:=h.pay.pos
  have E:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hL
  have U:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨C,A⟩|⟨C,A⟩:=cost
  obtain M|M:=hf;obtain D|D:=more (by omega);exact Ztu 4 h.so A D S P Q B I h.pay.pole.1 M F h.b0 R K J E;exact Ziy 23 C A D h.so B I O h.b0 N U F K E J;obtain D|D:=more (by omega);exact Ztu 5 h.so A C D S R B h.pay.pole.1 I F h.b0 P Q K E J;exact Ziy 23 C A D h.so B I O h.b0 N U F K E J;exact Ziy 22 C h.so B A I O h.b0 K gr her E N U F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev f ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,W,um,V,o,j,uk,ur,s,l,ya,ay,x,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.2
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have K:=h.so
  have N:=h.b0
  have Q:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step f
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨J,O⟩|⟨J,O,P,U⟩|⟨J,O,P,U⟩|⟨J,O,P⟩:=eqn;obtain E|E:=nu;exact ZjV 7 E hk K j W O A C hL J D N l ya I f B;exact ZlL 17 K hk A O V hL N o Q E D I J B f;obtain E|E:=nu;exact ZjV 8 E hk K j W U A C O J D N l ya I f B;exact ZlL 18 K hk A U V O N o Q E D I J B f;obtain E|E:=nu;exact ZjV 9 E hk K j W U A C O J D N l ya I f B;exact ZlL 19 K hk A U V O N o Q E D I J B f;obtain E|E:=nu;exact Ztu 3 hk lmu E K j rv s V A P C N I D F B
  obtain S|⟨S,g⟩:=uca nuq;exact ZlL 20 K hk A P V J N o Q E D I S F B;obtain R|⟨R,d⟩:=h.cash67;obtain m|⟨m,YF,YE,YD,YC,YA⟩:=h.vCases;exact Ziy 21 K hk A P V J N s re W B I F m;exact Ziy 20 K hk A P C J N I D F rv m YA B;exact ZlL 9 hk d K A P j J rv s re B W I N F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain J|J:=nu;exact ZjV 6 A y C lmu K N J hs j l ya s D W x F B;obtain E|⟨E,n⟩:=uca nuq;exact ZlL 15 K hk A y V lmu N o Q J D x E F B;obtain S|⟨S,g⟩:=h.cash67;obtain R|⟨R,d,YI,YH,YG,YB⟩:=h.vCases;exact ZlL 16 K hk A y E N n re B V x F S D R;exact ZlL 14 K hk A y C E N n x F D rv R YB B;exact Ztu 2 hk g K A y j E rv s re n B W N x F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,g,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.2
  have C:=h.q.he.2
  have D:=h.q.hc
  have E:=h.q.hv.1
  have M:=h.q.hL
  have N:=high.w2
  have O:=h.pay.pole.1
  have S:=h.pay.pos
  have j:=h.b0
  have m:=h.q.hi
  have YC:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨f,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,s⟩|⟨I,s⟩|⟨I,s⟩:=h.bucket x
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨F,J,Q,YB⟩|⟨F,J,Q⟩|⟨F,J,Q⟩|⟨F,J⟩|⟨F,J,Q,YB⟩|⟨F,J,Q⟩|⟨F,J,Q,_⟩|⟨F,J⟩:=one;exact Zaa 11 E YC F A h.so B hw j x;exact Zaa 18 E YC F A h.so B hw j x;exact Ztu 6 hw la F A g yn ya E S Q O J D C j x;exact Ztu 0 F la A g yn ya un J m S O M D j x C;exact Ztu 1 F la A g yn ya un YB m S O J D j x C;obtain R|R:=ubS h.q.hp (by decide) (357);exact Zah 26 C F h.so j A R B YC E x;obtain K|⟨K,P,W,U,l,YF⟩:=h.vCases;exact ZlL 8 F n g la A Q S M m R K D j x C
  exact ZlL 7 F h.so A Q S O M B j D m x P C YF;obtain ⟨R,V⟩|⟨R,V,YA,o⟩|⟨R,V,YA,o⟩|⟨R,V,YA,o,YG⟩|⟨R,V,YA,o,YG⟩:=h.ubv high;obtain K|⟨K,P⟩:=h.cash67;exact yk 6 R K;obtain d|d:=ubS h.q.hp (by decide) (340);exact Zaj 8 C f d B E YC x;exact ZoA 6 N P h.pay.floor F A f g uv B Q J D C I;obtain K|K:=ubS h.q.hp (by decide) (340);exact Zaj 8 C f K B E YC x;exact ZlL 21 B YA o N F A Q J K C D n R I;obtain ⟨K,P⟩|K|⟨K,P,W,U⟩|⟨K,P,W,U⟩:=h.ueM high;exact yk 8 R K;exact ZlL 22 V o F N f A Q J K D n R C I
  exact ZlL 13 A N U F W ie B Q J D n R P I;obtain d|d:=ubS h.q.hp (by decide) (418);obtain YD|⟨YD,YE,YK,YJ,YI,YH⟩:=h.vCases;exact ZoA 3 U Q J F A f V P D n R C I YD;exact yk 5 P YE;exact ZlL 23 Q h.pay.floor A n F high.w5 d ie J B D uv un I;exact ZlL 26 V o F A f Q J D n R ie B E I;exact ZlL 26 V o F A f Q J D n R ie B E I;obtain ⟨R,V⟩|R:=se I F;simp only at V;obtain ⟨K,P⟩|⟨K,P,W,U⟩|⟨K,P,W,U⟩|⟨K,P,W,U,l⟩|⟨K,P,W,U,l⟩:=h.ubv high;exact ZoA 4 N P h.pay.floor F g A f V M D B E I C
  exact ZoA 1 W U A F N V M B D n K C E I;exact ZlL 24 high.w5 f U F A N B V M D n K C I;exact ZlL 27 P U F A f V M D n K ie B E I;exact ZlL 27 P U F A f V M D n K ie B E I;obtain ⟨K,P⟩|⟨K,P,W,U⟩|⟨K,P,W,U⟩|⟨K,P,W,U,l⟩|⟨K,P,W,U,l⟩:=h.ubv high;exact ZoA 5 N P h.pay.floor R g A f J M D B E I C;exact ZoA 2 W U A R N J M B D n K C E I;exact ZlL 25 high.w5 f U R A N B J M D n K C I;exact ZoA 0 P U R A f J M D n K ie B E I;exact ZoA 0 P U R A f J M D n K ie B E I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlL 10 A la N f g y S M O un j m s I C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlL 11 A la N f g y S M O un j m cm I C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlL 12 A la N f g y S M O un I j m s C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xen (z:wb9) (pay:∀ (d:Line53),ub6 .f 1024 d -> 0<=T0 1024 z d):qZA z:=by
 have h:=pay ⟨27034853,27034853,-33554969,5346542,21800016,-27146418,-380420,0,10132078,10,667376,998279,-15978508,0,1071499,0,390141⟩ ⟨by decide,by decide,by decide,qhi⟩
 dsimp only [qZA,holds,coords,xd6,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qaO:JRulesB72 .z .skip 64 ⟨65686503,27858490,-121054884,24067623,42644534,-66712017,-3790414,0,29299916,115536127,0,19427029,-35589573,0,5880449,0,34111⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,W,um,V,s,av,uk,ur,n,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have E:=h.q.hi
  have F:=h.q.hL
  have G:=h.bi
  have K:=h.q.hv.1
  have O:=h.q.he.2
  have Q:=h.q.hr
  have m:=h.pay.pole.1
  have x:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,U,P,l,o,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,D,YA,S⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩:=cost
  obtain N|⟨N,j,YE,YD,YC,YB⟩:=h.vCases;obtain ⟨J,I⟩|⟨J,I⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩:=h.ucJ;exact ZcL 23 n o C P G U S D K B J W;obtain d|d:=ubS h.q.hp (by decide) (0);exact ZcL 24 E o J V C P G g S D B N;exact ZcL 22 C J x V S G E D d O B N;exact ZaE 16 E C J V I M P G S D B O N;exact ZaE 16 E C J V I M P G S D B O N;exact ZaE 16 E C J V I M P G S D B O N;exact ZaE 16 E C J V I M P G S D B O N;exact ZaE 16 E C J V I M P G S D B O N;exact ZeS 4 S C D B U f l G E m W N
  obtain N|⟨N,j⟩|N:=h.noGPay;exact ZaE 18 um az V N C P D F B G f h.q.he.1 K;exact ZcL 27 Q n C P G U D F K B N W;obtain ⟨J,I⟩|⟨J,I⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩:=h.ucJ;exact ZcL 26 Q n C P U g G D F B W J;exact ZaE 15 C I D F h.limit U f s B G E V W;exact ZcL 25 E Q C P G U D F K B V W;exact ZcL 25 E Q C P G U D F K B V W;exact ZeS 0 Q n C P G U D F K B V W;exact ZcL 25 E Q C P G U D F K B V W;exact ZcL 25 E Q C P G U D F K B V W;exact ZeS 1 Q n C P G U D F K B m W;obtain N|⟨N,j⟩|N:=h.noGPay
  exact Zaq 13 h.q.he.1 C N az x hz.hw h.b0 h.q.hv.2 K;exact ZeS 3 Q n C P G U D F K B N W;exact ZeS 2 Q n C P U g G D F B m W;obtain N|⟨N,j⟩:=h.neg hz;obtain ⟨J,I⟩|⟨J,I⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩:=h.ucJ;exact ZeS 5 D C uk l f O F B G E J N;exact ZeS 7 J V D C o l f O F B G E;exact ZaE 17 C D M I x F V f s W B G E;exact ZaE 17 C D M I x F V f s W B G E;exact ZaE 17 C D M I x F V f s W B G E;exact ZaE 17 C D M I x F V f s W B G E;exact ZaE 17 C D M I x F V f s W B G E
  exact ZeS 6 um V D F C j f O B N G E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 O K hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,R,S,N,P,V,U,j,m,W,f,s,M,o⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hL
  have F:=h.q.hv.2
  have I:=h.q.hi
  have Q:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside O hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,E⟩|⟨B,C,E⟩|⟨B,C⟩:=cost
  exact Zkf 10 C h.so D M gr U N h.pay.pole.1 her K F Q I;obtain J|J:=hf;exact Zkf 11 P B h.so N C D K F M J Q h.b0 O;exact ZrR 20 B h.so J C D Q V K I h.pay.pole.1 h.q.he.1 R M O;exact Zkf 14 S B E h.so N D K her gr M O Q I;exact Zkf 13 P N E D M gr B hw her K F Q I;exact Zkf 12 P N C D M gr B hw her K F Q I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev R Q hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,j,x,U,f,m,d,n,s,V,W,ay,o,l⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have I:=h.q.hc
  have J:=h.q.he.1
  have K:=h.q.hi
  have N:=h.so
  have O:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain E|E:=h.step R
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,F⟩|⟨C,F,S,P⟩|⟨C,F,S,P⟩|⟨C,F,S⟩:=eqn
  have lh:=(logs rfl E).1 hL;obtain D|D:=nu;exact ZpL 24 hs N D F O Q m V W lh C B R I J j;exact ZrR 25 hk N F Q f U O D K lh B I C R;obtain D|D:=nu;exact ZpL 25 hs N D P O Q m V W F C B R I J j;exact ZrR 26 hk N P Q f U O D K F B I C R;obtain D|D:=nu;exact ZpL 26 hs N D P O Q m V W F C B R I J j;exact ZrR 27 hk N P Q f U O D K F B I C R
  have lz:=(logs rfl E).2 C;exact Zkf 9 hk N S lz n rv Q J O K B I E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact ZpL 23 hk y lmu C N s U B Q J O V W o K E;exact ZrR 24 hk N y lmu C Q rv n U B o E O K
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,s,uv,f,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=high.eq
  have F:=h.q.he.1
  have I:=h.q.hc
  have M:=h.q.hi
  have N:=h.q.hL
  have O:=h.q.hv.1
  have P:=high.w2
  have R:=h.bi
  have V:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have d:=high.hi
  have W:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,j⟩|⟨E,j⟩|⟨E,j⟩:=h.bucket d
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,K,J,g⟩|⟨D,K,J⟩|⟨D,K,J⟩|⟨D,K⟩|⟨D,K,J,g⟩|⟨D,K,J⟩|⟨D,K,J,_⟩|⟨D,K⟩:=one
  have lz:=(logs rfl E).1 K;exact Zaa 7 O h.q.ha D C V h.q.hv.2 hw h.b0 d;exact Zaa 14 O h.q.ha D C V h.q.hv.2 hw h.b0 d
  have lz:=(logs rfl E).1 K;exact Znr 1 C W V D hw J h.b0 lz B I f d l O;exact ZrR 21 D V C K N R f W M B d I F l
  have lz:=(logs rfl E).1 K;exact ZrR 22 D V C g R f W M lz B d I F l;obtain Q|⟨Q,S,n,m,YB,YD⟩:=h.vCases;obtain U|U:=ubS h.q.hp (by decide) (22);obtain YA|YA:=step53 i (0);exact Zej 12 f D s la C U J N O I h.b0 yn ya YA d;exact Zej 11 V f s la D C J N yn ya I W O d YA;exact Znr 5 f D C V s J N R M I E U F Q;obtain U|U:=ubS h.q.hp (by decide) (22);exact Zal 2 h.q.he.2 D m C U S d;exact Znr 8 J N D I B C U W Q S R YD E M
  have lz:=(logs rfl E).1 K;obtain ⟨Q,S⟩|⟨Q,S,n,m⟩|⟨Q,S,n,m⟩|⟨Q,S,n,m,YB⟩|⟨Q,S,n,m,YB⟩:=h.ubv high;exact Znr 4 x D f C P J W F lz Q I R M E;exact Zej 10 C Q s D P J yn ya R W lz O I E F;obtain U|⟨U,YC,YI,YH,YG,YF⟩:=h.vCases;exact Zej 13 Q s J D lz C x I S R M yn ya E U;exact Zag 9 h.q.he.2 n P M YC U;exact Znr 3 C Q s D S x J W F lz I E R M;exact Znr 3 C Q s D S x J W F lz I E R M;obtain ⟨Q,S⟩|Q:=se E D;simp only at S;exact Znr 6 S D P x f R W O N s B I E F;exact Znr 2 C Q P x f W R K N s B I E F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Znr 0 C V P x f W R y N B l F j E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain o|⟨o,YE,YJ⟩|o:=hb3 E;exact Znr 9 o V C y N R f W M B F l cm E;exact ZrR 23 o V P x f W y YE R B l cm E M;exact Znr 7 y o P x cm E f R W O N s B F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Znr 10 P la V C R W f y E N B l j F
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qCl (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jqY z:=by
 have h:=pay ⟨65686503,27858490,-121054884,24067623,42644534,-66712017,-3790414,0,29299916,115536127,0,19427029,-35589573,0,5880449,0,34111⟩ (0) (0) ⟨by decide,by decide,by decide,qaO⟩
 dsimp only [jqY,holds,coords,qIX,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qbx:JRulesB72 .e .psi 256 ⟨14996983,14996983,-26524692,3464715,14736317,-18200892,-2913625,0,4000000010,44089113,465849,3096761,-8080575,921999,750899,0,408268⟩ 67836 248914:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have E:=h.q.he.1
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hv.2
  have K:=h.pay.pole.1
  have M:=h.limit
  have N:=h.pay.pos
  have R:=h.q.hr
  have V:=h.q.hi
  have YE:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨g,j,W,kz,YG,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨D,G,YK,o⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩:=cost
  ·have f:0<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YB,P,YD,d⟩|⟨YB,P,YD,d,YJ⟩:=uqn (mix) D (by decide)
   ·obtain S|⟨S,YF,YQ,YP,YO,YN⟩:=h.vCases
    ·obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·obtain ⟨U,s⟩|⟨U,s⟩|⟨U,s,YA,YC⟩|⟨U,s,YA,YC⟩|⟨U,s,YA,YC⟩|⟨U,s,YA,YC⟩|⟨U,s,YA,YC⟩:=h.ucJ
      ·exact ZrO 27 R D W ue j re d f N o I G U A S B
      ·obtain O|O:=step53 i (0)
       ·exact ZnK 4 h.q.hK D W re d f N o I G x U A h.bi h.b0 S B
       ·obtain YI|YI:=step53 k (-1)
        ·exact ZnK 1 d f N o I G h.so g C h.b0 K A R uk O YI B
        ·exact ZnK 0 d f N o I G D x U g J YI A R O B
      ·exact Zna 16 YA D s d f N o I G x U Q ay A V YE S B
      ·exact Zna 15 YA D s d f N o I G x U Q ay g S A V B
      ·exact Zna 16 YA D s d f N o I G x U Q ay A V YE S B
      ·exact Zna 17 YA YC D s d f o I G x U A Q ay g S V B
      ·exact Zna 13 D YC YA s d f o I G x U V A Q ay YE S B
     ·obtain U|U:=step53 i (0)
      ·obtain O|O:=step53 e (0)
       ·exact Zna 14 h.so D x uk d f N o I G M h.bi h.b0 Q ya A O S B
       ·exact ZrO 24 D W ue O d f N o I G K U A S B
      ·obtain O|O:=step53 k (-1)
       ·exact ZnK 1 d f N o I G h.so g C h.b0 K A R uk U O B
       ·exact Zna 18 d f N o I G j g J K D M Q ya O A U B
    ·obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact ZnK 2 d f N o I G K D j g kz A V un S B
     ·exact Zac 3 ya Q YF
   ·exact ZnK 3 kz D W j ue YJ f N o G d V K un A B
  ·have f:-512<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YB,P⟩|⟨YB,P,YD⟩:=uhz (mix) D (by decide)
   ·obtain S|⟨S,YF⟩|S:=h.noGPay
    ·exact Zae 9 E D S az h.so hz.hw h.b0 J C
    ·obtain Q|⟨Q,n⟩:=h.cash67
     ·exact yk 6 S Q
     ·exact Zna 19 P f n D W ur V G F I av S yn ya A E C B
    ·obtain ⟨Q,n⟩|⟨Q,n⟩|⟨Q,n,l,m⟩|⟨Q,n,l,m⟩|⟨Q,n,l,m⟩|⟨Q,n,l,m⟩|⟨Q,n,l,m⟩:=h.ucJ
     ·exact ZsX 24 P n S f G F av j D W R I A g E C B
     ·exact ZsX 6 D S n P f G F M j g J C I x A un B
     ·exact Zph 1 P f m G F I D W E M R x Q J A C B
     ·exact Zph 12 YE m D W M g j P f G F I C x A un B
     ·exact Zph 0 P f m G F I D l W R g x Q J C A B
     ·obtain U|⟨U,s,YA,YC,YM,YL⟩:=h.vCases
      ·obtain O|O|O|⟨O,YH⟩|O|O|O:=h.zero67
       ·exact yk 8 Q O
       ·exact gk 0 n O
       ·exact ZsX 26 P f O G F I M D W R x Q g A E C B
       ·exact Zph 3 P YH D W g f G F I M J C x Q R A B
       ·exact Zph 8 m O P f F G I x Q D W E A J C R B
       ·exact ZsX 12 O P f G F D W E I M J C x Q R A B
       ·exact ZsX 16 O P f G F I M D W E x Q J C R A B
      ·obtain O|O|O|⟨O,YH⟩|O|O|O:=h.zero67
       ·exact yk 8 Q O
       ·exact gk 0 n O
       ·exact ZsX 10 O m D P f G F I K V A j E s U un B
       ·exact ZsX 9 YH m D P f G F I K V A j E s un U B
       ·exact ZsX 8 O m D P f G F I V K A j E s U un B
       ·exact ZsX 14 O m D P f G F I V K A j E s U un B
       ·exact ZsX 18 O m D P f G F I K V A j E s U un B
     ·obtain U|U|U|⟨U,s⟩|U|U|U:=h.zero67
      ·exact yk 8 Q U
      ·exact gk 0 n U
      ·exact ZsX 27 P f U G M D W j x Q F I g A E C B
      ·obtain O|O|O|O|⟨O,YH⟩|O|O|O:=h.ucM
       ·exact yk 8 Q O
       ·exact gk 0 n O
       ·exact Zph 11 m s D W P j re G f F I x A un O R B
       ·exact ZsX 25 P f O G M D W j x Q F I g A E C B
       ·exact Zph 2 P YH D W g f G F I M J C x Q R A B
       ·exact Zph 9 m O P G f F I D x Q W E A J C R B
       ·exact ZsX 11 O P f G F I M x D W j E J A un C B
       ·exact ZsX 15 O P f G F I M x D W J j A E un C B
      ·exact Zph 10 m U P G f F I D x Q W E A J C R B
      ·exact ZsX 13 U P f G F I M x D W j E J A un C B
      ·exact ZsX 17 U P f G F I M x D W J j A E un C B
   ·exact Zph 7 rb h.pay.floor az YD f G F D W j E P um A J C B
  ·have f:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YB,P⟩:=ugc (mix) D (by decide)
   obtain S|⟨S,YF⟩|S:=h.noGPay
   ·exact Zae 14 E D S az h.so hz.hw h.b0 J C
   ·exact ZsX 20 P YF h.pay.floor G f F I av j D W R A g E C B
   ·obtain ⟨Q,n⟩|⟨Q,n⟩|⟨Q,n,l,m⟩|⟨Q,n,l,m⟩|⟨Q,n,l,m⟩|⟨Q,n,l,m⟩|⟨Q,n,l,m⟩:=h.ucJ
    ·exact ZsX 21 P n S f G F av j D W R I A g E C B
    ·exact ZsX 7 D S n P f G F M j g J C I x A un B
    ·exact ZsX 23 P f m G F I D W E M R x Q J A C B
    ·exact Zph 13 YE m D W M g j P f G F I C x A un B
    ·exact ZsX 22 P f m G F I D l W R g x Q J C A B
    ·exact Zph 5 S m D P f G F I M j g V uv x A un B
    ·exact Zph 6 S m D P f G F M j g V I uv x un A B
  ·have f:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YB,P⟩:=ugT (mix) D (by decide)
   obtain S|⟨S,YF⟩|S:=h.noGPay
   ·exact Zaq 15 E D S az h.so hz.hw h.b0 J C
   ·exact ZsX 19 P YF h.pay.floor G f F I av j D W R A g E C B
   ·exact Zph 4 S av j D W R P f G F E I K A J C B
  ·have f:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YB,P,YD⟩|⟨YB,P,YD⟩|⟨YB,P⟩:=uqo (mix) D (by decide)
   ·obtain S|S:=ubS h.q.hp (by decide) (31)
    ·exact Zai 0 C D YG g S
    ·exact ZrO 25 YB G YG x uv kz g S YD f N F I A V B
   ·exact ZrO 26 uv G D x uk g kz YG YD f N F P A V B
   ·obtain S|S:=ubS h.q.hp (by decide) (63)
    ·exact Zai 9 C YB YG g S
    ·exact ZnK 5 uk P G x YG uv kz g S f N F I A V B
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 R f hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,g,o,uv,j,uk,ur,ue,x,d,ay,U,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have D:=h.q.he.1
  have E:=h.q.hL
  have I:=h.q.hi
  have J:=h.pay.pole.1
  have M:=h.cz
  have V:=h.so
  have W:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have S:-1024<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨C,F⟩|⟨C,F⟩|⟨C,F,Q⟩|⟨C,F,Q⟩|⟨C,F⟩:=cost
  obtain ⟨P,N⟩|⟨P,N,O⟩:=ulh (ucN mix hp) C (by decide);obtain K|K:=hf;exact Ztv 17 D lf N h.pay.floor F j f S E M uk h.q.hK J K I A U R;exact Zrh 12 C N F V K I S E B M j x d J W A un D U R;obtain K|K:=hf;exact Znb 6 P F V O S B E M W o f D g A K I U R;exact Zrh 11 C F V K O I S E B M j x d J W A un D U R
  obtain ⟨P,N,O⟩:=uet (ucN mix hp) C (by decide);obtain K|K:=hf;exact Znb 0 C V O S B F E M W o f D g A K I U R;obtain l|l:=h.far1 R more C;obtain n|n:=ubS h.q.hp (by decide) (140);exact ZpR 24 C V f K n O S B F E M J j W A h.q.hv.1 x d U R;obtain m|⟨m,YA⟩:=h.cash67;obtain s|s:=step53 k (115);exact Zjw 27 C V f n O S B F E M o m A W s h.q.hv.1 U R;exact ZpR 22 C K O S B F E M f j o m x d A s I U R;exact ZlG 27 C V j K O B F S E M W m n A f I D U R
  exact ZpR 23 C V K O I F S E B M j x d J W A un D U l;obtain ⟨P,N,O⟩|⟨P,N⟩:=umh (ucN mix hp) C (by decide);exact Znb 7 C Q V O S B M N W o uv A f D I gr U R;obtain K|K:=hf;exact Znb 8 P Q V N S B E M W o f D g A K I U R;exact Ztv 20 N S h.pay.floor Q E M j f D J P K hw gr A I U R
  obtain ⟨P,N⟩:=uqh (ucN mix hp) C (by decide);exact Ztv 19 N S h.pay.floor j f D Q E M C o g A hw gr I U R
  obtain ⟨P,N⟩:=uqi (ucN mix hp) C (by decide);exact Ztv 18 N S h.pay.floor j f D F E M C o g A hw gr I U R
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev V U hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,s,f,uv,j,l,x,ue,o,m,ay,g,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have E:=h.pay.pole.1
  have F:=h.q.hi
  have I:=h.q.hc
  have N:=h.cz
  have P:=h.so
  have Q:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain J|J:=h.step V
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 J;simp only[ubq,psiSpec] at eqn2;specialize eqn3 J;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain K|K:=nu;obtain S|S:=ubS h.q.hp (by decide) (134);exact ZhS 13 K P hs U S wx3 O B wx1 N hL Q E j wx0 A h.q.hv.1 o m V I;exact Zrh 7 wx3 O B f j K wx0 wx1 N P hs hL Q J S A U F C I
  exact Ztv 21 wx3 O B P hs wx1 N hL Q f U C s K wx0 A F V I;obtain K|K:=nu;exact ZhS 10 hs P K wx7 F wx3 O B wx1 N j o m Q E wx0 A d V C I;exact Ztv 26 wx7 O B P hs wx3 N wx1 Q f U C s K wx0 A F V I;obtain K|K:=nu;exact ZhS 11 hs P K wx7 F wx3 O B wx1 N j o m Q E wx0 A d V C I;exact Ztv 27 wx7 O B P hs wx3 N wx1 Q f U C s K wx0 A F V I;obtain K|K:=nu;exact Zrh 14 wx5 O B wx2 N lmu K P Q hs J j rv x F E d A C I;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact Znb 9 wx5 O B h.q.hs hs wx2 U C N wx0 E x h.q.hr J A F I;obtain n|⟨n,YA⟩:=uca nuq;exact Zfl 2 wx5 O B P hs wx2 N wx0 Q f U C s K n J A F I;exact Zrh 13 wx5 f l hk hs O U C B wx2 N wx0 h.limit S m J A F I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67
  have O:=rest3 (by omega);norm_num[urn,eSpec] at O;obtain W|W:=nu;exact ZhS 12 W P hs w71 y71 lmu hL O B N Q j U F E o m A C g J;exact Ztv 13 w71 O B P hs y71 N lmu Q W E x rv U F A C g J
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,l,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hc
  have E:=h.q.he.1
  have F:=h.pay.pos
  have I:=h.q.hv.1
  have K:=h.q.hL
  have M:=h.cz
  have P:=h.q.hi
  have W:=high.w2
  have f:=h.pay.pole.1
  have m:=h.b0
  have s:=h.so
  have YH:=h.q.hv.2
  have YO:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have g:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain N|⟨N,YI⟩|⟨N,YI⟩|⟨N,YI⟩:=h.bucket hg
  ·specialize one N
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY N
   simp only[Main,ubq,psiSpec] at extra
   specialize jm N
   simp only[Main,urn,eSpec] at jm
   obtain ⟨D,O,S,YC⟩|⟨D,O,S⟩|⟨D,O,S⟩|⟨D,O⟩|⟨D,O,S,YC⟩|⟨D,O,S⟩|⟨D,O,S,_⟩|⟨D,O⟩:=one
   ·have j:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YG,o,n,YF⟩:=wcn (extra) D (by decide)
    exact Zaa 9 I h.q.ha D B s YH hw m hg
   ·have j:0<=yJ:=by clear*-jm D;omega
    obtain ⟨YG,o,n⟩:=wco (extra) D (by decide)
    exact Zaa 16 I h.q.ha D B s YH hw m hg
   ·have j:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨YG,o,n⟩:=uqj (extra) D (by decide)
    exact Zrh 5 hw D s B g n j F S M O f av yn ya A m hg I C
   ·have j:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨YG,o⟩:=uqk (extra) D (by decide)
    obtain U|U:=ubS h.q.hp (by decide) (115)
    ·obtain J|J:=step53 i (0)
     ·obtain Q|Q:=step53 e (0)
      ·exact Zan 3 I s D m B h.q.ha J hg U Q
      ·exact Ztv 1 D la av B o j F O K M un f U m J A hg Q C
     ·exact ZpR 25 D s B o O j K F M l av m yn ya A hg g I J C
    ·obtain J|⟨J,R⟩:=h.cash67
     ·obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
      ·obtain x|x:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
       ·exact Zrh 6 o j F O K M D l J B x ay A g U E N P C
       ·exact Znb 2 D s o j F O K M m l J N A g U E P C
      ·exact ZpR 26 D s B o O j K F M l J m A g P Q ya hg E C
     ·obtain Q|⟨Q,YN,YM,YQ,YP⟩:=h.uCases
      ·exact Znb 1 D s o j F O K M m J N A g U E Q P C
      ·obtain x|x:=ubS h.q.hp (by decide) (116)
       ·exact Ztv 0 D s g x B o j F O K M J m A uv I hg YM C
       ·exact Ztv 2 D R B s o j O K M J P m uv A N x I E C
   ·have j:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YG,o,n,YF⟩:=uql (extra) D (by decide)
    obtain U|U:=ubS h.q.hp (by decide) (102)
    ·obtain J|J:=step53 i (0)
     ·exact Ztv 4 D la B U YF j F YC M O f A m av I un hg J C
     ·exact ZpR 27 D s B YF YC j F O M l av m yn ya A hg g I J C
    ·obtain J|⟨J,R⟩:=h.cash67
     ·obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·exact Zrh 10 YF j F YC M D O l J B Q ay A g U E N P C
      ·exact Zrh 0 D s B YF YC j F O M l J m A g P Q ya hg E C
     ·obtain Q|⟨Q,YN,YM,YQ,YP⟩:=h.uCases
      ·exact Znb 3 D s YF j F YC M O m J N A g U E Q P C
      ·exact Ztv 3 D s B YF P YC j F O M J uv I m A hg YM E C
   ·have j:0<=yJ:=by clear*-jm D;omega
    obtain ⟨YG,o,n⟩:=uqm (extra) D (by decide)
    obtain U|U:=ubS h.q.hp (by decide) (89)
    ·exact Zrh 1 D s g B U n j F S K M f av m A I yn ya hg C
    ·obtain ⟨J,R⟩|J|⟨J,R,d,V⟩|⟨J,R,d,V⟩:=h.ueM high
     ·obtain Q|⟨Q,YN,YM,YQ,YP⟩:=h.uCases
      ·exact Znb 4 D s n j F S K M m J N A g U E Q P C
      ·exact Ztv 5 D s B n P S j K F M J uv I m A hg YM E C
     ·obtain Q|⟨Q,YN⟩:=h.cash67
      ·exact Ztv 25 n j F S K M D l Q B J A g U E N P C
      ·obtain x|⟨x,YJ,YL,YK,YR⟩:=h.uCases
       ·exact Ztv 24 n j F S K M D Q B J A x g U E N P C
       ·exact yk 9 J YL
     ·obtain Q|Q:=ubS h.q.hp (by decide) (90)
      ·obtain x|⟨x,YJ,YL,YK,YR,YU⟩:=h.vCases
       ·exact Ztv 6 D s g Q B n j F S K M l J m A I hg R C
       ·exact yk 5 R YJ
      ·exact Znb 5 D s n j F S K M m l J N A g Q E P C
     ·exact Ztv 7 B h.pay.floor d D s n j S K M l J A YH m YO I hg C
   ·have j:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨YG,o,n,_⟩:=uiO (extra) D (by decide)
    obtain U|⟨U,YA,YW,YV,YT,YS⟩:=h.vCases
    ·obtain ⟨J,R⟩|⟨J,R,d,V⟩|⟨J,R,d,V⟩|⟨J,R,d,V,YE⟩|⟨J,R,d,V,YE⟩:=h.ubv high
     ·obtain Q|⟨Q,YN⟩:=h.cash67
      ·exact yk 6 J Q
      ·exact Zfl 8 W YN av D B lm n j S M O J P A U E N C
     ·obtain Q|Q:=ubS h.q.hp (by decide) (85)
      ·obtain x|x:=step53 i (0)
       ·exact Zrh 3 B V D d Q n j S M O l J A I yn ya hg x C
       ·obtain YD|YD:=ubS h.q.hp (by decide) (84)
        ·exact Zaj 7 YO lm YD YH I h.q.ha hg
        ·obtain YB|YB:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
         ·exact Zrh 8 n j V S M O D l J A B YB ay YD g I N x C
         ·exact Zal 6 YO B R Q YB ya hg
      ·obtain ⟨x,YJ⟩|x|⟨x,YJ,YL,YK⟩|⟨x,YJ,YL,YK⟩:=h.ueM high
       ·exact yk 8 J x
       ·obtain YD|YD:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
        ·obtain YB|YB:=step53 p (839)
         ·exact Zfl 6 V D g B Q n j S M O l J A YB x I C N
         ·exact Ztv 22 n j S YB M D O l J B x A P N U Q E C
        ·exact Zac 4 ya YD x
       ·obtain YD|YD:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
        ·exact Zac 13 ay YD YJ
        ·obtain YB|YB:=step53 p (829)
         ·exact Ztv 14 R YK D B Q g n j S M O YB l J U A N C
         ·exact Zrh 2 B D R n j S YB M O l J N A P YD ya E U C
       ·exact Ztv 11 B YL YK D R Q n j S M O l J A P N U C
     ·exact Zrh 9 n j V S M D B lm yn ya O l J R P A N U C
     ·exact Zfl 3 R V D B lm n j S M O l J A g I E N C
     ·obtain Q|Q:=ubS h.q.hp (by decide) (85)
      ·exact Zak 24 I B R lm Q g YH hg
      ·exact Ztv 23 n V D B lm g I j S M O l J Q A E N C
    ·obtain ⟨J,R⟩|⟨J,R,d,V⟩|⟨J,R,d,V⟩|⟨J,R,d,V,YE⟩|⟨J,R,d,V,YE⟩:=h.ubv high
     ·exact yk 8 YT J
     ·exact Ztv 12 B V D W n j S M O YA f A YS g P N U C
     ·exact Zag 9 YO d W P YA U
     ·exact Zad 0 g W R YA U
     ·exact Zad 0 g W R YA U
   ·have j:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YG,o⟩:=ued (extra) D (by decide)
    obtain ⟨U,YA⟩|U:=se N D
    ·simp only at YA
     obtain ⟨J,R⟩|⟨J,R,d,V⟩|⟨J,R,d,V⟩|⟨J,R,d,V,YE⟩|⟨J,R,d,V,YE⟩:=h.ubv high
     ·exact Zfl 7 W R h.pay.floor D B lm av g o j YA K M un A E N C
     ·obtain Q|Q:=ubS h.q.hp (by decide) (85)
      ·exact Zrh 4 B V D W g Q o j YA K M yn ya l J N A I C
      ·exact Ztv 15 R V D B o j YA K M l J Q g E A P N C
     ·exact Zfl 0 high.w5 R V lm D W g o j YA K M l J A P N C
     ·exact Zfl 4 R V D B lm o j YA K M l J A g I E N C
     ·exact Zfl 4 R V D B lm o j YA K M l J A g I E N C
    ·obtain ⟨J,R⟩|⟨J,R,d,V⟩|⟨J,R,d,V⟩|⟨J,R,d,V,YE⟩|⟨J,R,d,V,YE⟩:=h.ubv high
     ·exact Zrh 15 W R h.pay.floor av U g lm B o j yn ya O K M A E N C
     ·exact Ztv 16 R V U B W o j O K M g l J A I E N C
     ·exact Zfl 1 high.w5 R V lm U W g o j O K M l J A P N C
     ·exact Zfl 5 R V U B lm o j O K M l J A g I E N C
     ·exact Zfl 5 R V U B lm o j O K M l J A g I E N C
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   exact Ztv 8 B s W lm av y2 j F y K M m P f un A E YI N
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   exact Ztv 9 B s W lm av y2 j F y K M m P f un A E cm N
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   exact Ztv 10 B s W lm av y2 N j F y K M m P f un A E YI
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qBV (z:wb9) (J:ℚ) (b:J+1024<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jdp z:=by
 have h:=pay ⟨14996983,14996983,-26524692,3464715,14736317,-18200892,-2913625,0,4000000010,44089113,465849,3096761,-8080575,921999,750899,0,408268⟩ (67836) (248914) ⟨by decide,by decide,by decide,qbx⟩
 dsimp only [jdp,holds,coords,qOO,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (995656:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qdG:JRulesB72 .e .psi 512 ⟨2560244687,2536922406,-2462623529,515791798,1484208317,-1999999975,-376204979,0,77711350,4000000010,36363637,554001638,-812336827,5858268,78360124,0,45519118⟩ 517190 21530307:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have D:=h.q.hi
  have E:=h.q.hL
  have G:=h.q.hv.1
  have I:=h.q.he.2
  have J:=h.bi
  have K:=h.cz
  have N:=h.limit
  have O:=h.q.he.1
  have Q:=h.pay.pos
  have f:=h.q.hv.2
  have n:=h.q.hr
  have o:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,m,U,kz,YD,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨C,F,YL,s⟩|⟨C,F⟩|⟨C,F⟩|⟨C,F⟩|⟨C,F⟩:=cost
  ·have j:0<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YB,P,g,YA⟩|⟨YB,P,g,YA,YF⟩:=uqn (mix) C (by decide)
   ·obtain V|⟨V,YC,YP,YO,YN,YM⟩:=h.vCases
    ·obtain ⟨M,R⟩|⟨M,R⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩:=h.ucJ
     ·exact Zrm 9 h.q.hs C U m YA K J j Q s B F A M D G un
     ·obtain d|d:=ubS h.q.hp (by decide) (0)
      ·exact Zrm 10 h.q.hs M x C U re YA K J j Q s B F A V D
      ·exact Zrm 5 h.so M x C U d YA K J j Q s B F A V D
     ·exact Zhr 22 C M x R W U YA K J j Q s B F A V I D
     ·exact Zhr 22 C M x R W U YA K J j Q s B F A V I D
     ·exact Zhr 22 C M x R W U YA K J j Q s B F A V I D
     ·obtain d|d:=ubS h.q.hp (by decide) (0)
      ·exact Zab 21 I W d C R
      ·exact Zrm 4 C M h.so x YA K j Q s B F h.b0 A d I D V
     ·exact Ztw 21 M W x S R C U YA K J j s B F I D G A
    ·exact Zrm 7 YA K J j Q s B F C A o m ez kz un D V
   ·obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
    ·exact Zrm 8 h.q.hs C m U re YF YA J j Q s B F G A o D
    ·exact ZrX 7 N V ya C U m YF YA J j Q s B F A o D G un
  ·have j:-1024<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YB,P⟩|⟨YB,P,g⟩:=uhz (mix) C (by decide)
   ·obtain V|⟨V,YC⟩|V:=h.noGPay
    ·exact Zae 10 O C V az h.so hz.hw h.b0 f G
    ·exact Ztw 8 P K YC h.pay.floor J j F B E av m C U f n A O G
    ·obtain ⟨M,R⟩|⟨M,R⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩:=h.ucJ
     ·exact Ztw 7 P R V K J j B E F av m C U n f A O G
     ·exact Zhr 23 C V R P K j J B E F N m ez I x A D un
     ·obtain d|⟨d,YE,YK,YJ,YI,YH⟩:=h.vCases
      ·exact Ztw 24 M x P K J j S F B E C U O N D n A G
      ·exact Ztw 10 P K J j S F B E C A o W m O D YE un d
     ·exact Ztw 11 P K J j S F B E C U N m I A D G x un
     ·exact Ztw 0 n M S C W U re x P K J j F B E D G A
     ·obtain d|⟨d,YE,YK,YJ,YI,YH⟩:=h.vCases
      ·obtain l|l|l|⟨l,YG⟩|l|l|l:=h.zero67
       ·exact yk 8 M l
       ·exact gk 0 R l
       ·exact Ztw 23 M x P K J j l F B E N C U D n A O G
       ·exact Ztw 19 re M x YG N C U hz.hw P K J j F B E D A d
       ·exact Ztw 20 re M S l x C U hz.hw P K J j F B E D A d
       ·exact Zhr 26 U M x l N C hz.hw re P K j J B E F D A d
       ·exact Zhr 27 U M x l N C re hz.hw P K j J B E F D A d
      ·exact Ztw 16 V S C P K J j B E F o A YE m O D un d
     ·exact Ztw 9 P K J j S F B E C U N m ez I A D x un
   ·obtain V|⟨V,YC⟩|V:=h.noGPay
    ·exact Zae 10 O C V az h.so hz.hw h.b0 f G
    ·exact Ztw 12 g YC h.pay.floor P J j F B E av m C U f n A O G
    ·obtain ⟨M,R⟩|⟨M,R⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩:=h.ucJ
     ·exact Ztw 13 g R V P J j B E F av m C U n f A O G
     ·exact Zhr 24 C V R g P j J B E F N m ez I x A D un
     ·exact Ztw 25 M x g P J j S F B E C U O N D n A G
     ·exact Ztw 15 g P J j S F B E C U N m I A D G x un
     ·exact Ztw 1 n M S C W U re x g P J j F B E D G A
     ·exact Ztw 17 V S C g P J j B E F N m ez I x A D un
     ·exact Ztw 14 g P J j S F B E C U N m ez I A D x un
  ·have j:-2048<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YB,P⟩:=ugc (mix) C (by decide)
   obtain V|⟨V,YC⟩|V:=h.noGPay
   ·exact Zae 15 O C V az h.so hz.hw h.b0 f G
   ·exact Ztw 4 P K YC h.pay.floor J j F B E av m C U f n A O G
   ·obtain ⟨M,R⟩|⟨M,R⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩:=h.ucJ
    ·exact Ztw 3 P R V K J j B E F av m C U n f A O G
    ·exact Zhr 25 C V R P K j J B E F N m ez I x A D un
    ·exact Ztw 22 M x P K J j S F B E C U O N D n A G
    ·exact Ztw 6 P K J j S F B E C U N m I A D G x un
    ·exact Ztw 2 n M S C W U re x P K J j F B E D G A
    ·exact Ztw 18 V S C P K J j B E F N m ez I x A D un
    ·exact Ztw 5 P K J j S F B E C U N m ez I A D x un
  ·have j:-2048<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YB,P⟩:=ugT (mix) C (by decide)
   exact Zrm 6 O rb C U m P K x o j J B E F A f G
  ·have j:-2048<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YB,P,g⟩|⟨YB,P,g⟩|⟨YB,P⟩:=uqo (mix) C (by decide)
   ·exact Zrm 12 uk x g K J j Q F B E C A YD kz ez I D
   ·exact Zrm 13 uk x g P J j Q F B E C A YD kz ez I D
   ·exact Zrm 11 uk x P K J j Q F B E YB A YD kz ez I D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 W f hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,d,n,uv,j,l,ur,ue,s,x,ay,V,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.pay.pos
  have J:=h.q.he.1
  have N:=h.cz
  have Q:=h.q.hv.2
  have m:=h.q.hv.1
  have o:=h.b0
  have g:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside W hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have U:-2048<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨C,E⟩|⟨C,E⟩|⟨C,E,R⟩|⟨C,E,R⟩|⟨C,E⟩:=cost
  obtain ⟨P,M⟩|⟨P,M,O⟩:=ulh (ucN mix hp) C (by decide);obtain K|K:=hf;obtain S|S:=ubV hb0 (by decide) (-49);exact ZrA 16 M N lf U E S h.bi V K W F B f Q l h.q.hK A D;exact ZlM 10 M N h.pay.floor E S h.bi U j F V f Q l un A B K D W;exact ZrY 18 C M E g K N U I F V j m D o B s x A W J;obtain K|K:=hf;exact ZrA 20 d P E g n O N U I F V o A f J K D W;exact ZrY 17 C E g K O N U I F V j m D o B s x A W J
  obtain ⟨P,M,O⟩:=uet (ucN mix hp) C (by decide);obtain K|K:=hf;exact ZrA 18 d C g n O N U I E F V o A f J K D W;obtain S|S:=h.far1 W more C;exact ZrY 8 C g K O N U I E F V j m D o B s x A W J;exact ZrY 9 C g K O N U I E F V j m D o B s x A S J;obtain ⟨P,M,O⟩|⟨P,M⟩:=umh (ucN mix hp) C (by decide);exact ZrA 21 d ef R C n O N U I V M o A f J gr W D;exact ZlM 21 M N h.bi U h.pay.floor j n B R F V P gr hw her f Q A D
  obtain ⟨P,M⟩:=uqh (ucN mix hp) C (by decide);exact ZlM 20 M N h.bi U h.pay.floor j n B R F V C gr hw her f Q A D
  obtain ⟨P,M⟩:=uqi (ucN mix hp) C (by decide);exact ZlM 19 M N h.bi U h.pay.floor j n B E F V C gr hw her f Q A D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U n hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,m,V,g,W,o,x,ue,f,j,ay,s,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have E:=h.pay.pole.1
  have I:=h.q.hi
  have K:=h.q.hc
  have N:=h.cz
  have O:=h.bi
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain J|J:=h.step U
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 J;simp only[ubq,psiSpec] at eqn2;specialize eqn3 J;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,P⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,P⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,P⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,P⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain F|F:=nu;exact Zru 21 F hk hs wx3 N O P B wx1 K hL wx0 W S I E f j A U C;exact ZlM 25 m V wx3 N O P B wx1 K hL hk hs A n C F wx0 I U;obtain F|F:=nu;exact Zru 22 F hk hs wx7 N O P B wx3 K wx1 wx0 W S I E f j A U C
  exact ZlM 26 m V wx7 N O P B wx3 K wx1 hk hs A n C F wx0 I U;obtain F|F:=nu;exact Zru 23 F hk hs wx7 N O P B wx3 K wx1 wx0 W S I E f j A U C;exact ZlM 27 m V wx7 N O P B wx3 K wx1 hk hs A n C F wx0 I U;obtain F|F:=nu;exact ZrY 16 x lmu F W o h.q.hs hs rv wx5 N O P B wx2 K J A E I C;exact ZrA 17 wx5 N P O B hs rv x o V K wx0 wx2 E A I J C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-1536+3*U67<=yT:=Zaf 4 y um67
  have w71:-1024+2*U67<=yW:=Zaf 6 y2 ur67
  have P:=rest3 (by omega);norm_num[urn,eSpec] at P;obtain Q|Q:=nu;exact Zru 20 Q hk hs w71 N y71 lmu hL O P B s W S I E f j A J C;obtain F|⟨F,d⟩:=uca nuq;exact ZlM 24 m V w71 N O P B y71 s lmu hk hs Q F J A n C I;exact ZlM 6 hk w71 y71 hs Q rv N O P B s F J o V E A C I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.1
  have E:=h.pay.pos
  have F:=h.q.hv.1
  have J:=h.q.hc
  have K:=h.q.hi
  have M:=h.q.hL
  have N:=h.cz
  have Q:=h.pay.pole.1
  have R:=high.w2
  have W:=h.bi
  have f:=h.b0
  have YC:=h.so
  have YG:=h.q.he.2
  have YM:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,g⟩|⟨I,g⟩|⟨I,g⟩:=h.bucket hg
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   obtain ⟨D,P,V,YH⟩|⟨D,P,V⟩|⟨D,P,V⟩|⟨D,P⟩|⟨D,P,V,YH⟩|⟨D,P,V⟩|⟨D,P,V,_⟩|⟨D,P⟩:=one
   ·have U:-2048<=yJ:=by clear*-jm D;omega
    obtain ⟨YB,j,s,YI⟩:=wcn (extra) D (by decide)
    exact Zaa 10 F YM D B YC h.q.hv.2 hw f hg
   ·have U:0<=yJ:=by clear*-jm D;omega
    obtain ⟨YB,j,s⟩:=wco (extra) D (by decide)
    exact Zaa 17 F YM D B YC h.q.hv.2 hw f hg
   ·have U:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YB,j,s⟩:=uqj (extra) D (by decide)
    exact ZlM 11 YC av D x la B hw l s N U E J P V A f hg F
   ·have U:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YB,j⟩:=uqk (extra) D (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (230)
    ·obtain O|O:=step53 i (0)
     ·exact ZrY 10 D la B S j N U E P J M av A Q yn ya F f O hg
     ·exact ZrY 13 av D x YC B j N U E P J M f A yn ya hg l F O
    ·exact ZlM 15 av D B YC x j N U E P J M f A I l S C K
   ·have U:-2048<=yJ:=by clear*-jm D;omega
    obtain ⟨YB,j,s,YI⟩:=uql (extra) D (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (204)
    ·exact ZlM 4 D la l B S YI N U E YH J P A Q av f un F hg
    ·obtain O|O:=step53 k (307)
     ·exact ZlM 16 av D B x YC S l YI N U E J P YH A I f O F
     ·exact ZlM 3 D B YI N W U E YH J av l C P hg A Q un O K
   ·have U:0<=yJ:=by clear*-jm D;omega
    obtain ⟨YB,j,s⟩:=uqm (extra) D (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (179)
    ·obtain O|O:=step53 e (0)
     ·exact Zam 18 F D YC l f B YM hg S O
     ·obtain YA|⟨YA,YQ,YV,YP,YU,YT⟩:=h.vCases
      ·obtain YN|YN:=ubS h.q.hp (by decide) (178)
       ·exact Zah 25 YG D YC f B YN h.q.hv.2 YM F hg
       ·exact ZlM 17 av D x la B s N U E J M hg V YA YN A K f O
      ·exact Zal 3 YG D YP B S YQ hg
    ·obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact ZrY 15 av x s N U W E J M V D A B O ay l S C I K
     ·obtain YA|YA:=step53 k (333)
      ·exact ZrA 19 um D x YC S l s N U E V J M A I f YA F
      ·exact ZrY 14 av D x B S l s N U W E J M V I O ya A YA K
   ·have U:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YB,j,s,_⟩:=uiO (extra) D (by decide)
    obtain ⟨S,o⟩|⟨S,o,YL,YF⟩|⟨S,o,YL,YF⟩|⟨S,o,YL,YF,YR⟩|⟨S,o,YL,YF,YR⟩:=h.ubv high
    ·exact ZgK 0 R o h.pay.floor av D B lm s N W U J P V l K A C I
    ·obtain O|O:=ubS h.q.hp (by decide) (170)
     ·exact ZrY 12 lm S x W YF D R l O s N U V J P yn ya I A F
     ·obtain YA|YA:=step53 p (1679)
      ·exact ZlM 8 B S YF x D o O l s N W U V YA J P A I K
      ·exact ZlM 7 B S D o x s N W U V YA J P A O l C I K
    ·obtain O|⟨O,n,YE,d,YK,YW⟩:=h.vCases
     ·obtain YA|YA:=ubS h.q.hp (by decide) (170)
      ·exact Zal 14 YG lm o O YA YM hg
      ·exact ZgK 7 S x s N W U YF V J P D B lm YA A o I K O
     ·exact Zag 9 YG YL R K n O
    ·exact ZgK 9 S o x YF D B lm s N U W J P V l F A I C
    ·exact ZgK 9 S o x YF D B lm s N U W J P V l F A I C
   ·have U:-2048<=yJ:=by clear*-jm D;omega
    obtain ⟨YB,j⟩:=ued (extra) D (by decide)
    obtain ⟨S,o⟩|S:=se I D
    ·simp only at o
     obtain ⟨O,n⟩|⟨O,n,YE,d⟩|⟨O,n,YE,d⟩|⟨O,n,YE,d,YK⟩|⟨O,n,YE,d,YK⟩:=h.ubv high
     ·exact ZgK 1 R n h.pay.floor av D B lm j N W U J M o l K A C I
     ·exact ZgK 5 O n x d D B R j N U W J M o A K C F I
     ·exact ZlM 13 l high.w5 O x d lm D R n j N U W J M o A K I
     ·exact ZgK 10 O n x d D B lm j N U W J M o l F A I C
     ·exact ZgK 10 O n x d D B lm j N U W J M o l F A I C
    ·obtain ⟨O,n⟩|⟨O,n,YE,d⟩|⟨O,n,YE,d⟩|⟨O,n,YE,d,YK⟩|⟨O,n,YE,d,YK⟩:=h.ubv high
     ·exact ZgK 2 R n h.pay.floor av S B lm j N W U J M P l K A C I
     ·exact ZgK 6 O n x d S B R j N U W J M P A K C F I
     ·exact ZlM 14 l high.w5 O x d lm S R n j N U W J M P A K I
     ·exact ZgK 11 O n x d S B lm j N U W J M P l F A I C
     ·exact ZgK 11 O n x d S B lm j N U W J M P l F A I C
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,eSpec] at U
   obtain m|⟨m,YD⟩|m:=hb2 I
   ·exact ZlM 22 m B la y2 N U E y M g av F x K Q A f I C
   ·exact ZlM 5 m B la y2 N U E y g YD av F x K Q A f I C
   ·exact ZgK 3 R W h.pay.floor m B lm l av y2 N U M g y x Q A I C
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,eSpec] at U
   obtain m|⟨m,YD,YJ⟩|m:=hb3 I
   ·exact ZlM 23 m B la y2 N U E y M cm av F x K Q A f I C
   ·exact ZlM 18 av la m R B lm y2 N U E y cm YD x Q I A K C
   ·exact ZgK 4 R W h.pay.floor m B lm l av y2 N U M cm y x Q A I C
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,eSpec] at U
   obtain ⟨m,YD⟩|⟨m,YD,YJ,YO⟩|⟨m,YD,YJ,YO⟩|⟨m,YD,YJ,YO,YS⟩|⟨m,YD,YJ,YO,YS⟩:=h.ubv high
   ·exact ZlM 12 YC la av R B lm y2 N I U E M g y f m A K C
   ·exact ZrY 11 B m x YC R y2 N I U E M g y f F yn ya A K C
   ·obtain YB|⟨YB,j,s,YI,Yj,Yf⟩:=h.vCases
    ·exact ZrY 19 m x y2 N la B lm I U E y M g yn ya A f YD K YB
    ·exact Zag 9 YG YJ R K j YB
   ·exact ZgK 8 m YD x YC B lm y2 N I U E M g y f l K A C
   ·obtain YB|YB:=ubV hb0 (by decide) (26)
    ·exact ZgK 8 m YD x YC B lm y2 N I U E M g y f l K A C
    ·exact ZlM 9 lm m cm B YD YB YC x y2 N U E y M f A l K C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qDr (z:wb9) (J:ℚ) (b:J+2048<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 512 d C E -> 0<=d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jfH z:=by
 have h:=pay ⟨2560244687,2536922406,-2462623529,515791798,1484208317,-1999999975,-376204979,0,77711350,4000000010,36363637,554001638,-812336827,5858268,78360124,0,45519118⟩ (517190) (21530307) ⟨by decide,by decide,by decide,qdG⟩
 dsimp only [jfH,holds,coords,qQQ,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (86121228:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem qcc:Rules53 .f 512 ⟨3766206,3766206,-2772779,-82661,2067258,-1984458,-82708,0,4000000010,6688372,128478,863668,-1168855,4000000002,75382,131040,15810⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have C:=h.pay.pos
  have D:=h.q.hv.1
  have F:=h.cz
  have G:=h.q.hX
  have I:=h.q.hL
  have K:=h.q.hi
  have M:=h.q.he.1
  have s:=h.q.he.2
  have d:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,f,W,kz,g,l,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨E,B,R,Q⟩|⟨E,B⟩|⟨tn71,B⟩:=cost
  obtain J|⟨J,V⟩|J:=h.noGPay;obtain O|O:=step53 e (0);exact Zmn 10 W E Q C B R h.pay.pole.1 f ur O x K A F;exact Zmn 11 W O E f Q C B R h.pay.pole.1 D x K A F;exact Zmn 15 ur W E f ue Q C B R J x K A F;obtain O|⟨O,YA⟩:=h.cash67;obtain ⟨U,N⟩|⟨U,N⟩|⟨U,N,S,P⟩|⟨U,N,S,P⟩|⟨U,N,S,P⟩|⟨U,N,S,P⟩|⟨U,N,S,P⟩:=h.ucJ;exact yk 8 O U;exact Zmn 12 h.q.hr W E f Q C B R m D K x A F;exact ZiK 21 W S N E f n Q C B R m x K A F;exact ZiK 21 W S N E f n Q C B R m x K A F;exact ZiK 21 W S N E f n Q C B R m x K A F
  exact ZiK 19 S P N E W n D Q B R m O s A F;exact ZiK 20 S P N E W n Q C B R m O D A F;exact Zmn 13 M W E f ue Q C B R O x K A F;obtain J|⟨J,V⟩:=h.cash67;obtain O|⟨O,YA⟩|O:=h.noGPay;exact Zaq 6 M E O l h.so hz.hw h.b0 h.q.hv.2 D;exact yk 8 J O;obtain ⟨U,N⟩|⟨U,N⟩|⟨U,N,S,P⟩|⟨U,N,S,P⟩|⟨U,N,S,P⟩|⟨U,N,S,P⟩|⟨U,N,S,P⟩:=h.ucJ;exact yk 8 J U;exact ZiK 22 E B O N I G d n f h.q.hr m x M A F;exact Zpg 1 O B P d E W I G m J n M D A F;exact Zpg 2 O B P E I G d n f D h.q.hr m x A F
  exact Zpg 3 l B P E S W I G m J n M D A F;exact ZiK 27 O B P E d f n uv I G M m x A F;exact Zpg 0 O B P E d n f h.q.hr I G M m x A F;exact Zmo 7 B I G V av E W l yn ya J K M D A F
  have tf:4*(k-r+w)<= -512:=(by omega);obtain ⟨J,V⟩|⟨J,V⟩|⟨J,V,j,o⟩|⟨J,V,j,o⟩|⟨J,V,j,o⟩|⟨J,V,j,o⟩|⟨J,V,j,o⟩:=h.ucJ;exact ZiK 18 V B av tf uk g kz n I G C J K A F;exact Zmn 14 kz B tf g I G C m n uv x K A F;exact ZiK 23 tf B h.pay.floor j V h.so I G m J n s h.b0 D A F;exact ZiK 26 tf B o j V h.so I G m J n M h.b0 K A F;exact ZiK 23 tf B h.pay.floor j V h.so I G m J n s h.b0 D A F;exact ZiK 24 tf B o j V h.so I G m J n s h.b0 K A F;exact ZiK 25 tf B o j V h.so I G m J n D h.b0 s A F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 D E hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,R,S,J,O,I,P,Q,U,M,N,f,F,W⟩:=h.basics
  have K:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside D hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,A⟩|⟨B,A⟩:=cost
  obtain C|C:=hf;exact ZlN 16 lf A h.pay.floor I P J h.q.hL h.q.hX C E h.q.hv.1 h.pay.pole.1 K h.cz F D;exact ZsR 14 B A h.so C h.q.hL h.q.hX h.pay.pos h.b0 I M N E h.pay.pole.1 K h.q.hi h.cz F D;exact ZlN 11 h.pay.floor I A h.q.hL h.q.hX h.pay.pos hw J O gr E K h.q.hi h.cz F D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev Q U hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,f,o,W,j,V,s,m,x,R,S,l,n,g⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have O:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step Q
  specialize eqn N;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,J⟩|⟨F,J,K,P⟩|⟨F,J,K,P⟩|⟨F,J,K⟩:=eqn;obtain E|E:=nu;exact Zsb 26 hs hk E V R S J hL A hX F C f Q D B I O;exact ZlN 22 hs hk J hL A hX W j E F U B D Q I O;obtain E|E:=nu;exact Zsb 27 hs hk E V R S P J A K F C f Q D B I O;exact ZlN 23 hs hk P J A K W j E F U B D Q I O;obtain E|E:=nu;exact Zpy 0 hs hk E V R S P J A K F C f Q D B I O;exact ZlN 24 hs hk P J A K W j E F U B D Q I O;obtain E|E:=nu
  exact Zsb 25 m hk lmu xmu E hs V rv K A R S Q C D B I O;exact ZrZ 20 hs hk K F A J m h.q.hr C N U B D I O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact Zsb 24 y hk lmu xmu F hs rv V R S A C f D B O n N;exact ZlN 21 hs hk y lmu A W m xmu F rv U B D O n N
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,x,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have E:=h.q.hc
  have I:=h.pay.pos
  have K:=h.q.hX
  have M:=h.q.hL
  have O:=h.cz
  have P:=h.pay.pole.1
  have R:=high.w2
  have V:=h.q.hi
  have m:=h.b0
  have YA:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have f:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,d⟩|⟨F,d⟩|⟨F,d⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,J,N,l⟩|⟨D,J,N⟩|⟨D,J,N⟩|⟨D,J⟩|⟨D,J,N,l⟩|⟨D,J,N⟩|⟨D,J,N,_⟩|⟨D,J⟩:=one;exact Zaa 10 B h.q.ha D A YA h.q.hv.2 hw m hg;exact Zaa 17 B h.q.ha D A YA h.q.hv.2 hw m hg;exact ZlN 18 la n x f YA A D hw N J K I m hg B E O;exact ZlN 17 la D A J M K I x un f m P hg V C E O;obtain Q|Q:=ubS h.q.hp (by decide) (204);exact ZlN 7 D la f A Q l I J N P m x B un hg E O;exact ZlN 14 YA D A x n l m I J N F Q f C V E O;obtain Q|Q:=ubS h.q.hp (by decide) (179)
  obtain S|S:=step53 i (0);obtain W|W:=step53 e (0);exact Zan 5 B YA D m A h.q.ha S hg Q W;exact ZlN 8 D la x A N M I J Q P un h.bi hg m W E O;obtain W|W:=ubS h.q.hp (by decide) (178);exact Zah 25 h.q.he.2 D YA m A W h.q.hv.2 h.q.ha B hg;exact ZlN 15 YA D A x n N m M I J F W f B S E O;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZsR 12 A D N M I n x S ay J F Q f C V E O;obtain W|W:=step53 k (333);exact ZrZ 18 D YA Q f N M I J n um F m W B E O;obtain YB|⟨YB,YE⟩:=h.cash67
  exact ZrZ 19 W D N M I J n YB F Q f C V E O;exact ZsR 13 A YE D N M x S ya J YB f F C W V E O;obtain ⟨Q,U⟩|⟨Q,U,YD,s⟩|⟨Q,U,YD,s⟩|⟨Q,U,YD,s,YG⟩|⟨Q,U,YD,s,YG⟩:=h.ubv high;exact ZlN 27 R U h.pay.floor x D A g N J K f B C F E O;exact ZlN 19 U s D A R N f K J n Q B F C E O;exact ZlE 1 R U s g D high.w5 f N K J n Q V F E O;exact ZlN 25 U s D A g N K J n Q f C B F E O;exact ZlN 25 U s D A g N K J n Q f C B F E O;obtain ⟨Q,U⟩|Q:=se F D;simp only at U
  obtain ⟨S,j⟩|⟨S,j,YC,o⟩|⟨S,j,YC,o⟩|⟨S,j,YC,o,YF⟩|⟨S,j,YC,o,YF⟩:=h.ubv high;exact ZlE 0 R j h.pay.floor x D A g U M K f B C F E O;exact ZlN 20 j o D A R U f M K n S B F C E O;exact ZlE 2 R j o g D high.w5 f U M K n S V F E O;exact ZlN 26 j o D A g U M K n S f C B F E O;exact ZlN 26 j o D A g U M K n S f C B F E O;exact ZlN 9 A h.pay.floor Q R J x n P M K f F C B E O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlN 12 h.pay.floor y M K I R g P x un f C V O d F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlN 13 h.pay.floor y M K I R g P x un f C V O cm F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlN 10 A h.pay.floor R g x y F M K I un P V C O d
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FtU (z:wb9) (pay:∀ (d:Line53),ub6 .f 512 d -> 0<=T0 512 z d):xZk z:=by
 have h:=pay ⟨3766206,3766206,-2772779,-82661,2067258,-1984458,-82708,0,4000000010,6688372,128478,863668,-1168855,4000000002,75382,131040,15810⟩ ⟨by decide,by decide,by decide,qcc⟩
 dsimp only [xZk,holds,coords,jeo,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zYn:EvenRules53 128 ⟨584900522,365311433,-467651369,237610997,171347258,-69657680,-233140315,-17976180,57145426,10486116,0,39737625,140559,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,M,o,S,f,av,s,n,j,m,N,ay,l,d⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.limit
  have C:=h.q.hc
  have D:=h.pay.pole.1
  have F:=h.so
  have G:=h.bi
  have K:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨U,W,I,g,V,az,ar⟩:=h.noG hz
  obtain L|L|L:=cost
  obtain E|E:=ubS h.q.hp (by decide) (2);obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zcj 13 L R F D G j W h.q.hr C A M;obtain Q|Q:=step53 i (0);exact Zcj 12 L I F D B G Q R N C M A;exact Zcj 11 L F D B N C h.q.hr G M U Q A;exact Zcj 10 L F D B E h.q.he.2 G h.q.hi N C M A;obtain ⟨E,J⟩|⟨E,J⟩|⟨E,J,P,O⟩|⟨E,J,P,O⟩|⟨E,J,P,O⟩|⟨E,J,P,O⟩|⟨E,J,P,O⟩:=h.ucJ;exact Zcj 15 I L B F hz.hw U G E N C A M;exact Zcj 14 F L J B S U f N C G h.q.hi M;exact Zcj 17 L B F I hz.hw S G K N C A M
  exact Zcj 17 L B F I hz.hw S G K N C A M;exact Zcj 17 L B F I hz.hw S G K N C A M;exact Zcj 17 L B F I hz.hw S G K N C A M;exact Zcj 17 L B F I hz.hw S G K N C A M;exact Zcj 16 V B L F D N G U C h.q.he.2 M A
 ·intro k r e w a H G c b v i p T u h lev hb0 E R hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨J,D,O,M,L,V,P,N,I,K,F,U,S,Q⟩:=h.basics
  have A:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain C|C:=ubV hb0 (by decide) (0)
  obtain B|B:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZnM 9 C B h.so E A h.bi I J h.q.hc h.q.hr h.q.hv.1 D;exact ZnM 13 J B h.limit I C h.so h.bi E A F h.q.hc D h.q.hv.1;exact ZnM 11 C h.limit h.so hw E A F h.q.hc h.q.he.2 h.q.hv.2 h.bi h.q.hi D
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,M,x,W,o,av,d,s,g,n,N,ay,P,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have C:=h.q.hv.1
  have E:=h.q.he.2
  have I:=h.q.hv.2
  have K:=h.bi
  have L:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have f:=high.hi
  have j:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high.toHigh53
  obtain U|U:=ubV hb0 (by decide) (2)
  obtain D|D:=ubS h.q.hp (by decide) (51);obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZnM 12 K la L U A F E B h.b0 M P f C;exact ZnM 8 B P L I M U A F N D E C f;exact ZnM 10 U A L B D h.q.he.1 N K h.b0 P M f C;obtain D|⟨D,R⟩|⟨D,R⟩|⟨D,R⟩:=h.bucket f;obtain F|⟨F,J,O,Q,V,m⟩:=h.vCases;exact ZnM 4 S A U high.w5 B K j h.q.he.1 N h.q.hc M D F;exact ZnM 0 A U high.w2 B N h.q.hc E K h.q.hi M D J F;exact ZnM 1 S A la L E B K I N R D C M
  obtain ⟨F,J⟩|⟨F,J,O,Q⟩|⟨F,J,O,Q⟩|⟨F,J,O,Q,V⟩|⟨F,J,O,Q,V⟩:=h.ubv high.toHigh53;exact ZnM 3 S A la L E F K I N P D C M;exact ZnM 6 la J O S A L K W C N P D M;exact ZnM 7 C S A la L J K W N P D E M;exact ZnM 5 S J A L W N j P D K I C M;exact ZnM 5 S J A L W N j P D K I C M;exact ZnM 2 S A la L E B K I N P R C M
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xe5 (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):xa5 z:=by
 have h:=pay ⟨584900522,365311433,-467651369,237610997,171347258,-69657680,-233140315,-17976180,57145426,10486116,0,39737625,140559,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zYn⟩⟩
 dsimp only [xa5,holds,coords,xoM,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zRz:EvenRules53 32 ⟨18884652,7820135,-31916857,9767939,6190614,-10106986,-9116260,0,2274088,16171228,0,2712938,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,O,um,V,uv,av,uk,ur,ue,yn,f,n,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.he.2
  have C:=h.pay.pole.1
  have F:=h.bi
  have G:=h.q.hv.1
  have I:=h.so
  have U:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨R,x,W,m,s,az,ar⟩:=h.noG hz
  obtain L|L|L:=cost
  obtain N|⟨N,j,YA,l,g,d⟩:=h.vCases;obtain D|D:=ubS h.q.hp (by decide) (0);obtain ⟨K,E⟩|⟨K,E⟩|⟨K,E,J,Q⟩|⟨K,E,J,Q⟩|⟨K,E,J,Q⟩|⟨K,E,J,Q⟩|⟨K,E,J,Q⟩:=h.ucJ;exact ZbO 12 L N I W o R F A K O;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain P|P:=step53 i (0);exact ZbO 17 A V L W G D h.q.hr O F P;obtain S|S:=step53 k (-1);exact ZbO 14 I L A C O R U h.q.hr S G;exact ZbO 16 A C O L D F R U S P;obtain P|P:=step53 i (0);exact ZtZ 1 A L W D h.limit V M f G O F P
  obtain S|S:=step53 k (-1);exact ZbO 14 I L A C O R U h.q.hr S G;exact ZbO 16 A C O L D F R U S P;exact Zab 21 B J D L E;exact Zab 21 B J D L E;exact Zab 21 B J D L E;exact Zab 21 B J D L E;exact Zab 21 B J D L E;obtain ⟨K,E⟩|⟨K,E⟩|⟨K,E,J,Q⟩|⟨K,E,J,Q⟩|⟨K,E,J,Q⟩|⟨K,E,J,Q⟩|⟨K,E,J,Q⟩:=h.ucJ;exact ZbO 9 L I D F R B N A O K;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact ZtZ 2 E I W F R D A V P n N O;exact ZbO 10 L I D F R B N A V O
  exact ZaX 25 L I h.limit F R N M f A B V O;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZaX 27 I F L J D h.q.he.1 A V O M n N;exact ZtZ 0 E L I A F R G V M f B O;exact ZbO 13 L N I D R F h.q.hi A V O;exact ZbO 13 L N I D R F h.q.hi A V O;exact ZbO 10 L I D F R B N A V O;obtain M|M:=step53 p (4);exact ZaX 26 L Q E I F D R M A G V O;exact ZbO 10 L I D F R B N A V O;obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZbO 11 L I F R m h.q.hi A C O N;exact Zac 3 f D j
  exact ZbO 15 h.q.he.1 W L I A C O F U G;exact ZbO 18 L I F m R B A C O G
 ·intro k r e w a H G c b v i p T u h lev hb0 I N hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,F,x,o,n,av,d,s,g,m,Q,ay,cm,l⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hc
  have K:=h.so
  have L:=h.bi
  have R:=h.q.hv.2
  have S:=h.q.hv.1
  have U:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain M|M:=ubV hb0 (by decide) (0)
  obtain E|E:=step53 k (0);obtain B|B:=step53 i (0);obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Ztx 2 I K L C A F U S h.q.hr E B;exact ZgG 5 I K L C A h.limit F D Q U S E B;exact Ztx 5 M I K C V N S A F L B;obtain B|⟨B,P,O,j,f,W⟩:=h.vCases;exact Ztx 4 I M K L h.q.hi C A F U E B;obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain J|J:=step53 k (1);exact Ztx 1 I K L C A F N R O B J;exact Ztx 3 I C M K A F L N R J h.q.hi;exact Zac 3 Q D P
  exact Ztx 10 M I K hw C A F L N R h.q.hi
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,O,um,ut,uv,av,uk,ur,ue,yn,d,g,W,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.he.1
  have F:=h.bi
  have K:=h.q.hi
  have M:=high.w5
  have N:=h.q.hc
  have Q:=h.q.hv.1
  have S:=h.so
  have m:=high.w2
  have l:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have f:=high.hi
  have P:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨j,la,lb⟩:=h.peak high.toHigh53
  obtain R|R:=ubV hb0 (by decide) (2)
  obtain E|E:=ubS h.q.hp (by decide) (12);exact Znx 24 S la B R E P h.q.he.2 A O W Q f;obtain D|⟨D,U,x,s,o,n⟩:=h.vCases;obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain I|I:=step53 k (19);exact Ztx 0 S F E P C A O W f Q I;exact ZgG 7 W B R S J g A O C F K I D;obtain I|I:=step53 e (0);exact ZgG 2 B R S F P I Q A O J d W f;exact Ztx 7 R S F l D A O W f E I;obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Ztx 6 R S A O W f E P D F K;exact Zac 3 d J U
  obtain E|⟨E,V⟩|⟨E,V⟩|⟨E,V⟩:=h.bucket f;obtain D|⟨D,U,x,s,o,n⟩:=h.vCases;obtain J|J:=ubS h.q.hp (by decide) (11);obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZgG 4 j F P J R B I g N A O E D;exact ZgG 3 j R M J F P I d N A O E D;obtain I|I:=ubS h.q.hp (by decide) (12);obtain L|L|L:=high.step66 (1) K C A;exact Ztx 8 L R M J F P A N O E D;exact Znx 25 N A O F K R B D L J C E;exact Zch 20 h.q.he.2 M B I l Q f L;obtain L|L|L:=high.step66 (2) K C A
  exact Ztx 9 L R M I F P A N O E D;exact Znx 26 N A O F K R B D L I C E;exact Znx 19 B R M L N F P C A O E D;exact Znx 20 B R m N F P K A O U E D;obtain D|D:=ubV hb0 (by decide) (5);exact Znx 18 B la D S F P C Q A O V E;exact Ztx 11 m D M A V O F P l K E;obtain D|⟨D,U,x,s,o,n⟩:=h.vCases;obtain J|J:=ubV hb0 (by decide) (8);exact ZgG 6 J S j F P C D yn d A O W E;exact Znx 22 j B J M F P C A W O E D;exact Znx 21 B m S F P K W E U A O D;exact Znx 23 j la B m S F P C W V A O
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FFb (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):jcu z:=by
 have h:=pay ⟨18884652,7820135,-31916857,9767939,6190614,-10106986,-9116260,0,2274088,16171228,0,2712938,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zRz⟩⟩
 dsimp only [jcu,holds,coords,jAX,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zOn:Rules53 .p 32 ⟨1130861,1130861,20,45,70,25,-2,0,10,-77555598,0,0,2423733,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,f,N,V,U,g,O,W,K,R,S,d,s,m⟩:=h.basics
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have E:=h.q.hi
  have F:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,Q,J,n,I,x,l⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨A,D,G,M⟩|⟨A,D,G,M,P⟩|⟨A,D⟩|⟨A,D,G⟩|⟨A,D⟩|⟨A,D,G⟩|⟨A,D,G⟩|⟨A,D⟩:=cost
  exact ZaL 19 A K F B h.q.hK C E;exact ZaL 19 A K F B h.q.hK C E;exact ZaL 20 A J K F B C E;exact ZaL 20 A J K F B C E;exact ZaL 23 A J K F B C E;exact ZaL 21 F C B A I O N E;exact ZaL 21 F C B A I O N E;exact ZaL 22 F C B A I O N E
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 E f hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,S,I,Q,P,n,M,R,U,N,O,m,j,W⟩:=h.basics
  have C:=h.q.hv.1
  have D:=h.q.he.2
  have J:=h.q.hi
  have K:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside E hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨A,B⟩|⟨A,B,F⟩|⟨A,B,F⟩|⟨A,B⟩:=ucN cost hp
  exact ZbG 24 h.so h.b0 K C M I her J E D;linarith only[K,D,J,C,h.b0,h.so,I,E,her,A];linarith only[K,D,J,C,h.b0,I,E,ef,her,A];exact ZbG 26 K A C hw I her J E D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev K o hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,I,f,V,U,x,j,W,J,R,S,s,Q,n⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have P:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain C|C:=h.step K
  specialize eqn C;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,E⟩|⟨F,E,N,O⟩|⟨F,E,N,O⟩|⟨F,E,N⟩:=eqn;exact ZbG 25 P hk hs J I A D K B;exact ZbG 25 P hk hs J I A D K B;exact ZbG 25 P hk hs J I A D K B;exact ZbG 25 P hk hs J I A D K B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZbG 27 Q hk hs J I A D C B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,s,x,n,m,P,d,o,g,Q,R,ay,j,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=high.eq
  have D:=h.q.he.2
  have E:=h.q.hi
  have J:=h.q.hc
  have N:=h.b0
  have f:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have O:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,M⟩|⟨F,M⟩|⟨F,M⟩:=h.bucket O
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K⟩|⟨C,I⟩|⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K,_⟩|⟨C,I⟩:=one;exact Zaa 6 A h.q.ha C B f h.q.hv.2 hw N O;exact Zaa 13 A h.q.ha C B f h.q.hv.2 hw N O;exact ZsP 20 f J P la B C hw N A O D;exact ZsP 17 f C la B P J N A E O D;exact ZsP 18 f C la B P J N A E O D;exact ZsP 19 f C la B P J N A E O D;exact Zdf 6 J C P B S Q R A E O D;obtain ⟨U,W⟩|U:=se F C;simp only at W;exact Zdf 7 J C P B S Q R A E O D;exact Zdf 8 J U P B S Q R A E O D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zdf 3 Q R la B S P M N A E F D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zdf 5 Q R la B S P j N A E F D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zdf 4 Q R la B S P M N A E F D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FJK (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):jon z:=by
 have h:=pay ⟨1130861,1130861,20,45,70,25,-2,0,10,-77555598,0,0,2423733,0,0,0,0⟩ ⟨by decide,by decide,by decide,zOn⟩
 dsimp only [jon,holds,coords,jyu,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qv5:JRulesB72 .z .psi 128 ⟨4000000500,4000000500,-3999999980,1149859552,3101579067,-2720603415,121901449,0,2209631423,4000000010,34265270,869195978,-2651557576,49524023,441926284,0,0⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,j,g,av,uk,d,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.q.hc
  have D:=h.q.hv.1
  have E:=h.q.hi
  have F:=h.q.hL
  have G:=h.pay.pos
  have I:=h.q.hr
  have J:=h.pay.pole.1
  have K:=h.q.he.1
  have M:=h.cz
  have f:=h.limit
  have x:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,O,R,kz,n,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨B,N,YD,YC⟩|⟨B,N⟩|⟨B,N⟩|⟨B,N⟩|⟨B,N⟩:=cost
  obtain ⟨W,S,s,YA⟩|⟨W,S,s,YA,YE⟩:=uqn (mix) B (by decide);obtain Q|Q:=ubS h.q.hp (by decide) (2);obtain P|P:=ubS h.q.hp (by decide) (0);obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zdb 20 h.q.hs n M G O re I N A J l C E;exact ZtY 12 M G B R O re N A J f o ya D C E;obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zdb 10 h.so B M G h.b0 N A P K j g x C E;exact Zdb 14 M G B R O j J N A P K C E;exact Zdb 11 h.so B M G h.b0 N A Q K j g x C E
  exact Zdb 12 G YA B kz O ue d N A E J l C;obtain ⟨W,S⟩|⟨W,S,s⟩:=uhz (mix) B (by decide);obtain Q|Q:=step53 p (678);obtain ⟨P,V⟩|⟨P,V⟩|⟨P,V,m,U⟩|⟨P,V,m,U⟩|⟨P,V,m,U⟩|⟨P,V,m,U⟩|⟨P,V,m,U⟩:=h.ucJ;exact Zua 2 V Q M B R d F av A O I C K D;exact Zua 4 rb B V f M Q F A C j ez D P K;exact Zua 6 U M f B R O j P F A D E I C;exact Zua 7 U M F f B A j R E O D I C l;exact ZtY 15 U M B R D F yn ya ue j P A E I C;exact Zua 3 R U B M f O I F A j E D C l;exact Zua 5 U M F B R A f O I j E D C l
  exact Zdb 13 M Q F B R O ue d A J E I C;obtain Q|⟨Q,YB⟩|Q:=h.noGPay;exact Zae 8 K B Q az h.so hz.hw h.b0 x D;exact ZtY 13 S YB yn ya Q F B R d O A K I C D;exact ZtY 14 Q S yn ya F B R d O I A D J l C
  obtain ⟨W,S⟩:=ugc (mix) B (by decide);exact Zdb 18 d rb B R ue j O M F A D I C
  obtain ⟨W,S⟩:=ugT (mix) B (by decide);exact Zdb 19 d rb B R ue j O M F A D I C;obtain ⟨W,S,s⟩|⟨W,S,s⟩|⟨W,S⟩:=uqo (mix) B (by decide);exact Zdb 15 kz j ez g uk B n G M F A C E;exact Zdb 16 kz j ez g uk B n G S F A C E;exact Zdb 17 kz j ez g uk W n G M F A C E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 K R hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,o,s,M,Q,U,m,n,x,f,j,l,N,g⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.q.hi
  have D:=h.pay.pos
  have F:=h.q.hL
  have O:=h.cz
  have P:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨B,J⟩|⟨B,J⟩|⟨B,J,W⟩|⟨B,J,W⟩|⟨B,J⟩:=cost
  obtain ⟨E,I⟩|⟨E,I,V⟩:=ulh (ucN mix hp) B (by decide);exact Zkc 18 Q K h.pay.floor U M m N gr R her D O F A C;obtain S|S:=hf;exact ZmE 15 E h.so O D M Q R P F h.b0 A S C N K;exact Zji 19 B h.so S O D A F C M U h.q.hv.1 P h.b0 f j N K
  obtain ⟨E,I,V⟩:=uet (ucN mix hp) B (by decide);exact ZmE 14 B h.so O D M Q R P F h.b0 A C N gr K;obtain ⟨E,I,V⟩|⟨E,I⟩:=umh (ucN mix hp) B (by decide);exact ZmE 17 ef B M Q R P O D h.b0 I A N gr K C;exact Zkc 21 O h.pay.floor U F E A M Q hw R her gr N K C
  obtain ⟨E,I⟩:=uqh (ucN mix hp) B (by decide);exact Zkc 22 O h.pay.floor U F B A M Q hw R her gr N K C
  obtain ⟨E,I⟩:=uqi (ucN mix hp) B (by decide);exact Zkc 23 O h.pay.floor U F B A M Q hw R her gr N K C
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev N j hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,x,d,P,f,W,n,m,g,U,V,ay,o,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have D:=h.q.hi
  have I:=h.pay.pole.1
  have J:=h.q.hc
  have K:=h.cz
  have Q:=h.so
  have S:=h.b0
  have s:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain E|E:=h.step N
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide)
  have lh:=(logs rfl E).1 hL;obtain F|F:=nu;exact ZgS 27 hs F Q B K wx0 lh A D S I W U V J C s N;exact Zkc 15 Q hk K B P f j C S lh A F D wx0 J N;obtain F|F:=nu;exact Zuh 0 hs F Q B K wx0 wx1 A D S I W U V J C s N;exact Zkc 16 Q hk K B P f j C S wx1 A F D wx0 J N;obtain F|F:=nu;exact Zuh 1 hs F Q B K wx0 wx1 A D S I W U V J C s N;exact Zkc 17 Q hk K B P f j C S wx1 A F D wx0 J N
  have lz:=(logs rfl E).2 wx0;exact ZmE 16 K B hk P n m lz A rv h.q.hr C J D E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-384+3*U67<=yT:=Zaf 10 y um67
  have w71:-256+2*U67<=yW:=Zaf 12 y2 ur67;obtain O|O:=nu;exact Zuh 2 h.q.hs Q lmu O hk rv W P B K A S C D U V o E;exact Zkc 24 K B hk lmu O rv m n P I A C D o E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,V,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have D:=high.eq
  have E:=h.q.he.1
  have I:=h.q.hc
  have J:=h.pay.pos
  have K:=h.cz
  have M:=h.q.hL
  have N:=high.w2
  have O:=h.q.hi
  have P:=h.pay.pole.1
  have W:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,g⟩|⟨F,g⟩|⟨F,g⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY F;simp only[Main,ubq,psiSpec] at extra;obtain ⟨C,R,m,YE⟩|⟨C,R,m⟩|⟨C,R,m⟩|⟨C,R⟩|⟨C,R,m,YE⟩|⟨C,R,m⟩|⟨C,R,m,_⟩|⟨C,R⟩:=one
  have lz:=(logs rfl F).1 R
  obtain ⟨x,s,YA,YH⟩:=wcn (extra) C (by decide);exact Zaa 8 B h.q.ha C D h.so h.q.hv.2 hw W hg
  obtain ⟨x,s,YA⟩:=wco (extra) C (by decide);exact Zaa 15 B h.q.ha C D h.so h.q.hv.2 hw W hg
  have lz:=(logs rfl F).1 R
  obtain ⟨x,s,YA⟩:=uqj (extra) C (by decide);exact Zkc 20 la l h.so C n D hw J K lz A P I hg W B
  obtain ⟨x,s⟩:=uqk (extra) C (by decide);exact Zji 14 C la D n yn ya J K l M A P I E B W hg
  have lz:=(logs rfl F).1 R
  obtain ⟨x,s,YA,YH⟩:=uql (extra) C (by decide);exact Zji 15 C la D K J l A V n yn ya lz B hg I E W
  obtain ⟨x,s,YA⟩:=uqm (extra) C (by decide);obtain Q|Q:=ubS h.q.hp (by decide) (44);exact Zji 16 C la l Q D K J M V n A yn ya I B W hg;obtain S|S:=step53 k (83);exact Zkc 12 C V n D h.so l Q K J M A F I W S B;exact Zkc 25 V n D C l Q E K J M A F S I O
  have lz:=(logs rfl F).1 R
  obtain ⟨x,s,YA,_⟩:=uiO (extra) C (by decide);obtain ⟨Q,U⟩|⟨Q,U,YD,j⟩|⟨Q,U,YD,j⟩|⟨Q,U,YD,j,YG⟩|⟨Q,U,YD,j,YG⟩:=h.ubv high;exact ZgW 0 N U C n D d K O Q lz A B I E F;obtain S|S:=ubS h.q.hp (by decide) (42);exact Zji 21 j K C N d S h.q.he.2 F lz A V Q I B yn ya;exact Zkc 13 D j C U K l S E lz A V Q I O F;exact ZgW 3 N j C D d U n K lz A V un O I F;exact Zkc 26 U j C D d K lz A V Q l B I E F;exact Zkc 26 U j C D d K lz A V Q l B I E F
  obtain ⟨x,s⟩:=ued (extra) C (by decide);obtain ⟨Q,U⟩|Q:=se F C;simp only at U;obtain ⟨S,f⟩|⟨S,f,YC,o⟩|⟨S,f,YC,o⟩|⟨S,f,YC,o,YF⟩|⟨S,f,YC,o,YF⟩:=h.ubv high;exact ZgW 1 N f C n D d K O S M A B I E F;exact Zji 22 o K C N d M yn ya A E O V S I B F;exact ZgW 4 N o C D d f n K M A V un O I F;exact Zkc 27 f o C D d K M A V S l B I E F;exact Zkc 27 f o C D d K M A V S l B I E F;exact Zkc 14 h.pay.floor K Q N d n V M O P A I E B F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zji 18 K J V n la N D d M A O yn ya E W g F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain YB|⟨YB,YI,YJ⟩|YB:=hb3 F;exact Zji 20 YB la D n yn ya J K l M A P E B W cm F;exact Zkc 19 la YB N d n K J W un YI A O P cm F E;exact Zji 17 h.pay.floor K YB N d M O V n yn ya cm F A E B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZgW 2 N la D K J n V M F A O P E W B g
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xVK (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):juv z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1149859552,3101579067,-2720603415,121901449,0,2209631423,4000000010,34265270,869195978,-2651557576,49524023,441926284,0,0⟩ (0) (0) ⟨by decide,by decide,by decide,qv5⟩
 dsimp only [juv,holds,coords,xB9,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (0:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem zXS:Rules53 .a 128 ⟨34763378,34763378,-8772946,5660207,13695264,-19355332,1273677,0,12054271,8772976,438649,7484440,-12934008,4018089,722229,0,669680⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,j,uv,av,uk,ur,g,l,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.hi
  have F:=h.q.hL
  have G:=h.q.he.2
  have I:=h.pay.pos
  have K:=h.limit
  have N:=h.cz
  have V:=h.q.he.1
  have m:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,n,M,kz,YA,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨D,E,U,P⟩|⟨D,E,U,P,d⟩|⟨D,E⟩|⟨D,E,U⟩|⟨D,E⟩|⟨D,E,U⟩|⟨D,E,U⟩|⟨D,E⟩:=cost
  obtain ⟨J,O⟩|⟨J,O⟩|⟨J,O,f,o⟩|⟨J,O,f,o⟩|⟨J,O,f,o⟩|⟨J,O,f,o⟩|⟨J,O,f,o⟩:=h.ucJ;exact Zem 24 x uk kz M D g I E P N J B C;obtain R|⟨R,S,s,W,YD,YC⟩:=h.vCases;exact ZpK 0 h.q.hs R M D g I E P N B j C x;exact Zct 5 O D I E P N n V h.pay.pole.1 S B x C R;exact ZbX 26 A J f M D O j I E P N B G C;exact ZbX 26 A J f M D O j I E P N B G C;obtain R|⟨R,S⟩:=h.neg hz;exact ZbX 26 A J f M D O j I E P N B G C;exact Zgi 7 J j I E P N B ez G D O l ya R C;exact Zct 6 J f j o O D M E P N B G A C
  exact Zct 8 J f j o O D M E P N G B C A;obtain ⟨J,O⟩|⟨J,O⟩|⟨J,O,f,o⟩|⟨J,O,f,o⟩|⟨J,O,f,o⟩|⟨J,O,f,o⟩|⟨J,O,f,o⟩:=h.ucJ;exact Zem 25 x uk kz M D g I E d P J B C;exact Zem 27 h.q.hs kz M D g I E d P j B C x;exact ZbX 27 A J f M D O j I E d P B G C;exact ZbX 27 A J f M D O j I E d P B G C;exact ZbX 27 A J f M D O j I E d P B G C;exact Zct 7 J f j o O D M E d P B G A C;exact Zct 9 J f j o O D M E d P G B C A;obtain J|⟨J,O⟩|J:=h.noGPay;exact Zae 8 V D J az h.so hz.hw h.b0 h.q.hv.2 A
  exact Zgi 2 O h.pay.floor F E n D M m l ya C N B V A;obtain ⟨R,S⟩|⟨R,S⟩|⟨R,S,s,W⟩|⟨R,S,s,W⟩|⟨R,S,s,W⟩|⟨R,S,s,W⟩|⟨R,S,s,W⟩:=h.ucJ;exact Zgi 4 S J F n D M m E l ya C N B V A;exact ZbX 18 D J S E F N K n G C j B A x;exact Zct 4 W F D M g j x E N K m B C A;exact ZbX 22 M W D F E K n G N j B C A x;exact Zgi 6 l ya W D s M g F E N C j x B A;obtain Q|Q|Q|⟨Q,YB⟩|Q|Q|Q:=h.zero67;exact yk 8 R Q;exact gk 0 S Q;exact ZbX 20 M Q K D n hz.hw F E A N j B C x;exact ZbX 19 M YB K D hz.hw n F E N j B C A x
  exact Zct 11 R W Q j F D M re E N B A m C;exact ZbX 24 Q E F K N D M g j x A m B C;exact Zct 10 R j Q E F K D M re N m B C A;obtain Q|Q|Q|⟨Q,YB⟩|Q|Q|Q:=h.zero67;exact yk 8 R Q;exact gk 0 S Q;exact ZbX 20 M Q K D n hz.hw F E A N j B C x;exact ZbX 19 M YB K D hz.hw n F E N j B C A x;exact Zct 2 W Q D M g j x F E N B A m C;exact ZbX 23 Q E F K N D M n V j B C x A;exact ZbX 25 Q E F K D M g j x N m B C A;obtain J|⟨J,O⟩|J:=h.noGPay;exact Zae 8 V D J az h.so hz.hw h.b0 h.q.hv.2 A
  exact Zgi 1 O h.pay.floor F U n D M m l ya C E B V A;obtain ⟨R,S⟩|⟨R,S⟩|⟨R,S,s,W⟩|⟨R,S,s,W⟩|⟨R,S,s,W⟩|⟨R,S,s,W⟩|⟨R,S,s,W⟩:=h.ucJ;exact Zgi 3 S J F n D M m U l ya C E B V A;exact ZbX 17 D J S U F E K n G C j B A x;exact Zct 3 W F D M g j x U K E m B C A;exact ZbX 21 M W D F U K n G E j B C A x;exact Zgi 5 l ya W D s M g F U E C j x B A;exact Zct 0 J W D F U E K n G j B C A x;exact Zct 1 J W D F U E K n G j B C A x;exact Zem 26 rb E F D M ez n V j h.pay.pole.1 N B A;obtain J|J:=ubS h.q.hp (by decide) (15)
  exact Zad 7 A D YA ez J;exact ZpK 3 uk kz D h.so j ez J I U F h.b0 N B C;exact ZpK 1 uk ez j D kz YA I F U E B C G;exact ZpK 2 uk ez j D kz YA I F E N B C G
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M V hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,j,m,O,Q,P,W,f,n,S,U,x,N,s⟩:=h.basics
  have C:=h.pay.pole.1
  have D:=h.pay.pos
  have I:=h.q.hi
  have J:=h.q.he.2
  have K:=h.q.hL
  have R:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩:=ucN cost hp
  obtain E|E:=hf;exact ZpV 4 h.pay.floor D P K A R W O C J h.q.hv.2 E I N M;exact ZmI 9 B h.so E K D A h.b0 R P S U J C N I h.q.hv.1 M;obtain E|E:=hf;exact ZpW 24 Q B h.so O D F K h.b0 h.q.hv.2 R J E I N M;exact ZmI 10 A h.so E K D F h.b0 R P S U J C N I h.q.hv.1 M;exact ZpW 23 Q B ef O D A F h.b0 V her gr N M R I;exact ZpV 3 h.pay.floor P K N gr A R B hw her V Q O C I
 ·intro k r e w a H G c b v i p T u z L xT yT h lev j ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,W,o,x,uk,ur,d,m,n,ay,s,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have D:=h.q.he.2
  have J:=h.q.hc
  have K:=h.cz
  have N:=h.so
  have O:=h.b0
  have R:=h.q.hv.2
  have f:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step j
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,P⟩|⟨F,P,U,V⟩|⟨F,P,U,V⟩|⟨F,P,U⟩:=eqn;obtain E|E:=nu;exact ZeV 18 hs N E A hL P O F K x m n J D B j C f;exact ZpV 7 N o hk W A P hL O R K D E F J C j;obtain E|E:=nu;exact ZeV 19 hs N E A P V O F K x m n J D B j C f;exact ZpV 8 N o hk W A V P O R K D E F J C j;obtain E|E:=nu;exact ZeV 20 hs N E A P V O F K x m n J D B j C f;exact ZpV 9 N o hk W A V P O R K D E F J C j;obtain E|E:=nu
  exact ZeV 21 h.q.hs hk lmu E N d rv x A U O m n K B I J C;obtain Q|⟨Q,l⟩:=uca nuq;exact ZpV 10 N o hk W A U F O R K D E Q J C I;obtain S|S:=step53 k (0);exact ZpW 25 A F U N O K hk S d h.q.hr W J un I C;exact ZpW 26 B ur W hk rv re A F U K S J I C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZeV 17 A y lmu F N hs d O K x m n D B C f s I;obtain E|⟨E,YA⟩:=uca nuq;exact ZpV 6 N o hk W A y lmu O R K D F E s I C;obtain Q|⟨Q,l,YD,YC,YB,g⟩:=h.vCases;obtain S|S:=step53 k (0);exact ZpV 17 A y E hk F re h.q.hr K W uk un s I Q C;exact ZpV 16 A y hk F d ur W E K B s I S Q C;exact ZpV 5 N hk A y E YA O K D B s I rv g C Q
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have D:=h.q.he.2
  have E:=h.q.hc
  have F:=h.q.hv.1
  have I:=h.pay.pos
  have J:=h.q.hi
  have P:=h.cz
  have R:=h.q.hL
  have f:=high.w2
  have j:=h.b0
  have x:=h.q.hv.2
  have d:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,o⟩|⟨K,o⟩|⟨K,o⟩:=h.bucket hg
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,M,N,YA⟩|⟨C,M,N⟩|⟨C,M,N⟩|⟨C,M⟩|⟨C,M,N,YA⟩|⟨C,M,N⟩|⟨C,M,N,_⟩|⟨C,M⟩:=one;exact Zaa 8 F h.q.ha C A h.so x hw j hg;exact Zaa 15 F h.q.ha C A h.so x hw j hg;exact ZpV 14 hw la C A I M N D P s g B E hg F j;obtain O|O:=ubS h.q.hp (by decide) (57);exact ZmI 5 I R M P la C B s A yn ya E O D F j hg;exact ZpV 11 s C A h.so g I R M j ie O d P E K J;obtain O|⟨O,n,YK,YJ,YG,YE⟩:=h.vCases;obtain Q|Q:=ubS h.q.hp (by decide) (50)
  exact Zah 19 D C h.so j A Q x h.q.ha F hg;exact ZmI 2 s C g la A Q I YA M yn ya K F P j E J;exact ZpV 0 C h.so A I M YA j P E D B hg O n J YE;obtain O|O:=ubS h.q.hp (by decide) (44);exact ZmI 4 I R N P la C B s A yn ya E O D F j hg;obtain Q|⟨Q,S,m,W,YC,YI⟩:=h.vCases;obtain U|U:=step53 e (0);obtain V|V:=step53 k (83);exact Zak 12 F C h.so ie j O U V;exact ZpV 13 s A g C I N R P ie O U V E K J;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZmI 3 s g I N R C P A V ay Q E K O U J
  exact ZpV 12 s C A h.so g I R N j Q P O U E K J;exact ZpV 18 I R N C P B A O ie Q S E YI K J;obtain O|⟨O,n,YK,YJ,YG,YE⟩:=h.vCases;obtain ⟨Q,S⟩|⟨Q,S,m,W⟩|⟨Q,S,m,W⟩|⟨Q,S,m,W,YC⟩|⟨Q,S,m,W,YC⟩:=h.ubv high;exact ZpV 22 f S h.pay.floor s C A l d M N J P F E K;obtain U|U:=ubS h.q.hp (by decide) (42);exact ZmI 1 l Q g W C m U M N P x K E F yn ya;exact ZpV 15 d A Q g W C S U M N P E O J K;obtain ⟨U,YB⟩|U|⟨U,YB,YF,YD⟩|⟨U,YB,YF,YD⟩:=h.ueM high;exact yk 8 Q U;obtain V|V:=ubS h.q.hp (by decide) (42)
  exact Zal 13 D l S O V h.q.ha hg;exact ZaC 14 J S m A V K O U;exact ZpV 2 A Q g YD C YF N M S O P YB E J K;obtain V|V:=ubS h.q.hp (by decide) (42);exact Zaj 19 D x S l V YB hg;exact ZpV 24 Q g YD N l M C high.w5 V D P E J O K;obtain U|U:=ubS h.q.hp (by decide) (43);exact ZpV 26 Q S g W C A l U ie M N P E F K;exact ZpV 23 Q g W M N P A C high.w5 ie O E U d K;exact ZpV 25 Q S g W C A l N M P ie d E F K;obtain ⟨Q,S⟩|⟨Q,S,m,W⟩|⟨Q,S,m,W⟩|⟨Q,S,m,W,YC⟩|⟨Q,S,m,W,YC⟩:=h.ubv high;exact yk 8 YG Q
  exact ZpV 1 A W C f n M N P B E D J YE K O;exact Zag 9 D m f J n O;exact Zad 0 ie f S n O;exact Zad 0 ie f S n O;obtain ⟨O,n⟩|O:=se K C;simp only at n;exact ZpV 19 f h.pay.floor C s A l R M P D J B un E K;exact ZpV 20 f h.pay.floor O s A l R M P D J B un E K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZmI 6 I y R la A l s yn ya P D F j B J o K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZmI 7 I y R la A l s yn ya P D F j B J cm K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YH|YH:=ubV hb0 (by decide) (26);exact ZmI 8 I y R la A l s yn ya K P D F j B J o;exact ZpV 21 f h.pay.floor YH s A l R y cm o P D J B un
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Fms (z:wb9) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):jfW z:=by
 have h:=pay ⟨34763378,34763378,-8772946,5660207,13695264,-19355332,1273677,0,12054271,8772976,438649,7484440,-12934008,4018089,722229,0,669680⟩ ⟨by decide,by decide,by decide,zXS⟩
 dsimp only [jfW,holds,coords,jlj,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zQy:EvenRules53 128 ⟨72112121,66954390,-114359178,34019157,23160557,-57179574,-32934779,4887147,8689965,124133499,0,2639061,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,O,um,P,uv,av,x,ur,ue,R,ya,V,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have D:=h.q.he.2
  have L:=h.bi
  have S:=h.so
  have f:=h.b0
  have l:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨U,W,m,o,d,j,ar⟩:=h.noG hz
  obtain M|M|M:=cost
  obtain J|⟨J,Q,YB,YA,g,n⟩:=h.vCases;obtain ⟨K,F⟩|⟨K,F⟩|⟨K,F,I,N⟩|⟨K,F,I,N⟩|⟨K,F,I,N⟩|⟨K,F,I,N⟩|⟨K,F,I,N⟩:=h.ucJ;exact Zbz 20 C l S R x m M j L V A K;obtain E|E:=ubS h.q.hp (by decide) (0);obtain G|G:=step53 i (0);exact Zbz 21 h.q.hr f R L m M E A P l O;obtain s|s:=step53 k (-1);exact Zbz 25 x S F M h.q.hr V A B U h.q.hv.2 h.q.hK G;exact Zbz 15 W R L A B M E U h.q.hv.2 s G;exact Zbz 14 M F S V A C f P E D O J;obtain E|E:=ubS h.q.hp (by decide) (0);exact Zab 21 D I E M F
  obtain G|G:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zbz 19 C F L j M E A P O G V J;exact Zbz 17 F M S U G ya A P J f O D;obtain E|E:=ubS h.q.hp (by decide) (0);exact Zab 21 D I E M F;obtain G|G:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zbz 19 C F L j M E A P O G V J;exact Zbz 13 M G S C A f P E D O J;obtain E|E:=ubS h.q.hp (by decide) (0);exact Zab 21 D I E M F;obtain G|G:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zbz 19 C F L j M E A P O G V J
  exact Zbz 13 M G S C A f P E D O J;obtain E|E:=ubS h.q.hp (by decide) (0);exact Zab 21 D I E M F;obtain G|G:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zbz 19 C F L j M E A P O G V J;exact Zbz 13 M G S C A f P E D O J;obtain E|E:=ubS h.q.hp (by decide) (0);exact Zab 21 D I E M F;obtain G|G:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zbz 19 C F L j M E A P O G V J;exact Zbz 13 M G S C A f P E D O J;obtain ⟨K,F⟩|⟨K,F⟩|⟨K,F,I,N⟩|⟨K,F,I,N⟩|⟨K,F,I,N⟩|⟨K,F,I,N⟩|⟨K,F,I,N⟩:=h.ucJ
  exact yk 8 g K;exact Zbz 24 F M L R A B W h.q.he.1 C Q J O;exact Zbz 18 I n M L R Q A B U o C J;exact Zbz 23 L R A B I W U Q o C J O;exact Zbz 18 I n M L R Q A B U o C J;exact Zbz 18 I n M L R Q A B U o C J;exact Zbz 23 L R A B I W U Q o C J O;exact Zbz 22 h.q.he.1 C l R P m M j L V A B;exact Zbz 16 S x R M d A U C f B D
 ·intro k r e w a H G c b v i p T u h lev hb0 I K hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨W,R,S,M,P,n,U,Q,V,F,O,m,j,f⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have D:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain J|⟨J,x,N,s,o,L⟩:=h.vCases
  obtain B|B:=ubV hb0 (by decide) (0);exact ZkY 2 M I F hw h.so h.q.hK C h.b0 D A h.q.he.1 J;exact ZkY 10 B M I F h.so hw C h.b0 D A h.q.he.1 J;obtain B|B:=ubV hb0 (by decide) (0);exact ZkY 0 B L I F h.so D h.b0 A N K J C;obtain E|E:=ubS h.q.hp (by decide) (61);exact Ztd 27 I L F h.bi D A B hw E K h.q.hv.2 C;exact Ztd 26 I L F h.so hw E D h.b0 A K J C
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,U,uv,av,uk,ur,ue,m,ya,s,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.he.1
  have D:=h.q.hc
  have F:=h.q.hv.1
  have I:=h.q.hi
  have M:=h.b0
  have N:=h.so
  have P:=h.q.ha
  have Q:=h.q.hv.2
  have R:=h.bi
  have j:=h.q.he.2
  have YA:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:=high.hi
  have V:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high.toHigh53
  obtain S|S:=ubV hb0 (by decide) (2)
  obtain L|L:=ubS h.q.hp (by decide) (51);obtain E|E:=step53 i (0);obtain K|K:=step53 e (0);exact Zan 6 F N M S B P E n L K;obtain J|J:=ubS h.q.hp (by decide) (50);exact Zar 11 j la S B J P M F n E;exact Ztd 23 N m la S B U cm un L E M n K;obtain K|K:=ubS h.q.hp (by decide) (50);exact Zar 22 j M N S B K Q P F n;obtain J|⟨J,YB⟩|⟨J,YB⟩|⟨J,YB⟩:=h.bucket n;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Ztd 25 D N M U B O s un J K V F E;exact ZkY 1 S n O N D M U K un V F E
  exact ZbE 25 j h.q.hs S B L Q F P J;exact ZbE 26 j h.q.hs S B L Q F P J;exact ZbE 27 j h.q.hs S B L Q F P J;obtain E|⟨E,f⟩|⟨E,f⟩|⟨E,f⟩:=h.bucket n;obtain K|⟨K,YD,YJ,YI,YH,YC⟩:=h.vCases;obtain J|J:=ubV hb0 (by decide) (1);exact Ztd 11 B U V N J hw D A m ya M n F;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZkY 5 U R D A J I B O s L E K C;obtain W|W:=step53 k (77);exact ZkY 11 J B N L V s D U E un M W F;obtain g|g:=ubS h.q.hp (by decide) (52)
  exact ZkY 3 U n O R D A S g C I W K;obtain d|d:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact ZkY 6 U R D A J I B d s E K g C;exact ZkY 4 U n d S N M D A C I W K;exact ZkY 14 YC m D N M A B YD E L V K I;exact Ztd 12 B U m la V N S hw f A M E F;exact Zaa 24 F P N B Q S hw M E;exact Zaa 25 F P N B Q S hw M E;obtain L|⟨L,o⟩|⟨L,o⟩|⟨L,o⟩:=h.bucket n;obtain E|⟨E,f,YG,YF,YE,l⟩:=h.vCases;obtain K|K|K:=high.step66 (0) I C A;obtain J|J:=ubS h.q.hp (by decide) (42)
  exact Ztd 24 V U R x S B J m L D A P E;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZkY 7 U R D A S I B O s L E J C;obtain W|W:=ubS h.q.hp (by decide) (43);exact Ztd 19 x U R K S V B W D O ya L E;exact ZkY 8 U R s B K S YA D V W C L E;obtain J|J:=ubS h.q.hp (by decide) (42);exact Ztd 21 x S B J R m D A n Q av K un;exact ZkY 13 R m D A S I B av L J C K un;obtain J|J:=ubS h.q.hp (by decide) (43);exact Ztd 20 x U R S YA V J s L D A K E;obtain O|O|O:=high.step66 (1) I C A
  exact ZkY 8 U R s B O S YA D V J C L E;exact ZkY 9 U R s D A S I B O L E J C;exact Ztd 14 B U S YA R V s O D A L C E;exact Ztd 16 B l S high.w2 R m D A f V L I E;exact Ztd 17 x U m B la N o L M A V C I;obtain E|E:=ubV hb0 (by decide) (7);exact Ztd 13 B U m la E N V I A cm M L C;exact Ztd 18 x U m B la N cm L M A V C I;obtain E|⟨E,f,YG,YF,YE,l⟩:=h.vCases;obtain K|K:=ubV hb0 (by decide) (13);exact Ztd 22 x E K U B high.w2 N m I M A o C;exact ZkY 12 K U N B x cm I m P M A E C
  exact Ztd 15 B l N high.w2 m cm o f M A V I E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Fgs (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):jfe z:=by
 have h:=pay ⟨72112121,66954390,-114359178,34019157,23160557,-57179574,-32934779,4887147,8689965,124133499,0,2639061,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zQy⟩⟩
 dsimp only [jfe,holds,coords,jfX,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qcE:JRulesB72 .d .psi 1024 ⟨4000000500,4000000500,-3999999980,1035244370,2215887017,-3251131246,-597108527,0,68370809,4000000010,54411763,809389214,-1323725295,4342779,125748300,8057052,29226522⟩ 88920392 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have D:=h.q.hL
  have E:=h.q.hv.1
  have F:=h.q.hX
  have I:=h.q.hi
  have J:=h.limit
  have M:=h.cz
  have N:=h.q.he.2
  have S:=h.pay.pos
  have j:=h.q.hr
  have g:=h.pay.pole.1
  have YE:=h.q.hv.2
  have YF:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,V,Q,kz,YC,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,G,x,s⟩|⟨C,G⟩|⟨C,G⟩|⟨C,G⟩|⟨C,G⟩:=cost
  obtain ⟨o,O,YB,YA⟩|⟨o,O,YB,YA,YH⟩:=uqn (mix) C (by decide);obtain K|K:=ubS h.q.hp (by decide) (0);obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨W,n⟩|⟨W,n⟩|⟨W,n,l,YD⟩|⟨W,n,l,YD⟩|⟨W,n,l,YD⟩|⟨W,n,l,YD⟩|⟨W,n,l,YD⟩:=h.ucJ;exact ZrW 26 h.q.hs V C Q re M x s B S YA G W A E I;obtain YG|YG:=step53 i (0);exact ZrW 23 j C Q V re M x s S B G YA m un A h.bi h.b0;exact ZrW 25 M x s V d E S B G YA C hz.hw j g A YG;exact Zab 21 N l K C n;exact Zab 21 N l K C n;exact Zab 21 N l K C n
  exact Zab 21 N l K C n;exact Zab 21 N l K C n;exact ZrX 23 J P ya V C Q re M x s S B G YA E g A I;exact ZrW 18 V C h.so d K M x s B S YA G h.b0 m g A I;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZrW 22 h.b0 h.so C Q V ue x YA s S B G YH un g A I;exact ZrX 21 V m x YA s S B G YH C Q d N J K ya A I;obtain ⟨o,O⟩|⟨o,O,YB⟩:=uhz (mix) C (by decide);obtain K|K:=ubS h.q.hp (by decide) (0);obtain ⟨P,U⟩|⟨P,U⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩:=h.ucJ
  exact ZrX 22 M F U h.pay.floor G B O D yn ya C Q YE V A K j E;exact ZdG 21 C rb U M F G B O D m J d V K A N un;obtain W|W|W|W|⟨W,n⟩|W|W|W:=h.ucM;exact yk 8 P W;exact gk 0 U W;exact Zqa 17 P m F M G R B D O C Q K W I A E j;exact Zqa 16 P m F M G W B D O J C Q I A E K j;exact Zqa 15 P m F M G n B D O C Q re J I E j A;exact Zqa 14 P m F M G W B D O C f Q I E K A j;exact Zqa 13 P m M W F G B O D C Q re E J I A j;exact Zqa 12 P m W M F C Q K G B O D J I E A j;exact Zqa 7 F M G R B D O C J Q V re N I m A un
  exact Zqa 10 hz.hw P R C f Q re m F M G B D O I E A;exact Zqa 0 Q R C F M G B D O J I m V K A N un;exact Zqa 6 F M G R B D O C Q J I V K m A N un;obtain ⟨P,U⟩|⟨P,U⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩:=h.ucJ;exact ZdG 24 YE d U h.pay.floor az C Q hz.hw K M F G B O D A um;exact ZdG 22 C rb U M F G B O D m J K d uv un A I;exact Zqa 18 P m F M G R B D O J C Q I K YF A E;exact Zqa 8 F M G R B D O C J Q K d m A I uv un;exact Zqa 11 P f m R C az Q d K F M G B D I O A
  exact ZdG 27 Q R C F M G B D O m A J K d uv un I;exact Zqa 9 K R C Q J V d F M G B D O m A I un;exact ZrW 21 Q rb C hz.hw V d O F m um G B YB D A E
  obtain ⟨o,O⟩:=ugc (mix) C (by decide);obtain K|⟨K,YI⟩|K:=h.noGPay;exact Zae 16 YF C K az h.so hz.hw h.b0 YE E;exact ZdG 25 Q YI h.pay.floor az C hz.hw d V M F G B O D A E un;obtain ⟨P,U⟩|⟨P,U⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩:=h.ucJ;exact ZdG 26 Q U K az C hz.hw d V M F G B D O E un A;exact ZdG 23 C K U M F G B O D J V d N A m I un;exact Zqa 4 F M G R B D O J C Q I V YF m un A E;exact Zqa 5 F M G R B D O C J Q V N I m A E un;exact Zqa 2 j R C f Q ue re F M G B D O m un E A
  exact Zqa 1 Q R C F M G B D O J V d N m A I un;exact Zqa 3 F M G R B D O C Q J V d N m A I un
  obtain ⟨o,O⟩:=ugT (mix) C (by decide);exact ZrW 24 YF rb C Q V M F m um G B O D A YE E;obtain ⟨o,O,YB⟩|⟨o,O,YB⟩|⟨o,O⟩:=uqo (mix) C (by decide);obtain K|K:=ubS h.q.hp (by decide) (127);exact Zad 26 E C YC d K;exact ZrW 19 uv o m G h.so kz d K M O S B D YB h.b0 A I;obtain K|K:=ubS h.q.hp (by decide) (127);exact Zad 26 E C YC d K;exact ZrW 20 uv o m G h.so kz d K F O S B D YB h.b0 A I;obtain K|K:=ubS h.q.hp (by decide) (255);exact Zai 11 E o YC d K;exact ZrW 27 uk m F M G S B D O YC kz d K N A I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 S U hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,um,s,j,V,l,ur,ue,n,o,ay,R,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.pay.pos
  have E:=h.q.hi
  have F:=h.q.hX
  have M:=h.q.hL
  have O:=h.cz
  have W:=h.q.hv.2
  have f:=h.q.he.1
  have m:=h.b0
  have x:=h.so
  have g:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside S hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨C,I⟩|⟨C,I⟩|⟨C,I,Q⟩|⟨C,I,Q⟩|⟨C,I⟩:=cost
  obtain ⟨N,K⟩|⟨N,K,P⟩:=ulh (ucN mix hp) C (by decide);obtain J|J:=hf;exact Zty 19 F O I K h.pay.floor D V M R l d B U A J S W E;exact ZpA 15 C I K x J O F D R M f V g B n o A E m S;obtain J|J:=hf;exact ZrS 3 N I x O F D R P M U j s m B A J E S;exact ZpA 16 C I x J O F D R P M f V g B n o A E m S
  obtain ⟨N,K,P⟩:=uet (ucN mix hp) C (by decide);obtain J|J:=hf;exact ZrS 0 C x O F I D R P M U j s m B A J E S;exact ZpA 9 C x J O F I D R P M f V g B n o A E m S;obtain ⟨N,K,P⟩|⟨N,K⟩:=umh (ucN mix hp) C (by decide);obtain J|J:=hf;exact ZrS 4 C Q x O F D R P K U j s m B A J E S;exact Zty 0 N Q ef J F O D V U R K P m B S A f E d;exact Zty 22 F O Q h.pay.floor V M R K N gr hw her B U A j W E
  obtain ⟨N,K⟩:=uqh (ucN mix hp) C (by decide);exact Zty 21 F O Q h.pay.floor V M R K C gr hw her B U A j W E
  obtain ⟨N,K⟩:=uqi (ucN mix hp) C (by decide);exact Zty 20 F O I h.pay.floor V M R K C gr hw her B U A j W E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U S hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,l,P,n,m,g,o,ue,f,j,ay,s,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have E:=h.q.hc
  have J:=h.so
  have K:=h.cz
  have N:=h.b0
  have O:=h.q.he.1
  have x:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain I|I:=h.step U
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain F|F:=nu;obtain Q|Q:=ubS h.q.hp (by decide) (537);exact ZtX 1 m P K hX wx1 E B wx3 hL J N hs F wx0 A Q h.q.he.2 x f j U;obtain V|V:=step53 k (358);exact ZrS 1 J n P hk S Q K hX wx1 B E hL wx3 A I N V x
  exact ZpA 14 hs wx0 F m P J S Q K hX wx1 E B wx3 hL N V A I D;exact Zty 16 K hX J hs wx1 E B wx3 hL S n P N C A F D wx0 U;obtain F|F:=nu;exact ZtX 2 m hs J F P K wx2 wx3 E B S wx1 wx7 N wx0 O A D f j U;exact Zty 17 K wx2 J hs wx3 E B wx7 wx1 S n P N C A F D wx0 U;obtain F|F:=nu;exact ZtX 3 m hs J F P K wx2 wx3 E B S wx1 wx7 N wx0 O A D f j U;exact Zty 18 K wx2 J hs wx3 E B wx7 wx1 S n P N C A F D wx0 U;obtain F|F:=nu;exact ZtX 4 K xmu wx2 E B wx5 lmu F J hs S rv I N o d f j A C D
  exact ZrS 2 J g P h.q.hs hs rv K wx1 N wx2 E B wx5 wx0 A O I D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-3072+3*U67<=yT:=Zaf 1 y um67
  have w71:-2048+2*U67<=yW:=Zaf 3 y2 ur67;obtain W|W:=nu;exact ZtX 5 W J hs K hX y71 B s w71 lmu hL O m x N C f j A D I;exact Zty 2 hk J K xmu y71 B s w71 lmu W rv o P I N C A O D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have E:=h.q.hX
  have F:=h.q.he.1
  have I:=h.q.hv.1
  have J:=h.q.hi
  have K:=h.q.hL
  have M:=h.q.hc
  have N:=h.cz
  have O:=h.pay.pos
  have Q:=h.pay.pole.1
  have U:=high.w2
  have o:=h.b0
  have x:=h.so
  have YB:=h.q.hv.2
  have YI:=h.q.he.2
  have YO:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have g:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,n⟩|⟨D,n⟩|⟨D,n⟩:=h.bucket hg
  specialize one D;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY D;simp only[Main,ubq,psiSpec] at extra;obtain ⟨C,R,S,YK⟩|⟨C,R,S⟩|⟨C,R,S⟩|⟨C,R⟩|⟨C,R,S,YK⟩|⟨C,R,S⟩|⟨C,R,S,_⟩|⟨C,R⟩:=one
  obtain ⟨f,W,m,YA⟩:=wcn (extra) C (by decide);exact Zaa 11 I h.q.ha C B x YB hw o hg
  obtain ⟨f,W,m⟩:=wco (extra) C (by decide);exact Zaa 18 I h.q.ha C B x YB hw o hg
  obtain ⟨f,W,m⟩:=uqj (extra) C (by decide);obtain P|P:=ubS h.q.hp (by decide) (511);exact Zah 11 YI C x o B P YB h.q.ha I hg;exact ZaC 1 I g C x YB P hw o
  have ineq:=ex rfl rfl D C
  obtain ⟨f,W⟩:=uqk (extra) C (by decide);obtain P|P:=ubS h.q.hp (by decide) (460);exact Zty 12 la x C B P E N R O M K ineq Q A o av I un hg;exact Zty 7 av C B x d N E R O M ineq K o A g P F D J
  obtain ⟨f,W,m,YA⟩:=uql (extra) C (by decide);obtain P|P:=ubS h.q.hp (by decide) (409);exact Zty 13 la x C B P N S YK O M R YA Q A o av I un hg;exact Zty 8 av C B x d N S YK O M YA R o A g P F D J
  obtain ⟨f,W,m⟩:=uqm (extra) C (by decide);obtain P|P:=ubS h.q.hp (by decide) (358);obtain V|V:=step53 i (0);exact ZpA 10 C la B P N R S O M K m Q av yn ya A V I o hg;obtain YD|YD:=ubS h.q.hp (by decide) (357);exact Zah 26 YI C x o B YD YB h.q.ha I hg;obtain ⟨YC,YG⟩|YC|⟨YC,YG,YL,YJ⟩|⟨YC,YG,YL,YJ⟩:=h.ueM high;exact Zty 1 C x av B N R S O M K m D o YC A YD g I V;exact Zty 11 av d N R S M O m K C A B YD g I YC D V;exact Zay 25 YI C x o B P YB YG I hg;exact Zay 26 YI C P x YL B o I hg
  obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZpA 13 av d N R S M O m K C A B g P F V ay D J;exact ZpA 12 av C d x B N R S M O K g m F o A J V ya hg
  obtain ⟨f,W,m,_⟩:=uiO (extra) C (by decide);obtain ⟨P,j⟩|⟨P,j,YF,l⟩|⟨P,j,YF,l⟩|⟨P,j,YF,l,YQ⟩|⟨P,j,YF,l,YQ⟩:=h.ubv high;exact ZkX 0 U j h.pay.floor av C B lm N E S M R m g F J A D;obtain V|V:=ubS h.q.hp (by decide) (341);exact ZpA 11 lm P d l C U B V E N S M R m yn ya A I D;obtain YD|YD:=step53 p (3399);obtain ⟨YC,YG⟩|YC|⟨YC,YG,YL,YJ⟩|⟨YC,YG,YL,YJ⟩:=h.ueM high;exact Zar 17 YI j YD YG C B V un P D;exact ZkX 13 P l d C g B V E N S M R m A YD I YC D;exact ZkX 6 P j YF d YJ C B g V E N S M R m A J D
  exact Zty 5 B P j d YJ C YF g V E N S M R m A J D;exact ZkX 5 P j YF d C B g V E N S YD M R m A D J;exact Zty 26 YO P j l lm C U g d N E S M m R A J D;exact ZkX 9 P j d l C B lm E N S M g J R m A F D;exact ZkX 9 P j d l C B lm E N S M g J R m A F D
  obtain ⟨f,W⟩:=ued (extra) C (by decide);obtain ⟨P,j⟩|P:=se D C;simp only at j;obtain ⟨V,YE⟩|⟨V,YE,YN,YH⟩|⟨V,YE,YN,YH⟩|⟨V,YE,YN,YH,YP⟩|⟨V,YE,YN,YH,YP⟩:=h.ubv high;exact ZkX 1 U YE h.pay.floor av C B lm N E j M K W g F J A D;exact ZkX 3 V YE d YH C B U N E j M W K F A J I D;exact Zty 27 YO V YE YH lm C U g d N E j M W K A J D;exact ZkX 10 V YE d YH C B lm E N j M K g J W A F D;exact ZkX 10 V YE d YH C B lm E N j M K g J W A F D;exact Zty 3 B h.pay.floor P U lm av g N E R M W K d Q A F D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain s|⟨s,YM⟩|s:=hb2 D;exact Zty 23 s B la N E y J O n y2 K av I d Q A D F o;obtain f|f:=ubS h.q.hp (by decide) (716);exact Zty 14 la x s B f E N y O n y2 YM Q A o av I un D;exact Zty 9 av s B x d N E y O n y2 YM o A g f F D J;obtain ⟨f,W⟩|⟨f,W,m,YA⟩|⟨f,W,m,YA⟩|⟨f,W,m,YA,YR⟩|⟨f,W,m,YA,YR⟩:=h.ubv high;exact ZkX 2 U W h.pay.floor av s B lm N E y n K y2 g F J A D;exact ZkX 4 f W d YA s B U N E y n y2 K F A J I D
  obtain ⟨P,j⟩|P|⟨P,j,YF,l⟩|⟨P,j,YF,l⟩:=h.ueM high;exact yk 8 f P;exact ZkX 7 f W d YA lm s U B N E y n y2 K P A J D;exact Zty 6 B f W d l s YF g N E y n y2 K A D j J;exact Zty 25 YO f W l lm s U g d N E y n y2 K A J D;obtain P|P:=ubS h.q.hp (by decide) (683);exact ZkX 12 f W d YA s B lm P g E N y K n y2 A I D;exact ZkX 8 f d N E y n y2 YA K B s A YO P g F J D;exact ZkX 11 f W d YA s B lm E N y K g J n y2 A F D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain s|⟨s,YM,YS⟩|s:=hb3 D;exact Zty 24 s B la N E y J O cm y2 K av I d Q A D F o;exact Zty 10 av s U B lm N YS y O cm y2 YM d Q A F D J;exact Zty 4 B h.pay.floor s U lm av g N E y cm y2 K d Q A F D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zty 15 la x av B U E N y O D K n y2 F o Q A J I
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Fvo (z:wb9) (J:ℚ) (b:J+2048<=(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 1024 d C E -> 0<=d.total 1024 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jd8 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1035244370,2215887017,-3251131246,-597108527,0,68370809,4000000010,54411763,809389214,-1323725295,4342779,125748300,8057052,29226522⟩ (88920392) (0) ⟨by decide,by decide,by decide,qcE⟩
 dsimp only [jd8,holds,coords,jeF,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zV6:Rules53 .g 16 ⟨4000000500,3479520713,-2799416800,784373849,1801064658,-2390182870,-680258489,2,212433850,2016580871,55969110,415192447,-900928180,0,96287867,0,57308536⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,P,um,K,uv,av,uk,ur,ue,R,N,U,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.he.1
  have D:=h.q.hL
  have G:=h.bi
  have I:=h.limit
  have S:=h.pay.pos
  have V:=h.q.hi
  have f:=h.b0
  have g:=h.pay.pole.1
  have YA:=h.q.hr
  have YJ:=h.q.hv.2
  have YK:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,m,O,kz,YM,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨E,F,YN,x⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩:=cost
  obtain ⟨J,W⟩|⟨J,W⟩|⟨J,W,s,o⟩|⟨J,W,s,o⟩|⟨J,W,s,o⟩|⟨J,W,s,o⟩|⟨J,W,s,o⟩:=h.ucJ;exact Zjq 23 h.so R E O ue C S P x F B G J V;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain j|⟨j,YB⟩|j:=h.noGPay;obtain Q|Q:=ubS h.q.hp (by decide) (0);exact Zjq 22 h.so R E O m l S x F K J B G V;exact ZkW 12 W E S x F B K G m Q C M U V P;exact yk 8 J j;obtain Q|⟨Q,YD,YR,YQ,YP,YO⟩:=h.vCases;exact ZkW 7 h.q.hs R E O ue S F x B K Q G V P;exact ZkW 13 W R E S x F B G g m C YD V P Q
  obtain j|⟨j,YB,YH,YG,YF,YE⟩:=h.vCases;exact ZkW 2 S x E O l I M N A F B K J G V;exact Zac 3 N M YB;exact Zjq 11 E R W s O S x A F B K J G YK V;exact Zjq 11 E R W s O S x A F B K J G YK V;exact Zjq 11 E R W s O S x A F B K J G YK V;exact Zjq 24 s U o W E O x F B YK K J G V A;exact Zjq 21 h.so s U o O E W az G x F B K J A;obtain ⟨J,W⟩|⟨J,W⟩|⟨J,W,s,o⟩|⟨J,W,s,o⟩|⟨J,W,s,o⟩|⟨J,W,s,o⟩|⟨J,W,s,o⟩:=h.ucJ;exact Zjq 20 m W E ue O hz.hw az G S F R D N B A;exact ZkW 5 rb E R h.pay.floor W I m ez K J F D B G V
  obtain M|M|M|M|⟨M,d⟩|M|M|M:=h.ucM;exact yk 8 J M;exact gk 0 W M;exact ZfE 3 R o F D B K J G E O V M C YA A;exact ZfE 12 f R M G I E O m F D B K J C A;exact ZfE 22 f U d G I E O F D B K m C P A;exact ZfE 10 f R M G E s O m K J F D B C A;obtain j|⟨j,YB,YH,YG,YF,YE⟩:=h.vCases;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zjq 26 M F D Q U B G E O V K J C YA A;exact ZkW 11 N Q M I G E O F D B K J l C A;exact ZfE 4 R o F D B G g E s m C V YB j P;exact ZfE 26 f U M I G E O F D B K m P C A
  obtain M|M|M|⟨M,d⟩|M|M|M:=h.zero67;exact yk 8 J M;exact gk 0 W M;exact ZfE 14 f R M G I E O m F D B K J C A;exact ZfE 13 f R d G I E O F D B K m C P A;exact ZkW 10 o R M az G E O F D B K m P C A;exact ZfE 15 f R M I G E O F D B K m P C A;exact ZfE 27 f U M I G E O F D B K m P C A;obtain M|M|M|M|⟨M,d⟩|M|M|M:=h.ucM;exact yk 8 J M;exact gk 0 W M;exact ZkW 1 h.q.ha R o G E s O C F D B YA K J A;exact ZfE 1 R o N M G E O m K J F D B C A;exact ZfE 16 f o R d G E O F D B K m P C A
  exact ZfE 11 f R M G E s O hz.hw F D B YA K J C;exact ZfE 17 f o R M G E O D F K J B C YA A;exact ZfE 18 f o R M G E O F D B K J C YA A;obtain M|⟨M,d⟩|M:=h.noGPay;obtain j|⟨j,YB,YH,YG,YF,YE⟩:=h.vCases;obtain Q|⟨Q,YD⟩:=h.neg hz;obtain n|n|n|⟨n,YL⟩|n|n|n:=h.zero67;exact yk 8 J n;exact gk 0 W n;exact Zjq 14 M R n I G E O l D F K J B C A;exact Zjq 13 M R YL I G E O D F K J B l C A;exact ZkW 9 o U n G E O V F D K J B l C A;exact ZfE 5 R N n I G E O F D B K J l C A;exact ZfE 6 R N n I G E O F D B K J l C A
  exact ZkW 8 o U M G S D F B K J E l YA j Q;exact ZaC 3 C s M E O YB YJ j;exact yk 8 J M;obtain j|⟨j,YB,YH,YG,YF,YE⟩:=h.vCases;obtain Q|Q|Q|⟨Q,YD⟩|Q|Q|Q:=h.zero67;exact yk 8 J Q;exact gk 0 W Q;exact ZfE 21 f l R Q I E O hz.hw G F D B K J j;obtain n|n|n|n|⟨n,YL⟩|n|n|n:=h.ucM;exact yk 8 J n;exact gk 0 W n;exact Zjq 27 R YD F D B K J E O C G V n A YA;exact ZfE 20 f l R n I E O hz.hw G F D B K J j;exact ZfE 23 f U YL G I E O F D B K J l C A;exact ZkW 15 l o R n O E hz.hw D G V F K J B j
  exact ZfE 8 f O U n I G E hz.hw l F D B K J j;exact ZfE 9 f O U n I G E hz.hw l F D B K J j;exact ZkW 9 o U Q G E O V F D K J B l C A;exact ZfE 25 f U Q I G E O F D B K J l C A;exact ZkW 0 f U Q I G E O F D B K J l C A;exact ZkW 3 M R o E D F B g G m C V YB j P;obtain M|⟨M,d⟩|M:=h.noGPay;obtain j|⟨j,YB,YH,YG,YF,YE⟩:=h.vCases;obtain Q|Q|Q|⟨Q,YD⟩|Q|Q|Q:=h.zero67;exact yk 8 J Q;exact gk 0 W Q;exact ZkW 14 l M R Q I E O hz.hw G D F K J B j;exact Zjq 13 M R YD I G E O D F K J B l C A
  exact ZfE 19 f o R Q G E O F D B K J l C A;exact ZfE 5 R N Q I G E O F D B K J l C A;exact ZfE 6 R N Q I G E O F D B K J l C A;exact ZaC 3 C s M E O YB YJ j;exact yk 8 J M;obtain j|⟨j,YB,YH,YG,YF,YE⟩:=h.vCases;obtain Q|Q|Q|⟨Q,YD⟩|Q|Q|Q:=h.zero67;exact yk 8 J Q;exact gk 0 W Q;exact ZfE 21 f l R Q I E O hz.hw G F D B K J j;exact ZfE 24 f U YD G I E O F D B K J l C A;exact ZfE 19 f o R Q G E O F D B K J l C A;exact ZfE 25 f U Q I G E O F D B K J l C A;exact ZkW 0 f U Q I G E O F D B K J l C A
  exact ZfE 2 R o F D B E s G g m C V YB j P;obtain J|⟨J,W⟩|J:=h.noGPay;obtain ⟨M,d⟩|⟨M,d⟩|⟨M,d,YI,YC⟩|⟨M,d,YI,YC⟩|⟨M,d,YI,YC⟩|⟨M,d,YI,YC⟩|⟨M,d,YI,YC⟩:=h.ucJ;exact Zjq 25 O J R d az G E hz.hw m S F D B P A;exact Zjq 12 E J U h.so d I S F D B K M ez C A;exact ZfE 7 R N YC G I E O YA F D B K M C A;exact Zjq 18 J U YC G E I O ez m F D B K A P;exact Zjq 16 J U YC G E YI O m K M F D B C A;exact Zjq 15 J U YC E O G I m ez F D B A K P;exact Zjq 17 J U YC G E O I m ez F D B A K P
  exact Zjq 19 h.pay.floor hz.hw W G E O m S F R N D P B A;exact ZkW 4 J F D K m E O hz.hw az R B N G YJ A;exact ZkW 6 rb R h.pay.floor az K E m O D F B C G YJ A;exact ZfE 0 R S F D ez kz E YM uk P B G g V
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 W x hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,O,um,M,s,V,uk,ur,ue,N,K,S,R,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.2
  have E:=h.q.hL
  have I:=h.q.hi
  have f:=h.bi
  have o:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside W hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨D,F⟩|⟨D,F⟩|⟨D,F,Q⟩|⟨D,F,Q⟩|⟨D,F⟩:=cost
  obtain J|J:=hf;obtain P|P:=ubV hb0 (by decide) (-11);obtain U|⟨U,n,l,g,d,m⟩:=h.vCases;exact Ztz 12 h.pay.floor F P M uk f J h.q.hK N K B E R C W U;exact Ztz 21 N h.pay.floor F P n E R C f A J h.q.hK h.q.hv.2 I W m;exact Ztz 22 N F P B E R f A uk O J W x C I;exact ZiI 9 D F o J B E M V h.b0 R C h.q.hv.1 N K W I;obtain J|J:=hf;exact ZoB 17 D N o f B F E R M s O C J I W;obtain P|P:=h.far1 W more D;obtain U|⟨U,n,l,g,d,m⟩:=h.vCases;obtain j|j:=ubS h.q.hp (by decide) (8)
  exact ZiI 4 B F E M V R o D h.b0 J N K h.q.hv.1 j C W;exact ZoB 18 D R J o h.b0 B F E M V N K U j h.q.he.1 I;exact ZoB 16 D N o J B F E R C h.b0 A U n I W m;exact ZoB 15 D o J B F E M V h.b0 R C h.q.hv.1 N K P I;obtain J|J:=hf;exact ZiI 8 D S V Q o f B E M s R x C J I W;exact ZiI 7 D Q R J ef M V x her h.q.he.1 f B E N K I;exact ZiI 22 S h.pay.floor V Q E R D gr hw her C f A I s O;exact ZiI 21 S h.pay.floor V F E R D gr hw her C f A I s O
 ·intro k r e w a H G c b v i p T u z L xT yT h lev j s hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,Q,um,N,n,V,l,ur,x,O,J,R,d,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.hi
  have C:=h.q.he.2
  have F:=h.q.hc
  have K:=h.bi
  have f:=h.pay.pole.1
  have m:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step j
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,P⟩|⟨E,P,U,S⟩|⟨E,P,U,S⟩|⟨E,P,U⟩:=eqn;obtain D|D:=nu;exact ZrW 5 D hk hs A P N V hL F E C m K O J B j;exact ZrW 2 O A P hL F N hk hs n Q C K D B E j;obtain D|D:=nu;exact ZrW 6 D hk hs A S N V P F E C m K B O J j;exact ZrW 9 R V A S P F N hk hs n Q C K D B E j;obtain D|D:=nu;exact ZrW 7 D hk hs A S N V P F E C m K B O J j;obtain W|⟨W,g⟩:=h.cash67;exact ZrW 3 O A S P F N hk hs n Q C K D B E j
  exact ZgR 27 hk R V h.so K A S P F n um C W D B E j;obtain D|D:=nu;exact ZrW 0 hk R lmu D V x hs rv A U I F K f l Q B;obtain W|⟨W,g⟩:=uca nuq;exact ZrW 4 O A U E F N n K hk hs s C D B W I;obtain o|⟨o,YA⟩:=h.cash67;exact Ztz 27 O hs x rv h.q.hr A N Q U E F K h.q.hK I B;exact Ztz 2 hk O h.so K rv x h.q.hr A U E F o h.q.he.1 B I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact ZrW 8 E h.so hs y lmu hL A K N V d C m O J I B;obtain D|⟨D,YB⟩:=uca nuq;exact ZrW 1 O A y lmu d N hk hs n Q C K E B D I;exact ZgR 26 hk O y E re hs rv A D N l Q d K I B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,um,N,uv,av,uk,ur,ue,V,O,W,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pos
  have C:=h.q.hv.1
  have D:=h.q.hc
  have I:=h.q.hi
  have K:=h.q.hL
  have M:=h.q.he.2
  have P:=h.q.he.1
  have S:=h.bi
  have n:=high.w2
  have d:=h.pay.pole.1
  have g:=h.b0
  have YB:=h.so
  have YC:=h.q.ha
  have YD:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,YH⟩|⟨F,YH⟩|⟨F,YH⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,Q,f,YL⟩|⟨E,Q,f⟩|⟨E,Q,f⟩|⟨E,Q⟩|⟨E,Q,f,YL⟩|⟨E,Q,f⟩|⟨E,Q,f,_⟩|⟨E,Q⟩:=one;exact Zaa 5 C YC E A YB YD hw g hg;exact Zaa 12 C YC E A YB YD hw g hg;exact Ztz 17 hw la YB E A B f N av Q D V O g hg C;obtain R|R:=ubS h.q.hp (by decide) (6);exact Zah 12 M E YB g A R YD YC C hg;obtain J|J:=step53 i (0);obtain j|⟨j,YE⟩:=h.cash67;obtain s|s:=ubS h.q.hp (by decide) (7);obtain o|⟨o,YU,YT,YS,Yf,Yd⟩:=h.vCases;obtain YA|YA:=step53 e (0)
  exact Zan 9 C la E A YC g hg J s YA;exact ZoB 20 E V YB B Q K N j D F o R YA S g;exact Zai 21 M E YS A s YU hg;exact ZoB 21 E V YB B Q K N j D ie s P F S g;obtain s|⟨s,YP,YV⟩:=h.fix;exact yk 6 j s;obtain o|o:=ubS h.q.hp (by decide) (7);obtain YA|⟨YA,Yx,YW,Ys,Yo⟩:=h.uCases;exact ZoB 19 E la o A B Q K D V S O j C g hg YA;exact Zay 8 M E YB g A o J YW C hg;exact ZoB 22 E o YB A B Q K D av V O C j F S g;exact ZiI 2 g W YB E A av N B Q K D R ie C F J;obtain R|R:=ubS h.q.hp (by decide) (6)
  exact ZoB 23 E la R A B YL N av Q V O D I C g hg;obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZiI 6 B YL N av Q D E S ie A R P J W F I;exact ZiI 0 g V YB E A av N B YL Q D ie R P F I;obtain R|R:=ubS h.q.hp (by decide) (5);obtain J|J:=step53 i (0);exact Zar 5 M E la A R YC g C hg J;obtain j|j:=ubS h.q.hp (by decide) (4);exact Zaj 5 M lm j YD C YC hg;exact ZiI 3 g W YB E A av N B f K D j ie C F J;obtain ⟨J,U⟩|J|⟨J,U,l,x⟩|⟨J,U,l,x⟩:=h.ueM high
  obtain j|⟨j,YE,YJ,YI,YR⟩:=h.uCases;exact ZoB 25 E V YB S B f K D ie R P J F j I;exact ZoB 26 E W YB A B f K D N M g uv C hg YJ I;obtain j|⟨j,YE⟩:=h.cash67;obtain s|⟨s,YP,YV,Yl,Yg,Yj⟩:=h.vCases;obtain o|o:=step53 e (0);exact Ztz 23 V B f K D E N j S A R ie C J F I;exact Ztz 24 V B f K D E N j S A J I F R s o;exact Ztz 25 V B f K D E S d A R ie s J Yj F I;obtain s|⟨s,YP,YV⟩:=h.fix;exact yk 6 j s;obtain o|⟨o,YU,YT,YS,Yf⟩:=h.uCases;exact Ztz 26 V B f K D E S j A J o R P I F YP;exact yk 9 J YT
  obtain j|⟨j,YE,YJ,YI,YR,YQ⟩:=h.vCases;obtain s|s:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 W s U;obtain o|o:=step53 e (0);exact ZoB 24 E YB A B f K D N J C g o s O hg I;exact Ztz 6 A V E l B f K D N J S I R j F o;exact yk 5 U YE;exact Ztz 3 A E W l YB R C B f K N J D hg g I;obtain R|⟨R,YF,Z22,Yq,Yn,Ym⟩:=h.vCases;obtain ⟨J,U⟩|⟨J,U,l,x⟩|⟨J,U,l,x⟩|⟨J,U,l,x,YK⟩|⟨J,U,l,x,YK⟩:=h.ubv high;obtain j|⟨j,YE⟩:=h.cash67;exact yk 6 J j;exact Ztz 15 U YE av E A lm V O Q f D S I P R F
  obtain j|j:=ubS h.q.hp (by decide) (4);exact Zaj 5 M lm j YD C YC hg;obtain s|s:=step53 i (0);obtain o|o:=ubS h.q.hp (by decide) (5);obtain YA|YA:=step53 p (34);exact Zaq 20 C x YA E l o YC s;exact Ztz 5 A E l o f YA Q D N J S C hg s V O;exact Ztz 7 A V x E U f Q D o P N J S g F R;obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YA|YA:=ubS h.q.hp (by decide) (5);exact ZiI 5 B f Q D E N J S A j ie C o W F s;exact ZiI 16 x f Q D N J S E A YA ie C o W F s
  exact Ztz 4 A E U B f Q D N J S o O M F YD s;obtain ⟨j,YE⟩|j|⟨j,YE,YJ,YI⟩|⟨j,YE,YJ,YI⟩:=h.ueM high;exact yk 8 J j;obtain s|s:=ubS h.q.hp (by decide) (4);exact Zaj 24 M YD U lm s YC hg;obtain o|o:=ubS h.q.hp (by decide) (5);obtain YA|YA:=step53 i (0);obtain YN|YN:=step53 k (13);exact Zae 6 V E A lm o O F YA YN;obtain YO|YO:=step53 p (34);exact ZbP 1 M x YA YO A E o hg R YN;exact ZoB 27 E V A s f YO Q D F N J YC YN S g R;exact gk 8 M U R YA;exact ZaC 10 I U l A o F R j
  exact Ztz 9 A W YI E YJ f Q N J D S U I YE F R;obtain s|s:=ubS h.q.hp (by decide) (5);exact Zal 8 M lm U R s YE hg;obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZiI 15 YI f Q N J D S E A s U o W R I F;obtain YA|YA:=step53 e (0);exact gk 4 I U R YA;exact ZiI 20 W A B Q f D E N J high.w5 S s YA I F R;exact ZiI 13 U W x E A lm f Q D N J S ie P C F;exact ZiI 13 U W x E A lm f Q D N J S ie P C F;obtain ⟨J,U⟩|⟨J,U,l,x⟩|⟨J,U,l,x⟩|⟨J,U,l,x,YK⟩|⟨J,U,l,x,YK⟩:=h.ubv high;exact yk 8 Yn J
  exact Ztz 10 A W x E n f Q D M S d I YF Ym F R;exact Zag 9 M l n I YF R;exact Zad 0 ie n U YF R;exact Zad 0 ie n U YF R;obtain ⟨R,YF⟩|R:=se F E;simp only at YF;obtain ⟨J,U⟩|⟨J,U,l,x⟩|⟨J,U,l,x⟩|⟨J,U,l,x,YK⟩|⟨J,U,l,x,YK⟩:=h.ubv high;exact Ztz 14 h.pay.floor n W U E A lm av uv ie S B YF K D F;exact Ztz 19 U l W x lm E n A YF K N J D S I F;obtain j|⟨j,YE,YJ,YI,YR,YQ⟩:=h.vCases;exact ZiI 17 x S E A lm U V O YF K D N J M F j;exact Zag 9 M l n I YE j;exact ZiI 14 U W x E A lm YF K D N J S ie P C F
  exact ZiI 14 U W x E A lm YF K D N J S ie P C F;obtain ⟨J,U⟩|⟨J,U,l,x⟩|⟨J,U,l,x⟩|⟨J,U,l,x,YK⟩|⟨J,U,l,x,YK⟩:=h.ubv high;exact ZiI 19 n W U h.pay.floor R A lm av uv S ie K M Q D F;exact Ztz 20 U l W x lm R n A Q K N J D S I F;exact ZiI 1 g n V x A R high.w5 S Q K D M N uv m F;exact ZiI 12 U x S R ie lm A Q K V D O N J P F;exact ZiI 12 U x S R ie lm A Q K V D O N J P F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YG|⟨YG,YM⟩|YG:=hb2 F;exact ZiI 10 YG A la N av V B O y K YH P C I g F;exact Ztz 0 YG A la N av V B O y YM YH P C I g F;obtain R|⟨R,YF⟩:=h.cash67;exact Ztz 16 av V YG n A lm M B y K YH N S m F I;exact ZiI 18 n YF N av YG ie lm A V O K y YH S I F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YG|⟨YG,YM,Z12⟩|YG:=hb3 F;exact ZiI 11 YG A la N av V B O y K cm P C I g F;obtain R|⟨R,YF⟩:=h.cash67;obtain J|J:=ubS h.q.hp (by decide) (15);exact Zal 20 M lm J YD C YC F;obtain j|⟨j,YE,YJ,YI,YR,YQ⟩:=h.vCases;exact Ztz 1 YG V YB S B y YM N R cm F J P j I;exact Ztz 8 A W YG n B y YM YE cm M S d F I YQ j;exact Ztz 18 la av YB YG lm A B y YM cm V O g R F I;exact Ztz 13 h.pay.floor N av YG lm n A B K y V O cm S I F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Ztz 11 lm V la YB N av A n B cm y K YH g C I
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xQq (z:wb9) (pay:∀ (d:Line53),ub6 .g 16 d -> 0<=T0 16 z d):xFd z:=by
 have h:=pay ⟨4000000500,3479520713,-2799416800,784373849,1801064658,-2390182870,-680258489,2,212433850,2016580871,55969110,415192447,-900928180,0,96287867,0,57308536⟩ ⟨by decide,by decide,by decide,zV6⟩
 dsimp only [xFd,holds,coords,xwJ,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
