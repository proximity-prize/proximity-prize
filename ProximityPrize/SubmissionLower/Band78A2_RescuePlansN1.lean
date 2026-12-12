import ProximityPrize.SubmissionLower.Band78A2_RescuePlansCore

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A2.RescuePlansN1
open Koala6978.Band78A2.RescuePlans (StageId NormalEntry)

private abbrev s0 : StageId := .h0 ⟨0, by decide⟩
private abbrev s1 : StageId := .hR ⟨3, by decide⟩
private abbrev s2 : StageId := .hR ⟨4, by decide⟩
private abbrev s3 : StageId := .solo ⟨9, by decide⟩
private abbrev s4 : StageId := .wd
private abbrev s5 : StageId := .dd
private abbrev s6 : StageId := .solo ⟨7, by decide⟩
private abbrev s7 : StageId := .solo ⟨8, by decide⟩
private abbrev s8 : StageId := .solo ⟨24, by decide⟩
private abbrev s9 : StageId := .h0 ⟨1, by decide⟩
private abbrev s10 : StageId := .hR ⟨1, by decide⟩
private abbrev s11 : StageId := .solo ⟨23, by decide⟩
private abbrev s12 : StageId := .h0 ⟨2, by decide⟩
private abbrev s13 : StageId := .hR ⟨2, by decide⟩
private abbrev s14 : StageId := .k3
private abbrev s15 : StageId := .h0 ⟨3, by decide⟩
private abbrev s16 : StageId := .h0 ⟨4, by decide⟩
private abbrev s17 : StageId := .solo ⟨154, by decide⟩
private abbrev s18 : StageId := .solo ⟨155, by decide⟩
private abbrev s19 : StageId := .solo ⟨156, by decide⟩
private abbrev s20 : StageId := .solo ⟨157, by decide⟩
private abbrev s21 : StageId := .solo ⟨158, by decide⟩
private abbrev s22 : StageId := .solo ⟨159, by decide⟩
private abbrev s23 : StageId := .solo ⟨160, by decide⟩
private abbrev s24 : StageId := .solo ⟨161, by decide⟩
private abbrev s25 : StageId := .solo ⟨162, by decide⟩
private abbrev s26 : StageId := .solo ⟨163, by decide⟩
private abbrev s27 : StageId := .solo ⟨164, by decide⟩
private abbrev s28 : StageId := .solo ⟨165, by decide⟩
private abbrev s29 : StageId := .solo ⟨166, by decide⟩
private abbrev s30 : StageId := .solo ⟨221, by decide⟩
private abbrev s31 : StageId := .solo ⟨222, by decide⟩
private abbrev s32 : StageId := .solo ⟨223, by decide⟩
private abbrev s33 : StageId := .solo ⟨224, by decide⟩
private abbrev s34 : StageId := .solo ⟨225, by decide⟩
private abbrev s35 : StageId := .solo ⟨226, by decide⟩
private abbrev s36 : StageId := .solo ⟨227, by decide⟩
private abbrev s37 : StageId := .solo ⟨269, by decide⟩
private abbrev s38 : StageId := .solo ⟨270, by decide⟩
private abbrev s39 : StageId := .solo ⟨271, by decide⟩
private abbrev s40 : StageId := .solo ⟨272, by decide⟩
private abbrev s41 : StageId := .solo ⟨273, by decide⟩
private abbrev s42 : StageId := .solo ⟨274, by decide⟩
private abbrev s43 : StageId := .solo ⟨275, by decide⟩
private abbrev s44 : StageId := .solo ⟨276, by decide⟩
private abbrev s45 : StageId := .solo ⟨277, by decide⟩
private abbrev s46 : StageId := .solo ⟨28, by decide⟩
private abbrev s47 : StageId := .solo ⟨29, by decide⟩
private abbrev s48 : StageId := .solo ⟨30, by decide⟩
private abbrev s49 : StageId := .solo ⟨31, by decide⟩
private abbrev s50 : StageId := .solo ⟨32, by decide⟩
private abbrev s51 : StageId := .solo ⟨33, by decide⟩
private abbrev s52 : StageId := .solo ⟨50, by decide⟩
private abbrev s53 : StageId := .solo ⟨51, by decide⟩
private abbrev s54 : StageId := .solo ⟨52, by decide⟩
private abbrev s55 : StageId := .solo ⟨53, by decide⟩
private abbrev s56 : StageId := .solo ⟨54, by decide⟩
private abbrev s57 : StageId := .solo ⟨55, by decide⟩
private abbrev s58 : StageId := .solo ⟨56, by decide⟩
private abbrev s59 : StageId := .solo ⟨57, by decide⟩
private abbrev s60 : StageId := .solo ⟨58, by decide⟩
private abbrev s61 : StageId := .solo ⟨59, by decide⟩
private abbrev s62 : StageId := .solo ⟨60, by decide⟩
private abbrev s63 : StageId := .solo ⟨61, by decide⟩
private abbrev s64 : StageId := .solo ⟨62, by decide⟩
private abbrev s65 : StageId := .solo ⟨63, by decide⟩
private abbrev s66 : StageId := .solo ⟨64, by decide⟩
private abbrev s67 : StageId := .solo ⟨65, by decide⟩
private abbrev s68 : StageId := .solo ⟨66, by decide⟩
private abbrev s69 : StageId := .solo ⟨67, by decide⟩
private abbrev s70 : StageId := .solo ⟨77, by decide⟩
private abbrev s71 : StageId := .solo ⟨78, by decide⟩
private abbrev s72 : StageId := .cls ⟨1, by decide⟩
private abbrev s73 : StageId := .cls ⟨5, by decide⟩
private abbrev s74 : StageId := .cls ⟨2, by decide⟩
private abbrev s75 : StageId := .cls ⟨6, by decide⟩
private abbrev s76 : StageId := .cls ⟨3, by decide⟩
private abbrev s77 : StageId := .cls ⟨7, by decide⟩
private abbrev s78 : StageId := .solo ⟨79, by decide⟩
private abbrev s79 : StageId := .solo ⟨80, by decide⟩
private abbrev s80 : StageId := .solo ⟨81, by decide⟩
private abbrev s81 : StageId := .solo ⟨82, by decide⟩
private abbrev s82 : StageId := .solo ⟨83, by decide⟩
private abbrev s83 : StageId := .solo ⟨84, by decide⟩
private abbrev s84 : StageId := .solo ⟨85, by decide⟩
private abbrev s85 : StageId := .solo ⟨86, by decide⟩
private abbrev s86 : StageId := .solo ⟨87, by decide⟩
private abbrev s87 : StageId := .solo ⟨88, by decide⟩
private abbrev s88 : StageId := .solo ⟨89, by decide⟩
private abbrev s89 : StageId := .solo ⟨90, by decide⟩
private abbrev s90 : StageId := .solo ⟨91, by decide⟩
private abbrev s91 : StageId := .solo ⟨92, by decide⟩
private abbrev s92 : StageId := .solo ⟨93, by decide⟩
private abbrev s93 : StageId := .solo ⟨94, by decide⟩
private abbrev s94 : StageId := .solo ⟨95, by decide⟩
private abbrev s95 : StageId := .solo ⟨96, by decide⟩
private abbrev s96 : StageId := .solo ⟨97, by decide⟩
private abbrev s97 : StageId := .solo ⟨98, by decide⟩
private abbrev s98 : StageId := .solo ⟨99, by decide⟩
private abbrev s99 : StageId := .solo ⟨100, by decide⟩
private abbrev s100 : StageId := .solo ⟨101, by decide⟩
private abbrev s101 : StageId := .solo ⟨102, by decide⟩
private abbrev s102 : StageId := .solo ⟨103, by decide⟩
private abbrev s103 : StageId := .solo ⟨104, by decide⟩
private abbrev s104 : StageId := .solo ⟨105, by decide⟩
private abbrev s105 : StageId := .solo ⟨106, by decide⟩
private abbrev s106 : StageId := .solo ⟨107, by decide⟩
private abbrev s107 : StageId := .solo ⟨108, by decide⟩
private abbrev s108 : StageId := .solo ⟨109, by decide⟩
private abbrev s109 : StageId := .solo ⟨110, by decide⟩
private abbrev s110 : StageId := .solo ⟨111, by decide⟩
private abbrev s111 : StageId := .solo ⟨112, by decide⟩
private abbrev s112 : StageId := .solo ⟨113, by decide⟩
private abbrev s113 : StageId := .solo ⟨114, by decide⟩
private abbrev s114 : StageId := .solo ⟨115, by decide⟩
private abbrev s115 : StageId := .solo ⟨116, by decide⟩
private abbrev s116 : StageId := .solo ⟨117, by decide⟩
private abbrev s117 : StageId := .solo ⟨118, by decide⟩
private abbrev s118 : StageId := .solo ⟨119, by decide⟩
private abbrev s119 : StageId := .solo ⟨120, by decide⟩
private abbrev s120 : StageId := .solo ⟨121, by decide⟩
private abbrev s121 : StageId := .solo ⟨122, by decide⟩
private abbrev s122 : StageId := .solo ⟨123, by decide⟩
private abbrev s123 : StageId := .solo ⟨124, by decide⟩
private abbrev s124 : StageId := .solo ⟨125, by decide⟩
private abbrev s125 : StageId := .solo ⟨126, by decide⟩
private abbrev s126 : StageId := .solo ⟨127, by decide⟩
private abbrev s127 : StageId := .solo ⟨128, by decide⟩
private abbrev s128 : StageId := .solo ⟨129, by decide⟩
private abbrev s129 : StageId := .solo ⟨130, by decide⟩
private abbrev s130 : StageId := .solo ⟨131, by decide⟩
private abbrev s131 : StageId := .solo ⟨132, by decide⟩
private abbrev s132 : StageId := .solo ⟨133, by decide⟩
private abbrev s133 : StageId := .solo ⟨134, by decide⟩
private abbrev s134 : StageId := .solo ⟨135, by decide⟩
private abbrev s135 : StageId := .solo ⟨136, by decide⟩
private abbrev s136 : StageId := .solo ⟨137, by decide⟩
private abbrev s137 : StageId := .solo ⟨138, by decide⟩
private abbrev s138 : StageId := .solo ⟨139, by decide⟩
private abbrev s139 : StageId := .solo ⟨140, by decide⟩
private abbrev s140 : StageId := .solo ⟨141, by decide⟩
private abbrev s141 : StageId := .solo ⟨142, by decide⟩
private abbrev s142 : StageId := .solo ⟨143, by decide⟩
private abbrev s143 : StageId := .solo ⟨144, by decide⟩
private abbrev s144 : StageId := .solo ⟨167, by decide⟩
private abbrev s145 : StageId := .solo ⟨168, by decide⟩
private abbrev s146 : StageId := .solo ⟨169, by decide⟩
private abbrev s147 : StageId := .solo ⟨170, by decide⟩
private abbrev s148 : StageId := .solo ⟨171, by decide⟩
private abbrev s149 : StageId := .solo ⟨172, by decide⟩
private abbrev s150 : StageId := .solo ⟨173, by decide⟩
private abbrev s151 : StageId := .solo ⟨174, by decide⟩
private abbrev s152 : StageId := .solo ⟨175, by decide⟩
private abbrev s153 : StageId := .solo ⟨176, by decide⟩
private abbrev s154 : StageId := .solo ⟨177, by decide⟩
private abbrev s155 : StageId := .solo ⟨178, by decide⟩
private abbrev s156 : StageId := .solo ⟨179, by decide⟩
private abbrev s157 : StageId := .solo ⟨180, by decide⟩
private abbrev s158 : StageId := .solo ⟨181, by decide⟩
private abbrev s159 : StageId := .solo ⟨182, by decide⟩
private abbrev s160 : StageId := .solo ⟨183, by decide⟩
private abbrev s161 : StageId := .solo ⟨184, by decide⟩
private abbrev s162 : StageId := .solo ⟨185, by decide⟩
private abbrev s163 : StageId := .solo ⟨186, by decide⟩
private abbrev s164 : StageId := .solo ⟨187, by decide⟩
private abbrev s165 : StageId := .solo ⟨188, by decide⟩
private abbrev s166 : StageId := .solo ⟨189, by decide⟩
private abbrev s167 : StageId := .solo ⟨190, by decide⟩
private abbrev s168 : StageId := .solo ⟨191, by decide⟩
private abbrev s169 : StageId := .solo ⟨192, by decide⟩
private abbrev s170 : StageId := .solo ⟨193, by decide⟩
private abbrev s171 : StageId := .solo ⟨194, by decide⟩
private abbrev s172 : StageId := .solo ⟨195, by decide⟩
private abbrev s173 : StageId := .solo ⟨196, by decide⟩
private abbrev s174 : StageId := .solo ⟨197, by decide⟩
private abbrev s175 : StageId := .solo ⟨198, by decide⟩
private abbrev s176 : StageId := .solo ⟨199, by decide⟩
private abbrev s177 : StageId := .solo ⟨200, by decide⟩
private abbrev s178 : StageId := .solo ⟨201, by decide⟩
private abbrev s179 : StageId := .solo ⟨202, by decide⟩
private abbrev s180 : StageId := .solo ⟨203, by decide⟩
private abbrev s181 : StageId := .solo ⟨204, by decide⟩
private abbrev s182 : StageId := .solo ⟨205, by decide⟩
private abbrev s183 : StageId := .solo ⟨206, by decide⟩
private abbrev s184 : StageId := .solo ⟨207, by decide⟩
private abbrev s185 : StageId := .solo ⟨208, by decide⟩
private abbrev s186 : StageId := .solo ⟨209, by decide⟩
private abbrev s187 : StageId := .solo ⟨210, by decide⟩
private abbrev s188 : StageId := .solo ⟨220, by decide⟩
private abbrev s189 : StageId := .solo ⟨228, by decide⟩
private abbrev s190 : StageId := .solo ⟨229, by decide⟩
private abbrev s191 : StageId := .solo ⟨230, by decide⟩
private abbrev s192 : StageId := .solo ⟨231, by decide⟩
private abbrev s193 : StageId := .solo ⟨232, by decide⟩
private abbrev s194 : StageId := .solo ⟨233, by decide⟩
private abbrev s195 : StageId := .solo ⟨234, by decide⟩
private abbrev s196 : StageId := .solo ⟨235, by decide⟩
private abbrev s197 : StageId := .solo ⟨236, by decide⟩
private abbrev s198 : StageId := .solo ⟨237, by decide⟩
private abbrev s199 : StageId := .solo ⟨238, by decide⟩
private abbrev s200 : StageId := .solo ⟨239, by decide⟩
private abbrev s201 : StageId := .solo ⟨240, by decide⟩
private abbrev s202 : StageId := .solo ⟨241, by decide⟩
private abbrev s203 : StageId := .solo ⟨242, by decide⟩
private abbrev s204 : StageId := .solo ⟨243, by decide⟩
private abbrev s205 : StageId := .solo ⟨244, by decide⟩
private abbrev s206 : StageId := .solo ⟨245, by decide⟩
private abbrev s207 : StageId := .solo ⟨246, by decide⟩
private abbrev s208 : StageId := .solo ⟨247, by decide⟩
private abbrev s209 : StageId := .solo ⟨248, by decide⟩
private abbrev s210 : StageId := .solo ⟨249, by decide⟩
private abbrev s211 : StageId := .solo ⟨250, by decide⟩
private abbrev s212 : StageId := .solo ⟨251, by decide⟩
private abbrev s213 : StageId := .solo ⟨253, by decide⟩
private abbrev s214 : StageId := .solo ⟨254, by decide⟩
private abbrev s215 : StageId := .solo ⟨255, by decide⟩
private abbrev s216 : StageId := .solo ⟨256, by decide⟩
private abbrev s217 : StageId := .solo ⟨257, by decide⟩
private abbrev s218 : StageId := .solo ⟨258, by decide⟩
private abbrev s219 : StageId := .solo ⟨259, by decide⟩
private abbrev s220 : StageId := .solo ⟨11, by decide⟩
private abbrev s221 : StageId := .solo ⟨12, by decide⟩
private abbrev s222 : StageId := .solo ⟨278, by decide⟩
private abbrev s223 : StageId := .solo ⟨279, by decide⟩
private abbrev s224 : StageId := .solo ⟨280, by decide⟩
private abbrev s225 : StageId := .solo ⟨281, by decide⟩
private abbrev s226 : StageId := .solo ⟨282, by decide⟩
private abbrev s227 : StageId := .solo ⟨283, by decide⟩
private abbrev s228 : StageId := .solo ⟨284, by decide⟩
private abbrev s229 : StageId := .solo ⟨69, by decide⟩
private abbrev s230 : StageId := .solo ⟨70, by decide⟩
private abbrev s231 : StageId := .solo ⟨71, by decide⟩
private abbrev s232 : StageId := .solo ⟨72, by decide⟩
private abbrev s233 : StageId := .solo ⟨73, by decide⟩
private abbrev s234 : StageId := .solo ⟨74, by decide⟩
private abbrev s235 : StageId := .solo ⟨75, by decide⟩
private abbrev s236 : StageId := .solo ⟨76, by decide⟩
private abbrev s237 : StageId := .solo ⟨146, by decide⟩
private abbrev s238 : StageId := .solo ⟨147, by decide⟩
private abbrev s239 : StageId := .solo ⟨148, by decide⟩
private abbrev s240 : StageId := .solo ⟨149, by decide⟩
private abbrev s241 : StageId := .solo ⟨150, by decide⟩
private abbrev s242 : StageId := .solo ⟨151, by decide⟩
private abbrev s243 : StageId := .solo ⟨152, by decide⟩
private abbrev s244 : StageId := .solo ⟨153, by decide⟩
private abbrev s245 : StageId := .solo ⟨211, by decide⟩
private abbrev s246 : StageId := .solo ⟨212, by decide⟩
private abbrev s247 : StageId := .solo ⟨213, by decide⟩
private abbrev s248 : StageId := .solo ⟨214, by decide⟩
private abbrev s249 : StageId := .solo ⟨215, by decide⟩
private abbrev s250 : StageId := .solo ⟨216, by decide⟩
private abbrev s251 : StageId := .solo ⟨217, by decide⟩
private abbrev s252 : StageId := .solo ⟨218, by decide⟩
private abbrev s253 : StageId := .solo ⟨219, by decide⟩
private abbrev s254 : StageId := .solo ⟨261, by decide⟩
private abbrev s255 : StageId := .solo ⟨262, by decide⟩
private abbrev s256 : StageId := .solo ⟨263, by decide⟩
private abbrev s257 : StageId := .solo ⟨264, by decide⟩
private abbrev s258 : StageId := .solo ⟨265, by decide⟩
private abbrev s259 : StageId := .solo ⟨266, by decide⟩
private abbrev s260 : StageId := .solo ⟨286, by decide⟩
private abbrev s261 : StageId := .solo ⟨287, by decide⟩
private abbrev s262 : StageId := .solo ⟨288, by decide⟩
private abbrev s263 : StageId := .solo ⟨289, by decide⟩
private abbrev s264 : StageId := .solo ⟨290, by decide⟩
private abbrev s265 : StageId := .solo ⟨291, by decide⟩
private abbrev s266 : StageId := .solo ⟨292, by decide⟩
private abbrev s267 : StageId := .solo ⟨293, by decide⟩
private abbrev s268 : StageId := .solo ⟨294, by decide⟩
private abbrev s269 : StageId := .solo ⟨295, by decide⟩
private abbrev s270 : StageId := .solo ⟨296, by decide⟩
private abbrev s271 : StageId := .solo ⟨297, by decide⟩
private abbrev s272 : StageId := .solo ⟨298, by decide⟩
private abbrev s273 : StageId := .solo ⟨299, by decide⟩
private abbrev s274 : StageId := .solo ⟨300, by decide⟩
private abbrev s275 : StageId := .solo ⟨301, by decide⟩
private abbrev s276 : StageId := .solo ⟨302, by decide⟩
private abbrev s277 : StageId := .solo ⟨22, by decide⟩
private abbrev s278 : StageId := .solo ⟨68, by decide⟩
private abbrev s279 : StageId := .solo ⟨145, by decide⟩
private abbrev s280 : StageId := .solo ⟨260, by decide⟩
private abbrev s281 : StageId := .solo ⟨267, by decide⟩
private abbrev s282 : StageId := .solo ⟨268, by decide⟩
private abbrev s283 : StageId := .solo ⟨285, by decide⟩
private abbrev s284 : StageId := .solo ⟨6, by decide⟩

def nBatch_40 : List NormalEntry := [
 ⟨[s0,s1,s2],3,27,8,10,0,1,1157796296891576,9772350120,1240289976951019,67,1257⟩,
 ⟨[s0,s1,s2],3,28,8,10,0,1,1191042148665334,9913179680,1274524617348441,67,1267⟩,
 ⟨[s0,s1,s2],3,39,6,10,0,1,1571785314983967,11462304840,1666144458527378,67,1379⟩,
 ⟨[s0,s1,s2],3,42,6,10,0,1,1680410998504805,11884793520,1777736507919208,67,1409⟩,
 ⟨[s0,s1,s2],3,44,6,10,0,1,1753967588239943,12166452640,1853270674901674,67,1429⟩,
 ⟨[s0,s1,s2],3,52,6,10,0,1,2057310167185099,13293089120,2164523562836142,67,1511⟩,
 ⟨[s0,s1,s2],4,19,8,10,0,1,1192452510103048,10635697640,1285715643757723,77,1175⟩,
 ⟨[s0,s1,s2],4,25,8,10,0,1,1422071866691125,11480675000,1521293300564992,77,1236⟩,
 ⟨[s0,s1,s2],4,36,6,10,0,1,1864345257194537,13029800160,1974490241470256,77,1348⟩,
 ⟨[s0,s1,s2],4,37,6,10,0,1,1905919668136031,13170629720,2017057702448282,77,1358⟩,
 ⟨[s0,s1,s2],4,43,6,10,0,1,2160152225061068,14015607080,2277248559592511,77,1419⟩,
 ⟨[s0,s1,s2,s3],4,50,6,10,0,1,2912627768284057,19436547200,3036679888204424,77,1410⟩,
 ⟨[s0,s1,s2],5,12,10,10,0,1,1183413693092760,11639874720,1288375409186179,87,1104⟩,
 ⟨[s0,s1,s2],5,24,8,10,0,1,1707038251601993,13329829440,1823967705088212,87,1226⟩,
 ⟨[s0,s1,s2],7,3,10,10,0,1,1196189363218217,14352376680,1329398436224348,108,1012⟩,
 ⟨[s0,s1,s2],6,24,8,10,0,1,2030844330445504,15319813440,2166474853580607,98,1226⟩,
 ⟨[s0,s1,s2,s4,s5],2,30,8,10,0,1,1692917535555062,20116886146,1759662855390751,40,639⟩,
 ⟨[s0,s1,s2,s4,s5],2,41,6,10,0,1,2364485978114899,25008512303,2442064439770341,40,719⟩,
 ⟨[s0,s1,s2,s4,s5],2,48,6,10,0,1,2830068745328196,28121365312,2914541024505299,40,771⟩,
 ⟨[s0,s1,s2,s4,s5],2,54,6,10,0,1,3252799837262214,30789525034,3343181102886455,40,815⟩,
 ⟨[s0,s1,s2,s4,s5],3,23,8,10,0,1,1815258161778237,20392076905,1893807870388049,47,588⟩,
 ⟨[s0,s1,s2,s4,s5],3,25,8,10,0,1,1947498274100008,21281463479,2028026167684602,47,602⟩,
 ⟨[s0,s1,s2,s4,s5],3,26,8,10,0,1,2014528274236658,21726156766,2096045260308643,47,610⟩,
 ⟨[s0,s1,s2,s4,s5],3,27,8,10,0,1,2082164943467739,22170850053,2164671022027115,47,617⟩,
 ⟨[s0,s1,s2,s4,s5],3,28,8,10,0,1,2150408281793250,22615543340,2233903452840017,47,624⟩,
 ⟨[s0,s1,s2,s4,s5],3,39,6,10,0,1,2941122624683064,27507169497,3035497813091132,47,705⟩,
 ⟨[s0,s1,s2,s4,s5],3,42,6,10,0,1,3169512754387709,28841249358,3266855220257950,47,727⟩,
 ⟨[s0,s1,s2,s4,s5],3,44,6,10,0,1,3324806098470204,29730635932,3424126749315227,47,741⟩,
 ⟨[s0,s1,s2,s4,s5],3,52,6,10,0,1,3970246522398874,33288182228,4077479913143025,47,800⟩,
 ⟨[s0,s1,s2,s4,s5],4,19,8,10,0,1,2021361851590088,22001347525,2114636350894648,54,558⟩,
 ⟨[s0,s1,s2,s4,s5],4,25,8,10,0,1,2483071382315247,24669507247,2582306005021361,54,602⟩,
 ⟨[s0,s1,s2,s4,s5],4,36,6,10,0,1,3386258049287592,29561133404,3496419564896555,54,683⟩
]
theorem nBatch_40_ok : nBatch_40.all NormalEntry.ok = true := by decide +kernel
def nBatch_41 : List NormalEntry := [
 ⟨[s0,s1,s2,s6,s4,s5],4,37,6,10,0,1,3453863209313930,30005826691,3565018078823152,54,690⟩,
 ⟨[s0,s1,s2,s7,s4,s5],4,38,6,10,0,1,3535334227724553,30450519978,3647482451134034,54,698⟩,
 ⟨[s0,s1,s2,s7,s4,s5],4,43,6,10,0,1,3973178926687037,32673986413,4090293919597813,54,734⟩,
 ⟨[s0,s1,s2,s3,s4,s5],4,50,6,10,0,1,4495975201323903,35786839422,4620043671536492,54,785⟩,
 ⟨[s0,s1,s2,s4,s5],5,12,10,10,0,1,1889298331784657,22276538284,1994270684541640,62,507⟩,
 ⟨[s0,s1,s2,s4,s5],5,24,8,10,0,1,2928131235949253,27612857728,3045074972463760,62,595⟩,
 ⟨[s0,s1,s2,s8,s4,s5],5,42,6,10,0,1,4603377507671949,35617336894,4738278319822742,62,727⟩,
 ⟨[s0,s1,s2,s4,s5],6,24,8,10,0,1,3451659442450159,31000901496,3587305646673318,69,595⟩,
 ⟨[s0,s1,s2,s4,s5],7,3,10,10,0,1,1708674570778971,25050386237,1841894341794659,76,441⟩,
 ⟨[s9,s10,s1,s2],2,15,8,10,1,2,521193391579370,7310229750,583470597501973,57,1134⟩,
 ⟨[s9,s10,s1,s2],2,24,8,10,1,2,720065783495924,8804415600,792680540610841,57,1226⟩,
 ⟨[s9,s10,s1,s2],3,15,8,10,1,2,776851309572011,9720189750,861716413655131,67,1134⟩,
 ⟨[s9,s10,s1,s2],3,19,8,10,1,2,882421212552274,10384272350,971897829483450,67,1175⟩,
 ⟨[s9,s10,s1,s2],4,14,8,10,1,2,1001689819607562,11964129100,1107985682226317,77,1124⟩,
 ⟨[s9,s10,s1,s2],4,15,8,10,1,2,1032509424303559,12130149750,1139962426547196,77,1134⟩,
 ⟨[s9,s10,s1,s2],5,9,8,10,1,2,1075820699774379,13543985850,1198893193952033,87,1073⟩,
 ⟨[s9,s10,s1,s2],6,8,8,10,1,2,1261854847081853,15787925200,1406324008492198,98,1063⟩,
 ⟨[s9,s10,s1,s2],2,30,8,10,1,2,862023406622151,9800539500,941529864531944,57,1287⟩,
 ⟨[s9,s10,s1,s2],2,35,8,10,1,2,985291643630275,10630642750,1070541185535798,57,1338⟩,
 ⟨[s9,s10,s1,s2],2,48,6,10,1,2,1326934442951127,12788911200,1427116003245548,57,1470⟩,
 ⟨[s9,s10,s1,s2],2,54,6,10,1,2,1494917970023160,13785035100,1601991231112457,57,1531⟩,
 ⟨[s9,s10,s1,s2],3,23,8,10,1,2,993416834912921,11048354950,1087504964692153,67,1216⟩,
 ⟨[s9,s10,s1,s2],3,25,8,10,1,2,1049999083718209,11380396250,1146392969921469,67,1236⟩,
 ⟨[s9,s10,s1,s2],3,26,8,10,1,2,1078561291171066,11546416900,1176108055586340,67,1246⟩,
 ⟨[s9,s10,s1,s2],3,27,8,10,1,2,1107304234631792,11712437550,1206003877259080,67,1257⟩,
 ⟨[s9,s10,s1,s2],3,28,8,10,1,2,1136227914100387,11878458200,1236080434939689,67,1267⟩,
 ⟨[s9,s10,s1,s2],3,34,8,10,1,2,1313565534312450,12874582100,1420335324423836,67,1328⟩,
 ⟨[s9,s10,s1,s2],3,52,6,10,1,2,1884615937212378,15862953800,2012137535140016,67,1511⟩,
 ⟨[s9,s10,s1,s2],4,19,8,10,1,2,1158104543145444,12794232350,1270186103888609,77,1175⟩,
 ⟨[s9,s10,s1,s2],4,25,8,10,1,2,1356724745051798,13790356250,1475749143544255,77,1236⟩,
 ⟨[s9,s10,s1,s2],4,33,8,10,1,2,1631672820986854,15118521450,1759954336478367,77,1318⟩,
 ⟨[s9,s10,s1,s2],4,36,8,10,1,2,1737760525315920,15616583400,1869513459682079,77,1348⟩
]
theorem nBatch_41_ok : nBatch_41.all NormalEntry.ok = true := by decide +kernel
def nBatch_42 : List NormalEntry := [
 ⟨[s9,s10,s1,s2],4,37,8,10,1,2,1773484549015033,15782604050,1906394623006074,77,1358⟩,
 ⟨[s9,s10,s1,s2,s3],4,50,6,10,1,2,2699843523977204,23312018000,2847801784237211,77,1410⟩,
 ⟨[s9,s10,s1,s2],5,12,8,10,1,2,1181276694692411,14042047800,1307833391983315,87,1104⟩,
 ⟨[s9,s10,s1,s2],5,24,8,10,1,2,1624721590495750,16034295600,1765215100239654,87,1226⟩,
 ⟨[s9,s10,s1,s2],5,34,8,10,1,2,2020143986536689,17694502100,2172251506658093,87,1328⟩,
 ⟨[s9,s10,s1,s2],7,3,10,10,1,2,1245863829277328,17367781950,1407041439640684,108,1012⟩,
 ⟨[s9,s10,s1,s2],6,24,8,10,1,2,1926273824095426,18444255600,2089393584715659,98,1226⟩,
 ⟨[s9,s10,s1,s2,s5],2,30,8,10,1,2,1658194297953072,24131062420,1737715086385785,40,639⟩,
 ⟨[s9,s10,s1,s2,s5],2,35,8,10,1,2,1937082173049540,26785215100,2022347869527413,40,676⟩,
 ⟨[s9,s10,s1,s2,s5],2,48,6,10,1,2,2727651820178349,33686012068,2827854277573638,40,771⟩,
 ⟨[s9,s10,s1,s2,s5],2,54,6,10,1,2,3124422127687952,36870995284,3231518474737433,40,815⟩,
 ⟨[s9,s10,s1,s2,s5],3,23,8,10,1,2,1781583145925553,24518321838,1875684745671673,47,588⟩,
 ⟨[s9,s10,s1,s2,s5],3,25,8,10,1,2,1905509058225226,25579982910,2001917144015146,47,602⟩,
 ⟨[s9,s10,s1,s2,s5],3,26,8,10,1,2,1968311218206929,26110813446,2065872547018749,47,610⟩,
 ⟨[s9,s10,s1,s2,s5],3,27,8,10,1,2,2031672881207955,26641643982,2130387453041675,47,617⟩,
 ⟨[s9,s10,s1,s2,s5],3,28,8,10,1,2,2095594047228303,27172474518,2195461862083923,47,624⟩,
 ⟨[s9,s10,s1,s2,s5],3,34,8,10,1,2,2490870823627720,30357457734,2597658096614740,47,668⟩,
 ⟨[s9,s10,s1,s2,s5],3,52,6,10,1,2,3797552292426154,39912407382,3925097939807374,47,800⟩,
 ⟨[s9,s10,s1,s2,s5],4,19,8,10,1,2,1987013884632483,26498072864,2099109149216162,54,558⟩,
 ⟨[s9,s10,s1,s2,s5],4,25,8,10,1,2,2417724260675919,29683056080,2536764551868206,54,602⟩,
 ⟨[s9,s10,s1,s2,s5],4,33,8,10,1,2,3023336753359859,33929700368,3151637080030290,54,661⟩,
 ⟨[s9,s10,s1,s2,s5],4,36,8,10,1,2,3259673317408976,35522191976,3391446157383711,54,683⟩,
 ⟨[s9,s10,s1,s2,s6,s5],4,37,8,10,1,2,3321428090192931,36053022512,3454358434602434,54,690⟩,
 ⟨[s9,s10,s1,s2,s7,s5],4,38,8,10,1,2,3397001533030855,36583853048,3531089381875126,54,698⟩,
 ⟨[s9,s10,s1,s2,s7,s5],4,43,6,10,1,2,3807552763324479,39238005728,3947428134342590,54,734⟩,
 ⟨[s9,s10,s1,s2,s3,s5],4,50,6,10,1,2,4283190957017051,42953819480,4431168859078538,54,785⟩,
 ⟨[s9,s10,s1,s2,s5],5,12,8,10,1,2,1887161333384308,26885332282,2013730873959694,62,507⟩,
 ⟨[s9,s10,s1,s2,s5],5,24,8,10,1,2,2845814574843011,33255298714,2986325305590029,62,595⟩,
 ⟨[s9,s10,s1,s2,s11,s5],5,34,8,10,1,2,3712241696736318,38563604074,3864370085959696,62,668⟩,
 ⟨[s9,s10,s1,s2,s8,s5],5,42,6,10,1,2,4403372741184181,42810248362,4564795257188647,62,727⟩,
 ⟨[s9,s10,s1,s2,s5],6,24,8,10,1,2,3347088936100081,37358371884,3510227610836598,69,595⟩,
 ⟨[s9,s10,s1,s2,s5],7,3,10,10,1,2,1758349036838083,30314003798,1919539593423287,76,441⟩
]
theorem nBatch_42_ok : nBatch_42.all NormalEntry.ok = true := by decide +kernel
def nBatch_43 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s4],2,30,8,10,1,2,1658194297953072,24131062420,1737715086385785,40,639⟩,
 ⟨[s9,s10,s1,s2,s4],2,35,8,10,1,2,1937082173049540,26785215100,2022347869527413,40,676⟩,
 ⟨[s9,s10,s1,s2,s4],2,48,6,10,1,2,2727651820178349,33686012068,2827854277573638,40,771⟩,
 ⟨[s9,s10,s1,s2,s4],2,54,6,10,1,2,3124422127687952,36870995284,3231518474737433,40,815⟩,
 ⟨[s9,s10,s1,s2,s4],3,23,8,10,1,2,1781583145925553,24518321838,1875684745671673,47,588⟩,
 ⟨[s9,s10,s1,s2,s4],3,25,8,10,1,2,1905509058225226,25579982910,2001917144015146,47,602⟩,
 ⟨[s9,s10,s1,s2,s4],3,26,8,10,1,2,1968311218206929,26110813446,2065872547018749,47,610⟩,
 ⟨[s9,s10,s1,s2,s4],3,27,8,10,1,2,2031672881207955,26641643982,2130387453041675,47,617⟩,
 ⟨[s9,s10,s1,s2,s4],3,28,8,10,1,2,2095594047228303,27172474518,2195461862083923,47,624⟩,
 ⟨[s9,s10,s1,s2,s4],3,34,8,10,1,2,2490870823627720,30357457734,2597658096614740,47,668⟩,
 ⟨[s9,s10,s1,s2,s4],3,52,6,10,1,2,3797552292426154,39912407382,3925097939807374,47,800⟩,
 ⟨[s9,s10,s1,s2,s4],4,19,8,10,1,2,1987013884632483,26498072864,2099109149216162,54,558⟩,
 ⟨[s9,s10,s1,s2,s4],4,25,8,10,1,2,2417724260675919,29683056080,2536764551868206,54,602⟩,
 ⟨[s9,s10,s1,s2,s4],4,33,8,10,1,2,3023336753359859,33929700368,3151637080030290,54,661⟩,
 ⟨[s9,s10,s1,s2,s4],4,36,8,10,1,2,3259673317408976,35522191976,3391446157383711,54,683⟩,
 ⟨[s9,s10,s1,s2,s6,s4],4,37,8,10,1,2,3321428090192931,36053022512,3454358434602434,54,690⟩,
 ⟨[s9,s10,s1,s2,s7,s4],4,38,8,10,1,2,3397001533030855,36583853048,3531089381875126,54,698⟩,
 ⟨[s9,s10,s1,s2,s7,s4],4,43,6,10,1,2,3807552763324479,39238005728,3947428134342590,54,734⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,50,6,10,1,2,4283190957017051,42953819480,4431168859078538,54,785⟩,
 ⟨[s9,s10,s1,s2,s4],5,12,8,10,1,2,1887161333384308,26885332282,2013730873959694,62,507⟩,
 ⟨[s9,s10,s1,s2,s4],5,24,8,10,1,2,2845814574843011,33255298714,2986325305590029,62,595⟩,
 ⟨[s9,s10,s1,s2,s4],5,34,8,10,1,2,3712241696736318,38563604074,3864370085959696,62,668⟩,
 ⟨[s9,s10,s1,s2,s8,s4],5,42,6,10,1,2,4403372741184181,42810248362,4564795257188647,62,727⟩,
 ⟨[s9,s10,s1,s2,s4],6,24,8,10,1,2,3347088936100081,37358371884,3510227610836598,69,595⟩,
 ⟨[s9,s10,s1,s2,s4],7,3,10,10,1,2,1758349036838083,30314003798,1919539593423287,76,441⟩,
 ⟨[s9,s10,s1,s2,s4,s5],2,30,8,10,1,2,1658194297953072,24131062420,1737715086385785,40,639⟩,
 ⟨[s9,s10,s1,s2,s4,s5],2,35,8,10,1,2,1937082173049540,26785215100,2022347869527413,40,676⟩,
 ⟨[s9,s10,s1,s2,s4,s5],2,48,6,10,1,2,2727651820178349,33686012068,2827854277573638,40,771⟩,
 ⟨[s9,s10,s1,s2,s4,s5],2,54,6,10,1,2,3124422127687952,36870995284,3231518474737433,40,815⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,23,8,10,1,2,1781583145925553,24518321838,1875684745671673,47,588⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,25,8,10,1,2,1905509058225226,25579982910,2001917144015146,47,602⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,26,8,10,1,2,1968311218206929,26110813446,2065872547018749,47,610⟩
]
theorem nBatch_43_ok : nBatch_43.all NormalEntry.ok = true := by decide +kernel
def nBatch_44 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s4,s5],3,27,8,10,1,2,2031672881207955,26641643982,2130387453041675,47,617⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,28,8,10,1,2,2095594047228303,27172474518,2195461862083923,47,624⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,34,8,10,1,2,2490870823627720,30357457734,2597658096614740,47,668⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,52,6,10,1,2,3797552292426154,39912407382,3925097939807374,47,800⟩,
 ⟨[s9,s10,s1,s2,s4,s5],4,19,8,10,1,2,1987013884632483,26498072864,2099109149216162,54,558⟩,
 ⟨[s9,s10,s1,s2,s4,s5],4,25,8,10,1,2,2417724260675919,29683056080,2536764551868206,54,602⟩,
 ⟨[s9,s10,s1,s2,s4,s5],4,33,8,10,1,2,3023336753359859,33929700368,3151637080030290,54,661⟩,
 ⟨[s9,s10,s1,s2,s4,s5],4,36,8,10,1,2,3259673317408976,35522191976,3391446157383711,54,683⟩,
 ⟨[s9,s10,s1,s2,s6,s4,s5],4,37,8,10,1,2,3321428090192931,36053022512,3454358434602434,54,690⟩,
 ⟨[s9,s10,s1,s2,s7,s4,s5],4,38,8,10,1,2,3397001533030855,36583853048,3531089381875126,54,698⟩,
 ⟨[s9,s10,s1,s2,s7,s4,s5],4,43,6,10,1,2,3807552763324479,39238005728,3947428134342590,54,734⟩,
 ⟨[s9,s10,s1,s2,s3,s4,s5],4,50,6,10,1,2,4283190957017051,42953819480,4431168859078538,54,785⟩,
 ⟨[s9,s10,s1,s2,s4,s5],5,12,8,10,1,2,1887161333384308,26885332282,2013730873959694,62,507⟩,
 ⟨[s9,s10,s1,s2,s4,s5],5,24,8,10,1,2,2845814574843011,33255298714,2986325305590029,62,595⟩,
 ⟨[s9,s10,s1,s2,s4,s5],5,34,8,10,1,2,3712241696736318,38563604074,3864370085959696,62,668⟩,
 ⟨[s9,s10,s1,s2,s8,s4,s5],5,42,6,10,1,2,4403372741184181,42810248362,4564795257188647,62,727⟩,
 ⟨[s9,s10,s1,s2,s4,s5],6,24,8,10,1,2,3347088936100081,37358371884,3510227610836598,69,595⟩,
 ⟨[s9,s10,s1,s2,s4,s5],7,3,10,10,1,2,1758349036838083,30314003798,1919539593423287,76,441⟩,
 ⟨[s0,s10,s1,s2],2,15,8,10,1,2,452046672927337,6092411400,504012172569740,57,1134⟩,
 ⟨[s0,s10,s1,s2],2,24,8,10,1,2,632725111210304,7359877440,693551355749871,57,1226⟩,
 ⟨[s0,s10,s1,s2],3,15,8,10,1,2,678641394039234,8082395400,749269610614709,67,1134⟩,
 ⟨[s0,s10,s1,s2],3,19,8,10,1,2,776495553182320,8645713640,851078924252451,67,1175⟩,
 ⟨[s0,s10,s1,s2],4,14,8,10,1,2,877049893068188,9931549840,965347776540203,77,1124⟩,
 ⟨[s0,s10,s1,s2],4,15,8,10,1,2,905236206003792,10072379400,994527139512339,77,1134⟩,
 ⟨[s0,s10,s1,s2],5,9,8,10,1,2,938892933396520,11217386040,1040862715141739,87,1073⟩,
 ⟨[s0,s10,s1,s2],6,8,8,10,1,2,1101750005146835,13066540480,1221355362485650,98,1063⟩,
 ⟨[s0,s10,s1,s2],2,30,8,10,1,2,760416401518448,8204854800,827149809322791,57,1287⟩,
 ⟨[s0,s10,s1,s2],2,48,6,10,1,2,1178502617096516,10739786880,1262957514695187,57,1470⟩,
 ⟨[s0,s10,s1,s2],2,54,6,10,1,2,1329393528313121,11584764240,1419755589176568,57,1531⟩,
 ⟨[s0,s10,s1,s2],3,23,8,10,1,2,876923569881408,9209031880,955462095446195,67,1216⟩,
 ⟨[s0,s10,s1,s2],3,25,8,10,1,2,928102795343449,9490691000,1008618898155564,67,1236⟩,
 ⟨[s0,s10,s1,s2],3,26,8,10,1,2,953933686729859,9631520560,1035438578165638,67,1246⟩
]
theorem nBatch_44_ok : nBatch_44.all NormalEntry.ok = true := by decide +kernel
def nBatch_45 : List NormalEntry := [
 ⟨[s0,s10,s1,s2],3,27,8,10,1,2,979925444136498,9772350120,1062419124195941,67,1257⟩,
 ⟨[s0,s10,s1,s2],3,28,8,10,1,2,1006078067563369,9913179680,1089560536246476,67,1267⟩,
 ⟨[s0,s10,s1,s2],3,52,6,10,1,2,1682192354647803,13293089120,1789405750298846,67,1511⟩,
 ⟨[s0,s10,s1,s2],4,19,8,10,1,2,1022251653218005,10635697640,1115514786872680,77,1175⟩,
 ⟨[s0,s10,s1,s2],4,25,8,10,1,2,1202600830303662,11480675000,1301822264177529,77,1236⟩,
 ⟨[s0,s10,s1,s2,s3],4,50,6,10,1,2,2461982344971693,19436547200,2586034464892060,77,1410⟩,
 ⟨[s0,s10,s1,s2],5,12,8,10,1,2,1034537417277978,11639874720,1139499133371397,87,1104⟩,
 ⟨[s0,s10,s1,s2],5,24,8,10,1,2,1441848237357329,13329829440,1558777690843548,87,1226⟩,
 ⟨[s0,s10,s1,s2],7,3,10,10,1,2,1082076331853300,14352376680,1215285404859431,108,1012⟩,
 ⟨[s0,s10,s1,s2],6,24,8,10,1,2,1711556127778327,15319813440,1847186650913430,98,1226⟩,
 ⟨[s0,s10,s1,s2,s5],2,15,8,10,1,2,838173682696758,13446486841,890146536414602,40,529⟩,
 ⟨[s0,s10,s1,s2,s5],2,24,8,10,1,2,1254651712585381,17448726424,1315488045973932,40,595⟩,
 ⟨[s0,s10,s1,s2,s5],3,15,8,10,1,2,1212583862140974,16834530609,1283220830851658,47,529⟩,
 ⟨[s0,s10,s1,s2,s5],3,19,8,10,1,2,1434519804703478,18613303757,1509113143363726,47,558⟩,
 ⟨[s0,s10,s1,s2,s5],4,14,8,10,1,2,1522966899499738,19777881090,1611274629303003,54,522⟩,
 ⟨[s0,s10,s1,s2,s5],4,15,8,10,1,2,1586994132437853,20222574377,1676295216141377,54,529⟩,
 ⟨[s0,s10,s1,s2,s5],5,9,8,10,1,2,1524497799502773,20942458423,1626477306320375,62,485⟩,
 ⟨[s0,s10,s1,s2,s5],6,8,8,10,1,2,1755462681887538,23885808904,1875078858494777,69,478⟩,
 ⟨[s0,s10,s1,s2,s5],2,30,8,10,1,2,1556587292849369,20116886146,1623332612685058,40,639⟩,
 ⟨[s0,s10,s1,s2,s5],2,48,6,10,1,2,2579219994323739,28121365312,2663692273500842,40,771⟩,
 ⟨[s0,s10,s1,s2,s5],2,54,6,10,1,2,2958897685977913,30789525034,3049278951602154,40,815⟩,
 ⟨[s0,s10,s1,s2,s5],3,23,8,10,1,2,1665089880894040,20392076905,1743639589503852,47,588⟩,
 ⟨[s0,s10,s1,s2,s5],3,25,8,10,1,2,1783612769850466,21281463479,1864140663435060,47,602⟩,
 ⟨[s0,s10,s1,s2,s5],3,26,8,10,1,2,1843683613765722,21726156766,1925200599837707,47,610⟩,
 ⟨[s0,s10,s1,s2,s5],3,27,8,10,1,2,1904294090712661,22170850053,1986800169272037,47,617⟩,
 ⟨[s0,s10,s1,s2,s5],3,28,8,10,1,2,1965444200691284,22615543340,2048939371738051,47,624⟩,
 ⟨[s0,s10,s1,s2,s5],3,52,6,10,1,2,3595128709861578,33288182228,3702362100605729,47,800⟩,
 ⟨[s0,s10,s1,s2,s5],4,19,8,10,1,2,1851160994705045,22001347525,1944435494009605,54,558⟩,
 ⟨[s0,s10,s1,s2,s5],4,25,8,10,1,2,2263600345927783,24669507247,2362834968633897,54,602⟩,
 ⟨[s0,s10,s1,s2,s6,s5],4,37,6,10,1,2,3128679718608839,30005826691,3239834588118061,54,690⟩,
 ⟨[s0,s10,s1,s2,s7,s5],4,38,6,10,1,2,3200901955464514,30450519978,3313050178873995,54,698⟩,
 ⟨[s0,s10,s1,s2,s7,s5],4,43,6,10,1,2,3591497459273350,32673986413,3708612452184126,54,734⟩
]
theorem nBatch_45_ok : nBatch_45.all NormalEntry.ok = true := by decide +kernel
def nBatch_46 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s3,s5],4,50,6,10,1,2,4045329778011540,35786839422,4169398248224129,54,785⟩,
 ⟨[s0,s10,s1,s2,s5],5,12,8,10,1,2,1740422055969875,22276538284,1845394408726858,62,507⟩,
 ⟨[s0,s10,s1,s2,s5],5,24,8,10,1,2,2662941221704590,27612857728,2779884958219097,62,595⟩,
 ⟨[s0,s10,s1,s2,s8,s5],5,42,6,10,1,2,4150335413575968,35617336894,4285236225726761,62,727⟩,
 ⟨[s0,s10,s1,s2,s5],6,24,8,10,1,2,3132371239782982,31000901496,3268017444006141,69,595⟩,
 ⟨[s0,s10,s1,s2,s5],7,3,10,10,1,2,1594561539414054,25050386237,1727781310429742,76,441⟩,
 ⟨[s0,s10,s1,s2,s4],2,15,8,10,1,2,838173682696758,13446486841,890146536414602,40,529⟩,
 ⟨[s0,s10,s1,s2,s4],2,24,8,10,1,2,1254651712585381,17448726424,1315488045973932,40,595⟩,
 ⟨[s0,s10,s1,s2,s4],3,15,8,10,1,2,1212583862140974,16834530609,1283220830851658,47,529⟩,
 ⟨[s0,s10,s1,s2,s4],3,19,8,10,1,2,1434519804703478,18613303757,1509113143363726,47,558⟩,
 ⟨[s0,s10,s1,s2,s4],4,14,8,10,1,2,1522966899499738,19777881090,1611274629303003,54,522⟩,
 ⟨[s0,s10,s1,s2,s4],4,15,8,10,1,2,1586994132437853,20222574377,1676295216141377,54,529⟩,
 ⟨[s0,s10,s1,s2,s4],5,9,8,10,1,2,1524497799502773,20942458423,1626477306320375,62,485⟩,
 ⟨[s0,s10,s1,s2,s4],6,8,8,10,1,2,1755462681887538,23885808904,1875078858494777,69,478⟩,
 ⟨[s0,s10,s1,s2,s4],2,30,8,10,1,2,1556587292849369,20116886146,1623332612685058,40,639⟩,
 ⟨[s0,s10,s1,s2,s4],2,48,6,10,1,2,2579219994323739,28121365312,2663692273500842,40,771⟩,
 ⟨[s0,s10,s1,s2,s4],2,54,6,10,1,2,2958897685977913,30789525034,3049278951602154,40,815⟩,
 ⟨[s0,s10,s1,s2,s4],3,23,8,10,1,2,1665089880894040,20392076905,1743639589503852,47,588⟩,
 ⟨[s0,s10,s1,s2,s4],3,25,8,10,1,2,1783612769850466,21281463479,1864140663435060,47,602⟩,
 ⟨[s0,s10,s1,s2,s4],3,26,8,10,1,2,1843683613765722,21726156766,1925200599837707,47,610⟩,
 ⟨[s0,s10,s1,s2,s4],3,27,8,10,1,2,1904294090712661,22170850053,1986800169272037,47,617⟩,
 ⟨[s0,s10,s1,s2,s4],3,28,8,10,1,2,1965444200691284,22615543340,2048939371738051,47,624⟩,
 ⟨[s0,s10,s1,s2,s4],3,52,6,10,1,2,3595128709861578,33288182228,3702362100605729,47,800⟩,
 ⟨[s0,s10,s1,s2,s4],4,19,8,10,1,2,1851160994705045,22001347525,1944435494009605,54,558⟩,
 ⟨[s0,s10,s1,s2,s4],4,25,8,10,1,2,2263600345927783,24669507247,2362834968633897,54,602⟩,
 ⟨[s0,s10,s1,s2,s6,s4],4,37,6,10,1,2,3128679718608839,30005826691,3239834588118061,54,690⟩,
 ⟨[s0,s10,s1,s2,s7,s4],4,38,6,10,1,2,3200901955464514,30450519978,3313050178873995,54,698⟩,
 ⟨[s0,s10,s1,s2,s7,s4],4,43,6,10,1,2,3591497459273350,32673986413,3708612452184126,54,734⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,50,6,10,1,2,4045329778011540,35786839422,4169398248224129,54,785⟩,
 ⟨[s0,s10,s1,s2,s4],5,12,8,10,1,2,1740422055969875,22276538284,1845394408726858,62,507⟩,
 ⟨[s0,s10,s1,s2,s4],5,24,8,10,1,2,2662941221704590,27612857728,2779884958219097,62,595⟩,
 ⟨[s0,s10,s1,s2,s8,s4],5,42,6,10,1,2,4150335413575968,35617336894,4285236225726761,62,727⟩
]
theorem nBatch_46_ok : nBatch_46.all NormalEntry.ok = true := by decide +kernel
def nBatch_47 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s4],6,24,8,10,1,2,3132371239782982,31000901496,3268017444006141,69,595⟩,
 ⟨[s0,s10,s1,s2,s4],7,3,10,10,1,2,1594561539414054,25050386237,1727781310429742,76,441⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,15,8,10,1,2,838173682696758,13446486841,890146536414602,40,529⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,24,8,10,1,2,1254651712585381,17448726424,1315488045973932,40,595⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,15,8,10,1,2,1212583862140974,16834530609,1283220830851658,47,529⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,19,8,10,1,2,1434519804703478,18613303757,1509113143363726,47,558⟩,
 ⟨[s0,s10,s1,s2,s4,s5],4,14,8,10,1,2,1522966899499738,19777881090,1611274629303003,54,522⟩,
 ⟨[s0,s10,s1,s2,s4,s5],4,15,8,10,1,2,1586994132437853,20222574377,1676295216141377,54,529⟩,
 ⟨[s0,s10,s1,s2,s4,s5],5,9,8,10,1,2,1524497799502773,20942458423,1626477306320375,62,485⟩,
 ⟨[s0,s10,s1,s2,s4,s5],6,8,8,10,1,2,1755462681887538,23885808904,1875078858494777,69,478⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,30,8,10,1,2,1556587292849369,20116886146,1623332612685058,40,639⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,48,6,10,1,2,2579219994323739,28121365312,2663692273500842,40,771⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,54,6,10,1,2,2958897685977913,30789525034,3049278951602154,40,815⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,23,8,10,1,2,1665089880894040,20392076905,1743639589503852,47,588⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,25,8,10,1,2,1783612769850466,21281463479,1864140663435060,47,602⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,26,8,10,1,2,1843683613765722,21726156766,1925200599837707,47,610⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,27,8,10,1,2,1904294090712661,22170850053,1986800169272037,47,617⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,28,8,10,1,2,1965444200691284,22615543340,2048939371738051,47,624⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,52,6,10,1,2,3595128709861578,33288182228,3702362100605729,47,800⟩,
 ⟨[s0,s10,s1,s2,s4,s5],4,19,8,10,1,2,1851160994705045,22001347525,1944435494009605,54,558⟩,
 ⟨[s0,s10,s1,s2,s4,s5],4,25,8,10,1,2,2263600345927783,24669507247,2362834968633897,54,602⟩,
 ⟨[s0,s10,s1,s2,s6,s4,s5],4,37,6,10,1,2,3128679718608839,30005826691,3239834588118061,54,690⟩,
 ⟨[s0,s10,s1,s2,s7,s4,s5],4,38,6,10,1,2,3200901955464514,30450519978,3313050178873995,54,698⟩,
 ⟨[s0,s10,s1,s2,s7,s4,s5],4,43,6,10,1,2,3591497459273350,32673986413,3708612452184126,54,734⟩,
 ⟨[s0,s10,s1,s2,s3,s4,s5],4,50,6,10,1,2,4045329778011540,35786839422,4169398248224129,54,785⟩,
 ⟨[s0,s10,s1,s2,s4,s5],5,12,8,10,1,2,1740422055969875,22276538284,1845394408726858,62,507⟩,
 ⟨[s0,s10,s1,s2,s4,s5],5,24,8,10,1,2,2662941221704590,27612857728,2779884958219097,62,595⟩,
 ⟨[s0,s10,s1,s2,s8,s4,s5],5,42,6,10,1,2,4150335413575968,35617336894,4285236225726761,62,727⟩,
 ⟨[s0,s10,s1,s2,s4,s5],6,24,8,10,1,2,3132371239782982,31000901496,3268017444006141,69,595⟩,
 ⟨[s0,s10,s1,s2,s4,s5],7,3,10,10,1,2,1594561539414054,25050386237,1727781310429742,76,441⟩,
 ⟨[s12,s13,s1,s2],2,15,8,10,1,1,704553449153028,9824732550,788091227728471,57,1134⟩,
 ⟨[s12,s13,s1,s2],2,24,8,10,1,1,952785395619077,11772618480,1049556809165424,57,1226⟩
]
theorem nBatch_47_ok : nBatch_47.all NormalEntry.ok = true := by decide +kernel
def nBatch_48 : List NormalEntry := [
 ⟨[s12,s13,s1,s2],3,15,8,10,1,1,1039372172597212,13113860550,1153714732510707,67,1134⟩,
 ⟨[s12,s13,s1,s2],3,19,8,10,1,1,1171585065683923,13979587630,1291826286791514,67,1175⟩,
 ⟨[s12,s13,s1,s2],4,14,8,10,1,1,1335666169096001,16186556780,1479334583636156,77,1124⟩,
 ⟨[s12,s13,s1,s2],4,15,8,10,1,1,1374191275805158,16402988550,1519338617056705,77,1134⟩,
 ⟨[s12,s13,s1,s2],5,9,8,10,1,1,1445028705855312,18393525930,1612081699699351,87,1073⟩,
 ⟨[s12,s13,s1,s2],6,8,8,10,1,1,1694664471074658,21466222160,1891009228242413,98,1063⟩,
 ⟨[s12,s13,s1,s2],2,30,8,10,1,1,1128384546523182,13071209100,1233978383383465,57,1287⟩,
 ⟨[s12,s13,s1,s2],2,35,8,10,1,1,1280979918119030,14153367950,1393925774407593,57,1338⟩,
 ⟨[s12,s13,s1,s2],2,41,8,10,1,1,1471103753060415,15451958570,1592872032662914,57,1399⟩,
 ⟨[s12,s13,s1,s2],2,48,8,10,1,1,1702579397011943,16966980960,1834640503814034,57,1470⟩,
 ⟨[s12,s13,s1,s2],2,54,8,10,1,1,1909270936290909,18265571580,2050154466406936,57,1531⟩,
 ⟨[s12,s13,s1,s2],3,23,8,10,1,1,1307093707834738,14845314710,1433233590136425,67,1216⟩,
 ⟨[s12,s13,s1,s2],3,25,8,10,1,1,1376083955447316,15278178250,1505173168346051,67,1236⟩,
 ⟨[s12,s13,s1,s2],3,26,8,10,1,1,1410888035116099,15494610020,1541451913313358,67,1246⟩,
 ⟨[s12,s13,s1,s2],3,27,8,10,1,1,1446079581649444,15711041790,1578118125145227,67,1257⟩,
 ⟨[s12,s13,s1,s2],3,28,8,10,1,1,1481591439710437,15927473560,1615104648504744,67,1267⟩,
 ⟨[s12,s13,s1,s2],3,34,8,10,1,1,1699123198713017,17226064180,1841484399298468,67,1328⟩,
 ⟨[s12,s13,s1,s2],3,39,8,10,1,1,1886240800054827,18308223030,2035975327132898,67,1379⟩,
 ⟨[s12,s13,s1,s2],3,42,8,10,1,1,2001060250022629,18957518340,2155218772996272,67,1409⟩,
 ⟨[s12,s13,s1,s2],3,44,8,10,1,1,2078668550368961,19390381880,2235776403939652,67,1429⟩,
 ⟨[s12,s13,s1,s2],3,52,8,10,1,1,2397598078845767,21121836040,2566503254804650,67,1511⟩,
 ⟨[s12,s13,s1,s2],4,19,8,10,1,1,1530351591663858,17268715630,1681414639760973,77,1175⟩,
 ⟨[s12,s13,s1,s2],4,25,8,10,1,1,1770771618444681,18567306250,1930708226810148,77,1236⟩,
 ⟨[s12,s13,s1,s2],4,33,8,10,1,1,2105369551118881,20298760410,2277137573175484,77,1318⟩,
 ⟨[s12,s13,s1,s2],4,36,8,10,1,1,2234530161928419,20948055720,2410734964119198,77,1348⟩,
 ⟨[s12,s13,s1,s2],4,37,8,10,1,1,2278008494339867,21164487490,2455692223242038,77,1358⟩,
 ⟨[s12,s13,s1,s2],4,43,8,10,1,1,2543339113377201,22463078110,2729896402547724,77,1419⟩,
 ⟨[s12,s13,s1,s2,s3],4,50,8,10,1,1,3308057322869839,31308672400,3504974429592006,77,1410⟩,
 ⟨[s12,s13,s1,s2],5,12,8,10,1,1,1576092777284928,19042821240,1747595335501747,87,1104⟩,
 ⟨[s12,s13,s1,s2],5,24,8,10,1,1,2118887804664662,21640002480,2308188620372601,87,1226⟩,
 ⟨[s12,s13,s1,s2],5,34,8,10,1,1,2597298587737036,23804320180,2801431284687575,87,1328⟩,
 ⟨[s12,s13,s1,s2],7,4,8,10,1,1,1777401201298327,23889623080,1998554066114074,108,1023⟩
]
theorem nBatch_48_ok : nBatch_48.all NormalEntry.ok = true := by decide +kernel
def nBatch_49 : List NormalEntry := [
 ⟨[s12,s13,s1,s2],6,24,8,10,1,1,2507589367207383,24929130480,2727733316969186,98,1226⟩,
 ⟨[s12,s13,s1,s2,s5],2,30,8,10,1,1,1924555437854103,32415578702,2030168619083988,40,639⟩,
 ⟨[s12,s13,s1,s2,s5],2,35,8,10,1,1,2232770447538296,35951542117,2345738102001026,40,676⟩,
 ⟨[s12,s13,s1,s2,s5],2,41,8,10,1,1,2622137153816356,40194698215,2743930176158500,40,719⟩,
 ⟨[s12,s13,s1,s2,s5],2,48,8,10,1,1,3103296774239166,45145046996,3235386059107293,40,771⟩,
 ⟨[s12,s13,s1,s2,s5],2,54,8,10,1,1,3538775093955701,49388203094,3679689746703242,40,815⟩,
 ⟨[s12,s13,s1,s2,s5],3,23,8,10,1,1,2095260018847370,33065129027,2221418120963374,47,588⟩,
 ⟨[s12,s13,s1,s2,s5],3,25,8,10,1,1,2231593929954333,34479514393,2360702344189211,47,602⟩,
 ⟨[s12,s13,s1,s2,s5],3,26,8,10,1,1,2300637962151963,35186707076,2431221532446278,47,610⟩,
 ⟨[s12,s13,s1,s2,s5],3,27,8,10,1,1,2370448228225607,35893899759,2502506954579359,47,617⟩,
 ⟨[s12,s13,s1,s2,s5],3,28,8,10,1,1,2440957572838352,36601092442,2574491455251541,47,624⟩,
 ⟨[s12,s13,s1,s2,s5],3,34,8,10,1,1,2876428488028287,40844248540,3018813306798098,47,668⟩,
 ⟨[s12,s13,s1,s2,s5],3,39,8,10,1,1,3255578109753925,44380211955,3405338708820921,47,705⟩,
 ⟨[s12,s13,s1,s2,s5],3,42,8,10,1,1,3490162005905533,46501790004,3644348073150840,47,727⟩,
 ⟨[s12,s13,s1,s2,s5],3,44,8,10,1,1,3649507060599223,47916175370,3806643439963404,47,741⟩,
 ⟨[s12,s13,s1,s2,s5],3,52,8,10,1,1,4310534434059543,53573716834,4479472061899220,47,800⟩,
 ⟨[s12,s13,s1,s2,s5],4,19,8,10,1,1,2359260933150898,35836257401,2510342548789784,54,558⟩,
 ⟨[s12,s13,s1,s2,s5],4,25,8,10,1,1,2831771134068802,40079413499,2991729254541518,54,602⟩,
 ⟨[s12,s13,s1,s2,s5],4,33,8,10,1,1,3497033483491886,45736954963,3668826943743042,54,661⟩,
 ⟨[s12,s13,s1,s2,s5],4,36,8,10,1,1,3756442954021475,47858533012,3932674666689546,54,683⟩,
 ⟨[s12,s13,s1,s2,s6,s5],4,37,8,10,1,1,3825952035517765,48565725695,4003663165658141,54,690⟩,
 ⟨[s12,s13,s1,s2,s7,s5],4,38,8,10,1,1,3909311456549126,49272918378,4088502004161807,54,698⟩,
 ⟨[s12,s13,s1,s2,s7,s5],4,43,8,10,1,1,4356365815003169,52808881793,4542953449977375,54,734⟩,
 ⟨[s12,s13,s1,s2,s3,s5],4,50,8,10,1,1,4891404755909685,57759230574,5088348313190026,54,785⟩,
 ⟨[s12,s13,s1,s2,s5],5,12,8,10,1,1,2281977415976825,36485807726,2453497417180130,62,507⟩,
 ⟨[s12,s13,s1,s2,s5],5,24,8,10,1,1,3339980789011923,44972119922,3529304936837304,62,595⟩,
 ⟨[s12,s13,s1,s2,s11,s5],5,34,8,10,1,1,4289396297936664,52044046752,4493557234613775,62,668⟩,
 ⟨[s12,s13,s1,s2,s8,s5],5,42,8,10,1,1,5045480501355686,57701588216,5261510869114181,62,727⟩,
 ⟨[s12,s13,s1,s2,s5],6,24,8,10,1,1,3928404479212039,50572019028,4148574071862390,69,595⟩,
 ⟨[s12,s13,s1,s2,s5],7,4,8,10,1,1,2332235235546319,42028064474,2553406238803460,76,448⟩,
 ⟨[s12,s13,s1,s2,s4],2,30,8,10,1,1,1924555437854103,32415578702,2030168619083988,40,639⟩,
 ⟨[s12,s13,s1,s2,s4],2,35,8,10,1,1,2232770447538296,35951542117,2345738102001026,40,676⟩
]
theorem nBatch_49_ok : nBatch_49.all NormalEntry.ok = true := by decide +kernel
def nBatch_50 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s4],2,41,8,10,1,1,2622137153816356,40194698215,2743930176158500,40,719⟩,
 ⟨[s12,s13,s1,s2,s4],2,48,8,10,1,1,3103296774239166,45145046996,3235386059107293,40,771⟩,
 ⟨[s12,s13,s1,s2,s4],2,54,8,10,1,1,3538775093955701,49388203094,3679689746703242,40,815⟩,
 ⟨[s12,s13,s1,s2,s4],3,23,8,10,1,1,2095260018847370,33065129027,2221418120963374,47,588⟩,
 ⟨[s12,s13,s1,s2,s4],3,25,8,10,1,1,2231593929954333,34479514393,2360702344189211,47,602⟩,
 ⟨[s12,s13,s1,s2,s4],3,26,8,10,1,1,2300637962151963,35186707076,2431221532446278,47,610⟩,
 ⟨[s12,s13,s1,s2,s4],3,27,8,10,1,1,2370448228225607,35893899759,2502506954579359,47,617⟩,
 ⟨[s12,s13,s1,s2,s4],3,28,8,10,1,1,2440957572838352,36601092442,2574491455251541,47,624⟩,
 ⟨[s12,s13,s1,s2,s4],3,34,8,10,1,1,2876428488028287,40844248540,3018813306798098,47,668⟩,
 ⟨[s12,s13,s1,s2,s4],3,39,8,10,1,1,3255578109753925,44380211955,3405338708820921,47,705⟩,
 ⟨[s12,s13,s1,s2,s4],3,42,8,10,1,1,3490162005905533,46501790004,3644348073150840,47,727⟩,
 ⟨[s12,s13,s1,s2,s4],3,44,8,10,1,1,3649507060599223,47916175370,3806643439963404,47,741⟩,
 ⟨[s12,s13,s1,s2,s4],3,52,8,10,1,1,4310534434059543,53573716834,4479472061899220,47,800⟩,
 ⟨[s12,s13,s1,s2,s4],4,19,8,10,1,1,2359260933150898,35836257401,2510342548789784,54,558⟩,
 ⟨[s12,s13,s1,s2,s4],4,25,8,10,1,1,2831771134068802,40079413499,2991729254541518,54,602⟩,
 ⟨[s12,s13,s1,s2,s4],4,33,8,10,1,1,3497033483491886,45736954963,3668826943743042,54,661⟩,
 ⟨[s12,s13,s1,s2,s4],4,36,8,10,1,1,3756442954021475,47858533012,3932674666689546,54,683⟩,
 ⟨[s12,s13,s1,s2,s6,s4],4,37,8,10,1,1,3825952035517765,48565725695,4003663165658141,54,690⟩,
 ⟨[s12,s13,s1,s2,s7,s4],4,38,8,10,1,1,3909311456549126,49272918378,4088502004161807,54,698⟩,
 ⟨[s12,s13,s1,s2,s7,s4],4,43,8,10,1,1,4356365815003169,52808881793,4542953449977375,54,734⟩,
 ⟨[s12,s13,s1,s2,s3,s4],4,50,8,10,1,1,4891404755909685,57759230574,5088348313190026,54,785⟩,
 ⟨[s12,s13,s1,s2,s4],5,12,8,10,1,1,2281977415976825,36485807726,2453497417180130,62,507⟩,
 ⟨[s12,s13,s1,s2,s4],5,24,8,10,1,1,3339980789011923,44972119922,3529304936837304,62,595⟩,
 ⟨[s12,s13,s1,s2,s4],5,34,8,10,1,1,4289396297936664,52044046752,4493557234613775,62,668⟩,
 ⟨[s12,s13,s1,s2,s8,s4],5,42,8,10,1,1,5045480501355686,57701588216,5261510869114181,62,727⟩,
 ⟨[s12,s13,s1,s2,s4],6,24,8,10,1,1,3928404479212039,50572019028,4148574071862390,69,595⟩,
 ⟨[s12,s13,s1,s2,s4],7,4,8,10,1,1,2332235235546319,42028064474,2553406238803460,76,448⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,30,8,10,1,1,1924555437854103,32415578702,2030168619083988,40,639⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,35,8,10,1,1,2232770447538296,35951542117,2345738102001026,40,676⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,41,8,10,1,1,2622137153816356,40194698215,2743930176158500,40,719⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,48,8,10,1,1,3103296774239166,45145046996,3235386059107293,40,771⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,54,8,10,1,1,3538775093955701,49388203094,3679689746703242,40,815⟩
]
theorem nBatch_50_ok : nBatch_50.all NormalEntry.ok = true := by decide +kernel
def nBatch_51 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s4,s5],3,23,8,10,1,1,2095260018847370,33065129027,2221418120963374,47,588⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,25,8,10,1,1,2231593929954333,34479514393,2360702344189211,47,602⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,26,8,10,1,1,2300637962151963,35186707076,2431221532446278,47,610⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,27,8,10,1,1,2370448228225607,35893899759,2502506954579359,47,617⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,28,8,10,1,1,2440957572838352,36601092442,2574491455251541,47,624⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,34,8,10,1,1,2876428488028287,40844248540,3018813306798098,47,668⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,39,8,10,1,1,3255578109753925,44380211955,3405338708820921,47,705⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,42,8,10,1,1,3490162005905533,46501790004,3644348073150840,47,727⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,44,8,10,1,1,3649507060599223,47916175370,3806643439963404,47,741⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,52,8,10,1,1,4310534434059543,53573716834,4479472061899220,47,800⟩,
 ⟨[s12,s13,s1,s2,s4,s5],4,19,8,10,1,1,2359260933150898,35836257401,2510342548789784,54,558⟩,
 ⟨[s12,s13,s1,s2,s4,s5],4,25,8,10,1,1,2831771134068802,40079413499,2991729254541518,54,602⟩,
 ⟨[s12,s13,s1,s2,s4,s5],4,33,8,10,1,1,3497033483491886,45736954963,3668826943743042,54,661⟩,
 ⟨[s12,s13,s1,s2,s4,s5],4,36,8,10,1,1,3756442954021475,47858533012,3932674666689546,54,683⟩,
 ⟨[s12,s13,s1,s2,s6,s4,s5],4,37,8,10,1,1,3825952035517765,48565725695,4003663165658141,54,690⟩,
 ⟨[s12,s13,s1,s2,s7,s4,s5],4,38,8,10,1,1,3909311456549126,49272918378,4088502004161807,54,698⟩,
 ⟨[s12,s13,s1,s2,s7,s4,s5],4,43,8,10,1,1,4356365815003169,52808881793,4542953449977375,54,734⟩,
 ⟨[s12,s13,s1,s2,s3,s4,s5],4,50,8,10,1,1,4891404755909685,57759230574,5088348313190026,54,785⟩,
 ⟨[s12,s13,s1,s2,s4,s5],5,12,8,10,1,1,2281977415976825,36485807726,2453497417180130,62,507⟩,
 ⟨[s12,s13,s1,s2,s4,s5],5,24,8,10,1,1,3339980789011923,44972119922,3529304936837304,62,595⟩,
 ⟨[s12,s13,s1,s2,s4,s5],5,34,8,10,1,1,4289396297936664,52044046752,4493557234613775,62,668⟩,
 ⟨[s12,s13,s1,s2,s8,s4,s5],5,42,8,10,1,1,5045480501355686,57701588216,5261510869114181,62,727⟩,
 ⟨[s12,s13,s1,s2,s4,s5],6,24,8,10,1,1,3928404479212039,50572019028,4148574071862390,69,595⟩,
 ⟨[s12,s13,s1,s2,s4,s5],7,4,8,10,1,1,2332235235546319,42028064474,2553406238803460,76,448⟩,
 ⟨[s0,s13,s1,s2],2,15,8,10,1,2,443924820187158,6092411400,495890319829561,57,1134⟩,
 ⟨[s0,s13,s1,s2],2,24,8,10,1,2,617698797132802,7359877440,678525041672369,57,1226⟩,
 ⟨[s0,s13,s1,s2],3,15,8,10,1,2,661944523306871,8082395400,732572739882346,67,1134⟩,
 ⟨[s0,s13,s1,s2],3,19,8,10,1,2,756021683137272,8645713640,830605054207403,67,1175⟩,
 ⟨[s0,s13,s1,s2],4,14,8,10,1,2,852465244001211,9931549840,940763127473226,77,1124⟩,
 ⟨[s0,s13,s1,s2],4,15,8,10,1,2,879964342808230,10072379400,969255276316777,77,1134⟩,
 ⟨[s0,s13,s1,s2],5,9,8,10,1,2,908610367483214,11217386040,1010580149228433,87,1073⟩,
 ⟨[s0,s13,s1,s2],6,8,8,10,1,2,1064109109498773,13066540480,1183714466837588,98,1063⟩
]
theorem nBatch_51_ok : nBatch_51.all NormalEntry.ok = true := by decide +kernel
def nBatch_52 : List NormalEntry := [
 ⟨[s0,s13,s1,s2],2,30,8,10,1,2,739891222170274,8204854800,806624629974617,57,1287⟩,
 ⟨[s0,s13,s1,s2],2,35,8,10,1,2,848511041399147,8909002600,920167085257470,57,1338⟩,
 ⟨[s0,s13,s1,s2],2,41,8,10,1,2,987351277538826,9753979960,1064914484661925,57,1399⟩,
 ⟨[s0,s13,s1,s2],3,23,8,10,1,2,852354162241687,9209031880,930892687806474,67,1216⟩,
 ⟨[s0,s13,s1,s2],3,25,8,10,1,2,901366165286149,9490691000,981882268098264,67,1236⟩,
 ⟨[s0,s13,s1,s2],3,26,8,10,1,2,926083584254305,9631520560,1007588475690084,67,1246⟩,
 ⟨[s0,s13,s1,s2],3,27,8,10,1,2,950941960620117,9772350120,1033435640679560,67,1257⟩,
 ⟨[s0,s13,s1,s2],3,28,8,10,1,2,975941294383585,9913179680,1059423763066692,67,1267⟩,
 ⟨[s0,s13,s1,s2],3,34,8,10,1,2,1131164237193419,10758157040,1220579437618510,67,1328⟩,
 ⟨[s0,s13,s1,s2],3,39,8,10,1,2,1269799441005766,11462304840,1364158584549177,67,1379⟩,
 ⟨[s0,s13,s1,s2],3,42,8,10,1,2,1355036473002860,11884793520,1452361982417263,67,1409⟩,
 ⟨[s0,s13,s1,s2],3,44,8,10,1,2,1412717752822228,12166452640,1512020839483959,67,1429⟩,
 ⟨[s0,s13,s1,s2],4,19,8,10,1,2,992295354798677,10635697640,1085558488453352,77,1175⟩,
 ⟨[s0,s13,s1,s2],4,25,8,10,1,2,1165020617811677,11480675000,1264242051685544,77,1236⟩,
 ⟨[s0,s13,s1,s2],4,33,8,10,1,2,1404300737182726,12607311480,1511466571348849,77,1318⟩,
 ⟨[s0,s13,s1,s2],4,36,8,10,1,2,1500985892838724,13029800160,1611130877114443,77,1348⟩,
 ⟨[s0,s13,s1,s2],4,37,8,10,1,2,1533556910097842,13170629720,1644694944410093,77,1358⟩,
 ⟨[s0,s13,s1,s2],4,43,8,10,1,2,1732580925113227,14015607080,1849677259644670,77,1419⟩,
 ⟨[s0,s13,s1,s2,s3],4,50,6,10,0,1,2426481356573295,19436547200,2550533476493662,77,1410⟩,
 ⟨[s0,s13,s1,s2],5,12,8,10,1,2,1002625023501856,11639874720,1107586739595275,87,1104⟩,
 ⟨[s0,s13,s1,s2],5,24,8,10,1,2,1394971753781106,13329829440,1511901207267325,87,1226⟩,
 ⟨[s0,s13,s1,s2],5,34,8,10,1,2,1741551424966913,14738125040,1868453992947132,87,1328⟩,
 ⟨[s0,s13,s1,s2],7,4,8,10,1,2,1092243524659759,14493206240,1226458431941026,108,1023⟩,
 ⟨[s0,s13,s1,s2],6,25,8,10,1,2,1692329872007669,15460643000,1828961968005040,98,1236⟩,
 ⟨[s0,s13,s1,s2,s5],2,15,8,10,1,2,830051829956579,13446486841,882024683674423,40,529⟩,
 ⟨[s0,s13,s1,s2,s5],2,24,8,10,1,2,1239625398507878,17448726424,1300461731896429,40,595⟩,
 ⟨[s0,s13,s1,s2,s5],3,15,8,10,1,2,1195886991408612,16834530609,1266523960119296,47,529⟩,
 ⟨[s0,s13,s1,s2,s5],3,19,8,10,1,2,1414045934658430,18613303757,1488639273318678,47,558⟩,
 ⟨[s0,s13,s1,s2,s5],4,14,8,10,1,2,1498382250432761,19777881090,1586689980236026,54,522⟩,
 ⟨[s0,s13,s1,s2,s5],4,15,8,10,1,2,1561722269242291,20222574377,1651023352945815,54,529⟩,
 ⟨[s0,s13,s1,s2,s5],5,9,8,10,1,2,1494215233589466,20942458423,1596194740407068,62,485⟩,
 ⟨[s0,s13,s1,s2,s5],6,8,8,10,1,2,1717821786239475,23885808904,1837437962846714,69,478⟩
]
theorem nBatch_52_ok : nBatch_52.all NormalEntry.ok = true := by decide +kernel
def nBatch_53 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s5],2,30,8,10,1,2,1536062113501195,20116886146,1602807433336884,40,639⟩,
 ⟨[s0,s13,s1,s2,s5],2,35,8,10,1,2,1800301570818413,22340352581,1871971046026717,40,676⟩,
 ⟨[s0,s13,s1,s2,s5],2,41,8,10,1,2,2138384678294766,25008512303,2215963139950208,40,719⟩,
 ⟨[s0,s13,s1,s2,s5],3,23,8,10,1,2,1640520473254319,20392076905,1719070181864131,47,588⟩,
 ⟨[s0,s13,s1,s2,s5],3,25,8,10,1,2,1756876139793167,21281463479,1837404033377761,47,602⟩,
 ⟨[s0,s13,s1,s2,s5],3,26,8,10,1,2,1815833511290169,21726156766,1897350497362154,47,610⟩,
 ⟨[s0,s13,s1,s2,s5],3,27,8,10,1,2,1875310607196280,22170850053,1957816685755656,47,617⟩,
 ⟨[s0,s13,s1,s2,s5],3,28,8,10,1,2,1935307427511500,22615543340,2018802598558267,47,624⟩,
 ⟨[s0,s13,s1,s2,s5],3,34,8,10,1,2,2308469526508689,25283703062,2397899252479802,47,668⟩,
 ⟨[s0,s13,s1,s2,s5],3,39,8,10,1,2,2639136750704864,27507169497,2733511939112932,47,705⟩,
 ⟨[s0,s13,s1,s2,s5],3,42,8,10,1,2,2844138228885763,28841249358,2941480694756004,47,727⟩,
 ⟨[s0,s13,s1,s2,s5],3,44,8,10,1,2,2983556263052489,29730635932,3082876913897512,47,741⟩,
 ⟨[s0,s13,s1,s2,s5],4,19,8,10,1,2,1821204696285716,22001347525,1914479195590276,54,558⟩,
 ⟨[s0,s13,s1,s2,s5],4,25,8,10,1,2,2226020133435799,24669507247,2325254756141913,54,602⟩,
 ⟨[s0,s13,s1,s2,s5],4,33,8,10,1,2,2795964669555731,28227053543,2903146123463917,54,661⟩,
 ⟨[s0,s13,s1,s2,s5],4,36,8,10,1,2,3022898684931780,29561133404,3133060200540743,54,683⟩,
 ⟨[s0,s13,s1,s2,s6,s5],4,37,8,10,1,2,3081500451275740,30005826691,3192655320784962,54,690⟩,
 ⟨[s0,s13,s1,s2,s7,s5],4,38,8,10,1,2,3153911476104617,30450519978,3266059699514098,54,698⟩,
 ⟨[s0,s13,s1,s2,s7,s5],4,43,8,10,1,2,3545607626739196,32673986413,3662722619649972,54,734⟩,
 ⟨[s0,s13,s1,s2,s3,s5],4,50,6,10,0,1,4009828789613142,35786839422,4133897259825731,54,785⟩,
 ⟨[s0,s13,s1,s2,s5],5,12,8,10,1,2,1708509662193754,22276538284,1813482014950737,62,507⟩,
 ⟨[s0,s13,s1,s2,s5],5,24,8,10,1,2,2616064738128367,27612857728,2733008474642874,62,595⟩,
 ⟨[s0,s13,s1,s2,s11,s5],5,34,8,10,1,2,3433649135166542,32059790598,3560569024812319,62,668⟩,
 ⟨[s0,s13,s1,s2,s8,s5],5,42,8,10,1,2,4092295155100532,35617336894,4227195967251325,62,727⟩,
 ⟨[s0,s13,s1,s2,s5],6,25,8,10,1,2,3164308469866000,31445594783,3300956550815154,69,602⟩,
 ⟨[s0,s13,s1,s2,s5],7,4,8,10,1,2,1653562985763948,25495079524,1787788894918499,76,448⟩,
 ⟨[s0,s13,s1,s2,s4],2,15,8,10,1,2,830051829956579,13446486841,882024683674423,40,529⟩,
 ⟨[s0,s13,s1,s2,s4],2,24,8,10,1,2,1239625398507878,17448726424,1300461731896429,40,595⟩,
 ⟨[s0,s13,s1,s2,s4],3,15,8,10,1,2,1195886991408612,16834530609,1266523960119296,47,529⟩,
 ⟨[s0,s13,s1,s2,s4],3,19,8,10,1,2,1414045934658430,18613303757,1488639273318678,47,558⟩,
 ⟨[s0,s13,s1,s2,s4],4,14,8,10,1,2,1498382250432761,19777881090,1586689980236026,54,522⟩,
 ⟨[s0,s13,s1,s2,s4],4,15,8,10,1,2,1561722269242291,20222574377,1651023352945815,54,529⟩
]
theorem nBatch_53_ok : nBatch_53.all NormalEntry.ok = true := by decide +kernel
def nBatch_54 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s4],5,9,8,10,1,2,1494215233589466,20942458423,1596194740407068,62,485⟩,
 ⟨[s0,s13,s1,s2,s4],6,8,8,10,1,2,1717821786239475,23885808904,1837437962846714,69,478⟩,
 ⟨[s0,s13,s1,s2,s4],2,30,8,10,1,2,1536062113501195,20116886146,1602807433336884,40,639⟩,
 ⟨[s0,s13,s1,s2,s4],2,35,8,10,1,2,1800301570818413,22340352581,1871971046026717,40,676⟩,
 ⟨[s0,s13,s1,s2,s4],2,41,8,10,1,2,2138384678294766,25008512303,2215963139950208,40,719⟩,
 ⟨[s0,s13,s1,s2,s4],3,23,8,10,1,2,1640520473254319,20392076905,1719070181864131,47,588⟩,
 ⟨[s0,s13,s1,s2,s4],3,25,8,10,1,2,1756876139793167,21281463479,1837404033377761,47,602⟩,
 ⟨[s0,s13,s1,s2,s4],3,26,8,10,1,2,1815833511290169,21726156766,1897350497362154,47,610⟩,
 ⟨[s0,s13,s1,s2,s4],3,27,8,10,1,2,1875310607196280,22170850053,1957816685755656,47,617⟩,
 ⟨[s0,s13,s1,s2,s4],3,28,8,10,1,2,1935307427511500,22615543340,2018802598558267,47,624⟩,
 ⟨[s0,s13,s1,s2,s4],3,34,8,10,1,2,2308469526508689,25283703062,2397899252479802,47,668⟩,
 ⟨[s0,s13,s1,s2,s4],3,39,8,10,1,2,2639136750704864,27507169497,2733511939112932,47,705⟩,
 ⟨[s0,s13,s1,s2,s4],3,42,8,10,1,2,2844138228885763,28841249358,2941480694756004,47,727⟩,
 ⟨[s0,s13,s1,s2,s4],3,44,8,10,1,2,2983556263052489,29730635932,3082876913897512,47,741⟩,
 ⟨[s0,s13,s1,s2,s4],4,19,8,10,1,2,1821204696285716,22001347525,1914479195590276,54,558⟩,
 ⟨[s0,s13,s1,s2,s4],4,25,8,10,1,2,2226020133435799,24669507247,2325254756141913,54,602⟩,
 ⟨[s0,s13,s1,s2,s4],4,33,8,10,1,2,2795964669555731,28227053543,2903146123463917,54,661⟩,
 ⟨[s0,s13,s1,s2,s4],4,36,8,10,1,2,3022898684931780,29561133404,3133060200540743,54,683⟩,
 ⟨[s0,s13,s1,s2,s6,s4],4,37,8,10,1,2,3081500451275740,30005826691,3192655320784962,54,690⟩,
 ⟨[s0,s13,s1,s2,s7,s4],4,38,8,10,1,2,3153911476104617,30450519978,3266059699514098,54,698⟩,
 ⟨[s0,s13,s1,s2,s7,s4],4,43,8,10,1,2,3545607626739196,32673986413,3662722619649972,54,734⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,50,6,10,0,1,4009828789613142,35786839422,4133897259825731,54,785⟩,
 ⟨[s0,s13,s1,s2,s4],5,12,8,10,1,2,1708509662193754,22276538284,1813482014950737,62,507⟩,
 ⟨[s0,s13,s1,s2,s4],5,24,8,10,1,2,2616064738128367,27612857728,2733008474642874,62,595⟩,
 ⟨[s0,s13,s1,s2,s4],5,34,8,10,1,2,3433649135166542,32059790598,3560569024812319,62,668⟩,
 ⟨[s0,s13,s1,s2,s8,s4],5,42,8,10,1,2,4092295155100532,35617336894,4227195967251325,62,727⟩,
 ⟨[s0,s13,s1,s2,s4],6,25,8,10,1,2,3164308469866000,31445594783,3300956550815154,69,602⟩,
 ⟨[s0,s13,s1,s2,s4],7,4,8,10,1,2,1653562985763948,25495079524,1787788894918499,76,448⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,15,8,10,1,2,830051829956579,13446486841,882024683674423,40,529⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,24,8,10,1,2,1239625398507878,17448726424,1300461731896429,40,595⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,15,8,10,1,2,1195886991408612,16834530609,1266523960119296,47,529⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,19,8,10,1,2,1414045934658430,18613303757,1488639273318678,47,558⟩
]
theorem nBatch_54_ok : nBatch_54.all NormalEntry.ok = true := by decide +kernel
def nBatch_55 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s4,s5],4,14,8,10,1,2,1498382250432761,19777881090,1586689980236026,54,522⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,15,8,10,1,2,1561722269242291,20222574377,1651023352945815,54,529⟩,
 ⟨[s0,s13,s1,s2,s4,s5],5,9,8,10,1,2,1494215233589466,20942458423,1596194740407068,62,485⟩,
 ⟨[s0,s13,s1,s2,s4,s5],6,8,8,10,1,2,1717821786239475,23885808904,1837437962846714,69,478⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,30,8,10,1,2,1536062113501195,20116886146,1602807433336884,40,639⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,35,8,10,1,2,1800301570818413,22340352581,1871971046026717,40,676⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,41,8,10,1,2,2138384678294766,25008512303,2215963139950208,40,719⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,23,8,10,1,2,1640520473254319,20392076905,1719070181864131,47,588⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,25,8,10,1,2,1756876139793167,21281463479,1837404033377761,47,602⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,26,8,10,1,2,1815833511290169,21726156766,1897350497362154,47,610⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,27,8,10,1,2,1875310607196280,22170850053,1957816685755656,47,617⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,28,8,10,1,2,1935307427511500,22615543340,2018802598558267,47,624⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,34,8,10,1,2,2308469526508689,25283703062,2397899252479802,47,668⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,39,8,10,1,2,2639136750704864,27507169497,2733511939112932,47,705⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,42,8,10,1,2,2844138228885763,28841249358,2941480694756004,47,727⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,44,8,10,1,2,2983556263052489,29730635932,3082876913897512,47,741⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,19,8,10,1,2,1821204696285716,22001347525,1914479195590276,54,558⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,25,8,10,1,2,2226020133435799,24669507247,2325254756141913,54,602⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,33,8,10,1,2,2795964669555731,28227053543,2903146123463917,54,661⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,36,8,10,1,2,3022898684931780,29561133404,3133060200540743,54,683⟩,
 ⟨[s0,s13,s1,s2,s6,s4,s5],4,37,8,10,1,2,3081500451275740,30005826691,3192655320784962,54,690⟩,
 ⟨[s0,s13,s1,s2,s7,s4,s5],4,38,8,10,1,2,3153911476104617,30450519978,3266059699514098,54,698⟩,
 ⟨[s0,s13,s1,s2,s7,s4,s5],4,43,8,10,1,2,3545607626739196,32673986413,3662722619649972,54,734⟩,
 ⟨[s0,s13,s1,s2,s3,s4,s5],4,50,6,10,0,1,4009828789613142,35786839422,4133897259825731,54,785⟩,
 ⟨[s0,s13,s1,s2,s4,s5],5,12,8,10,1,2,1708509662193754,22276538284,1813482014950737,62,507⟩,
 ⟨[s0,s13,s1,s2,s4,s5],5,24,8,10,1,2,2616064738128367,27612857728,2733008474642874,62,595⟩,
 ⟨[s0,s13,s1,s2,s4,s5],5,34,8,10,1,2,3433649135166542,32059790598,3560569024812319,62,668⟩,
 ⟨[s0,s13,s1,s2,s8,s4,s5],5,42,8,10,1,2,4092295155100532,35617336894,4227195967251325,62,727⟩,
 ⟨[s0,s13,s1,s2,s4,s5],6,25,8,10,1,2,3164308469866000,31445594783,3300956550815154,69,602⟩,
 ⟨[s0,s13,s1,s2,s4,s5],7,4,8,10,1,2,1653562985763948,25495079524,1787788894918499,76,448⟩,
 ⟨[s9,s10,s13,s1,s2],2,15,8,10,1,1,505308723844552,7310229750,567585929767155,57,1134⟩,
 ⟨[s9,s10,s13,s1,s2],2,24,8,10,1,1,693743481607273,8804415600,766358238722190,57,1226⟩
]
theorem nBatch_55_ok : nBatch_55.all NormalEntry.ok = true := by decide +kernel
def nBatch_56 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2],3,15,8,10,1,1,751787278044332,9720189750,836652382127452,67,1134⟩,
 ⟨[s9,s10,s13,s1,s2],3,19,8,10,1,1,852732808571884,10384272350,942209425503060,67,1175⟩,
 ⟨[s9,s10,s13,s1,s2],4,14,8,10,1,1,969040734363806,11964129100,1075336596982561,77,1124⟩,
 ⟨[s9,s10,s13,s1,s2],4,15,8,10,1,1,998584282703024,12130149750,1106037284946661,77,1134⟩,
 ⟨[s9,s10,s13,s1,s2],5,9,8,10,1,1,1041978723418388,13543985850,1165051217596042,87,1073⟩,
 ⟨[s9,s10,s13,s1,s2],6,8,8,10,1,1,1222204385392190,15787925200,1366673546802535,98,1063⟩,
 ⟨[s9,s10,s13,s1,s2],2,30,8,10,1,1,827295089773286,9800539500,906801547683079,57,1287⟩,
 ⟨[s9,s10,s13,s1,s2],2,35,8,10,1,1,943042874416486,10630642750,1028292416322009,57,1338⟩,
 ⟨[s9,s10,s13,s1,s2],2,41,8,10,1,1,1087285968113370,11626766650,1179427210813769,57,1399⟩,
 ⟨[s9,s10,s13,s1,s2],2,48,8,10,1,1,1264604446776815,12788911200,1364786007071236,57,1470⟩,
 ⟨[s9,s10,s13,s1,s2],3,23,8,10,1,1,957146346818909,11048354950,1051234476598141,67,1216⟩,
 ⟨[s9,s10,s13,s1,s2],3,25,8,10,1,1,1010325090746458,11380396250,1106718976949718,67,1236⟩,
 ⟨[s9,s10,s13,s1,s2],3,26,8,10,1,1,1037157433220433,11546416900,1134704197635707,67,1246⟩,
 ⟨[s9,s10,s13,s1,s2],3,27,8,10,1,1,1064151768342204,11712437550,1162851410969492,67,1257⟩,
 ⟨[s9,s10,s13,s1,s2],3,28,8,10,1,1,1091308096111773,11878458200,1191160616951075,67,1267⟩,
 ⟨[s9,s10,s13,s1,s2],3,34,8,10,1,1,1257647984685581,12874582100,1364417774796967,67,1328⟩,
 ⟨[s9,s10,s13,s1,s2],3,39,8,10,1,1,1400719332569718,13704685350,1513253513741174,67,1379⟩,
 ⟨[s9,s10,s13,s1,s2],3,42,8,10,1,1,1488572246383956,14202747300,1604565062191454,67,1409⟩,
 ⟨[s9,s10,s13,s1,s2],3,44,8,10,1,1,1548533391181324,14534788600,1666831963412850,67,1429⟩,
 ⟨[s9,s10,s13,s1,s2],3,52,8,10,1,1,1795111742122544,15862953800,1922633340050182,67,1511⟩,
 ⟨[s9,s10,s13,s1,s2],4,19,8,10,1,1,1118560501471704,12794232350,1230642062214869,77,1175⟩,
 ⟨[s9,s10,s13,s1,s2],4,25,8,10,1,1,1305053238911788,13790356250,1424077637404245,77,1236⟩,
 ⟨[s9,s10,s13,s1,s2],4,33,8,10,1,1,1562781742603999,15118521450,1691063258095512,77,1318⟩,
 ⟨[s9,s10,s13,s1,s2],4,36,8,10,1,1,1662102837895226,15616583400,1793855772261385,77,1348⟩,
 ⟨[s9,s10,s13,s1,s2],4,37,8,10,1,1,1695533840536239,15782604050,1828443914527280,77,1358⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,50,8,10,1,1,2593578823468612,23312018000,2741537083728619,77,1410⟩,
 ⟨[s9,s10,s13,s1,s2],5,12,8,10,1,1,1142981649459388,14042047800,1269538346750292,87,1104⟩,
 ⟨[s9,s10,s13,s1,s2],5,24,8,10,1,1,1563477688085342,16034295600,1703971197829246,87,1226⟩,
 ⟨[s9,s10,s13,s1,s2],5,34,8,10,1,1,1933805816310884,17694502100,2085913336432288,87,1328⟩,
 ⟨[s9,s10,s13,s1,s2],7,5,8,10,1,1,1308449393519225,17699823250,1471966851609553,108,1033⟩,
 ⟨[s9,s10,s13,s1,s2],7,7,8,10,1,1,1393095955259336,18031864550,1558953261076636,108,1053⟩,
 ⟨[s9,s10,s13,s1,s2],6,24,8,10,1,1,1853389450011258,18444255600,2016509210631491,98,1226⟩
]
theorem nBatch_56_ok : nBatch_56.all NormalEntry.ok = true := by decide +kernel
def nBatch_57 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s5],2,15,8,10,1,1,891435733613972,16168604380,953721797911205,40,529⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,24,8,10,1,1,1315670082982350,20946079204,1388296981760871,40,595⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,15,8,10,1,1,1285729746146072,20271677550,1370605401716992,47,529⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,19,8,10,1,1,1510757060093042,22394999694,1600245687751562,47,558⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,14,8,10,1,1,1614957740795356,23843920184,1721265483205195,54,522⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,15,8,10,1,1,1680342209137085,24374750720,1787807455981692,54,529⟩,
 ⟨[s9,s10,s13,s1,s2,s5],5,9,8,10,1,1,1627583589524640,25292840674,1750667832557118,62,485⟩,
 ⟨[s9,s10,s13,s1,s2,s5],6,8,8,10,1,1,1875917062132893,28865083308,2020399300701346,69,478⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,30,8,10,1,1,1623465981104207,24131062420,1702986769536920,40,639⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,35,8,10,1,1,1894833403835752,26785215100,1980099100313625,40,676⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,41,8,10,1,1,2238319368869311,29970198316,2330478955001376,40,719⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,48,8,10,1,1,2665321824004038,33686012068,2765524281399327,40,771⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,23,8,10,1,1,1745312657831541,24518321838,1839414257577661,47,588⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,25,8,10,1,1,1865835065253476,25579982910,1962243151043396,47,602⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,26,8,10,1,1,1926907360256296,26110813446,2024468689068116,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,27,8,10,1,1,1988520414918367,26641643982,2087234986752087,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,28,8,10,1,1,2050674229239688,27172474518,2150542044095308,47,624⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,34,8,10,1,1,2434953274000851,30357457734,2541740546987871,47,668⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,39,8,10,1,1,2770056642268815,33011610414,2882610130365335,47,705⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,42,8,10,1,1,2977674002266860,34604102022,3093687219429080,47,727⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,44,8,10,1,1,3119371901411586,35665763094,3237691604617606,47,741⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,52,8,10,1,1,3708048097336319,39912407382,3835593744717539,47,800⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,19,8,10,1,1,1947469842958744,26498072864,2059565107542423,54,558⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,25,8,10,1,1,2366052754535909,29683056080,2485093045728196,54,602⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,33,8,10,1,1,2954445674977004,33929700368,3082746001647435,54,661⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,36,8,10,1,1,3184015629988282,35522191976,3315788469963017,54,683⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s5],4,37,8,10,1,1,3243477381714137,36053022512,3376407726123640,54,690⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s5],4,38,8,10,1,1,3316739053909417,36583853048,3450826902753688,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s5],4,43,8,10,1,1,3712994871841242,39238005728,3852870242859353,54,734⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s5],4,50,8,10,1,1,4176926256508458,42953819480,4324904158569945,54,785⟩,
 ⟨[s9,s10,s13,s1,s2,s5],5,12,8,10,1,1,1848866288151286,26885332282,1975435828726672,62,507⟩,
 ⟨[s9,s10,s13,s1,s2,s5],5,24,8,10,1,1,2784570672432603,33255298714,2925081403179621,62,595⟩
]
theorem nBatch_57_ok : nBatch_57.all NormalEntry.ok = true := by decide +kernel
def nBatch_58 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s11,s5],5,34,8,10,1,1,3625903526510513,38563604074,3778031915733891,62,668⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s5],5,42,8,10,1,1,4291190343483909,42810248362,4452612859488375,62,727⟩,
 ⟨[s9,s10,s13,s1,s2,s5],6,24,8,10,1,1,3274204562015914,37358371884,3437343236752431,69,595⟩,
 ⟨[s9,s10,s13,s1,s2,s5],7,5,8,10,1,1,1919266862407371,31375664870,2082797996339319,76,456⟩,
 ⟨[s9,s10,s13,s1,s2,s5],7,7,8,10,1,1,2103760674164620,32437325942,2269632385443312,76,470⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,15,8,10,1,1,891435733613972,16168604380,953721797911205,40,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,24,8,10,1,1,1315670082982350,20946079204,1388296981760871,40,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,15,8,10,1,1,1285729746146072,20271677550,1370605401716992,47,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,19,8,10,1,1,1510757060093042,22394999694,1600245687751562,47,558⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,14,8,10,1,1,1614957740795356,23843920184,1721265483205195,54,522⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,15,8,10,1,1,1680342209137085,24374750720,1787807455981692,54,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,9,8,10,1,1,1627583589524640,25292840674,1750667832557118,62,485⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,8,8,10,1,1,1875917062132893,28865083308,2020399300701346,69,478⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,30,8,10,1,1,1623465981104207,24131062420,1702986769536920,40,639⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,35,8,10,1,1,1894833403835752,26785215100,1980099100313625,40,676⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,41,8,10,1,1,2238319368869311,29970198316,2330478955001376,40,719⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,48,8,10,1,1,2665321824004038,33686012068,2765524281399327,40,771⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,23,8,10,1,1,1745312657831541,24518321838,1839414257577661,47,588⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,25,8,10,1,1,1865835065253476,25579982910,1962243151043396,47,602⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,26,8,10,1,1,1926907360256296,26110813446,2024468689068116,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,27,8,10,1,1,1988520414918367,26641643982,2087234986752087,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,28,8,10,1,1,2050674229239688,27172474518,2150542044095308,47,624⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,34,8,10,1,1,2434953274000851,30357457734,2541740546987871,47,668⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,39,8,10,1,1,2770056642268815,33011610414,2882610130365335,47,705⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,42,8,10,1,1,2977674002266860,34604102022,3093687219429080,47,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,44,8,10,1,1,3119371901411586,35665763094,3237691604617606,47,741⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,52,8,10,1,1,3708048097336319,39912407382,3835593744717539,47,800⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,19,8,10,1,1,1947469842958744,26498072864,2059565107542423,54,558⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,25,8,10,1,1,2366052754535909,29683056080,2485093045728196,54,602⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,33,8,10,1,1,2954445674977004,33929700368,3082746001647435,54,661⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,36,8,10,1,1,3184015629988282,35522191976,3315788469963017,54,683⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s4],4,37,8,10,1,1,3243477381714137,36053022512,3376407726123640,54,690⟩
]
theorem nBatch_58_ok : nBatch_58.all NormalEntry.ok = true := by decide +kernel
def nBatch_59 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s7,s4],4,38,8,10,1,1,3316739053909417,36583853048,3450826902753688,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s4],4,43,8,10,1,1,3712994871841242,39238005728,3852870242859353,54,734⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,50,8,10,1,1,4176926256508458,42953819480,4324904158569945,54,785⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,12,8,10,1,1,1848866288151286,26885332282,1975435828726672,62,507⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,24,8,10,1,1,2784570672432603,33255298714,2925081403179621,62,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,34,8,10,1,1,3625903526510513,38563604074,3778031915733891,62,668⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s4],5,42,8,10,1,1,4291190343483909,42810248362,4452612859488375,62,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,24,8,10,1,1,3274204562015914,37358371884,3437343236752431,69,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4],7,5,8,10,1,1,1919266862407371,31375664870,2082797996339319,76,456⟩,
 ⟨[s9,s10,s13,s1,s2,s4],7,7,8,10,1,1,2103760674164620,32437325942,2269632385443312,76,470⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,15,8,10,1,1,891435733613972,16168604380,953721797911205,40,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,24,8,10,1,1,1315670082982350,20946079204,1388296981760871,40,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,15,8,10,1,1,1285729746146072,20271677550,1370605401716992,47,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,19,8,10,1,1,1510757060093042,22394999694,1600245687751562,47,558⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,14,8,10,1,1,1614957740795356,23843920184,1721265483205195,54,522⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,15,8,10,1,1,1680342209137085,24374750720,1787807455981692,54,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],5,9,8,10,1,1,1627583589524640,25292840674,1750667832557118,62,485⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],6,8,8,10,1,1,1875917062132893,28865083308,2020399300701346,69,478⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,30,8,10,1,1,1623465981104207,24131062420,1702986769536920,40,639⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,35,8,10,1,1,1894833403835752,26785215100,1980099100313625,40,676⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,41,8,10,1,1,2238319368869311,29970198316,2330478955001376,40,719⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,48,8,10,1,1,2665321824004038,33686012068,2765524281399327,40,771⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,23,8,10,1,1,1745312657831541,24518321838,1839414257577661,47,588⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,25,8,10,1,1,1865835065253476,25579982910,1962243151043396,47,602⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,26,8,10,1,1,1926907360256296,26110813446,2024468689068116,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,27,8,10,1,1,1988520414918367,26641643982,2087234986752087,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,28,8,10,1,1,2050674229239688,27172474518,2150542044095308,47,624⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,34,8,10,1,1,2434953274000851,30357457734,2541740546987871,47,668⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,39,8,10,1,1,2770056642268815,33011610414,2882610130365335,47,705⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,42,8,10,1,1,2977674002266860,34604102022,3093687219429080,47,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,44,8,10,1,1,3119371901411586,35665763094,3237691604617606,47,741⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,52,8,10,1,1,3708048097336319,39912407382,3835593744717539,47,800⟩
]
theorem nBatch_59_ok : nBatch_59.all NormalEntry.ok = true := by decide +kernel
def nBatch_60 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,19,8,10,1,1,1947469842958744,26498072864,2059565107542423,54,558⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,25,8,10,1,1,2366052754535909,29683056080,2485093045728196,54,602⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,33,8,10,1,1,2954445674977004,33929700368,3082746001647435,54,661⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,36,8,10,1,1,3184015629988282,35522191976,3315788469963017,54,683⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s4,s5],4,37,8,10,1,1,3243477381714137,36053022512,3376407726123640,54,690⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s4,s5],4,38,8,10,1,1,3316739053909417,36583853048,3450826902753688,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s4,s5],4,43,8,10,1,1,3712994871841242,39238005728,3852870242859353,54,734⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4,s5],4,50,8,10,1,1,4176926256508458,42953819480,4324904158569945,54,785⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],5,12,8,10,1,1,1848866288151286,26885332282,1975435828726672,62,507⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],5,24,8,10,1,1,2784570672432603,33255298714,2925081403179621,62,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],5,34,8,10,1,1,3625903526510513,38563604074,3778031915733891,62,668⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s4,s5],5,42,8,10,1,1,4291190343483909,42810248362,4452612859488375,62,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],6,24,8,10,1,1,3274204562015914,37358371884,3437343236752431,69,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],7,5,8,10,1,1,1919266862407371,31375664870,2082797996339319,76,456⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],7,7,8,10,1,1,2103760674164620,32437325942,2269632385443312,76,470⟩,
 ⟨[s0,s14],6,6,8,10,0,1,3937724174320756,12853273968,4055326454327643,226,3084⟩,
 ⟨[s9,s10],2,14,6,10,1,2,955439770658836,7144209100,1016568359782293,217,4069⟩,
 ⟨[s9,s10],3,10,8,10,1,2,1272034468988373,8890086500,1351135182011423,256,3913⟩,
 ⟨[s9,s10],4,9,8,10,1,2,1688920320382627,11134025850,1789430484876972,295,3874⟩,
 ⟨[s9,s10],5,7,8,10,1,2,2013634279252966,13211944550,2134383971355120,334,3796⟩,
 ⟨[s9,s10,s14],6,6,8,10,1,2,2279751949892092,15538710420,2421889869227721,226,3084⟩,
 ⟨[s0,s10],2,14,8,10,1,2,890286939029750,5951581840,941267911461357,217,4069⟩,
 ⟨[s0,s10],3,10,8,10,1,2,1188723527786729,7378247600,1254407801243884,256,3913⟩,
 ⟨[s0,s10],4,9,8,10,1,2,1581929537674623,9227402040,1665262170963978,295,3874⟩,
 ⟨[s0,s10],5,7,8,10,1,2,1886850981729695,10935726920,1986826140576114,334,3796⟩,
 ⟨[s0,s10,s14],6,6,8,10,1,2,2131146081065251,12853273968,2248748361072138,226,3084⟩,
 ⟨[s12,s13],2,14,8,10,1,1,850997404065688,9608300780,933064778755475,119,2356⟩,
 ⟨[s12,s13],3,10,8,10,1,1,1120728070364200,12031701700,1227697303785075,140,2272⟩,
 ⟨[s12,s13],4,9,8,10,1,1,1474618859941063,15104397930,1610892640924258,161,2251⟩,
 ⟨[s12,s13],5,7,8,10,1,1,1756378642587674,17960662390,1920465260183193,182,2208⟩,
 ⟨[s12,s13],6,6,8,10,1,1,2074406398594172,21033358620,2267776256687671,203,2187⟩,
 ⟨[s0,s13],2,14,8,10,1,2,600555268225535,5951581840,651536240657142,119,2356⟩
]
theorem nBatch_60_ok : nBatch_60.all NormalEntry.ok = true := by decide +kernel
def nBatch_61 : List NormalEntry := [
 ⟨[s0,s13],3,10,8,10,1,2,793371758192774,7378247600,859056031649929,140,2272⟩,
 ⟨[s0,s13],4,9,8,10,1,2,1049411084749524,9227402040,1132743718038879,161,2251⟩,
 ⟨[s0,s13],5,7,8,10,1,2,1248296712225080,10935726920,1348271871071499,182,2208⟩,
 ⟨[s0,s13],6,6,8,10,1,2,1472049846053233,12784881360,1589652057667512,203,2187⟩,
 ⟨[s9,s10,s13],2,14,8,10,1,1,659722213035943,7144209100,720850802159400,119,2356⟩,
 ⟨[s9,s10,s13],3,10,8,10,1,1,873131062595234,8890086500,952231775618284,140,2272⟩,
 ⟨[s9,s10,s13],4,9,8,10,1,1,1154413260143824,11134025850,1254923424638169,161,2251⟩,
 ⟨[s9,s10,s13],5,7,8,10,1,1,1375813452507268,13211944550,1496563144609422,182,2208⟩,
 ⟨[s9,s10,s13],6,6,8,10,1,1,1623606294709446,15455883900,1765744131218555,203,2187⟩,
 ⟨[s0,s10,s13],2,14,8,10,1,2,592496281379598,5951581840,643477253811205,119,2356⟩,
 ⟨[s0,s10,s13],3,10,8,10,1,2,786070346174591,7378247600,851754619631746,140,2272⟩,
 ⟨[s0,s10,s13],4,9,8,10,1,2,1041449320923648,9227402040,1124781954213003,161,2251⟩,
 ⟨[s0,s10,s13],5,7,8,10,1,2,1241022733847386,10935726920,1340997892693805,182,2208⟩,
 ⟨[s0,s10,s13],6,6,8,10,1,2,1464888010333317,12784881360,1582490221947596,203,2187⟩,
 ⟨[s15,s1],2,14,8,10,1,1,1793897345491624,17693112020,1944960818082928,73,1448⟩,
 ⟨[s15,s1],3,10,8,10,1,1,2311440721195884,22144690300,2508237866746118,86,1395⟩,
 ⟨[s15,s1],4,9,8,10,1,1,2998093828767822,27794898870,3248754491032588,100,1382⟩,
 ⟨[s15,s1],5,7,8,10,1,1,3553598920617150,33045564010,3855389003671662,113,1356⟩,
 ⟨[s15,s1],6,6,8,10,1,1,4172791268080499,38695772580,4528423560785203,126,1342⟩,
 ⟨[s0,s1],2,14,8,10,0,1,519407124014747,5951581840,570388096446354,73,1448⟩,
 ⟨[s0,s1],3,10,1,1,0,1,675522763985559,7378247600,741207037442714,86,1395⟩,
 ⟨[s0,s1],4,9,1,1,0,1,894067067340990,9227402040,977399700630345,100,1382⟩,
 ⟨[s0,s1],5,7,1,1,0,1,1056003193273442,10935726920,1155978352119861,113,1356⟩,
 ⟨[s0,s1],6,6,1,1,0,1,1241992078418600,12784881360,1359594290032879,126,1342⟩,
 ⟨[s9,s10,s1],2,14,8,10,1,2,533137707740527,7144209100,594266296863984,73,1448⟩,
 ⟨[s9,s10,s1],3,10,8,10,1,2,697233930961851,8890086500,776334643984901,86,1395⟩,
 ⟨[s9,s10,s1],4,9,8,10,1,2,916061549780880,11134025850,1016571714275225,100,1382⟩,
 ⟨[s9,s10,s1],5,7,1,1,1,2,1087105172138392,13211944550,1207854864240546,113,1356⟩,
 ⟨[s9,s10,s1],6,6,1,1,1,2,1276354965474244,15455883900,1418492801983353,126,1342⟩,
 ⟨[s0,s10,s1],2,14,8,10,1,2,465983263822339,5951581840,516964236253946,73,1448⟩,
 ⟨[s0,s10,s1],3,10,8,10,1,2,611426680603638,7378247600,677110954060793,86,1395⟩,
 ⟨[s0,s10,s1],4,9,8,10,1,2,805929691891153,9227402040,889262325180508,100,1382⟩
]
theorem nBatch_61_ok : nBatch_61.all NormalEntry.ok = true := by decide +kernel
def nBatch_62 : List NormalEntry := [
 ⟨[s0,s10,s1],5,7,8,10,1,2,956907278392401,10935726920,1056882437238820,113,1356⟩,
 ⟨[s0,s10,s1],6,6,1,1,1,2,1124613938088399,12784881360,1242216149702678,126,1342⟩,
 ⟨[s12,s13,s1],2,14,8,10,1,1,710825631053209,9608300780,792893005742996,73,1448⟩,
 ⟨[s12,s13,s1],3,10,8,10,1,1,926776102292649,12031701700,1033745335713524,86,1395⟩,
 ⟨[s12,s13,s1],4,9,8,10,1,1,1212208488148867,15104397930,1348482269132062,100,1382⟩,
 ⟨[s12,s13,s1],5,7,8,10,1,1,1439765169527183,17960662390,1603851787122702,113,1356⟩,
 ⟨[s12,s13,s1],6,6,8,10,1,1,1696277904228866,21033358620,1889647762322365,126,1342⟩,
 ⟨[s0,s13,s1],2,14,8,10,1,2,458276968072063,5951581840,509257940503670,73,1448⟩,
 ⟨[s0,s13,s1],3,10,8,10,1,2,596754139787039,7378247600,662438413244194,86,1395⟩,
 ⟨[s0,s13,s1],4,9,8,10,1,2,783630035149886,9227402040,866962668439241,100,1382⟩,
 ⟨[s0,s13,s1],5,7,8,10,1,2,927686387256550,10935726920,1027661546102969,113,1356⟩,
 ⟨[s0,s13,s1],6,6,8,10,1,2,1090665087118275,12784881360,1208267298732554,126,1342⟩,
 ⟨[s9,s10,s13,s1],2,14,8,10,1,1,518131758476499,7144209100,579260347599956,73,1448⟩,
 ⟨[s9,s10,s13,s1],3,10,8,10,1,1,677381571130315,8890086500,756482284153365,86,1395⟩,
 ⟨[s9,s10,s13,s1],4,9,8,10,1,1,889729192876507,11134025850,990239357370852,100,1382⟩,
 ⟨[s9,s10,s13,s1],5,7,8,10,1,1,1056502071167441,13211944550,1177251763269595,113,1356⟩,
 ⟨[s9,s10,s13,s1],6,6,8,10,1,1,1243739377044510,15455883900,1385877213553619,126,1342⟩,
 ⟨[s0,s10,s13,s1],2,14,8,10,1,2,450217981226126,5951581840,501198953657733,73,1448⟩,
 ⟨[s0,s10,s13,s1],3,10,8,10,1,2,589452727768856,7378247600,655137001226011,86,1395⟩,
 ⟨[s0,s10,s13,s1],4,9,8,10,1,2,775668271324010,9227402040,859000904613365,100,1382⟩,
 ⟨[s0,s10,s13,s1],5,7,8,10,1,2,920412408878855,10935726920,1020387567725274,113,1356⟩,
 ⟨[s0,s10,s13,s1],6,6,8,10,1,2,1083503251398360,12784881360,1201105463012639,126,1342⟩,
 ⟨[s0,s10,s13,s1,s5],2,14,8,10,1,2,915785815687648,13001793554,966773838330969,40,522⟩,
 ⟨[s0,s10,s13,s1,s5],3,10,8,10,1,2,1087985927346630,14611064174,1153677433620359,47,492⟩,
 ⟨[s0,s10,s13,s1,s5],4,9,8,10,1,2,1383708338882801,17554414655,1467049299184771,54,485⟩,
 ⟨[s0,s10,s13,s1,s5],5,7,8,10,1,2,1573394200520355,20053071849,1673378476711703,62,470⟩,
 ⟨[s0,s10,s13,s1,s5],6,6,8,10,1,2,1810270553145364,22996422330,1927882976300613,69,463⟩,
 ⟨[s0,s10,s13,s1,s4],2,14,8,10,1,2,915785815687648,13001793554,966773838330969,40,522⟩,
 ⟨[s0,s10,s13,s1,s4],3,10,8,10,1,2,1087985927346630,14611064174,1153677433620359,47,492⟩,
 ⟨[s0,s10,s13,s1,s4],4,9,8,10,1,2,1383708338882801,17554414655,1467049299184771,54,485⟩,
 ⟨[s0,s10,s13,s1,s4],5,7,8,10,1,2,1573394200520355,20053071849,1673378476711703,62,470⟩,
 ⟨[s0,s10,s13,s1,s4],6,6,8,10,1,2,1810270553145364,22996422330,1927882976300613,69,463⟩
]
theorem nBatch_62_ok : nBatch_62.all NormalEntry.ok = true := by decide +kernel
def nBatch_63 : List NormalEntry := [
 ⟨[s16,s2],2,14,8,10,1,1,14336519322273006,53107575100,14789812042194346,57,1124⟩,
 ⟨[s16,s2],3,10,8,10,1,1,18285742327459002,66442776500,18876014453254674,67,1084⟩,
 ⟨[s16,s2],4,9,8,10,1,1,23580563371358047,83383046850,24332272626078729,77,1073⟩,
 ⟨[s16,s2],5,7,8,10,1,1,27869790627944892,99121627550,28774760289234106,87,1053⟩,
 ⟨[s16,s2],6,6,8,10,1,1,32661782919688860,116061897900,33728168402838744,98,1043⟩,
 ⟨[s0,s2],2,14,6,10,0,1,983390460170225,5951581840,1034371432601832,57,1124⟩,
 ⟨[s0,s2],3,10,6,10,0,1,1243067532776321,7378247600,1308751806233476,67,1084⟩,
 ⟨[s0,s2],4,9,8,10,0,1,1626571295664279,9227402040,1709903928953634,77,1073⟩,
 ⟨[s0,s2],5,7,8,10,0,1,1898289959417541,10935726920,1998265118263960,87,1053⟩,
 ⟨[s0,s2],6,6,8,10,0,1,2218198386246395,12784881360,2335800597860674,98,1043⟩,
 ⟨[s9,s10,s2],2,14,6,10,1,2,647535823541109,7144209100,708664412664566,57,1124⟩,
 ⟨[s9,s10,s2],3,10,8,10,1,2,828600110211554,8890086500,907700823234604,67,1084⟩,
 ⟨[s9,s10,s2],4,9,8,10,1,2,1082200396108291,11134025850,1182710560602636,77,1073⟩,
 ⟨[s9,s10,s2],5,7,8,10,1,2,1272541888803632,13211944550,1393291580905786,87,1053⟩,
 ⟨[s9,s10,s2],6,6,8,10,1,2,1490957682566339,15455883900,1633095519075448,98,1043⟩,
 ⟨[s0,s10,s2],2,14,8,10,1,2,582382991912023,5951581840,633363964343630,57,1124⟩,
 ⟨[s0,s10,s2],3,10,8,10,1,2,745289169009910,7378247600,810973442467065,67,1084⟩,
 ⟨[s0,s10,s2],4,9,8,10,1,2,975209613400287,9227402040,1058542246689642,77,1073⟩,
 ⟨[s0,s10,s2],5,7,8,10,1,2,1145758591280362,10935726920,1245733750126781,87,1053⟩,
 ⟨[s0,s10,s2],6,6,8,10,1,2,1342351813739498,12784881360,1459954025353777,98,1043⟩,
 ⟨[s12,s13,s2],2,14,8,10,1,1,726347236745821,9608300780,808414611435608,57,1124⟩,
 ⟨[s12,s13,s2],3,10,8,10,1,1,938280438107410,12031701700,1045249671528285,67,1084⟩,
 ⟨[s12,s13,s2],4,9,8,10,1,1,1223603670614933,15104397930,1359877451598128,77,1073⟩,
 ⟨[s12,s13,s2],5,7,8,10,1,1,1448839929863762,17960662390,1612926547459281,87,1053⟩,
 ⟨[s12,s13,s2],6,6,8,10,1,1,1705216910332452,21033358620,1898586768425951,98,1043⟩,
 ⟨[s0,s13,s2],2,14,8,10,1,2,475905100905667,5951581840,526886073337274,57,1124⟩,
 ⟨[s0,s13,s2],3,10,8,10,1,2,610924125935984,7378247600,676608399393139,67,1084⟩,
 ⟨[s0,s13,s2],4,9,8,10,1,2,798395895423394,9227402040,881728528712749,77,1073⟩,
 ⟨[s0,s13,s2],5,7,8,10,1,2,939823120943512,10935726920,1039798279789931,87,1053⟩,
 ⟨[s0,s13,s2],6,6,8,10,1,2,1101656437635833,12784881360,1219258649250112,98,1043⟩,
 ⟨[s9,s10,s13,s2],2,14,8,10,1,1,535072045716076,7144209100,596200634839533,57,1124⟩,
 ⟨[s9,s10,s13,s2],3,10,8,10,1,1,690683430338444,8890086500,769784143361494,67,1084⟩
]
theorem nBatch_63_ok : nBatch_63.all NormalEntry.ok = true := by decide +kernel
def nBatch_64 : List NormalEntry := [
 ⟨[s9,s10,s13,s2],4,9,8,10,1,1,903398070817694,11134025850,1003908235312039,77,1073⟩,
 ⟨[s9,s10,s13,s2],5,7,8,10,1,1,1067339861225701,13211944550,1188089553327855,87,1053⟩,
 ⟨[s9,s10,s13,s2],6,6,8,10,1,1,1253212886292047,15455883900,1395350722801156,98,1043⟩,
 ⟨[s0,s10,s13,s2],2,14,8,10,1,2,467846114059730,5951581840,518827086491337,57,1124⟩,
 ⟨[s0,s10,s13,s2],3,10,8,10,1,2,603622713917801,7378247600,669306987374956,67,1084⟩,
 ⟨[s0,s10,s13,s2],4,9,8,10,1,2,790434131597518,9227402040,873766764886873,77,1073⟩,
 ⟨[s0,s10,s13,s2],5,7,8,10,1,2,932549142565818,10935726920,1032524301412237,87,1053⟩,
 ⟨[s0,s10,s13,s2],6,6,8,10,1,2,1094494601915918,12784881360,1212096813530197,98,1043⟩,
 ⟨[s0,s10,s13,s2,s4],2,14,8,10,1,2,829667015942542,13001793554,880655038585863,40,522⟩,
 ⟨[s0,s10,s13,s2,s4],3,10,8,10,1,2,990985229259535,14611064174,1056676735533264,47,492⟩,
 ⟨[s0,s10,s13,s2,s4],4,9,8,10,1,2,1262827983120914,17554414655,1346168943422884,54,485⟩,
 ⟨[s0,s10,s13,s2,s4],5,7,8,10,1,2,1439861262175286,20053071849,1539845538366634,62,470⟩,
 ⟨[s0,s10,s13,s2,s4],6,6,8,10,1,2,1659137321535996,22996422330,1776749744691245,69,463⟩,
 ⟨[s15,s1,s2],2,14,8,10,1,1,1761258829118388,17693112020,1912322301709692,57,1124⟩,
 ⟨[s15,s1,s2],3,10,8,10,1,1,2263694378672216,22144690300,2460491524222450,67,1084⟩,
 ⟨[s15,s1,s2],4,9,8,10,1,1,2932347231131250,27794898870,3183007893396016,77,1073⟩,
 ⟨[s15,s1,s2],5,7,8,10,1,1,3472826920810453,33045564010,3774617003864965,87,1053⟩,
 ⟨[s15,s1,s2],6,6,8,10,1,1,4075831458148641,38695772580,4431463750853345,98,1043⟩,
 ⟨[s0,s1,s2],2,14,8,10,0,1,486583543931954,5951581840,537564516363561,57,1124⟩,
 ⟨[s0,s1,s2],3,10,1,1,0,1,627487374984186,7378247600,693171648441341,67,1084⟩,
 ⟨[s0,s1,s2],4,9,1,1,0,1,827988933374259,9227402040,911321566663614,77,1073⟩,
 ⟨[s0,s1,s2],5,7,1,1,0,1,974920552454061,10935726920,1074895711300480,87,1053⟩,
 ⟨[s0,s1,s2],6,6,1,1,0,1,1144718408337942,12784881360,1262320619952221,98,1043⟩,
 ⟨[s9,s10,s1,s2],2,14,8,10,1,2,500314127657735,7144209100,561442716781192,57,1124⟩,
 ⟨[s9,s10,s1,s2],3,10,8,10,1,2,649198541960478,8890086500,728299254983528,67,1084⟩,
 ⟨[s9,s10,s1,s2],4,9,8,10,1,2,849983415814149,11134025850,950493580308494,77,1073⟩,
 ⟨[s9,s10,s1,s2],5,7,1,1,1,2,1006022531319011,13211944550,1126772223421165,87,1053⟩,
 ⟨[s9,s10,s1,s2],6,6,1,1,1,2,1179081295393586,15455883900,1321219131902695,98,1043⟩,
 ⟨[s0,s10,s1,s2],2,14,8,10,1,2,433159683739547,5951581840,484140656171154,57,1124⟩,
 ⟨[s0,s10,s1,s2],3,10,8,10,1,2,563391291602265,7378247600,629075565059420,67,1084⟩,
 ⟨[s0,s10,s1,s2],4,9,8,10,1,2,739851557924422,9227402040,823184191213777,77,1073⟩,
 ⟨[s0,s10,s1,s2],5,7,8,10,1,2,875824637573020,10935726920,975799796419439,87,1053⟩
]
theorem nBatch_64_ok : nBatch_64.all NormalEntry.ok = true := by decide +kernel
def nBatch_65 : List NormalEntry := [
 ⟨[s0,s10,s1,s2],6,6,1,1,1,2,1027340268007741,12784881360,1144942479622020,98,1043⟩,
 ⟨[s0,s10,s1,s2,s4],2,14,8,10,1,2,794980585622359,13001793554,845968608265680,40,522⟩,
 ⟨[s0,s10,s1,s2,s4],3,10,8,10,1,2,950753806943998,14611064174,1016445313217727,47,492⟩,
 ⟨[s0,s10,s1,s2,s4],4,9,8,10,1,2,1212245409447818,17554414655,1295586369749788,54,485⟩,
 ⟨[s0,s10,s1,s2,s4],5,7,8,10,1,2,1383136757182488,20053071849,1483121033373836,62,470⟩,
 ⟨[s0,s10,s1,s2,s4],6,6,1,1,1,2,1591982987627818,22996422330,1709595410783067,69,463⟩,
 ⟨[s12,s13,s1,s2],2,14,8,10,1,1,678002050970417,9608300780,760069425660204,57,1124⟩,
 ⟨[s12,s13,s1,s2],3,10,8,10,1,1,878740713291276,12031701700,985709946712151,67,1084⟩,
 ⟨[s12,s13,s1,s2],4,9,8,10,1,1,1146130354182135,15104397930,1282404135165330,77,1073⟩,
 ⟨[s12,s13,s1,s2],5,7,8,10,1,1,1358926246272715,17960662390,1523012863868234,87,1053⟩,
 ⟨[s12,s13,s1,s2],6,6,8,10,1,1,1599318094297008,21033358620,1792687952390507,98,1043⟩,
 ⟨[s0,s13,s1,s2],2,14,8,10,1,2,425453387989270,5951581840,476434360420877,57,1124⟩,
 ⟨[s0,s13,s1,s2],3,10,8,10,1,2,548718750785666,7378247600,614403024242821,67,1084⟩,
 ⟨[s0,s13,s1,s2],4,9,8,10,1,2,717551901183155,9227402040,800884534472510,77,1073⟩,
 ⟨[s0,s13,s1,s2],5,7,8,10,1,2,846603746437169,10935726920,946578905283588,87,1053⟩,
 ⟨[s0,s13,s1,s2],6,6,8,10,1,2,993391417037617,12784881360,1110993628651896,98,1043⟩,
 ⟨[s0,s13,s1,s2,s4],2,14,8,10,1,2,787274289872082,13001793554,838262312515403,40,522⟩,
 ⟨[s0,s13,s1,s2,s4],3,10,8,10,1,2,936081266127399,14611064174,1001772772401128,47,492⟩,
 ⟨[s0,s13,s1,s2,s4],4,9,8,10,1,2,1189945752706551,17554414655,1273286713008521,54,485⟩,
 ⟨[s0,s13,s1,s2,s4],5,7,8,10,1,2,1353915866046637,20053071849,1453900142237985,62,470⟩,
 ⟨[s0,s13,s1,s2,s4],6,6,8,10,1,2,1558034136657695,22996422330,1675646559812944,69,463⟩,
 ⟨[s9,s10,s13,s1,s2],2,14,8,10,1,1,485308178393706,7144209100,546436767517163,57,1124⟩,
 ⟨[s9,s10,s13,s1,s2],3,10,8,10,1,1,629346182128942,8890086500,708446895151992,67,1084⟩,
 ⟨[s9,s10,s13,s1,s2],4,9,8,10,1,1,823651058909775,11134025850,924161223404120,77,1073⟩,
 ⟨[s9,s10,s13,s1,s2],5,7,8,10,1,1,975419430348060,13211944550,1096169122450214,87,1053⟩,
 ⟨[s9,s10,s13,s1,s2],6,6,8,10,1,1,1146465706963851,15455883900,1288603543472960,98,1043⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,14,8,10,1,1,847129080276518,15637773844,908266162964719,40,522⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,10,8,10,1,1,1016708697470676,17617524870,1095818137932096,47,492⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,9,8,10,1,1,1296044910433171,21189767504,1396565130669170,54,485⟩,
 ⟨[s9,s10,s13,s1,s2,s5],5,7,8,10,1,1,1482731549957528,24231179602,1603492261294734,62,470⟩,
 ⟨[s9,s10,s13,s1,s2,s5],6,6,8,10,1,1,1711108426583929,27803422236,1853258610631374,69,463⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,14,8,10,1,1,847129080276518,15637773844,908266162964719,40,522⟩
]
theorem nBatch_65_ok : nBatch_65.all NormalEntry.ok = true := by decide +kernel
def nBatch_66 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s4],3,10,8,10,1,1,1016708697470676,17617524870,1095818137932096,47,492⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,9,8,10,1,1,1296044910433171,21189767504,1396565130669170,54,485⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,7,8,10,1,1,1482731549957528,24231179602,1603492261294734,62,470⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,6,8,10,1,1,1711108426583929,27803422236,1853258610631374,69,463⟩,
 ⟨[s0,s17,s18,s19,s20,s21,s22],4,14,6,10,0,1,13155965963523039,42295284968,13244296210730182,267,6381⟩,
 ⟨[s0,s23,s24,s25,s26,s27,s28,s29],4,15,6,10,0,1,14628566563847071,57855079518,14717905280055736,237,4957⟩,
 ⟨[s0,s30,s31,s32,s33,s34,s35,s36],5,9,1,1,0,1,4276042292348759,30954268441,4378031810976379,196,2342⟩,
 ⟨[s37,s38,s39,s40,s41,s42,s43],6,8,8,10,1,2,2116055488613459,19522710688,2283071258893165,227,1557⟩,
 ⟨[s37,s38,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,2,3997487349216307,52805114128,4164536401899453,207,1455⟩,
 ⟨[s0,s38,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,0,1,3654058009744650,37843575016,3773688144118001,207,1455⟩,
 ⟨[s46,s47,s48,s49,s50,s51],2,41,6,10,1,4,10974611725519616,50225688794,11267239906021501,308,4418⟩,
 ⟨[s0,s47,s48,s49,s50,s51],2,41,6,10,0,1,6755804901057799,16483669448,6833374837870386,308,4418⟩,
 ⟨[s0,s14],2,44,6,10,0,1,4352808503626303,10678014432,4433325793927582,130,3990⟩,
 ⟨[s52,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,3081718774971775,20691980586,3222583423979181,131,1874⟩,
 ⟨[s0,s53,s54,s55,s56,s57,s58],2,51,6,10,0,1,2684216756650407,17056660536,2771631130266442,131,1874⟩,
 ⟨[s52,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,5194558846550150,34881849327,5335437685426297,120,1725⟩,
 ⟨[s0,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,0,1,4797056828228782,33133825207,4884487279009488,120,1725⟩,
 ⟨[s61,s62,s63,s64,s65,s66,s67],2,54,6,10,1,4,2967571579846167,16817218992,3078555588435229,131,1902⟩,
 ⟨[s0,s62,s63,s64,s65,s66,s67],2,54,6,10,0,1,2858783164643597,17825877744,2949151466620548,131,1902⟩,
 ⟨[s61,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,4,5168645789416152,27779597184,5279640760383406,120,1745⟩,
 ⟨[s0,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,0,1,5059857374213582,33871296448,5150241721609237,120,1745⟩,
 ⟨[s0,s70],3,25,6,10,0,1,9811692964938886,22677313234,9892222254373235,659,11228⟩,
 ⟨[s0,s71],3,26,6,10,0,1,4634755131163003,10016617376,4716260407695598,659,11328⟩,
 ⟨[s0,s71],3,27,6,10,0,1,4763032136969344,10172258352,4845526216937019,659,11428⟩,
 ⟨[s0,s72,s73,s74,s75,s76,s77],3,28,6,10,0,1,10401216957201417,18727988544,10484708240693388,659,9566⟩,
 ⟨[s0,s78,s79,s80,s81,s82],3,30,6,10,0,1,12903499591353165,26109353940,12988975551798740,463,7209⟩,
 ⟨[s83,s84,s85,s86,s87,s88],3,31,6,10,1,4,13410087806513200,68055783392,13757929767385219,363,4882⟩,
 ⟨[s0,s84,s85,s86,s87,s88,s89],3,31,6,10,0,1,10938850016680102,29915739885,11025318431305726,363,4641⟩,
 ⟨[s90,s91,s92,s93,s94,s95,s96],3,32,6,10,1,4,12797153994107880,83597033477,13106528807137517,308,4009⟩,
 ⟨[s0,s91,s92,s93,s94,s95,s96],3,32,6,10,0,1,8349683982224036,26025473656,8437137154377535,308,4009⟩,
 ⟨[s97,s98,s99,s100,s101,s102],3,34,6,10,1,4,9144834290266408,45266893624,9444431313987110,308,3700⟩,
 ⟨[s0,s98,s99,s100,s101,s102],3,34,6,10,0,1,5164350385720632,15307068448,5253770135057131,308,3700⟩
]
theorem nBatch_66_ok : nBatch_66.all NormalEntry.ok = true := by decide +kernel
def nBatch_67 : List NormalEntry := [
 ⟨[s103,s104,s105,s106,s107,s108],3,39,6,10,1,4,6277836743036109,34624927620,6523105025564611,231,3094⟩,
 ⟨[s0,s104,s105,s106,s107,s108],3,39,6,10,0,1,3995590447468149,15022805160,4089953151511880,231,3094⟩,
 ⟨[s109,s110,s111,s112,s113,s114],3,42,6,10,0,1,3104332234013127,20407997184,3257495036639144,165,2029⟩,
 ⟨[s109,s110,s111,s112,s113,s114,s115],3,42,6,10,0,1,3555195063314188,23120530644,3708360578473665,155,1942⟩,
 ⟨[s0,s110,s111,s112,s113,s114,s115],3,42,6,10,0,1,2993760831770072,16738992912,3091091195383867,155,1942⟩,
 ⟨[s109,s110,s111,s112,s113,s114,s115,s116],3,42,6,10,0,1,4499447478403262,30197775780,4652620070807875,149,1900⟩,
 ⟨[s0,s110,s111,s112,s113,s114,s115,s116],3,42,6,10,0,1,3938013246859146,22637598570,4035349509078599,149,1900⟩,
 ⟨[s117,s118,s119,s120,s121,s122,s123],3,44,6,10,1,2,3159523625609758,21025341092,3304387943949957,155,1799⟩,
 ⟨[s0,s118,s119,s120,s121,s122,s123],3,44,6,10,0,1,2749518184253708,17251804384,2848826356267183,155,1799⟩,
 ⟨[s117,s118,s119,s120,s121,s122,s123,s124,s125],3,44,6,10,1,2,5405205496669459,38377161738,5550087166830304,141,1670⟩,
 ⟨[s0,s118,s119,s120,s121,s122,s123,s124,s125],3,44,6,10,0,1,4995200055313409,34048765288,5094525024287788,141,1670⟩,
 ⟨[s126,s127,s128,s129,s130,s131],3,48,6,10,1,2,2943348800545568,19393788960,3093602174614219,165,1945⟩,
 ⟨[s126,s127,s128,s129,s130,s131,s132],3,48,6,10,1,2,3383165310534490,21642201360,3533420933015541,155,1839⟩,
 ⟨[s0,s127,s128,s129,s130,s131,s132],3,48,6,10,0,1,2979454968120383,18277427328,3082718756933218,155,1839⟩,
 ⟨[s126,s127,s128,s129,s130,s131,s132,s133,s134],3,48,6,10,1,2,5733190688618294,37297314582,5883461966212567,141,1696⟩,
 ⟨[s0,s127,s128,s129,s130,s131,s132,s133,s134],3,48,6,10,0,1,5329480346204187,34914692304,5432760772281998,141,1696⟩,
 ⟨[s135,s136,s137,s138,s139,s140],3,52,6,10,0,1,2796380643935707,15708689632,2916310380307004,165,1978⟩,
 ⟨[s135,s136,s137,s138,s139,s140,s141],3,52,6,10,0,1,3276185429836113,17666355212,3396117123872990,155,1867⟩,
 ⟨[s0,s136,s137,s138,s139,s140,s141],3,52,6,10,0,1,3198985417730304,19303050272,3306204823342499,155,1867⟩,
 ⟨[s135,s136,s137,s138,s139,s140,s141,s142,s143],3,52,6,10,0,1,5692085158766090,28997726039,5812028184173794,141,1714⟩,
 ⟨[s0,s136,s137,s138,s139,s140,s141,s142,s143],3,52,6,10,0,1,5614885146660281,35479475924,5722120728698128,141,1714⟩,
 ⟨[s0,s144,s145,s146,s147,s148],4,19,6,10,0,1,6543192920921907,20384504369,6636465803383311,267,5199⟩,
 ⟨[s149,s150,s151,s152,s153,s154,s155],4,25,8,10,1,2,13186039911947749,113810870017,13550048552706180,237,4223⟩,
 ⟨[s0,s150,s151,s152,s153,s154,s155],4,25,6,10,0,1,8411683266832679,30653981664,8510923874013210,237,4223⟩,
 ⟨[s156,s157,s158,s159,s160,s161],4,30,8,10,1,2,6532429106283521,37000793700,6795335621865724,264,3197⟩,
 ⟨[s0,s157,s158,s159,s160,s161],4,30,6,10,0,1,4189810787276160,14923669200,4294000210179087,264,3197⟩,
 ⟨[s0,s157,s158,s159,s160,s161,s162],4,30,6,10,0,1,5703211348071150,22220936614,5807408068241491,237,3015⟩,
 ⟨[s163,s164,s165,s166,s167,s168],4,33,6,10,1,4,4043918669803473,26487858528,4244235824362259,190,2351⟩,
 ⟨[s0,s164,s165,s166,s167,s168],4,33,6,10,0,1,2936052693541501,14418118368,3043220338514512,190,2351⟩,
 ⟨[s0,s164,s165,s166,s167,s168,s169],4,33,6,10,0,1,3589644594198667,16976129185,3696814797182495,179,2274⟩,
 ⟨[s163,s164,s165,s166,s167,s168],4,36,6,10,1,4,4360813776449168,27665640576,4567843834101616,190,2427⟩,
 ⟨[s0,s164,s165,s166,s167,s168],4,36,6,10,0,1,3176808704034942,15005225856,3286955663736357,190,2427⟩
]
theorem nBatch_67_ok : nBatch_67.all NormalEntry.ok = true := by decide +kernel
def nBatch_68 : List NormalEntry := [
 ⟨[s163,s164,s165,s166,s167,s168],4,37,6,10,1,4,4468289590642353,28058234592,4677557282659355,190,2453⟩,
 ⟨[s170,s171,s172,s173,s174,s175,s176],4,43,6,10,1,2,3847523162696691,27558481126,4021288524327147,179,1847⟩,
 ⟨[s0,s171,s172,s173,s174,s175,s176],4,43,6,10,0,1,3257586177179476,18985382648,3374687481486487,179,1847⟩,
 ⟨[s170,s171,s172,s173,s174,s175,s176,s177,s178],4,43,6,10,1,2,6629425871438805,55140140339,6803218814728474,163,1718⟩,
 ⟨[s0,s171,s172,s173,s174,s175,s176,s177,s178],4,43,6,10,0,1,6039488885921591,38308198633,6156609513044587,163,1718⟩,
 ⟨[s179,s180,s181,s182,s183,s184,s185],4,50,6,10,0,1,3652222948335316,19216714200,3784703922934300,179,1859⟩,
 ⟨[s0,s180,s181,s182,s183,s184,s185],4,50,6,10,0,1,3574030895487832,20780222800,3698084359083799,179,1859⟩,
 ⟨[s179,s180,s181,s182,s183,s184,s185,s186,s187],4,50,6,10,0,1,6385237253515768,32384187222,6517731395587774,163,1709⟩,
 ⟨[s0,s180,s181,s182,s183,s184,s185,s186,s187],4,50,6,10,0,1,6307045200668284,37909693498,6431115793734949,163,1709⟩,
 ⟨[s188,s30,s31,s32,s33,s34],5,12,8,10,1,2,4098379539304746,31679367840,4367334070109089,216,2593⟩,
 ⟨[s0,s30,s31,s32,s33,s34,s35,s36],5,12,1,1,0,1,4851894149210024,32545245268,4956876770673991,196,2411⟩,
 ⟨[s189,s190,s191,s192,s193,s194],5,16,8,10,1,2,3712065456743655,28679339808,3949516623636034,216,2352⟩,
 ⟨[s0,s190,s191,s192,s193,s194,s195,s196],5,16,8,10,0,1,4562750162175683,30080842808,4671719001716550,196,2183⟩,
 ⟨[s189,s190,s191,s192,s193,s194],5,24,8,10,1,2,4596690141365763,31727879712,4847337691195846,216,2555⟩,
 ⟨[s0,s190,s191,s192,s193,s194],5,24,8,10,0,1,3142708332194412,14646779904,3259639102631095,216,2555⟩,
 ⟨[s197,s198,s199,s200,s201,s202,s203],5,29,6,10,1,4,3635018572514041,24678693059,3809997687556772,203,1860⟩,
 ⟨[s0,s198,s199,s200,s201,s202,s203],5,29,8,10,0,1,3100010737936420,17385686344,3221930100378743,203,1860⟩,
 ⟨[s0,s198,s199,s200,s201,s202,s203,s204],5,29,8,10,0,1,4286909073144842,25567629948,4408836617530769,196,1803⟩,
 ⟨[s205,s206,s207,s208,s209,s210,s211],5,34,6,10,1,4,3450976366117174,21986770450,3605881534598309,203,1760⟩,
 ⟨[s0,s206,s207,s208,s209,s210,s211],5,34,6,10,0,1,3152137922065987,18667715024,3279044419636190,203,1760⟩,
 ⟨[s0,s206,s207,s208,s209,s210,s211,s212],5,34,6,10,0,1,4164940650836842,24005849414,4291852486541435,196,1703⟩,
 ⟨[s213,s214,s215,s216,s217,s218,s219],5,42,6,10,0,1,3712006262630604,20899943532,3858615504126745,203,1792⟩,
 ⟨[s0,s220,s221,s8],5,42,6,10,0,1,5936360519019624,18960862416,6071244674695939,119,1420⟩,
 ⟨[s222,s223,s224,s225,s226,s227,s228],6,24,8,10,1,2,3826764367122142,24732959592,4013605179079812,227,1881⟩,
 ⟨[s0,s223,s224,s225,s226,s227,s228],6,24,8,10,0,1,3343636852369592,18093641664,3479270149332919,227,1881⟩,
 ⟨[s0,s229,s230,s231,s232,s233],2,68,6,10,0,1,3219157606040419,17287737728,3323306779214658,140,2339⟩,
 ⟨[s0,s229,s230,s231,s232,s233,s234,s235,s236],2,68,6,10,0,1,7082490751791590,40714292608,7186663351520709,120,2020⟩,
 ⟨[s0,s237,s238,s239,s240,s241],3,66,6,10,0,1,3593784176194712,18886316736,3714844234190827,165,2290⟩,
 ⟨[s0,s237,s238,s239,s240,s241,s242,s243,s244],3,66,6,10,0,1,7677127356341900,41954551728,7798210482573007,141,1978⟩,
 ⟨[s245,s246,s247,s248,s249,s250],4,62,6,10,0,1,3971606097497312,18280615360,4114432846443340,190,2190⟩,
 ⟨[s245,s246,s247,s248,s249,s250,s251],4,62,6,10,0,1,4562154015916636,20346111260,4704982830358564,179,2066⟩,
 ⟨[s0,s246,s247,s248,s249,s250,s251],4,62,6,10,0,1,4519895034098816,23857091632,4655866485047279,179,2066⟩
]
theorem nBatch_68_ok : nBatch_68.all NormalEntry.ok = true := by decide +kernel
def nBatch_69 : List NormalEntry := [
 ⟨[s245,s246,s247,s248,s249,s250,s251,s252,s253],4,62,6,10,0,1,7904682749224081,31395796160,8047522613350909,163,1891⟩,
 ⟨[s0,s246,s247,s248,s249,s250,s251,s252,s253],4,62,6,10,0,1,7862423767406262,42103919704,7998413465182797,163,1891⟩,
 ⟨[s0,s254,s255,s256,s257,s258,s259],5,51,6,10,0,1,4092411045897584,23026612536,4236273802902579,203,1860⟩,
 ⟨[s0,s220,s221,s8],5,51,6,10,0,1,7141891183495517,20891778648,7285751805666624,119,1547⟩,
 ⟨[s0,s260,s261,s262,s263,s264,s265],6,32,6,10,0,1,3330130047716599,20144887552,3473776852187478,227,1656⟩,
 ⟨[s0,s260,s261,s262,s263,s264,s265,s266,s267],6,32,6,10,0,1,6103996285667226,40117524928,6247663062775481,207,1530⟩,
 ⟨[s268,s269,s270,s271,s272,s273,s274,s275,s276],7,8,8,10,1,2,3334638853644095,38828687956,3485812951184270,228,1211⟩,
 ⟨[s0,s269,s270,s271,s272,s273,s274,s275,s276],7,8,8,10,1,2,3216633567703545,35610542464,3354892366103340,228,1211⟩,
 ⟨[s0,s14,s5],2,44,6,10,0,1,7653278480369084,26342592164,7733811435248095,40,741⟩,
 ⟨[s0,s14,s5],2,48,6,10,0,1,8430553434368677,28121365312,8515025713545780,40,771⟩,
 ⟨[s0,s14,s5],2,51,6,10,0,1,9030211927728480,29455445173,9117638700129152,40,793⟩,
 ⟨[s0,s5],3,25,6,10,0,1,12123633135951416,21281463479,12204161029536010,47,602⟩,
 ⟨[s0,s5],3,26,6,10,0,1,12558551048866937,21726156766,12640068034938922,47,610⟩,
 ⟨[s0,s5],3,27,6,10,0,1,12997743763438154,22170850053,13080249841997530,47,617⟩,
 ⟨[s0,s5],3,28,6,10,0,1,13441211279665066,22615543340,13524706450711833,47,624⟩,
 ⟨[s0,s5],3,30,6,10,0,1,14340971522282842,23504929914,14426444878304391,47,639⟩,
 ⟨[s0,s5],3,31,6,10,0,1,14797263448963027,23949623201,14883725897471967,47,646⟩,
 ⟨[s0,s5],3,32,6,10,0,1,15257830177298907,24394316488,15345281718295238,47,654⟩,
 ⟨[s0,s5],3,34,6,10,0,1,16191788866079356,25283703062,16281218592050469,47,668⟩,
 ⟨[s0,s5],3,39,6,10,0,1,18601493431154598,27507169497,18695868619562666,47,705⟩,
 ⟨[s0,s14,s5],3,42,6,10,0,1,9616418754907000,28841249358,9713761220777241,47,727⟩,
 ⟨[s0,s14,s5],3,44,6,10,0,1,10069761614541090,29730635932,10169082265386113,47,741⟩,
 ⟨[s0,s14,s5],3,48,6,10,0,1,10995535943080155,31509409080,11098812963874742,47,771⟩,
 ⟨[s0,s14,s5],3,52,6,10,0,1,11946761221721457,33288182228,12053994612465608,47,800⟩,
 ⟨[s0,s14,s5],5,29,6,10,0,1,10544001715249909,29836324163,10665933528330051,62,632⟩,
 ⟨[s0,s14,s5],2,68,6,10,0,1,12698692455900186,37015231052,12802861356567749,40,917⟩,
 ⟨[s0,s14,s5],3,66,6,10,0,1,15476475706176653,39513888246,15597556391744278,47,903⟩,
 ⟨[s0,s14,s5],4,62,6,10,0,1,17520902887205786,41123158866,17656891604221483,54,873⟩,
 ⟨[s0,s14,s5],5,51,6,10,0,1,17059283082310605,39619576477,17203162432279541,62,793⟩,
 ⟨[s0,s14,s5],6,32,6,10,0,1,13358099361198077,34558447792,13501760579229196,69,654⟩,
 ⟨[s0,s14,s5],7,8,6,10,0,1,7203042856450876,27273852672,7341293318160879,76,478⟩,
 ⟨[s0,s14,s4],2,44,6,10,0,1,7653278480369084,26342592164,7733811435248095,40,741⟩
]
theorem nBatch_69_ok : nBatch_69.all NormalEntry.ok = true := by decide +kernel
def nBatch_70 : List NormalEntry := [
 ⟨[s0,s14,s4],2,48,6,10,0,1,8430553434368677,28121365312,8515025713545780,40,771⟩,
 ⟨[s0,s14,s4],2,51,6,10,0,1,9030211927728480,29455445173,9117638700129152,40,793⟩,
 ⟨[s0,s4],3,26,6,10,0,1,12558551048866937,21726156766,12640068034938922,47,610⟩,
 ⟨[s0,s4],3,30,6,10,0,1,14340971522282842,23504929914,14426444878304391,47,639⟩,
 ⟨[s0,s4],3,31,6,10,0,1,14797263448963027,23949623201,14883725897471967,47,646⟩,
 ⟨[s0,s4],3,32,6,10,0,1,15257830177298907,24394316488,15345281718295238,47,654⟩,
 ⟨[s0,s4],3,34,6,10,0,1,16191788866079356,25283703062,16281218592050469,47,668⟩,
 ⟨[s0,s4],3,39,6,10,0,1,18601493431154598,27507169497,18695868619562666,47,705⟩,
 ⟨[s0,s14,s4],3,42,6,10,0,1,9616418754907000,28841249358,9713761220777241,47,727⟩,
 ⟨[s0,s14,s4],3,44,6,10,0,1,10069761614541090,29730635932,10169082265386113,47,741⟩,
 ⟨[s0,s14,s4],3,48,6,10,0,1,10995535943080155,31509409080,11098812963874742,47,771⟩,
 ⟨[s0,s14,s4],3,52,6,10,0,1,11946761221721457,33288182228,12053994612465608,47,800⟩,
 ⟨[s0,s14,s4],5,29,6,10,0,1,10544001715249909,29836324163,10665933528330051,62,632⟩,
 ⟨[s0,s14,s4],2,68,6,10,0,1,12698692455900186,37015231052,12802861356567749,40,917⟩,
 ⟨[s0,s14,s4],3,66,6,10,0,1,15476475706176653,39513888246,15597556391744278,47,903⟩,
 ⟨[s0,s14,s4],4,62,6,10,0,1,17520902887205786,41123158866,17656891604221483,54,873⟩,
 ⟨[s0,s14,s4],5,51,6,10,0,1,17059283082310605,39619576477,17203162432279541,62,793⟩,
 ⟨[s0,s14,s4],6,32,6,10,0,1,13358099361198077,34558447792,13501760579229196,69,654⟩,
 ⟨[s0,s14,s4],7,8,6,10,0,1,7203042856450876,27273852672,7341293318160879,76,478⟩,
 ⟨[s9,s10,s30,s31,s32,s33,s34,s35,s36],5,9,8,10,1,2,4154727913908655,37379724316,4277824243824775,196,2342⟩,
 ⟨[s9,s10,s38,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,2,3756606357564203,45732292892,3901105463342240,207,1455⟩,
 ⟨[s9,s10,s47,s48,s49,s50,s51],2,41,6,10,1,2,4441855099293946,19776722870,4534004491950565,217,4418⟩,
 ⟨[s9,s10,s14],2,44,6,10,1,2,2276907508388554,12732223080,2372495208880871,130,3990⟩,
 ⟨[s9,s10,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,2745276417396993,20425338090,2848910966453792,131,1874⟩,
 ⟨[s9,s10,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,4858116488975368,39826948360,4961770439642437,120,1725⟩,
 ⟨[s9,s10,s62,s63,s64,s65,s66,s67],2,54,6,10,1,2,2922954255231466,21343303860,3030035074589523,131,1902⟩,
 ⟨[s9,s10,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,2,5124028464801451,40725498760,5231128666354408,120,1745⟩,
 ⟨[s9,s10],3,30,6,10,1,2,2337578100443844,12210499500,2439736377707174,256,4693⟩,
 ⟨[s9,s10],3,31,6,10,1,2,2393843747311489,12376520150,2497154902786833,256,4732⟩,
 ⟨[s9,s10,s91,s92,s93,s94,s95,s96],3,32,6,10,1,2,6864181485589857,31264244026,6968664240980441,256,4009⟩,
 ⟨[s9,s10,s98,s99,s100,s101,s102],3,34,6,10,1,2,4017528194596550,18383518120,4124303493643956,256,3700⟩,
 ⟨[s9,s10,s104,s105,s106,s107,s108],3,39,6,10,1,2,3477562479867447,18016611150,3590100972964703,231,3094⟩
]
theorem nBatch_70_ok : nBatch_70.all NormalEntry.ok = true := by decide +kernel
def nBatch_71 : List NormalEntry := [
 ⟨[s9,s10,s110,s111,s112,s113,s114,s115],3,42,6,10,1,2,2884892939722465,20081400780,3000891634183443,155,1942⟩,
 ⟨[s9,s10,s110,s111,s112,s113,s114,s115,s116],3,42,6,10,1,2,3829145354811539,27196163694,3945151164035431,149,1900⟩,
 ⟨[s9,s10,s118,s119,s120,s121,s122,s123],3,44,6,10,1,2,2825921939042549,20693377960,2944226669863435,155,1799⟩,
 ⟨[s9,s10,s118,s119,s120,s121,s122,s123,s124,s125],3,44,6,10,1,2,5071603810102250,40935126164,5189928782671340,141,1670⟩,
 ⟨[s9,s10,s127,s128,s129,s130,s131,s132],3,48,6,10,1,2,3064775014776360,21917332320,3187691818317062,155,1839⟩,
 ⟨[s9,s10,s14,s277],3,48,6,10,1,2,8466203810149392,37286297826,8589135982655600,116,1538⟩,
 ⟨[s9,s10],4,19,6,10,1,2,2311456891680475,12794232350,2423538452423640,295,4264⟩,
 ⟨[s9,s10,s150,s151,s152,s153,s154,s155],4,25,6,10,1,2,7038700332254544,36848714710,7157747789105461,237,4223⟩,
 ⟨[s9,s10,s157,s158,s159,s160,s161],4,30,6,10,1,2,3683961184720652,17937325500,3808774598203519,264,3197⟩,
 ⟨[s9,s10,s157,s158,s159,s160,s161,s162],4,30,6,10,1,2,5197361745515643,26712050620,5322183933723630,237,3015⟩,
 ⟨[s9,s10,s164,s165,s166,s167,s168],4,33,6,10,1,2,2765937958810028,17311489920,2894221667270011,190,2351⟩,
 ⟨[s9,s10,s164,s165,s166,s167,s168,s169],4,33,6,10,1,2,3419529859467194,20402088814,3547816658526071,179,2274⟩,
 ⟨[s9,s10,s164,s165,s166,s167,s168],4,36,6,10,1,2,2976074412898049,18008912640,3107829739593448,190,2427⟩,
 ⟨[s9,s10,s171,s172,s173,s174,s175,s176],4,43,6,10,1,2,3341142048398872,22797349370,3481000978760625,179,1847⟩,
 ⟨[s9,s10,s171,s172,s173,s174,s175,s176,s177,s178],4,43,6,10,1,2,6123044757140987,46071532244,6262926961685614,163,1718⟩,
 ⟨[s9,s10,s30,s31,s32,s33,s34,s35,s36],5,12,8,10,1,2,4698163624254471,39270707038,4824745550204613,196,2411⟩,
 ⟨[s9,s10,s190,s191,s192,s193,s194,s195,s196],5,16,8,10,1,2,4480254687825460,36267117190,4611478550254154,196,2183⟩,
 ⟨[s9,s10,s190,s191,s192,s193,s194],5,24,6,10,1,2,2992169764640112,17629181760,3132664869270176,216,2555⟩,
 ⟨[s9,s10,s198,s199,s200,s201,s202,s203],5,29,6,10,1,2,3154608312504325,20923469110,3300912886507239,203,1860⟩,
 ⟨[s9,s10,s198,s199,s200,s201,s202,s203,s204],5,29,6,10,1,2,4341506647712748,30779667534,4487821077914086,196,1803⟩,
 ⟨[s9,s10,s206,s207,s208,s209,s210,s211],5,34,6,10,1,2,3248736041026192,22453412060,3400848320057556,203,1760⟩,
 ⟨[s9,s10,s206,s207,s208,s209,s210,s211,s212],5,34,6,10,1,2,4261538769797047,28897273078,4413657492689429,196,1703⟩,
 ⟨[s9,s10,s220,s221,s8],5,42,6,10,1,2,4813583856792331,22772184540,4974986334732975,119,1420⟩,
 ⟨[s9,s10,s223,s224,s225,s226,s227,s228],6,24,6,10,1,2,3403576954360656,21803486160,3566700074211449,227,1881⟩,
 ⟨[s278,s229,s230,s231,s232,s233],2,66,6,10,0,1,3236756888099902,17048869056,3365391900471176,140,2289⟩,
 ⟨[s9,s10,s229,s230,s231,s232,s233],2,66,6,10,1,2,3130466781916087,20163219840,3251327830532076,140,2289⟩,
 ⟨[s278,s229,s230,s231,s232,s233,s234,s235,s236],2,66,6,10,0,1,6907733360691848,30733923336,7036382058117402,120,1977⟩,
 ⟨[s9,s10,s229,s230,s231,s232,s233,s234,s235,s236],2,66,6,10,1,2,6801443254508033,47677453464,6922331817357646,120,1977⟩,
 ⟨[s279,s237,s238,s239,s240,s241],3,64,6,10,0,1,3551919769662552,17680526656,3687761462840683,165,2240⟩,
 ⟨[s9,s10,s237,s238,s239,s240,s241],3,64,6,10,1,2,3538273643365654,22108231360,3679634032867220,165,2240⟩,
 ⟨[s279,s237,s238,s239,s240,s241,s242,s243,s244],3,64,6,10,0,1,7427996993757644,31116003824,7563852122412943,141,1934⟩,
 ⟨[s9,s10,s237,s238,s239,s240,s241,s242,s243,s244],3,64,6,10,1,2,7414350867460746,49188243728,7555738336974680,141,1934⟩
]
theorem nBatch_71_ok : nBatch_71.all NormalEntry.ok = true := by decide +kernel
def nBatch_72 : List NormalEntry := [
 ⟨[s280,s254,s255,s256,s257,s258,s259],5,49,6,10,0,1,3910579345139500,19321107867,4049032794237263,203,1813⟩,
 ⟨[s280,s254,s255,s256,s257,s258,s259,s281,s282],5,49,6,10,0,1,6790395018258697,31065929154,6928860212177747,185,1663⟩,
 ⟨[s9,s10,s220,s221,s8],5,49,6,10,1,2,5543086564363472,24559248630,5712619474487906,119,1518⟩,
 ⟨[s283,s260,s261,s262,s263,s264,s265],6,31,6,10,0,1,3379267956954054,20146199813,3529353757541696,227,1632⟩,
 ⟨[s283,s260,s261,s262,s263,s264,s265,s266,s267],6,31,6,10,0,1,6057603878285418,39457189382,6207708989862629,207,1509⟩,
 ⟨[s9,s10,s14,s5],2,44,6,10,1,2,5577377485131335,31562689924,5672984016090496,40,741⟩,
 ⟨[s9,s10,s14,s5],2,48,6,10,1,2,6145686086472137,33686012068,6245888543867426,40,771⟩,
 ⟨[s9,s10,s14,s5],2,51,6,10,1,2,6584354687273203,35278503676,6688004089495588,40,793⟩,
 ⟨[s9,s10,s5],3,30,6,10,1,2,6107254019616240,28234135590,6209428320515660,47,639⟩,
 ⟨[s9,s10,s5],3,31,6,10,1,2,6296859365751847,28764966126,6400186909673167,47,646⟩,
 ⟨[s9,s10,s5],3,32,6,10,1,2,6488190780973965,29295796662,6592671567917185,47,654⟩,
 ⟨[s9,s10,s14,s5],3,44,6,10,1,2,7273589159461081,35665763094,7391908862667101,47,741⟩,
 ⟨[s9,s10,s14,s5],3,48,6,10,1,2,7947292281712762,37789085238,8070224957006382,47,771⟩,
 ⟨[s9,s10,s5],4,30,6,10,1,2,7648657314781942,32337208760,7773485128148069,54,639⟩,
 ⟨[s9,s10,s7,s5],4,43,6,10,1,2,6883186445699739,39238005728,7023061816717850,54,734⟩,
 ⟨[s9,s10,s3,s5],4,50,6,10,1,2,7386031741136384,42953819480,7534009643197871,54,785⟩,
 ⟨[s9,s10,s5],5,16,6,10,1,2,5829679158334565,29008654426,5960895762300495,62,536⟩,
 ⟨[s9,s10,s11,s5],5,29,6,10,1,2,6275361128586145,35909451394,6421680688571343,62,632⟩,
 ⟨[s9,s10,s11,s5],5,34,6,10,1,2,7144357204766143,38563604074,7296485593989521,62,668⟩,
 ⟨[s9,s10,s8,s5],5,42,6,10,1,2,7517058559483379,42810248362,7678481075487845,62,727⟩,
 ⟨[s9,s10,s14,s5],7,2,8,10,1,2,3705307495837365,29783173262,3865327763749197,76,434⟩,
 ⟨[s9,s10,s14,s5],2,66,6,10,1,2,8937602559535211,43240961716,9058486685893076,40,903⟩,
 ⟨[s9,s10,s14,s5],3,64,6,10,1,2,10831622270216904,46282373814,10973006833860924,47,888⟩,
 ⟨[s9,s10,s3,s5],4,62,6,10,1,2,9398728236523512,49323785912,9560596191802215,54,873⟩,
 ⟨[s9,s10,s8,s5],5,49,6,10,1,2,8713286781126162,46526062114,8882841658064080,62,778⟩,
 ⟨[s9,s10,s14,s5],6,31,6,10,1,2,9275978962811467,41074185636,9447279828371512,69,646⟩,
 ⟨[s9,s10,s14,s5],7,8,6,10,1,2,5053736734085447,32968156478,5220778734037511,76,478⟩,
 ⟨[s9,s10,s14,s4],2,44,6,10,1,2,5577377485131335,31562689924,5672984016090496,40,741⟩,
 ⟨[s9,s10,s14,s4],2,48,6,10,1,2,6145686086472137,33686012068,6245888543867426,40,771⟩,
 ⟨[s9,s10,s14,s4],2,51,6,10,1,2,6584354687273203,35278503676,6688004089495588,40,793⟩,
 ⟨[s9,s10,s4],3,30,6,10,1,2,6107254019616240,28234135590,6209428320515660,47,639⟩,
 ⟨[s9,s10,s4],3,31,6,10,1,2,6296859365751847,28764966126,6400186909673167,47,646⟩
]
theorem nBatch_72_ok : nBatch_72.all NormalEntry.ok = true := by decide +kernel
def nBatch_73 : List NormalEntry := [
 ⟨[s9,s10,s4],3,32,6,10,1,2,6488190780973965,29295796662,6592671567917185,47,654⟩,
 ⟨[s9,s10,s14,s4],3,44,6,10,1,2,7273589159461081,35665763094,7391908862667101,47,741⟩,
 ⟨[s9,s10,s14,s4],3,48,6,10,1,2,7947292281712762,37789085238,8070224957006382,47,771⟩,
 ⟨[s9,s10,s4],4,30,6,10,1,2,7648657314781942,32337208760,7773485128148069,54,639⟩,
 ⟨[s9,s10,s7,s4],4,43,6,10,1,2,6883186445699739,39238005728,7023061816717850,54,734⟩,
 ⟨[s9,s10,s3,s4],4,50,6,10,1,2,7386031741136384,42953819480,7534009643197871,54,785⟩,
 ⟨[s9,s10,s4],5,16,6,10,1,2,5829679158334565,29008654426,5960895762300495,62,536⟩,
 ⟨[s9,s10,s11,s4],5,29,6,10,1,2,6275361128586145,35909451394,6421680688571343,62,632⟩,
 ⟨[s9,s10,s11,s4],5,34,6,10,1,2,7144357204766143,38563604074,7296485593989521,62,668⟩,
 ⟨[s9,s10,s8,s4],5,42,6,10,1,2,7517058559483379,42810248362,7678481075487845,62,727⟩,
 ⟨[s9,s10,s14,s4],7,2,8,10,1,2,3705307495837365,29783173262,3865327763749197,76,434⟩,
 ⟨[s9,s10,s14,s4],2,66,6,10,1,2,8937602559535211,43240961716,9058486685893076,40,903⟩,
 ⟨[s9,s10,s14,s4],3,64,6,10,1,2,10831622270216904,46282373814,10973006833860924,47,888⟩,
 ⟨[s9,s10,s3,s4],4,62,6,10,1,2,9398728236523512,49323785912,9560596191802215,54,873⟩,
 ⟨[s9,s10,s8,s4],5,49,6,10,1,2,8713286781126162,46526062114,8882841658064080,62,778⟩,
 ⟨[s9,s10,s14,s4],6,31,6,10,1,2,9275978962811467,41074185636,9447279828371512,69,646⟩,
 ⟨[s9,s10,s14,s4],7,8,6,10,1,2,5053736734085447,32968156478,5220778734037511,76,478⟩,
 ⟨[s0,s10],2,15,8,10,1,2,929185168204846,6092411400,981150667847249,217,4108⟩,
 ⟨[s0,s10],2,24,8,10,1,2,1291182888318452,7359877440,1352009132858019,217,4459⟩,
 ⟨[s0,s10],3,15,8,10,1,2,1432071587941036,8082395400,1502699804516511,256,4108⟩,
 ⟨[s0,s10],3,19,8,10,1,2,1631515456658152,8645713640,1706098827728283,256,4264⟩,
 ⟨[s0,s10],4,14,8,10,1,2,1875458160349346,9931549840,1963756043821361,295,4069⟩,
 ⟨[s0,s10],4,15,8,10,1,2,1934958098529886,10072379400,2024249032038433,295,4108⟩,
 ⟨[s0,s10,s30,s31,s32,s33,s34,s35,s36],5,9,8,10,1,2,4021643835316196,30954268441,4123633353943816,196,2342⟩,
 ⟨[s0,s10,s38,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,2,3598913952916226,37843575016,3718544087289577,207,1455⟩,
 ⟨[s0,s10],2,30,8,10,1,2,1544428262284938,8204854800,1611161670089281,217,4693⟩,
 ⟨[s0,s10],2,35,8,10,1,2,1762746498421007,8909002600,1834402542279330,217,4888⟩,
 ⟨[s0,s10,s47,s48,s49,s50,s51],2,41,8,10,1,2,4312235951701225,16483669448,4389805888513812,217,4418⟩,
 ⟨[s0,s10,s14],2,44,8,10,1,2,2139231287024929,10678014432,2219748577326208,130,3990⟩,
 ⟨[s0,s10,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,2588387650404825,17056660536,2675802024020860,131,1874⟩,
 ⟨[s0,s10,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,4701227721983200,33133825207,4788658172763906,120,1725⟩,
 ⟨[s0,s10,s62,s63,s64,s65,s66,s67],2,54,6,10,1,2,2757429813521427,17825877744,2847798115498378,131,1902⟩
]
theorem nBatch_73_ok : nBatch_73.all NormalEntry.ok = true := by decide +kernel
def nBatch_74 : List NormalEntry := [
 ⟨[s0,s10,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,2,4958504023091412,33871296448,5048888370487067,120,1745⟩,
 ⟨[s0,s10],3,23,8,10,1,2,1835195239397655,9209031880,1913733764962442,256,4420⟩,
 ⟨[s0,s10],3,25,8,10,1,2,1938623643977179,9490691000,2019139746789294,256,4498⟩,
 ⟨[s0,s10],3,26,8,10,1,2,1990734917827001,9631520560,2072239809262780,256,4537⟩,
 ⟨[s0,s10],3,27,8,10,1,2,2043110936159545,9772350120,2125604616218988,256,4576⟩,
 ⟨[s0,s10],3,28,8,10,1,2,2095751698974810,9913179680,2179234167657917,256,4615⟩,
 ⟨[s0,s10],3,30,8,10,1,2,2201827550393036,10194838800,2287287596323471,256,4693⟩,
 ⟨[s0,s10],3,31,8,10,1,2,2255262546943821,10335668360,2341711381497920,256,4732⟩,
 ⟨[s0,s10,s91,s92,s93,s94,s95,s96],3,32,8,10,1,2,6722749764917690,26025473656,6810202937071189,256,4009⟩,
 ⟨[s0,s10,s98,s99,s100,s101,s102],3,34,8,10,1,2,3870335822179199,15307068448,3959755571515698,256,3700⟩,
 ⟨[s0,s10,s104,s105,s106,s107,s108],3,39,8,10,1,2,3315620755063360,15022805160,3409983459107091,231,3094⟩,
 ⟨[s0,s10,s110,s111,s112,s113,s114,s115],3,42,8,10,1,2,2713863163165360,16738992912,2811193526779155,155,1942⟩,
 ⟨[s0,s10,s110,s111,s112,s113,s114,s115,s116],3,42,8,10,1,2,3658115578254434,22637598570,3755451840473887,149,1900⟩,
 ⟨[s0,s10,s118,s119,s120,s121,s122,s123],3,44,8,10,1,2,2648536284268929,17251804384,2747844456282404,155,1799⟩,
 ⟨[s0,s10,s118,s119,s120,s121,s122,s123,s124,s125],3,44,8,10,1,2,4894218155328630,34048765288,4993543124303009,141,1670⟩,
 ⟨[s0,s10,s127,s128,s129,s130,s131,s132],3,48,6,10,1,2,2875208112818287,18277427328,2978471901631122,155,1839⟩,
 ⟨[s0,s10,s14,s277],3,48,6,10,1,2,8276636908191319,31039952808,8379913459529634,116,1538⟩,
 ⟨[s0,s10,s136,s137,s138,s139,s140,s141],3,52,6,10,1,2,3091464233900816,19303050272,3198683639513011,155,1867⟩,
 ⟨[s0,s10,s136,s137,s138,s139,s140,s141,s142,s143],3,52,6,10,1,2,5507363962830793,35479475924,5614599544868640,141,1714⟩,
 ⟨[s0,s10],4,19,8,10,1,2,2175605397965660,10635697640,2268868531620335,295,4264⟩,
 ⟨[s0,s10,s150,s151,s152,s153,s154,s155],4,25,8,10,1,2,6884577907845724,30653981664,6983818515026255,237,4223⟩,
 ⟨[s0,s10,s157,s158,s159,s160,s161],4,30,8,10,1,2,3514066560975398,14923669200,3618255983878325,264,3197⟩,
 ⟨[s0,s10,s157,s158,s159,s160,s161,s162],4,30,8,10,1,2,5027467121770389,22220936614,5131663841940730,237,3015⟩,
 ⟨[s0,s10,s164,s165,s166,s167,s168],4,33,8,10,1,2,2586341576423022,14418118368,2693509221396033,190,2351⟩,
 ⟨[s0,s10,s164,s165,s166,s167,s168,s169],4,33,8,10,1,2,3239933477080189,16976129185,3347103680064017,179,2274⟩,
 ⟨[s0,s10,s164,s165,s166,s167,s168],4,36,8,10,1,2,2786597440627581,15005225856,2896744400328996,190,2427⟩,
 ⟨[s0,s10,s14,s6],4,37,8,10,1,2,3912644421609501,16452628288,4023785737920320,158,1649⟩,
 ⟨[s0,s10,s171,s172,s173,s174,s175,s176],4,43,8,10,1,2,3127443718976595,18985382648,3244545023283606,179,1847⟩,
 ⟨[s0,s10,s171,s172,s173,s174,s175,s176,s177,s178],4,43,8,10,1,2,5909346427718710,38308198633,6026467054841706,163,1718⟩,
 ⟨[s0,s10,s180,s181,s182,s183,s184,s185],4,50,6,10,1,2,3453470191505742,20780222800,3577523655101709,179,1859⟩,
 ⟨[s0,s10,s180,s181,s182,s183,s184,s185,s186,s187],4,50,6,10,1,2,6186484496686194,37909693498,6310555089752859,163,1709⟩,
 ⟨[s0,s10,s30,s31,s32,s33,s34,s35,s36],5,12,6,10,1,2,4555474734566754,32545245268,4660457356030721,196,2411⟩
]
theorem nBatch_74_ok : nBatch_74.all NormalEntry.ok = true := by decide +kernel
def nBatch_75 : List NormalEntry := [
 ⟨[s0,s10,s190,s191,s192,s193,s194,s195,s196],5,16,8,10,1,2,4324491974711835,30080842808,4433460814252702,196,2183⟩,
 ⟨[s0,s10,s190,s191,s192,s193,s194],5,24,6,10,1,2,2809292389611443,14646779904,2926223160048126,216,2555⟩,
 ⟨[s0,s10,s198,s199,s200,s201,s202,s203],5,29,6,10,1,2,2954140949636578,17385686344,3076060312078901,203,1860⟩,
 ⟨[s0,s10,s198,s199,s200,s201,s202,s203,s204],5,29,6,10,1,2,4141039284845000,25567629948,4262966829230927,196,1803⟩,
 ⟨[s0,s10,s206,s207,s208,s209,s210,s211],5,34,8,10,1,2,3027808704022300,18667715024,3154715201592503,203,1760⟩,
 ⟨[s0,s10,s206,s207,s208,s209,s210,s211,s212],5,34,8,10,1,2,4040611432793155,24005849414,4167523268497748,196,1703⟩,
 ⟨[s0,s10,s220,s221,s8],5,42,6,10,1,2,4565058992370751,18960862416,4699943148047066,119,1420⟩,
 ⟨[s0,s10,s223,s224,s225,s226,s227,s228],6,24,6,10,1,2,3188810573972202,18093641664,3324443870935529,227,1881⟩,
 ⟨[s0,s10,s229,s230,s231,s232,s233],2,68,6,10,1,2,3051240538538671,17287737728,3155389711712910,140,2339⟩,
 ⟨[s0,s10,s229,s230,s231,s232,s233,s234,s235,s236],2,68,6,10,1,2,6914573684289842,40714292608,7018746284018961,120,2020⟩,
 ⟨[s0,s10,s237,s238,s239,s240,s241],3,66,6,10,1,2,3420904355831345,18886316736,3541964413827460,165,2290⟩,
 ⟨[s0,s10,s237,s238,s239,s240,s241,s242,s243,s244],3,66,6,10,1,2,7504247535978532,41954551728,7625330662209639,141,1978⟩,
 ⟨[s0,s10,s246,s247,s248,s249,s250,s251],4,64,6,10,1,2,4537044508450127,24369903104,4675002290624006,179,2114⟩,
 ⟨[s0,s10,s246,s247,s248,s249,s250,s251,s252,s253],4,64,6,10,1,2,8045799064320096,43168674176,8183775645265047,163,1935⟩,
 ⟨[s0,s10,s220,s221,s8],5,54,6,10,1,2,5785798032574038,21535417392,5932650810243409,119,1589⟩,
 ⟨[s0,s10,s260,s261,s262,s263,s264,s265],6,34,6,10,1,2,3396527747656292,20657699024,3542177929004059,227,1704⟩,
 ⟨[s0,s10,s260,s261,s262,s263,s264,s265,s266,s267],6,34,6,10,1,2,6364936091933792,41311467704,6510606927050239,207,1574⟩,
 ⟨[s0,s10,s269,s270,s271,s272,s273,s274,s275,s276],7,8,8,10,1,2,3189380114287195,35610542464,3327638912686990,228,1211⟩,
 ⟨[s0,s10,s5],2,15,8,10,1,2,2336870715372912,13446486841,2388843569090756,40,529⟩,
 ⟨[s0,s10,s5],2,24,8,10,1,2,3567227374727020,17448726424,3628063708115571,40,595⟩,
 ⟨[s0,s10,s5],3,15,8,10,1,2,3374625759021846,16834530609,3445262727732530,47,529⟩,
 ⟨[s0,s10,s5],3,19,8,10,1,2,4029590056592053,18613303757,4104183395252301,47,558⟩,
 ⟨[s0,s10,s5],4,14,8,10,1,2,4221605129946609,19777881090,4309912859749874,54,522⟩,
 ⟨[s0,s10,s5],4,15,8,10,1,2,4412380893523440,20222574377,4501681977226964,54,529⟩,
 ⟨[s0,s10,s5],2,30,8,10,1,2,4464244338946838,20116886146,4530989658782527,40,639⟩,
 ⟨[s0,s10,s5],2,35,8,10,1,2,5258678793952886,22340352581,5330348269161190,40,676⟩,
 ⟨[s0,s10,s5],2,41,8,10,1,2,6268304676996466,25008512303,6345883138651908,40,719⟩,
 ⟨[s0,s10,s14,s5],2,44,8,10,1,2,5439701263767710,26342592164,5520234218646721,40,741⟩,
 ⟨[s0,s10,s14,s5],2,48,6,10,1,2,5997254260617527,28121365312,6081726539794630,40,771⟩,
 ⟨[s0,s10,s14,s5],2,51,6,10,1,2,6427465920281035,29455445173,6514892692681707,40,793⟩,
 ⟨[s0,s10,s5],3,23,8,10,1,2,4711853556842511,20392076905,4790403265452323,47,588⟩,
 ⟨[s0,s10,s5],3,25,8,10,1,2,5063222664300154,21281463479,5143750557884748,47,602⟩
]
theorem nBatch_75_ok : nBatch_75.all NormalEntry.ok = true := by decide +kernel
def nBatch_76 : List NormalEntry := [
 ⟨[s0,s10,s5],3,26,8,10,1,2,5241466362487250,21726156766,5322983348559235,47,610⟩,
 ⟨[s0,s10,s5],3,27,8,10,1,2,5421416259773220,22170850053,5503922338332596,47,617⟩,
 ⟨[s0,s10,s5],3,28,8,10,1,2,5603072356158062,22615543340,5686567527204829,47,624⟩,
 ⟨[s0,s10,s5],3,30,8,10,1,2,5971503469565432,23504929914,6056976825586981,47,639⟩,
 ⟨[s0,s10,s5],3,31,8,10,1,2,6158278165384179,23949623201,6244740613893119,47,646⟩,
 ⟨[s0,s10,s5],3,32,8,10,1,2,6346759060301799,24394316488,6434210601298130,47,654⟩,
 ⟨[s0,s10,s5],3,34,8,10,1,2,6728839779323865,25283703062,6818269505294978,47,668⟩,
 ⟨[s0,s10,s5],3,39,8,10,1,2,7713899584646850,27507169497,7808274773054918,47,705⟩,
 ⟨[s0,s10,s14,s5],3,42,8,10,1,2,6772814865796540,28841249358,6870157331666781,47,727⟩,
 ⟨[s0,s10,s14,s5],3,44,8,10,1,2,7096401332579284,29730635932,7195721983424307,47,741⟩,
 ⟨[s0,s10,s14,s5],3,48,6,10,1,2,7757725379754688,31509409080,7861002400549275,47,771⟩,
 ⟨[s0,s10,s5],4,19,8,10,1,2,5192546278308362,22001347525,5285820777612922,54,558⟩,
 ⟨[s0,s10,s5],4,25,8,10,1,2,6413980536667501,24669507247,6513215159373615,54,602⟩,
 ⟨[s0,s10,s5],4,30,8,10,1,2,7478762691036688,26892973682,7582964083244097,54,639⟩,
 ⟨[s0,s10,s5],4,33,8,10,1,2,8138106161457131,28227053543,8245287615365317,54,661⟩,
 ⟨[s0,s10,s7,s5],4,43,8,10,1,2,6669959314584816,32673986413,6787074307495592,54,734⟩,
 ⟨[s0,s10,s3,s5],4,50,6,10,1,2,7148170562130873,35786839422,7272239032343462,54,785⟩,
 ⟨[s0,s10,s5],5,16,6,10,1,2,5673913079100770,24055311432,5782875893110261,62,536⟩,
 ⟨[s0,s10,s11,s5],5,29,6,10,1,2,6074893765718397,29836324163,6196825578798539,62,632⟩,
 ⟨[s0,s10,s11,s5],5,34,6,10,1,2,6925803373424433,32059790598,7052723263070210,62,668⟩,
 ⟨[s0,s10,s8,s5],5,42,6,10,1,2,7268533695061799,35617336894,7403434507212592,62,727⟩,
 ⟨[s0,s10,s14,s5],2,68,6,10,1,2,9063317831900683,37015231052,9167486732568246,40,917⟩,
 ⟨[s0,s10,s14,s5],3,66,6,10,1,2,10963559848154339,39513888246,11084640533721964,47,903⟩,
 ⟨[s0,s10,s3,s5],4,64,6,10,1,2,9460921124622322,42012545440,9598896549438537,54,888⟩,
 ⟨[s0,s10,s8,s5],5,54,6,10,1,2,9304803087311224,40953656338,9451675283219541,62,815⟩,
 ⟨[s0,s10,s14,s5],6,34,6,10,1,2,9716127012413116,35447834366,9861791983896225,69,668⟩,
 ⟨[s0,s10,s14,s5],7,8,6,10,1,2,4872361212520478,27273852672,5010611674230481,76,478⟩,
 ⟨[s0,s10,s4],2,15,8,10,1,2,2336870715372912,13446486841,2388843569090756,40,529⟩,
 ⟨[s0,s10,s4],2,24,8,10,1,2,3567227374727020,17448726424,3628063708115571,40,595⟩,
 ⟨[s0,s10,s4],3,15,8,10,1,2,3374625759021846,16834530609,3445262727732530,47,529⟩,
 ⟨[s0,s10,s4],3,19,8,10,1,2,4029590056592053,18613303757,4104183395252301,47,558⟩,
 ⟨[s0,s10,s4],4,14,8,10,1,2,4221605129946609,19777881090,4309912859749874,54,522⟩
]
theorem nBatch_76_ok : nBatch_76.all NormalEntry.ok = true := by decide +kernel
def nBatch_77 : List NormalEntry := [
 ⟨[s0,s10,s4],4,15,8,10,1,2,4412380893523440,20222574377,4501681977226964,54,529⟩,
 ⟨[s0,s10,s4],2,30,8,10,1,2,4464244338946838,20116886146,4530989658782527,40,639⟩,
 ⟨[s0,s10,s4],2,35,8,10,1,2,5258678793952886,22340352581,5330348269161190,40,676⟩,
 ⟨[s0,s10,s4],2,41,8,10,1,2,6268304676996466,25008512303,6345883138651908,40,719⟩,
 ⟨[s0,s10,s14,s4],2,44,8,10,1,2,5439701263767710,26342592164,5520234218646721,40,741⟩,
 ⟨[s0,s10,s14,s4],2,48,6,10,1,2,5997254260617527,28121365312,6081726539794630,40,771⟩,
 ⟨[s0,s10,s14,s4],2,51,6,10,1,2,6427465920281035,29455445173,6514892692681707,40,793⟩,
 ⟨[s0,s10,s4],3,23,8,10,1,2,4711853556842511,20392076905,4790403265452323,47,588⟩,
 ⟨[s0,s10,s4],3,25,8,10,1,2,5063222664300154,21281463479,5143750557884748,47,602⟩,
 ⟨[s0,s10,s4],3,26,8,10,1,2,5241466362487250,21726156766,5322983348559235,47,610⟩,
 ⟨[s0,s10,s4],3,27,8,10,1,2,5421416259773220,22170850053,5503922338332596,47,617⟩,
 ⟨[s0,s10,s4],3,28,8,10,1,2,5603072356158062,22615543340,5686567527204829,47,624⟩,
 ⟨[s0,s10,s4],3,30,8,10,1,2,5971503469565432,23504929914,6056976825586981,47,639⟩,
 ⟨[s0,s10,s4],3,31,8,10,1,2,6158278165384179,23949623201,6244740613893119,47,646⟩,
 ⟨[s0,s10,s4],3,32,8,10,1,2,6346759060301799,24394316488,6434210601298130,47,654⟩,
 ⟨[s0,s10,s4],3,34,8,10,1,2,6728839779323865,25283703062,6818269505294978,47,668⟩,
 ⟨[s0,s10,s4],3,39,8,10,1,2,7713899584646850,27507169497,7808274773054918,47,705⟩,
 ⟨[s0,s10,s14,s4],3,42,8,10,1,2,6772814865796540,28841249358,6870157331666781,47,727⟩,
 ⟨[s0,s10,s14,s4],3,44,8,10,1,2,7096401332579284,29730635932,7195721983424307,47,741⟩,
 ⟨[s0,s10,s14,s4],3,48,6,10,1,2,7757725379754688,31509409080,7861002400549275,47,771⟩,
 ⟨[s0,s10,s4],4,19,8,10,1,2,5192546278308362,22001347525,5285820777612922,54,558⟩,
 ⟨[s0,s10,s4],4,25,8,10,1,2,6413980536667501,24669507247,6513215159373615,54,602⟩,
 ⟨[s0,s10,s4],4,30,8,10,1,2,7478762691036688,26892973682,7582964083244097,54,639⟩,
 ⟨[s0,s10,s4],4,33,8,10,1,2,8138106161457131,28227053543,8245287615365317,54,661⟩,
 ⟨[s0,s10,s7,s4],4,43,8,10,1,2,6669959314584816,32673986413,6787074307495592,54,734⟩,
 ⟨[s0,s10,s3,s4],4,50,6,10,1,2,7148170562130873,35786839422,7272239032343462,54,785⟩,
 ⟨[s0,s10,s4],5,16,6,10,1,2,5673913079100770,24055311432,5782875893110261,62,536⟩,
 ⟨[s0,s10,s11,s4],5,29,6,10,1,2,6074893765718397,29836324163,6196825578798539,62,632⟩,
 ⟨[s0,s10,s11,s4],5,34,6,10,1,2,6925803373424433,32059790598,7052723263070210,62,668⟩,
 ⟨[s0,s10,s8,s4],5,42,6,10,1,2,7268533695061799,35617336894,7403434507212592,62,727⟩,
 ⟨[s0,s10,s14,s4],2,68,6,10,1,2,9063317831900683,37015231052,9167486732568246,40,917⟩,
 ⟨[s0,s10,s14,s4],3,66,6,10,1,2,10963559848154339,39513888246,11084640533721964,47,903⟩
]
theorem nBatch_77_ok : nBatch_77.all NormalEntry.ok = true := by decide +kernel
def nBatch_78 : List NormalEntry := [
 ⟨[s0,s10,s3,s4],4,64,6,10,1,2,9460921124622322,42012545440,9598896549438537,54,888⟩,
 ⟨[s0,s10,s8,s4],5,54,6,10,1,2,9304803087311224,40953656338,9451675283219541,62,815⟩,
 ⟨[s0,s10,s14,s4],6,34,6,10,1,2,9716127012413116,35447834366,9861791983896225,69,668⟩,
 ⟨[s0,s10,s14,s4],7,8,6,10,1,2,4872361212520478,27273852672,5010611674230481,76,478⟩,
 ⟨[s12,s13,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,1,4095687542442568,62196105140,4292073029493303,203,1455⟩,
 ⟨[s12,s13],2,44,8,10,1,1,1972927286327704,16101253880,2099106777587171,119,2991⟩,
 ⟨[s12,s13],2,48,8,10,1,1,2139239769479936,16966980960,2271300876282027,119,3075⟩,
 ⟨[s12,s13,s54,s55,s56,s57,s58],2,51,8,10,1,1,3008248350214149,27358759962,3144730411156900,119,1874⟩,
 ⟨[s12,s13,s54,s55,s56,s57,s58,s59,s60],2,51,8,10,1,1,5115612052834172,53684527739,5252120439544700,119,1725⟩,
 ⟨[s12,s13],3,30,8,10,1,1,1985484104104146,16360337100,2121946643495501,140,2695⟩,
 ⟨[s12,s13],3,31,8,10,1,1,2031303937569508,16576768870,2169241142259387,140,2716⟩,
 ⟨[s12,s13],3,32,8,10,1,1,2077369680204092,16793200640,2216781550192495,140,2737⟩,
 ⟨[s12,s13,s111,s112,s113,s114],3,42,8,10,1,1,2698196812108139,22766761344,2852359144324786,140,2029⟩,
 ⟨[s12,s13,s111,s112,s113,s114,s115],3,42,8,10,1,1,3161119991847877,26980740204,3315286538043384,140,1942⟩,
 ⟨[s12,s13,s119,s120,s121,s122,s123],3,44,8,10,1,1,3165522689476928,27795661928,3322638948327667,140,1799⟩,
 ⟨[s12,s13,s119,s120,s121,s122,s123,s124,s125],3,44,8,10,1,1,5394798328878308,55197298892,5551941989366011,140,1670⟩,
 ⟨[s12,s13,s128,s129,s130,s131,s132],3,48,8,10,1,1,3434053838630846,29425505376,3597069522792049,140,1839⟩,
 ⟨[s12,s13,s277],3,48,8,10,1,1,6844127182801620,50206101090,7007163647558537,116,1538⟩,
 ⟨[s12,s13,s277],3,52,8,10,1,1,7469788910656872,53238578542,7638726203358257,116,1609⟩,
 ⟨[s12,s13],4,30,8,10,1,1,2549150378150038,19649465100,2716481620072465,161,2695⟩,
 ⟨[s12,s13,s165,s166,s167,s168],4,33,8,10,1,1,2959931417880784,23291737056,3131702432914033,161,2351⟩,
 ⟨[s12,s13,s165,s166,s167,s168,s169],4,33,8,10,1,1,3609359763966569,27493516571,3781134980779333,161,2274⟩,
 ⟨[s12,s13,s165,s166,s167,s168],4,36,8,10,1,1,3162433399178365,24213121152,3338641466434576,161,2427⟩,
 ⟨[s12,s13,s284],4,36,8,10,1,1,6847124466944198,54617049084,7023362938128341,161,1910⟩,
 ⟨[s12,s13,s6],4,37,8,10,1,1,3525526936840005,26589110696,3703216090365382,158,1649⟩,
 ⟨[s12,s13,s172,s173,s174,s175,s176],4,43,8,10,1,1,3757102586875336,30677329066,3943668090296815,161,1847⟩,
 ⟨[s12,s13,s191,s192,s193,s194,s195],5,16,8,10,1,1,3127687388027733,28930347244,3305131720540516,182,2244⟩,
 ⟨[s12,s13],5,24,8,10,1,1,2746422116704474,21640002480,2935722932412413,182,2568⟩,
 ⟨[s12,s13,s199,s200,s201,s202,s203],5,29,8,10,1,1,3514087734678522,28262004998,3710810030851429,182,1860⟩,
 ⟨[s12,s13,s199,s200,s201,s202,s203,s204],5,29,8,10,1,1,4679437781837132,41596123842,4876173412128883,182,1803⟩,
 ⟨[s12,s13,s207,s208,s209,s210,s211,s212],5,34,8,10,1,1,4694958905072804,39047175100,4899106844878263,182,1703⟩,
 ⟨[s12,s13,s220,s221,s8],5,42,8,10,1,1,4544295535469928,30653138172,4760298854778379,119,1420⟩
]
theorem nBatch_78_ok : nBatch_78.all NormalEntry.ok = true := by decide +kernel
def nBatch_79 : List NormalEntry := [
 ⟨[s12,s13,s224,s225,s226,s227,s228],6,24,6,10,1,1,3773166089583533,29513828688,3993314624043544,203,1881⟩,
 ⟨[s12,s13],7,2,1,1,1,1,2165173457360554,23456759540,2383342900276309,225,2103⟩,
 ⟨[s12,s13,s230,s231,s232,s233],2,66,8,10,1,1,3405367362426431,26848706112,3563901725123622,119,2289⟩,
 ⟨[s12,s13,s277],3,64,8,10,1,1,9464895412960496,62336010898,9651535189495285,116,1821⟩,
 ⟨[s12,s13,s220,s221,s8],5,49,8,10,1,1,5192561580028640,33021054534,5418948069100883,119,1518⟩,
 ⟨[s0,s13,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,2,3469923190005708,37843575016,3589553324379059,203,1455⟩,
 ⟨[s0,s13],2,44,6,10,1,4,1462254666867659,10176468640,1542771455623146,119,2991⟩,
 ⟨[s0,s13],2,48,6,10,1,4,1588060078174924,10739786880,1672514975773595,119,3075⟩,
 ⟨[s0,s13,s54,s55,s56,s57,s58],2,51,6,10,1,4,2425954703822992,17056660536,2513369077439027,119,1874⟩,
 ⟨[s0,s13,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,4,4533318406443015,33133825207,4620748857223721,119,1725⟩,
 ⟨[s0,s13,s63,s64,s65,s66],2,54,6,10,1,4,2064203806493823,14547902784,2154568830495814,119,2015⟩,
 ⟨[s0,s13,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,4,4788271793214496,33871296448,4878656140610151,119,1745⟩,
 ⟨[s0,s13],3,30,8,10,1,2,1458594559961235,10194838800,1544054605891670,140,2695⟩,
 ⟨[s0,s13],3,31,8,10,1,2,1493687523582089,10335668360,1580136358136188,140,2716⟩,
 ⟨[s0,s13],3,32,8,10,1,2,1528954947856502,10476497920,1616392571034265,140,2737⟩,
 ⟨[s0,s13,s111,s112,s113,s114],3,42,8,10,1,2,2052173035088370,14189456832,2149500849166085,140,2029⟩,
 ⟨[s0,s13,s111,s112,s113,s114,s115],3,42,8,10,1,2,2515096214828107,16738992912,2612426578441902,140,1942⟩,
 ⟨[s0,s13,s119,s120,s121,s122,s123],3,44,8,10,1,2,2499571891930195,17251804384,2598880063943670,140,1799⟩,
 ⟨[s0,s13,s119,s120,s121,s122,s123,s124,s125],3,44,8,10,1,2,4728847531331574,34048765288,4828172500305953,140,1670⟩,
 ⟨[s0,s13,s128,s129,s130,s131,s132],3,48,8,10,1,2,2727756020958808,18277427328,2831019809771643,140,1839⟩,
 ⟨[s0,s13,s277],3,48,8,10,1,2,6137829365129582,31039952808,6241105916467897,116,1538⟩,
 ⟨[s0,s13,s137,s138,s139,s140],3,52,6,10,1,4,2443919523122465,16146481792,2551135772166180,140,1978⟩,
 ⟨[s0,s13,s277],3,52,6,10,1,4,6721460424023421,32930018588,6828693456603932,116,1609⟩,
 ⟨[s0,s13],4,30,8,10,1,2,1883864373839668,12184822800,1988051057896195,161,2695⟩,
 ⟨[s0,s13,s165,s166,s167,s168],4,33,8,10,1,2,2258862603944629,14418118368,2366030248917640,161,2351⟩,
 ⟨[s0,s13,s165,s166,s167,s168,s169],4,33,8,10,1,2,2908290950030414,16976129185,3015461153014242,161,2274⟩,
 ⟨[s0,s13,s165,s166,s167,s168],4,36,8,10,1,2,2428889130088670,15005225856,2539036089790085,161,2427⟩,
 ⟨[s0,s13,s6],4,37,8,10,1,2,2781075352597980,16452628288,2892216668908799,158,1649⟩,
 ⟨[s0,s13,s172,s173,s174,s175,s176],4,43,8,10,1,2,2946344398611362,18985382648,3063445702918373,161,1847⟩,
 ⟨[s0,s13,s181,s182,s183,s184,s185],4,50,8,10,1,2,3301565314449384,20780222800,3425618778045351,161,1859⟩,
 ⟨[s0,s13,s191,s192,s193,s194,s195],5,16,8,10,1,2,2508436847979483,17711329520,2617393318007062,182,2244⟩,
 ⟨[s0,s13],5,24,8,10,1,2,2023496534302045,13329829440,2140425987788264,182,2568⟩
]
theorem nBatch_79_ok : nBatch_79.all NormalEntry.ok = true := by decide +kernel

end Koala6978.Band78A2.RescuePlansN1
