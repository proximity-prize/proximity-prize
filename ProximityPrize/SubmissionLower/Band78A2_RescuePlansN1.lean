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
 ⟨[s0,s1,s2],3,27,8,10,0,1,1158027911369693,9772350120,1240521591429136,67,1257⟩,
 ⟨[s0,s1,s2],3,28,8,10,0,1,1191280418300572,9913179680,1274762886983679,67,1267⟩,
 ⟨[s0,s1,s2],3,39,6,10,0,1,1572099737639745,11462304840,1666458881183156,67,1379⟩,
 ⟨[s0,s1,s2],3,42,6,10,0,1,1680747099787409,11884793520,1778072609201812,67,1409⟩,
 ⟨[s0,s1,s2],3,44,6,10,0,1,1754318413105231,12166452640,1853621499766962,67,1429⟩,
 ⟨[s0,s1,s2],3,52,6,10,0,1,2057721643140966,13293089120,2164935038792009,67,1511⟩,
 ⟨[s0,s1,s2],4,19,8,10,0,1,1192691112706534,10635697640,1285954246361209,77,1175⟩,
 ⟨[s0,s1,s2],4,25,8,10,0,1,1422356368548905,11480675000,1521577802422772,77,1236⟩,
 ⟨[s0,s1,s2],4,36,6,10,0,1,1864718223678572,13029800160,1974863207954291,77,1348⟩,
 ⟨[s0,s1,s2],4,37,6,10,0,1,1906300956919447,13170629720,2017438991231698,77,1358⟩,
 ⟨[s0,s1,s2],4,43,6,10,0,1,2160584332052860,14015607080,2277680666584303,77,1419⟩,
 ⟨[s0,s1,s2,s3],4,50,6,10,0,1,2913210282672830,19436547200,3037262402593197,77,1410⟩,
 ⟨[s0,s1,s2],5,12,10,10,0,1,1183650546906249,11639874720,1288612262999668,87,1104⟩,
 ⟨[s0,s1,s2],5,24,8,10,0,1,1707379858673048,13329829440,1824309312159267,87,1226⟩,
 ⟨[s0,s1,s2],7,3,10,10,0,1,1196428379017485,14352376680,1329637452023616,108,1012⟩,
 ⟨[s0,s1,s2],6,24,8,10,0,1,2031250749589418,15319813440,2166881272724521,98,1226⟩,
 ⟨[s0,s1,s2,s4,s5],2,30,8,10,0,1,1693254964493324,20116886146,1760000284329013,40,639⟩,
 ⟨[s0,s1,s2,s4,s5],2,41,6,10,0,1,2364957655036437,25008512303,2442536116691879,40,719⟩,
 ⟨[s0,s1,s2,s4,s5],2,48,6,10,0,1,2830633381537926,28121365312,2915105660715029,40,771⟩,
 ⟨[s0,s1,s2,s4,s5],2,54,6,10,0,1,3253448862812793,30789525034,3343830128437034,40,815⟩,
 ⟨[s0,s1,s2,s4,s5],3,23,8,10,0,1,1815621348484863,20392076905,1894171057094675,47,588⟩,
 ⟨[s0,s1,s2,s4,s5],3,25,8,10,0,1,1947887812106386,21281463479,2028415705690980,47,602⟩,
 ⟨[s0,s1,s2,s4,s5],3,26,8,10,0,1,2014931229747784,21726156766,2096448215819769,47,610⟩,
 ⟨[s0,s1,s2,s4,s5],3,27,8,10,0,1,2082581437942938,22170850053,2165087516502314,47,617⟩,
 ⟨[s0,s1,s2,s4,s5],3,28,8,10,0,1,2150838436691850,22615543340,2234333607738617,47,624⟩,
 ⟨[s0,s1,s2,s4,s5],3,39,6,10,0,1,2941710928178892,27507169497,3036086116586960,47,705⟩,
 ⟨[s0,s1,s2,s4,s5],3,42,6,10,0,1,3170146639582637,28841249358,3267489105452878,47,727⟩,
 ⟨[s0,s1,s2,s4,s5],3,44,6,10,0,1,3325471066620586,29730635932,3424791717465609,47,741⟩,
 ⟨[s0,s1,s2,s4,s5],3,52,6,10,0,1,3971040538833408,33288182228,4078273929577559,47,800⟩,
 ⟨[s0,s1,s2,s4,s5],4,19,8,10,0,1,2021766277082928,22001347525,2115040776387488,54,558⟩,
 ⟨[s0,s1,s2,s4,s5],4,25,8,10,0,1,2483568099329766,24669507247,2582802722035880,54,602⟩,
 ⟨[s0,s1,s2,s4,s5],4,36,6,10,0,1,3386935419531586,29561133404,3497096935140549,54,683⟩
]
theorem nBatch_40_ok : nBatch_40.all NormalEntry.ok = true := by decide +kernel
def nBatch_41 : List NormalEntry := [
 ⟨[s0,s1,s2,s6,s4,s5],4,37,6,10,0,1,3454554111459614,30005826691,3565708980968836,54,690⟩,
 ⟨[s0,s1,s2,s7,s4,s5],4,38,6,10,0,1,3536041291296008,30450519978,3648189514705489,54,698⟩,
 ⟨[s0,s1,s2,s7,s4,s5],4,43,6,10,0,1,3973973630153322,32673986413,4091088623064098,54,734⟩,
 ⟨[s0,s1,s2,s3,s4,s5],4,50,6,10,0,1,4496874400766292,35786839422,4620942870978881,54,785⟩,
 ⟨[s0,s1,s2,s4,s5],5,12,10,10,0,1,1889676439127470,22276538284,1994648791884453,62,507⟩,
 ⟨[s0,s1,s2,s4,s5],5,24,8,10,0,1,2928717164014905,27612857728,3045660900529412,62,595⟩,
 ⟨[s0,s1,s2,s8,s4,s5],5,42,6,10,0,1,4604298309944759,35617336894,4739199122095552,62,727⟩,
 ⟨[s0,s1,s2,s4,s5],6,24,8,10,0,1,3452350153512985,31000901496,3587996357736144,69,595⟩,
 ⟨[s0,s1,s2,s4,s5],7,3,10,10,0,1,1709016009665664,25050386237,1842235780681352,76,441⟩,
 ⟨[s9,s10,s1,s2],2,15,8,10,1,2,521297227576884,7310229750,583574433499487,57,1134⟩,
 ⟨[s9,s10,s1,s2],2,24,8,10,1,2,720209366951702,8804415600,792824124066619,57,1226⟩,
 ⟨[s9,s10,s1,s2],3,15,8,10,1,2,777006692462355,9720189750,861871796545475,67,1134⟩,
 ⟨[s9,s10,s1,s2],3,19,8,10,1,2,882597723674398,10384272350,972074340605574,67,1175⟩,
 ⟨[s9,s10,s1,s2],4,14,8,10,1,2,1001890187650201,11964129100,1108186050268956,77,1124⟩,
 ⟨[s9,s10,s1,s2],4,15,8,10,1,2,1032715960546311,12130149750,1140168962789948,77,1134⟩,
 ⟨[s9,s10,s1,s2],5,9,8,10,1,2,1076035937487936,13543985850,1199108431665590,87,1073⟩,
 ⟨[s9,s10,s1,s2],6,8,8,10,1,2,1262107360541327,15787925200,1406576521951672,98,1063⟩,
 ⟨[s9,s10,s1,s2],2,30,8,10,1,2,862195290369820,9800539500,941701748279613,57,1287⟩,
 ⟨[s9,s10,s1,s2],2,35,8,10,1,2,985488165987394,10630642750,1070737707892917,57,1338⟩,
 ⟨[s9,s10,s1,s2],2,48,6,10,1,2,1327199217139254,12788911200,1427380777433675,57,1470⟩,
 ⟨[s9,s10,s1,s2],2,54,6,10,1,2,1495216283269453,13785035100,1602289544358750,57,1531⟩,
 ⟨[s9,s10,s1,s2],3,23,8,10,1,2,993615560243659,11048354950,1087703690022891,67,1216⟩,
 ⟨[s9,s10,s1,s2],3,25,8,10,1,2,1050209090924854,11380396250,1146602977128114,67,1236⟩,
 ⟨[s9,s10,s1,s2],3,26,8,10,1,2,1078777014527970,11546416900,1176323778943244,67,1246⟩,
 ⟨[s9,s10,s1,s2],3,27,8,10,1,2,1107525710306100,11712437550,1206225352933388,67,1257⟩,
 ⟨[s9,s10,s1,s2],3,28,8,10,1,2,1136455178259242,11878458200,1236307699098544,67,1267⟩,
 ⟨[s9,s10,s1,s2],3,34,8,10,1,2,1313828245270979,12874582100,1420598035382365,67,1328⟩,
 ⟨[s9,s10,s1,s2],3,52,6,10,1,2,1884992835699545,15862953800,2012514433627183,67,1511⟩,
 ⟨[s9,s10,s1,s2],4,19,8,10,1,2,1158336216088986,12794232350,1270417776832151,77,1175⟩,
 ⟨[s9,s10,s1,s2],4,25,8,10,1,2,1356996122038312,13790356250,1476020520530769,77,1236⟩,
 ⟨[s9,s10,s1,s2],4,33,8,10,1,2,1631999224887218,15118521450,1760280740378731,77,1318⟩,
 ⟨[s9,s10,s1,s2],4,36,8,10,1,2,1738108111325783,15616583400,1869861045691942,77,1348⟩
]
theorem nBatch_41_ok : nBatch_41.all NormalEntry.ok = true := by decide +kernel
def nBatch_42 : List NormalEntry := [
 ⟨[s9,s10,s1,s2],4,37,8,10,1,2,1773839284488663,15782604050,1906749358479704,77,1358⟩,
 ⟨[s9,s10,s1,s2,s3],4,50,6,10,1,2,2700383424751598,23312018000,2848341685011605,77,1410⟩,
 ⟨[s9,s10,s1,s2],5,12,8,10,1,2,1181513039126572,14042047800,1308069736417476,87,1104⟩,
 ⟨[s9,s10,s1,s2],5,24,8,10,1,2,1625046639729030,16034295600,1765540149472934,87,1226⟩,
 ⟨[s9,s10,s1,s2],5,34,8,10,1,2,2020548066745674,17694502100,2172655586867078,87,1328⟩,
 ⟨[s9,s10,s1,s2],7,3,10,10,1,2,1246112818164208,17367781950,1407290428527564,108,1012⟩,
 ⟨[s9,s10,s1,s2],6,24,8,10,1,2,1926659213294971,18444255600,2089778973915204,98,1226⟩,
 ⟨[s9,s10,s1,s2,s5],2,30,8,10,1,2,1658524978545262,24131062420,1738045766977975,40,639⟩,
 ⟨[s9,s10,s1,s2,s5],2,35,8,10,1,2,1937468601565450,26785215100,2022734298043323,40,676⟩,
 ⟨[s9,s10,s1,s2,s5],2,48,6,10,1,2,2728196192836676,33686012068,2828398650231965,40,771⟩,
 ⟨[s9,s10,s1,s2,s5],2,54,6,10,1,2,3125045717852093,36870995284,3232142064901574,40,815⟩,
 ⟨[s9,s10,s1,s2,s5],3,23,8,10,1,2,1781939547976922,24518321838,1876041147723042,47,588⟩,
 ⟨[s9,s10,s1,s2,s5],3,25,8,10,1,2,1905890162391678,25579982910,2002298248181598,47,602⟩,
 ⟨[s9,s10,s1,s2,s5],3,26,8,10,1,2,1968704892126398,26110813446,2066266220938218,47,610⟩,
 ⟨[s9,s10,s1,s2,s5],3,27,8,10,1,2,2032079236879344,26641643982,2130793808713064,47,617⟩,
 ⟨[s9,s10,s1,s2,s5],3,28,8,10,1,2,2096013196650519,27172474518,2195881011506139,47,624⟩,
 ⟨[s9,s10,s1,s2,s5],3,34,8,10,1,2,2491368979096124,30357457734,2598156252083144,47,668⟩,
 ⟨[s9,s10,s1,s2,s5],3,52,6,10,1,2,3798311731391987,39912407382,3925857378773207,47,800⟩,
 ⟨[s9,s10,s1,s2,s5],4,19,8,10,1,2,1987411380465379,26498072864,2099506645049058,54,558⟩,
 ⟨[s9,s10,s1,s2,s5],4,25,8,10,1,2,2418207852819172,29683056080,2537248144011459,54,602⟩,
 ⟨[s9,s10,s1,s2,s5],4,33,8,10,1,2,3023941561923343,33929700368,3152241888593774,54,661⟩,
 ⟨[s9,s10,s1,s2,s5],4,36,8,10,1,2,3260325307178797,35522191976,3392098147153532,54,683⟩,
 ⟨[s9,s10,s1,s2,s6,s5],4,37,8,10,1,2,3322092439028830,36053022512,3455022783438333,54,690⟩,
 ⟨[s9,s10,s1,s2,s7,s5],4,38,8,10,1,2,3397680883251700,36583853048,3531768732095971,54,698⟩,
 ⟨[s9,s10,s1,s2,s7,s5],4,43,6,10,1,2,3808314281514979,39238005728,3948189652533090,54,734⟩,
 ⟨[s9,s10,s1,s2,s3,s5],4,50,6,10,1,2,4284047542845060,42953819480,4432025444906547,54,785⟩,
 ⟨[s9,s10,s1,s2,s5],5,12,8,10,1,2,1887538931347793,26885332282,2014108471923179,62,507⟩,
 ⟨[s9,s10,s1,s2,s5],5,24,8,10,1,2,2846383945070888,33255298714,2986894675817906,62,595⟩,
 ⟨[s9,s10,s1,s2,s11,s5],5,34,8,10,1,2,3712984227184276,38563604074,3865112616407654,62,668⟩,
 ⟨[s9,s10,s1,s2,s8,s5],5,42,6,10,1,2,4404253463654960,42810248362,4565675979659426,62,727⟩,
 ⟨[s9,s10,s1,s2,s5],6,24,8,10,1,2,3347758617218538,37358371884,3510897291955055,69,595⟩,
 ⟨[s9,s10,s1,s2,s5],7,3,10,10,1,2,1758700448812386,30314003798,1919891005397590,76,441⟩
]
theorem nBatch_42_ok : nBatch_42.all NormalEntry.ok = true := by decide +kernel
def nBatch_43 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s4],2,30,8,10,1,2,1658524978545262,24131062420,1738045766977975,40,639⟩,
 ⟨[s9,s10,s1,s2,s4],2,35,8,10,1,2,1937468601565450,26785215100,2022734298043323,40,676⟩,
 ⟨[s9,s10,s1,s2,s4],2,48,6,10,1,2,2728196192836676,33686012068,2828398650231965,40,771⟩,
 ⟨[s9,s10,s1,s2,s4],2,54,6,10,1,2,3125045717852093,36870995284,3232142064901574,40,815⟩,
 ⟨[s9,s10,s1,s2,s4],3,23,8,10,1,2,1781939547976922,24518321838,1876041147723042,47,588⟩,
 ⟨[s9,s10,s1,s2,s4],3,25,8,10,1,2,1905890162391678,25579982910,2002298248181598,47,602⟩,
 ⟨[s9,s10,s1,s2,s4],3,26,8,10,1,2,1968704892126398,26110813446,2066266220938218,47,610⟩,
 ⟨[s9,s10,s1,s2,s4],3,27,8,10,1,2,2032079236879344,26641643982,2130793808713064,47,617⟩,
 ⟨[s9,s10,s1,s2,s4],3,28,8,10,1,2,2096013196650519,27172474518,2195881011506139,47,624⟩,
 ⟨[s9,s10,s1,s2,s4],3,34,8,10,1,2,2491368979096124,30357457734,2598156252083144,47,668⟩,
 ⟨[s9,s10,s1,s2,s4],3,52,6,10,1,2,3798311731391987,39912407382,3925857378773207,47,800⟩,
 ⟨[s9,s10,s1,s2,s4],4,19,8,10,1,2,1987411380465379,26498072864,2099506645049058,54,558⟩,
 ⟨[s9,s10,s1,s2,s4],4,25,8,10,1,2,2418207852819172,29683056080,2537248144011459,54,602⟩,
 ⟨[s9,s10,s1,s2,s4],4,33,8,10,1,2,3023941561923343,33929700368,3152241888593774,54,661⟩,
 ⟨[s9,s10,s1,s2,s4],4,36,8,10,1,2,3260325307178797,35522191976,3392098147153532,54,683⟩,
 ⟨[s9,s10,s1,s2,s6,s4],4,37,8,10,1,2,3322092439028830,36053022512,3455022783438333,54,690⟩,
 ⟨[s9,s10,s1,s2,s7,s4],4,38,8,10,1,2,3397680883251700,36583853048,3531768732095971,54,698⟩,
 ⟨[s9,s10,s1,s2,s7,s4],4,43,6,10,1,2,3808314281514979,39238005728,3948189652533090,54,734⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,50,6,10,1,2,4284047542845060,42953819480,4432025444906547,54,785⟩,
 ⟨[s9,s10,s1,s2,s4],5,12,8,10,1,2,1887538931347793,26885332282,2014108471923179,62,507⟩,
 ⟨[s9,s10,s1,s2,s4],5,24,8,10,1,2,2846383945070888,33255298714,2986894675817906,62,595⟩,
 ⟨[s9,s10,s1,s2,s4],5,34,8,10,1,2,3712984227184276,38563604074,3865112616407654,62,668⟩,
 ⟨[s9,s10,s1,s2,s8,s4],5,42,6,10,1,2,4404253463654960,42810248362,4565675979659426,62,727⟩,
 ⟨[s9,s10,s1,s2,s4],6,24,8,10,1,2,3347758617218538,37358371884,3510897291955055,69,595⟩,
 ⟨[s9,s10,s1,s2,s4],7,3,10,10,1,2,1758700448812386,30314003798,1919891005397590,76,441⟩,
 ⟨[s9,s10,s1,s2,s4,s5],2,30,8,10,1,2,1658524978545262,24131062420,1738045766977975,40,639⟩,
 ⟨[s9,s10,s1,s2,s4,s5],2,35,8,10,1,2,1937468601565450,26785215100,2022734298043323,40,676⟩,
 ⟨[s9,s10,s1,s2,s4,s5],2,48,6,10,1,2,2728196192836676,33686012068,2828398650231965,40,771⟩,
 ⟨[s9,s10,s1,s2,s4,s5],2,54,6,10,1,2,3125045717852093,36870995284,3232142064901574,40,815⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,23,8,10,1,2,1781939547976922,24518321838,1876041147723042,47,588⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,25,8,10,1,2,1905890162391678,25579982910,2002298248181598,47,602⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,26,8,10,1,2,1968704892126398,26110813446,2066266220938218,47,610⟩
]
theorem nBatch_43_ok : nBatch_43.all NormalEntry.ok = true := by decide +kernel
def nBatch_44 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s4,s5],3,27,8,10,1,2,2032079236879344,26641643982,2130793808713064,47,617⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,28,8,10,1,2,2096013196650519,27172474518,2195881011506139,47,624⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,34,8,10,1,2,2491368979096124,30357457734,2598156252083144,47,668⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,52,6,10,1,2,3798311731391987,39912407382,3925857378773207,47,800⟩,
 ⟨[s9,s10,s1,s2,s4,s5],4,19,8,10,1,2,1987411380465379,26498072864,2099506645049058,54,558⟩,
 ⟨[s9,s10,s1,s2,s4,s5],4,25,8,10,1,2,2418207852819172,29683056080,2537248144011459,54,602⟩,
 ⟨[s9,s10,s1,s2,s4,s5],4,33,8,10,1,2,3023941561923343,33929700368,3152241888593774,54,661⟩,
 ⟨[s9,s10,s1,s2,s4,s5],4,36,8,10,1,2,3260325307178797,35522191976,3392098147153532,54,683⟩,
 ⟨[s9,s10,s1,s2,s6,s4,s5],4,37,8,10,1,2,3322092439028830,36053022512,3455022783438333,54,690⟩,
 ⟨[s9,s10,s1,s2,s7,s4,s5],4,38,8,10,1,2,3397680883251700,36583853048,3531768732095971,54,698⟩,
 ⟨[s9,s10,s1,s2,s7,s4,s5],4,43,6,10,1,2,3808314281514979,39238005728,3948189652533090,54,734⟩,
 ⟨[s9,s10,s1,s2,s3,s4,s5],4,50,6,10,1,2,4284047542845060,42953819480,4432025444906547,54,785⟩,
 ⟨[s9,s10,s1,s2,s4,s5],5,12,8,10,1,2,1887538931347793,26885332282,2014108471923179,62,507⟩,
 ⟨[s9,s10,s1,s2,s4,s5],5,24,8,10,1,2,2846383945070888,33255298714,2986894675817906,62,595⟩,
 ⟨[s9,s10,s1,s2,s4,s5],5,34,8,10,1,2,3712984227184276,38563604074,3865112616407654,62,668⟩,
 ⟨[s9,s10,s1,s2,s8,s4,s5],5,42,6,10,1,2,4404253463654960,42810248362,4565675979659426,62,727⟩,
 ⟨[s9,s10,s1,s2,s4,s5],6,24,8,10,1,2,3347758617218538,37358371884,3510897291955055,69,595⟩,
 ⟨[s9,s10,s1,s2,s4,s5],7,3,10,10,1,2,1758700448812386,30314003798,1919891005397590,76,441⟩,
 ⟨[s0,s10,s1,s2],2,15,8,10,1,2,452136687770856,6092411400,504102187413259,57,1134⟩,
 ⟨[s0,s10,s1,s2],2,24,8,10,1,2,632851237447237,7359877440,693677481986804,57,1226⟩,
 ⟨[s0,s10,s1,s2],3,15,8,10,1,2,678777141767885,8082395400,749405358343360,67,1134⟩,
 ⟨[s0,s10,s1,s2],3,19,8,10,1,2,776650886615091,8645713640,851234257685222,67,1175⟩,
 ⟨[s0,s10,s1,s2],4,14,8,10,1,2,877225342742925,9931549840,965523226214940,77,1124⟩,
 ⟨[s0,s10,s1,s2],4,15,8,10,1,2,905417296309865,10072379400,994708229818412,77,1134⟩,
 ⟨[s0,s10,s1,s2],5,9,8,10,1,2,939080795742688,11217386040,1041050577487907,87,1073⟩,
 ⟨[s0,s10,s1,s2],6,8,8,10,1,2,1101970508117322,13066540480,1221575865456137,98,1063⟩,
 ⟨[s0,s10,s1,s2],2,30,8,10,1,2,760567978396210,8204854800,827301386200553,57,1287⟩,
 ⟨[s0,s10,s1,s2],2,48,6,10,1,2,1178737725653366,10739786880,1263192623252037,57,1470⟩,
 ⟨[s0,s10,s1,s2],2,54,6,10,1,2,1329658760254558,11584764240,1420020821118005,57,1531⟩,
 ⟨[s0,s10,s1,s2],3,23,8,10,1,2,877099004134240,9209031880,955637529699027,67,1216⟩,
 ⟨[s0,s10,s1,s2],3,25,8,10,1,2,928288432116797,9490691000,1008804534928912,67,1236⟩,
 ⟨[s0,s10,s1,s2],3,26,8,10,1,2,954124493430540,9631520560,1035629384866319,67,1246⟩
]
theorem nBatch_44_ok : nBatch_44.all NormalEntry.ok = true := by decide +kernel
def nBatch_45 : List NormalEntry := [
 ⟨[s0,s10,s1,s2],3,27,8,10,1,2,980121452959260,9772350120,1062615133018703,67,1257⟩,
 ⟨[s0,s10,s1,s2],3,28,8,10,1,2,1006279310702957,9913179680,1089761779386064,67,1267⟩,
 ⟨[s0,s10,s1,s2],3,52,6,10,1,2,1682528782398253,13293089120,1789742178049296,67,1511⟩,
 ⟨[s0,s10,s1,s2],4,19,8,10,1,2,1022456164972192,10635697640,1115719298626867,77,1175⟩,
 ⟨[s0,s10,s1,s2],4,25,8,10,1,2,1202841393378742,11480675000,1302062827252609,77,1236⟩,
 ⟨[s0,s10,s1,s2,s3],4,50,6,10,1,2,2462474689594267,19436547200,2586526809514634,77,1410⟩,
 ⟨[s0,s10,s1,s2],5,12,8,10,1,2,1034744424030698,11639874720,1139706140124117,87,1104⟩,
 ⟨[s0,s10,s1,s2],5,24,8,10,1,2,1442136723304858,13329829440,1559066176791077,87,1226⟩,
 ⟨[s0,s10,s1,s2],7,3,10,10,1,2,1082292575297953,14352376680,1215501648304084,108,1012⟩,
 ⟨[s0,s10,s1,s2],6,24,8,10,1,2,1711898586727265,15319813440,1847529109862368,98,1226⟩,
 ⟨[s0,s10,s1,s2,s5],2,15,8,10,1,2,838340637567227,13446486841,890313491285071,40,529⟩,
 ⟨[s0,s10,s1,s2,s5],2,24,8,10,1,2,1254901912048638,17448726424,1315738245437189,40,595⟩,
 ⟨[s0,s10,s1,s2,s5],3,15,8,10,1,2,1212826397131011,16834530609,1283463365841695,47,529⟩,
 ⟨[s0,s10,s1,s2,s5],3,19,8,10,1,2,1434806763473163,18613303757,1509400102133411,47,558⟩,
 ⟨[s0,s10,s1,s2,s5],4,14,8,10,1,2,1523271540676947,19777881090,1611579270480212,54,522⟩,
 ⟨[s0,s10,s1,s2,s5],4,15,8,10,1,2,1587311588860250,20222574377,1676612672563774,54,529⟩,
 ⟨[s0,s10,s1,s2,s5],5,9,8,10,1,2,1524802836036417,20942458423,1626782342854019,62,485⟩,
 ⟨[s0,s10,s1,s2,s5],6,8,8,10,1,2,1755814062182629,23885808904,1875430238789868,69,478⟩,
 ⟨[s0,s10,s1,s2,s5],2,30,8,10,1,2,1556897666571652,20116886146,1623642986407341,40,639⟩,
 ⟨[s0,s10,s1,s2,s5],2,48,6,10,1,2,2579734701350788,28121365312,2664206980527891,40,771⟩,
 ⟨[s0,s10,s1,s2,s5],2,54,6,10,1,2,2959488194837198,30789525034,3049869460461439,40,815⟩,
 ⟨[s0,s10,s1,s2,s5],3,23,8,10,1,2,1665422991867504,20392076905,1743972700477316,47,588⟩,
 ⟨[s0,s10,s1,s2,s5],3,25,8,10,1,2,1783969503583622,21281463479,1864497397168216,47,602⟩,
 ⟨[s0,s10,s1,s2,s5],3,26,8,10,1,2,1844052371028968,21726156766,1925569357100953,47,610⟩,
 ⟨[s0,s10,s1,s2,s5],3,27,8,10,1,2,1904674979532505,22170850053,1987181058091881,47,617⟩,
 ⟨[s0,s10,s1,s2,s5],3,28,8,10,1,2,1965837329094234,22615543340,2049332500141001,47,624⟩,
 ⟨[s0,s10,s1,s2,s5],3,52,6,10,1,2,3595847678090695,33288182228,3703081068834846,47,800⟩,
 ⟨[s0,s10,s1,s2,s5],4,19,8,10,1,2,1851531329348586,22001347525,1944805828653146,54,558⟩,
 ⟨[s0,s10,s1,s2,s5],4,25,8,10,1,2,2264053124159603,24669507247,2363287746865717,54,602⟩,
 ⟨[s0,s10,s1,s2,s6,s5],4,37,6,10,1,2,3129305530422003,30005826691,3240460399931225,54,690⟩,
 ⟨[s0,s10,s1,s2,s7,s5],4,38,6,10,1,2,3201542099820874,30450519978,3313690323230355,54,698⟩,
 ⟨[s0,s10,s1,s2,s7,s5],4,43,6,10,1,2,3592215780302843,32673986413,3709330773213619,54,734⟩
]
theorem nBatch_45_ok : nBatch_45.all NormalEntry.ok = true := by decide +kernel
def nBatch_46 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s3,s5],4,50,6,10,1,2,4046138807687730,35786839422,4170207277900319,54,785⟩,
 ⟨[s0,s10,s1,s2,s5],5,12,8,10,1,2,1740770316251919,22276538284,1845742669008902,62,507⟩,
 ⟨[s0,s10,s1,s2,s5],5,24,8,10,1,2,2663474028646715,27612857728,2780417765161222,62,595⟩,
 ⟨[s0,s10,s1,s2,s8,s5],5,42,6,10,1,2,4151165544187804,35617336894,4286066356338597,62,727⟩,
 ⟨[s0,s10,s1,s2,s5],6,24,8,10,1,2,3132997990650832,31000901496,3268644194873991,69,595⟩,
 ⟨[s0,s10,s1,s2,s5],7,3,10,10,1,2,1594880205946132,25050386237,1728099976961820,76,441⟩,
 ⟨[s0,s10,s1,s2,s4],2,15,8,10,1,2,838340637567227,13446486841,890313491285071,40,529⟩,
 ⟨[s0,s10,s1,s2,s4],2,24,8,10,1,2,1254901912048638,17448726424,1315738245437189,40,595⟩,
 ⟨[s0,s10,s1,s2,s4],3,15,8,10,1,2,1212826397131011,16834530609,1283463365841695,47,529⟩,
 ⟨[s0,s10,s1,s2,s4],3,19,8,10,1,2,1434806763473163,18613303757,1509400102133411,47,558⟩,
 ⟨[s0,s10,s1,s2,s4],4,14,8,10,1,2,1523271540676947,19777881090,1611579270480212,54,522⟩,
 ⟨[s0,s10,s1,s2,s4],4,15,8,10,1,2,1587311588860250,20222574377,1676612672563774,54,529⟩,
 ⟨[s0,s10,s1,s2,s4],5,9,8,10,1,2,1524802836036417,20942458423,1626782342854019,62,485⟩,
 ⟨[s0,s10,s1,s2,s4],6,8,8,10,1,2,1755814062182629,23885808904,1875430238789868,69,478⟩,
 ⟨[s0,s10,s1,s2,s4],2,30,8,10,1,2,1556897666571652,20116886146,1623642986407341,40,639⟩,
 ⟨[s0,s10,s1,s2,s4],2,48,6,10,1,2,2579734701350788,28121365312,2664206980527891,40,771⟩,
 ⟨[s0,s10,s1,s2,s4],2,54,6,10,1,2,2959488194837198,30789525034,3049869460461439,40,815⟩,
 ⟨[s0,s10,s1,s2,s4],3,23,8,10,1,2,1665422991867504,20392076905,1743972700477316,47,588⟩,
 ⟨[s0,s10,s1,s2,s4],3,25,8,10,1,2,1783969503583622,21281463479,1864497397168216,47,602⟩,
 ⟨[s0,s10,s1,s2,s4],3,26,8,10,1,2,1844052371028968,21726156766,1925569357100953,47,610⟩,
 ⟨[s0,s10,s1,s2,s4],3,27,8,10,1,2,1904674979532505,22170850053,1987181058091881,47,617⟩,
 ⟨[s0,s10,s1,s2,s4],3,28,8,10,1,2,1965837329094234,22615543340,2049332500141001,47,624⟩,
 ⟨[s0,s10,s1,s2,s4],3,52,6,10,1,2,3595847678090695,33288182228,3703081068834846,47,800⟩,
 ⟨[s0,s10,s1,s2,s4],4,19,8,10,1,2,1851531329348586,22001347525,1944805828653146,54,558⟩,
 ⟨[s0,s10,s1,s2,s4],4,25,8,10,1,2,2264053124159603,24669507247,2363287746865717,54,602⟩,
 ⟨[s0,s10,s1,s2,s6,s4],4,37,6,10,1,2,3129305530422003,30005826691,3240460399931225,54,690⟩,
 ⟨[s0,s10,s1,s2,s7,s4],4,38,6,10,1,2,3201542099820874,30450519978,3313690323230355,54,698⟩,
 ⟨[s0,s10,s1,s2,s7,s4],4,43,6,10,1,2,3592215780302843,32673986413,3709330773213619,54,734⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,50,6,10,1,2,4046138807687730,35786839422,4170207277900319,54,785⟩,
 ⟨[s0,s10,s1,s2,s4],5,12,8,10,1,2,1740770316251919,22276538284,1845742669008902,62,507⟩,
 ⟨[s0,s10,s1,s2,s4],5,24,8,10,1,2,2663474028646715,27612857728,2780417765161222,62,595⟩,
 ⟨[s0,s10,s1,s2,s8,s4],5,42,6,10,1,2,4151165544187804,35617336894,4286066356338597,62,727⟩
]
theorem nBatch_46_ok : nBatch_46.all NormalEntry.ok = true := by decide +kernel
def nBatch_47 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s4],6,24,8,10,1,2,3132997990650832,31000901496,3268644194873991,69,595⟩,
 ⟨[s0,s10,s1,s2,s4],7,3,10,10,1,2,1594880205946132,25050386237,1728099976961820,76,441⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,15,8,10,1,2,838340637567227,13446486841,890313491285071,40,529⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,24,8,10,1,2,1254901912048638,17448726424,1315738245437189,40,595⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,15,8,10,1,2,1212826397131011,16834530609,1283463365841695,47,529⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,19,8,10,1,2,1434806763473163,18613303757,1509400102133411,47,558⟩,
 ⟨[s0,s10,s1,s2,s4,s5],4,14,8,10,1,2,1523271540676947,19777881090,1611579270480212,54,522⟩,
 ⟨[s0,s10,s1,s2,s4,s5],4,15,8,10,1,2,1587311588860250,20222574377,1676612672563774,54,529⟩,
 ⟨[s0,s10,s1,s2,s4,s5],5,9,8,10,1,2,1524802836036417,20942458423,1626782342854019,62,485⟩,
 ⟨[s0,s10,s1,s2,s4,s5],6,8,8,10,1,2,1755814062182629,23885808904,1875430238789868,69,478⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,30,8,10,1,2,1556897666571652,20116886146,1623642986407341,40,639⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,48,6,10,1,2,2579734701350788,28121365312,2664206980527891,40,771⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,54,6,10,1,2,2959488194837198,30789525034,3049869460461439,40,815⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,23,8,10,1,2,1665422991867504,20392076905,1743972700477316,47,588⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,25,8,10,1,2,1783969503583622,21281463479,1864497397168216,47,602⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,26,8,10,1,2,1844052371028968,21726156766,1925569357100953,47,610⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,27,8,10,1,2,1904674979532505,22170850053,1987181058091881,47,617⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,28,8,10,1,2,1965837329094234,22615543340,2049332500141001,47,624⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,52,6,10,1,2,3595847678090695,33288182228,3703081068834846,47,800⟩,
 ⟨[s0,s10,s1,s2,s4,s5],4,19,8,10,1,2,1851531329348586,22001347525,1944805828653146,54,558⟩,
 ⟨[s0,s10,s1,s2,s4,s5],4,25,8,10,1,2,2264053124159603,24669507247,2363287746865717,54,602⟩,
 ⟨[s0,s10,s1,s2,s6,s4,s5],4,37,6,10,1,2,3129305530422003,30005826691,3240460399931225,54,690⟩,
 ⟨[s0,s10,s1,s2,s7,s4,s5],4,38,6,10,1,2,3201542099820874,30450519978,3313690323230355,54,698⟩,
 ⟨[s0,s10,s1,s2,s7,s4,s5],4,43,6,10,1,2,3592215780302843,32673986413,3709330773213619,54,734⟩,
 ⟨[s0,s10,s1,s2,s3,s4,s5],4,50,6,10,1,2,4046138807687730,35786839422,4170207277900319,54,785⟩,
 ⟨[s0,s10,s1,s2,s4,s5],5,12,8,10,1,2,1740770316251919,22276538284,1845742669008902,62,507⟩,
 ⟨[s0,s10,s1,s2,s4,s5],5,24,8,10,1,2,2663474028646715,27612857728,2780417765161222,62,595⟩,
 ⟨[s0,s10,s1,s2,s8,s4,s5],5,42,6,10,1,2,4151165544187804,35617336894,4286066356338597,62,727⟩,
 ⟨[s0,s10,s1,s2,s4,s5],6,24,8,10,1,2,3132997990650832,31000901496,3268644194873991,69,595⟩,
 ⟨[s0,s10,s1,s2,s4,s5],7,3,10,10,1,2,1594880205946132,25050386237,1728099976961820,76,441⟩,
 ⟨[s12,s13,s1,s2],2,15,8,10,1,1,704693974905179,9824732550,788231753480622,57,1134⟩,
 ⟨[s12,s13,s1,s2],2,24,8,10,1,1,952975535648730,11772618480,1049746949195077,57,1226⟩
]
theorem nBatch_47_ok : nBatch_47.all NormalEntry.ok = true := by decide +kernel
def nBatch_48 : List NormalEntry := [
 ⟨[s12,s13,s1,s2],3,15,8,10,1,1,1039580029792506,13113860550,1153922589706001,67,1134⟩,
 ⟨[s12,s13,s1,s2],3,19,8,10,1,1,1171819378167180,13979587630,1292060599274771,67,1175⟩,
 ⟨[s12,s13,s1,s2],4,14,8,10,1,1,1335933292115567,16186556780,1479601706655722,77,1124⟩,
 ⟨[s12,s13,s1,s2],4,15,8,10,1,1,1374466107830648,16402988550,1519613449082195,77,1134⟩,
 ⟨[s12,s13,s1,s2],5,9,8,10,1,1,1445317738630411,18393525930,1612370732474450,87,1073⟩,
 ⟨[s12,s13,s1,s2],6,8,8,10,1,1,1695003493644074,21466222160,1891348250811829,98,1063⟩,
 ⟨[s12,s13,s1,s2],2,30,8,10,1,1,1128609712578035,13071209100,1234203549438318,57,1287⟩,
 ⟨[s12,s13,s1,s2],2,35,8,10,1,1,1281235585118398,14153367950,1394181441406961,57,1338⟩,
 ⟨[s12,s13,s1,s2],2,41,8,10,1,1,1471397423349594,15451958570,1593165702952093,57,1399⟩,
 ⟨[s12,s13,s1,s2],2,48,8,10,1,1,1702919298865730,16966980960,1834980405667821,57,1470⟩,
 ⟨[s12,s13,s1,s2],2,54,8,10,1,1,1909652115371991,18265571580,2050535645488018,57,1531⟩,
 ⟨[s12,s13,s1,s2],3,23,8,10,1,1,1307355134860708,14845314710,1433495017162395,67,1216⟩,
 ⟨[s12,s13,s1,s2],3,25,8,10,1,1,1376359145688911,15278178250,1505448358587646,67,1236⟩,
 ⟨[s12,s13,s1,s2],3,26,8,10,1,1,1411170189305304,15494610020,1541734067502563,67,1246⟩,
 ⟨[s12,s13,s1,s2],3,27,8,10,1,1,1446368777321434,15711041790,1578407320817217,67,1257⟩,
 ⟨[s12,s13,s1,s2],3,28,8,10,1,1,1481887740983247,15927473560,1615400949777554,67,1267⟩,
 ⟨[s12,s13,s1,s2],3,34,8,10,1,1,1699462982643600,17226064180,1841824183229051,67,1328⟩,
 ⟨[s12,s13,s1,s2],3,39,8,10,1,1,1886618023451253,18308223030,2036352550529324,67,1379⟩,
 ⟨[s12,s13,s1,s2],3,42,8,10,1,1,2001460402833614,18957518340,2155618925807257,67,1409⟩,
 ⟨[s12,s13,s1,s2],3,44,8,10,1,1,2079084231103044,19390381880,2236192084673735,67,1429⟩,
 ⟨[s12,s13,s1,s2],3,52,8,10,1,1,2398077525576354,21121836040,2566982701535237,67,1511⟩,
 ⟨[s12,s13,s1,s2],4,19,8,10,1,1,1530657671747265,17268715630,1681720719844380,77,1175⟩,
 ⟨[s12,s13,s1,s2],4,25,8,10,1,1,1771125759722461,18567306250,1931062368087928,77,1236⟩,
 ⟨[s12,s13,s1,s2],4,33,8,10,1,1,2105790644490572,20298760410,2277558666547175,77,1318⟩,
 ⟨[s12,s13,s1,s2],4,36,8,10,1,1,2234977050403067,20948055720,2411181852593846,77,1348⟩,
 ⟨[s12,s13,s1,s2],4,37,8,10,1,1,2278464082513041,21164487490,2456147811415212,77,1358⟩,
 ⟨[s12,s13,s1,s2],4,43,8,10,1,1,2543847741828383,22463078110,2730405030998906,77,1419⟩,
 ⟨[s12,s13,s1,s2,s3],4,50,8,10,1,1,3308718806925515,31308672400,3505635913647682,77,1410⟩,
 ⟨[s12,s13,s1,s2],5,12,8,10,1,1,1576408037524609,19042821240,1747910595741428,87,1104⟩,
 ⟨[s12,s13,s1,s2],5,24,8,10,1,1,2119311630460053,21640002480,2308612446167992,87,1226⟩,
 ⟨[s12,s13,s1,s2],5,34,8,10,1,1,2597818036899166,23804320180,2801950733849705,87,1328⟩,
 ⟨[s12,s13,s1,s2],7,4,8,10,1,1,1777756465515407,23889623080,1998909330331154,108,1023⟩
]
theorem nBatch_48_ok : nBatch_48.all NormalEntry.ok = true := by decide +kernel
def nBatch_49 : List NormalEntry := [
 ⟨[s12,s13,s1,s2],6,24,8,10,1,1,2508090951565369,24929130480,2728234901327172,98,1226⟩,
 ⟨[s12,s13,s1,s2,s5],2,30,8,10,1,1,1924939400753478,32415578702,2030552581983363,40,639⟩,
 ⟨[s12,s13,s1,s2,s5],2,35,8,10,1,1,2233216020696454,35951542117,2346183675159184,40,676⟩,
 ⟨[s12,s13,s1,s2,s5],2,41,8,10,1,1,2622660563889587,40194698215,2744453586231731,40,719⟩,
 ⟨[s12,s13,s1,s2,s5],2,48,8,10,1,1,3103916274563151,45145046996,3236005559431278,40,771⟩,
 ⟨[s12,s13,s1,s2,s5],2,54,8,10,1,1,3539481549954631,49388203094,3680396202702172,40,815⟩,
 ⟨[s12,s13,s1,s2,s5],3,23,8,10,1,1,2095679122593972,33065129027,2221837224709976,47,588⟩,
 ⟨[s12,s13,s1,s2,s5],3,25,8,10,1,1,2232040217155736,34479514393,2361148631390614,47,602⟩,
 ⟨[s12,s13,s1,s2,s5],3,26,8,10,1,1,2301098066903731,35186707076,2431681637198046,47,610⟩,
 ⟨[s12,s13,s1,s2,s5],3,27,8,10,1,1,2370922303894679,35893899759,2502981030248431,47,617⟩,
 ⟨[s12,s13,s1,s2,s5],3,28,8,10,1,1,2441445759374524,36601092442,2574979641787713,47,624⟩,
 ⟨[s12,s13,s1,s2,s5],3,34,8,10,1,1,2877003716468745,40844248540,3019388535238556,47,668⟩,
 ⟨[s12,s13,s1,s2,s5],3,39,8,10,1,1,3256229213990400,44380211955,3405989813057396,47,705⟩,
 ⟨[s12,s13,s1,s2,s5],3,42,8,10,1,1,3490859942628841,46501790004,3645046009874148,47,727⟩,
 ⟨[s12,s13,s1,s2,s5],3,44,8,10,1,1,3650236884618400,47916175370,3807373263982581,47,741⟩,
 ⟨[s12,s13,s1,s2,s5],3,52,8,10,1,1,4311396421268796,53573716834,4480334049108473,47,800⟩,
 ⟨[s12,s13,s1,s2,s5],4,19,8,10,1,1,2359732836123659,35836257401,2510814451762545,54,558⟩,
 ⟨[s12,s13,s1,s2,s5],4,25,8,10,1,1,2832337490503322,40079413499,2992295610976038,54,602⟩,
 ⟨[s12,s13,s1,s2,s5],4,33,8,10,1,1,3497732981526697,45736954963,3669526441777853,54,661⟩,
 ⟨[s12,s13,s1,s2,s5],4,36,8,10,1,1,3757194246256081,47858533012,3933425958924152,54,683⟩,
 ⟨[s12,s13,s1,s2,s6,s5],4,37,8,10,1,1,3826717237053208,48565725695,4004428367193584,54,690⟩,
 ⟨[s12,s13,s1,s2,s7,s5],4,38,8,10,1,1,3910093216451064,49272918378,4089283764063745,54,698⟩,
 ⟨[s12,s13,s1,s2,s7,s5],4,43,8,10,1,1,4357237039928845,52808881793,4543824674903051,54,734⟩,
 ⟨[s12,s13,s1,s2,s3,s5],4,50,8,10,1,1,4892382925018978,57759230574,5089326482299319,54,785⟩,
 ⟨[s12,s13,s1,s2,s5],5,12,8,10,1,1,2282433929745829,36485807726,2453953930949134,62,507⟩,
 ⟨[s12,s13,s1,s2,s5],5,24,8,10,1,1,3340648935801911,44972119922,3529973083627292,62,595⟩,
 ⟨[s12,s13,s1,s2,s11,s5],5,34,8,10,1,1,4290254197337767,52044046752,4494415134014878,62,668⟩,
 ⟨[s12,s13,s1,s2,s8,s5],5,42,8,10,1,1,5046489577519244,57701588216,5262519945277739,62,727⟩,
 ⟨[s12,s13,s1,s2,s5],6,24,8,10,1,1,3929190355488936,50572019028,4149359948139287,69,595⟩,
 ⟨[s12,s13,s1,s2,s5],7,4,8,10,1,1,2332701398834004,42028064474,2553872402091145,76,448⟩,
 ⟨[s12,s13,s1,s2,s4],2,30,8,10,1,1,1924939400753478,32415578702,2030552581983363,40,639⟩,
 ⟨[s12,s13,s1,s2,s4],2,35,8,10,1,1,2233216020696454,35951542117,2346183675159184,40,676⟩
]
theorem nBatch_49_ok : nBatch_49.all NormalEntry.ok = true := by decide +kernel
def nBatch_50 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s4],2,41,8,10,1,1,2622660563889587,40194698215,2744453586231731,40,719⟩,
 ⟨[s12,s13,s1,s2,s4],2,48,8,10,1,1,3103916274563151,45145046996,3236005559431278,40,771⟩,
 ⟨[s12,s13,s1,s2,s4],2,54,8,10,1,1,3539481549954631,49388203094,3680396202702172,40,815⟩,
 ⟨[s12,s13,s1,s2,s4],3,23,8,10,1,1,2095679122593972,33065129027,2221837224709976,47,588⟩,
 ⟨[s12,s13,s1,s2,s4],3,25,8,10,1,1,2232040217155736,34479514393,2361148631390614,47,602⟩,
 ⟨[s12,s13,s1,s2,s4],3,26,8,10,1,1,2301098066903731,35186707076,2431681637198046,47,610⟩,
 ⟨[s12,s13,s1,s2,s4],3,27,8,10,1,1,2370922303894679,35893899759,2502981030248431,47,617⟩,
 ⟨[s12,s13,s1,s2,s4],3,28,8,10,1,1,2441445759374524,36601092442,2574979641787713,47,624⟩,
 ⟨[s12,s13,s1,s2,s4],3,34,8,10,1,1,2877003716468745,40844248540,3019388535238556,47,668⟩,
 ⟨[s12,s13,s1,s2,s4],3,39,8,10,1,1,3256229213990400,44380211955,3405989813057396,47,705⟩,
 ⟨[s12,s13,s1,s2,s4],3,42,8,10,1,1,3490859942628841,46501790004,3645046009874148,47,727⟩,
 ⟨[s12,s13,s1,s2,s4],3,44,8,10,1,1,3650236884618400,47916175370,3807373263982581,47,741⟩,
 ⟨[s12,s13,s1,s2,s4],3,52,8,10,1,1,4311396421268796,53573716834,4480334049108473,47,800⟩,
 ⟨[s12,s13,s1,s2,s4],4,19,8,10,1,1,2359732836123659,35836257401,2510814451762545,54,558⟩,
 ⟨[s12,s13,s1,s2,s4],4,25,8,10,1,1,2832337490503322,40079413499,2992295610976038,54,602⟩,
 ⟨[s12,s13,s1,s2,s4],4,33,8,10,1,1,3497732981526697,45736954963,3669526441777853,54,661⟩,
 ⟨[s12,s13,s1,s2,s4],4,36,8,10,1,1,3757194246256081,47858533012,3933425958924152,54,683⟩,
 ⟨[s12,s13,s1,s2,s6,s4],4,37,8,10,1,1,3826717237053208,48565725695,4004428367193584,54,690⟩,
 ⟨[s12,s13,s1,s2,s7,s4],4,38,8,10,1,1,3910093216451064,49272918378,4089283764063745,54,698⟩,
 ⟨[s12,s13,s1,s2,s7,s4],4,43,8,10,1,1,4357237039928845,52808881793,4543824674903051,54,734⟩,
 ⟨[s12,s13,s1,s2,s3,s4],4,50,8,10,1,1,4892382925018978,57759230574,5089326482299319,54,785⟩,
 ⟨[s12,s13,s1,s2,s4],5,12,8,10,1,1,2282433929745829,36485807726,2453953930949134,62,507⟩,
 ⟨[s12,s13,s1,s2,s4],5,24,8,10,1,1,3340648935801911,44972119922,3529973083627292,62,595⟩,
 ⟨[s12,s13,s1,s2,s4],5,34,8,10,1,1,4290254197337767,52044046752,4494415134014878,62,668⟩,
 ⟨[s12,s13,s1,s2,s8,s4],5,42,8,10,1,1,5046489577519244,57701588216,5262519945277739,62,727⟩,
 ⟨[s12,s13,s1,s2,s4],6,24,8,10,1,1,3929190355488936,50572019028,4149359948139287,69,595⟩,
 ⟨[s12,s13,s1,s2,s4],7,4,8,10,1,1,2332701398834004,42028064474,2553872402091145,76,448⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,30,8,10,1,1,1924939400753478,32415578702,2030552581983363,40,639⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,35,8,10,1,1,2233216020696454,35951542117,2346183675159184,40,676⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,41,8,10,1,1,2622660563889587,40194698215,2744453586231731,40,719⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,48,8,10,1,1,3103916274563151,45145046996,3236005559431278,40,771⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,54,8,10,1,1,3539481549954631,49388203094,3680396202702172,40,815⟩
]
theorem nBatch_50_ok : nBatch_50.all NormalEntry.ok = true := by decide +kernel
def nBatch_51 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s4,s5],3,23,8,10,1,1,2095679122593972,33065129027,2221837224709976,47,588⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,25,8,10,1,1,2232040217155736,34479514393,2361148631390614,47,602⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,26,8,10,1,1,2301098066903731,35186707076,2431681637198046,47,610⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,27,8,10,1,1,2370922303894679,35893899759,2502981030248431,47,617⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,28,8,10,1,1,2441445759374524,36601092442,2574979641787713,47,624⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,34,8,10,1,1,2877003716468745,40844248540,3019388535238556,47,668⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,39,8,10,1,1,3256229213990400,44380211955,3405989813057396,47,705⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,42,8,10,1,1,3490859942628841,46501790004,3645046009874148,47,727⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,44,8,10,1,1,3650236884618400,47916175370,3807373263982581,47,741⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,52,8,10,1,1,4311396421268796,53573716834,4480334049108473,47,800⟩,
 ⟨[s12,s13,s1,s2,s4,s5],4,19,8,10,1,1,2359732836123659,35836257401,2510814451762545,54,558⟩,
 ⟨[s12,s13,s1,s2,s4,s5],4,25,8,10,1,1,2832337490503322,40079413499,2992295610976038,54,602⟩,
 ⟨[s12,s13,s1,s2,s4,s5],4,33,8,10,1,1,3497732981526697,45736954963,3669526441777853,54,661⟩,
 ⟨[s12,s13,s1,s2,s4,s5],4,36,8,10,1,1,3757194246256081,47858533012,3933425958924152,54,683⟩,
 ⟨[s12,s13,s1,s2,s6,s4,s5],4,37,8,10,1,1,3826717237053208,48565725695,4004428367193584,54,690⟩,
 ⟨[s12,s13,s1,s2,s7,s4,s5],4,38,8,10,1,1,3910093216451064,49272918378,4089283764063745,54,698⟩,
 ⟨[s12,s13,s1,s2,s7,s4,s5],4,43,8,10,1,1,4357237039928845,52808881793,4543824674903051,54,734⟩,
 ⟨[s12,s13,s1,s2,s3,s4,s5],4,50,8,10,1,1,4892382925018978,57759230574,5089326482299319,54,785⟩,
 ⟨[s12,s13,s1,s2,s4,s5],5,12,8,10,1,1,2282433929745829,36485807726,2453953930949134,62,507⟩,
 ⟨[s12,s13,s1,s2,s4,s5],5,24,8,10,1,1,3340648935801911,44972119922,3529973083627292,62,595⟩,
 ⟨[s12,s13,s1,s2,s4,s5],5,34,8,10,1,1,4290254197337767,52044046752,4494415134014878,62,668⟩,
 ⟨[s12,s13,s1,s2,s8,s4,s5],5,42,8,10,1,1,5046489577519244,57701588216,5262519945277739,62,727⟩,
 ⟨[s12,s13,s1,s2,s4,s5],6,24,8,10,1,1,3929190355488936,50572019028,4149359948139287,69,595⟩,
 ⟨[s12,s13,s1,s2,s4,s5],7,4,8,10,1,1,2332701398834004,42028064474,2553872402091145,76,448⟩,
 ⟨[s0,s13,s1,s2],2,15,8,10,1,2,444013253438106,6092411400,495978753080509,57,1134⟩,
 ⟨[s0,s13,s1,s2],2,24,8,10,1,2,617821962459369,7359877440,678648206998936,57,1226⟩,
 ⟨[s0,s13,s1,s2],3,15,8,10,1,2,662076923718865,8082395400,732705140294340,67,1134⟩,
 ⟨[s0,s13,s1,s2],3,19,8,10,1,2,756172912290654,8645713640,830756283360785,67,1175⟩,
 ⟨[s0,s13,s1,s2],4,14,8,10,1,2,852635764113377,9931549840,940933647585392,77,1124⟩,
 ⟨[s0,s13,s1,s2],4,15,8,10,1,2,880140366417882,10072379400,969431299926429,77,1134⟩,
 ⟨[s0,s13,s1,s2],5,9,8,10,1,2,908792156461301,11217386040,1010761938206520,87,1073⟩,
 ⟨[s0,s13,s1,s2],6,8,8,10,1,2,1064322062230838,13066540480,1183927419569653,98,1063⟩
]
theorem nBatch_51_ok : nBatch_51.all NormalEntry.ok = true := by decide +kernel
def nBatch_52 : List NormalEntry := [
 ⟨[s0,s13,s1,s2],2,30,8,10,1,2,740038745766730,8204854800,806772153571073,57,1287⟩,
 ⟨[s0,s13,s1,s2],2,35,8,10,1,2,848680275674814,8909002600,920336319533137,57,1338⟩,
 ⟨[s0,s13,s1,s2],2,41,8,10,1,2,987548267120736,9753979960,1065111474243835,57,1399⟩,
 ⟨[s0,s13,s1,s2],3,23,8,10,1,2,852524671426763,9209031880,931063196991550,67,1216⟩,
 ⟨[s0,s13,s1,s2],3,25,8,10,1,2,901546446191940,9490691000,982062549004055,67,1236⟩,
 ⟨[s0,s13,s1,s2],3,26,8,10,1,2,926268811979478,9631520560,1007773703415257,67,1246⟩,
 ⟨[s0,s13,s1,s2],3,27,8,10,1,2,951132163370316,9772350120,1033625843429759,67,1257⟩,
 ⟨[s0,s13,s1,s2],3,28,8,10,1,2,976136500364455,9913179680,1059618969047562,67,1267⟩,
 ⟨[s0,s13,s1,s2],3,34,8,10,1,2,1131390468750837,10758157040,1220805669175928,67,1328⟩,
 ⟨[s0,s13,s1,s2],3,39,8,10,1,2,1270053418689056,11462304840,1364412562232467,67,1379⟩,
 ⟨[s0,s13,s1,s2],3,42,8,10,1,2,1355307465155386,11884793520,1452632974569789,67,1409⟩,
 ⟨[s0,s13,s1,s2],3,44,8,10,1,2,1413000288841980,12166452640,1512303375503711,67,1429⟩,
 ⟨[s0,s13,s1,s2],4,19,8,10,1,2,992493861080483,10635697640,1085756994735158,77,1175⟩,
 ⟨[s0,s13,s1,s2],4,25,8,10,1,2,1165253651493934,11480675000,1264475085367801,77,1236⟩,
 ⟨[s0,s13,s1,s2],4,33,8,10,1,2,1404581664447196,12607311480,1511747498613319,77,1318⟩,
 ⟨[s0,s13,s1,s2],4,36,8,10,1,2,1501286121678488,13029800160,1611431105954207,77,1348⟩,
 ⟨[s0,s13,s1,s2],4,37,8,10,1,2,1533863657839202,13170629720,1645001692151453,77,1358⟩,
 ⟨[s0,s13,s1,s2],4,43,8,10,1,2,1732927455252927,14015607080,1850023789784370,77,1419⟩,
 ⟨[s0,s13,s1,s2,s3],4,50,6,10,0,1,2426966633020714,19436547200,2551018752941081,77,1410⟩,
 ⟨[s0,s13,s1,s2],5,12,8,10,1,2,1002825629884601,11639874720,1107787345978020,87,1104⟩,
 ⟨[s0,s13,s1,s2],5,24,8,10,1,2,1395250842571983,13329829440,1512180296058202,87,1226⟩,
 ⟨[s0,s13,s1,s2],5,34,8,10,1,2,1741899781214134,14738125040,1868802349194353,87,1328⟩,
 ⟨[s0,s13,s1,s2],7,4,8,10,1,2,1092461810830539,14493206240,1226676718111806,108,1023⟩,
 ⟨[s0,s13,s1,s2],6,25,8,10,1,2,1692668411242859,15460643000,1829300507240230,98,1236⟩,
 ⟨[s0,s13,s1,s2,s5],2,15,8,10,1,2,830217203234477,13446486841,882190056952321,40,529⟩,
 ⟨[s0,s13,s1,s2,s5],2,24,8,10,1,2,1239872637060771,17448726424,1300708970449322,40,595⟩,
 ⟨[s0,s13,s1,s2,s5],3,15,8,10,1,2,1196126179081991,16834530609,1266763147792675,47,529⟩,
 ⟨[s0,s13,s1,s2,s5],3,19,8,10,1,2,1414328789148726,18613303757,1488922127808974,47,558⟩,
 ⟨[s0,s13,s1,s2,s5],4,14,8,10,1,2,1498681962047399,19777881090,1586989691850664,54,522⟩,
 ⟨[s0,s13,s1,s2,s5],4,15,8,10,1,2,1562034658968267,20222574377,1651335742671791,54,529⟩,
 ⟨[s0,s13,s1,s2,s5],5,9,8,10,1,2,1494514196755031,20942458423,1596493703572633,62,485⟩,
 ⟨[s0,s13,s1,s2,s5],6,8,8,10,1,2,1718165616296145,23885808904,1837781792903384,69,478⟩
]
theorem nBatch_52_ok : nBatch_52.all NormalEntry.ok = true := by decide +kernel
def nBatch_53 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s5],2,30,8,10,1,2,1536368433942172,20116886146,1603113753777861,40,639⟩,
 ⟨[s0,s13,s1,s2,s5],2,35,8,10,1,2,1800660711252871,22340352581,1872330186461175,40,676⟩,
 ⟨[s0,s13,s1,s2,s5],2,41,8,10,1,2,2138811407660728,25008512303,2216389869316170,40,719⟩,
 ⟨[s0,s13,s1,s2,s5],3,23,8,10,1,2,1640848659160027,20392076905,1719398367769839,47,588⟩,
 ⟨[s0,s13,s1,s2,s5],3,25,8,10,1,2,1757227517658764,21281463479,1837755411243358,47,602⟩,
 ⟨[s0,s13,s1,s2,s5],3,26,8,10,1,2,1816196689577905,21726156766,1897713675649890,47,610⟩,
 ⟨[s0,s13,s1,s2,s5],3,27,8,10,1,2,1875685689943561,22170850053,1958191768502937,47,617⟩,
 ⟨[s0,s13,s1,s2,s5],3,28,8,10,1,2,1935694518755732,22615543340,2019189689802499,47,624⟩,
 ⟨[s0,s13,s1,s2,s5],3,34,8,10,1,2,2308931202575982,25283703062,2398360928547095,47,668⟩,
 ⟨[s0,s13,s1,s2,s5],3,39,8,10,1,2,2639664609228203,27507169497,2734039797636271,47,705⟩,
 ⟨[s0,s13,s1,s2,s5],3,42,8,10,1,2,2844707004950614,28841249358,2942049470820855,47,727⟩,
 ⟨[s0,s13,s1,s2,s5],3,44,8,10,1,2,2984152942357336,29730635932,3083473593202359,47,741⟩,
 ⟨[s0,s13,s1,s2,s5],4,19,8,10,1,2,1821569025456877,22001347525,1914843524761437,54,558⟩,
 ⟨[s0,s13,s1,s2,s5],4,25,8,10,1,2,2226465382274794,24669507247,2325700004980908,54,602⟩,
 ⟨[s0,s13,s1,s2,s5],4,33,8,10,1,2,2796524001483321,28227053543,2903705455391507,54,661⟩,
 ⟨[s0,s13,s1,s2,s5],4,36,8,10,1,2,3023503317531503,29561133404,3133664833140466,54,683⟩,
 ⟨[s0,s13,s1,s2,s6,s5],4,37,8,10,1,2,3082116812379370,30005826691,3193271681888592,54,690⟩,
 ⟨[s0,s13,s1,s2,s7,s5],4,38,8,10,1,2,3154542205966869,30450519978,3266690429376350,54,698⟩,
 ⟨[s0,s13,s1,s2,s7,s5],4,43,8,10,1,2,3546316753353389,32673986413,3663431746264165,54,734⟩,
 ⟨[s0,s13,s1,s2,s3,s5],4,50,6,10,0,1,4010630751114176,35786839422,4134699221326765,54,785⟩,
 ⟨[s0,s13,s1,s2,s5],5,12,8,10,1,2,1708851522105821,22276538284,1813823874862804,62,507⟩,
 ⟨[s0,s13,s1,s2,s5],5,24,8,10,1,2,2616588147913840,27612857728,2733531884428347,62,595⟩,
 ⟨[s0,s13,s1,s2,s11,s5],5,34,8,10,1,2,3434335941652735,32059790598,3561255831298512,62,668⟩,
 ⟨[s0,s13,s1,s2,s8,s5],5,42,8,10,1,2,4093113655412323,35617336894,4228014467563116,62,727⟩,
 ⟨[s0,s13,s1,s2,s5],6,25,8,10,1,2,3164941460651792,31445594783,3301589541600946,69,602⟩,
 ⟨[s0,s13,s1,s2,s5],7,4,8,10,1,2,1653893467518949,25495079524,1788119376673500,76,448⟩,
 ⟨[s0,s13,s1,s2,s4],2,15,8,10,1,2,830217203234477,13446486841,882190056952321,40,529⟩,
 ⟨[s0,s13,s1,s2,s4],2,24,8,10,1,2,1239872637060771,17448726424,1300708970449322,40,595⟩,
 ⟨[s0,s13,s1,s2,s4],3,15,8,10,1,2,1196126179081991,16834530609,1266763147792675,47,529⟩,
 ⟨[s0,s13,s1,s2,s4],3,19,8,10,1,2,1414328789148726,18613303757,1488922127808974,47,558⟩,
 ⟨[s0,s13,s1,s2,s4],4,14,8,10,1,2,1498681962047399,19777881090,1586989691850664,54,522⟩,
 ⟨[s0,s13,s1,s2,s4],4,15,8,10,1,2,1562034658968267,20222574377,1651335742671791,54,529⟩
]
theorem nBatch_53_ok : nBatch_53.all NormalEntry.ok = true := by decide +kernel
def nBatch_54 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s4],5,9,8,10,1,2,1494514196755031,20942458423,1596493703572633,62,485⟩,
 ⟨[s0,s13,s1,s2,s4],6,8,8,10,1,2,1718165616296145,23885808904,1837781792903384,69,478⟩,
 ⟨[s0,s13,s1,s2,s4],2,30,8,10,1,2,1536368433942172,20116886146,1603113753777861,40,639⟩,
 ⟨[s0,s13,s1,s2,s4],2,35,8,10,1,2,1800660711252871,22340352581,1872330186461175,40,676⟩,
 ⟨[s0,s13,s1,s2,s4],2,41,8,10,1,2,2138811407660728,25008512303,2216389869316170,40,719⟩,
 ⟨[s0,s13,s1,s2,s4],3,23,8,10,1,2,1640848659160027,20392076905,1719398367769839,47,588⟩,
 ⟨[s0,s13,s1,s2,s4],3,25,8,10,1,2,1757227517658764,21281463479,1837755411243358,47,602⟩,
 ⟨[s0,s13,s1,s2,s4],3,26,8,10,1,2,1816196689577905,21726156766,1897713675649890,47,610⟩,
 ⟨[s0,s13,s1,s2,s4],3,27,8,10,1,2,1875685689943561,22170850053,1958191768502937,47,617⟩,
 ⟨[s0,s13,s1,s2,s4],3,28,8,10,1,2,1935694518755732,22615543340,2019189689802499,47,624⟩,
 ⟨[s0,s13,s1,s2,s4],3,34,8,10,1,2,2308931202575982,25283703062,2398360928547095,47,668⟩,
 ⟨[s0,s13,s1,s2,s4],3,39,8,10,1,2,2639664609228203,27507169497,2734039797636271,47,705⟩,
 ⟨[s0,s13,s1,s2,s4],3,42,8,10,1,2,2844707004950614,28841249358,2942049470820855,47,727⟩,
 ⟨[s0,s13,s1,s2,s4],3,44,8,10,1,2,2984152942357336,29730635932,3083473593202359,47,741⟩,
 ⟨[s0,s13,s1,s2,s4],4,19,8,10,1,2,1821569025456877,22001347525,1914843524761437,54,558⟩,
 ⟨[s0,s13,s1,s2,s4],4,25,8,10,1,2,2226465382274794,24669507247,2325700004980908,54,602⟩,
 ⟨[s0,s13,s1,s2,s4],4,33,8,10,1,2,2796524001483321,28227053543,2903705455391507,54,661⟩,
 ⟨[s0,s13,s1,s2,s4],4,36,8,10,1,2,3023503317531503,29561133404,3133664833140466,54,683⟩,
 ⟨[s0,s13,s1,s2,s6,s4],4,37,8,10,1,2,3082116812379370,30005826691,3193271681888592,54,690⟩,
 ⟨[s0,s13,s1,s2,s7,s4],4,38,8,10,1,2,3154542205966869,30450519978,3266690429376350,54,698⟩,
 ⟨[s0,s13,s1,s2,s7,s4],4,43,8,10,1,2,3546316753353389,32673986413,3663431746264165,54,734⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,50,6,10,0,1,4010630751114176,35786839422,4134699221326765,54,785⟩,
 ⟨[s0,s13,s1,s2,s4],5,12,8,10,1,2,1708851522105821,22276538284,1813823874862804,62,507⟩,
 ⟨[s0,s13,s1,s2,s4],5,24,8,10,1,2,2616588147913840,27612857728,2733531884428347,62,595⟩,
 ⟨[s0,s13,s1,s2,s4],5,34,8,10,1,2,3434335941652735,32059790598,3561255831298512,62,668⟩,
 ⟨[s0,s13,s1,s2,s8,s4],5,42,8,10,1,2,4093113655412323,35617336894,4228014467563116,62,727⟩,
 ⟨[s0,s13,s1,s2,s4],6,25,8,10,1,2,3164941460651792,31445594783,3301589541600946,69,602⟩,
 ⟨[s0,s13,s1,s2,s4],7,4,8,10,1,2,1653893467518949,25495079524,1788119376673500,76,448⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,15,8,10,1,2,830217203234477,13446486841,882190056952321,40,529⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,24,8,10,1,2,1239872637060771,17448726424,1300708970449322,40,595⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,15,8,10,1,2,1196126179081991,16834530609,1266763147792675,47,529⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,19,8,10,1,2,1414328789148726,18613303757,1488922127808974,47,558⟩
]
theorem nBatch_54_ok : nBatch_54.all NormalEntry.ok = true := by decide +kernel
def nBatch_55 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s4,s5],4,14,8,10,1,2,1498681962047399,19777881090,1586989691850664,54,522⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,15,8,10,1,2,1562034658968267,20222574377,1651335742671791,54,529⟩,
 ⟨[s0,s13,s1,s2,s4,s5],5,9,8,10,1,2,1494514196755031,20942458423,1596493703572633,62,485⟩,
 ⟨[s0,s13,s1,s2,s4,s5],6,8,8,10,1,2,1718165616296145,23885808904,1837781792903384,69,478⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,30,8,10,1,2,1536368433942172,20116886146,1603113753777861,40,639⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,35,8,10,1,2,1800660711252871,22340352581,1872330186461175,40,676⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,41,8,10,1,2,2138811407660728,25008512303,2216389869316170,40,719⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,23,8,10,1,2,1640848659160027,20392076905,1719398367769839,47,588⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,25,8,10,1,2,1757227517658764,21281463479,1837755411243358,47,602⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,26,8,10,1,2,1816196689577905,21726156766,1897713675649890,47,610⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,27,8,10,1,2,1875685689943561,22170850053,1958191768502937,47,617⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,28,8,10,1,2,1935694518755732,22615543340,2019189689802499,47,624⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,34,8,10,1,2,2308931202575982,25283703062,2398360928547095,47,668⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,39,8,10,1,2,2639664609228203,27507169497,2734039797636271,47,705⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,42,8,10,1,2,2844707004950614,28841249358,2942049470820855,47,727⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,44,8,10,1,2,2984152942357336,29730635932,3083473593202359,47,741⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,19,8,10,1,2,1821569025456877,22001347525,1914843524761437,54,558⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,25,8,10,1,2,2226465382274794,24669507247,2325700004980908,54,602⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,33,8,10,1,2,2796524001483321,28227053543,2903705455391507,54,661⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,36,8,10,1,2,3023503317531503,29561133404,3133664833140466,54,683⟩,
 ⟨[s0,s13,s1,s2,s6,s4,s5],4,37,8,10,1,2,3082116812379370,30005826691,3193271681888592,54,690⟩,
 ⟨[s0,s13,s1,s2,s7,s4,s5],4,38,8,10,1,2,3154542205966869,30450519978,3266690429376350,54,698⟩,
 ⟨[s0,s13,s1,s2,s7,s4,s5],4,43,8,10,1,2,3546316753353389,32673986413,3663431746264165,54,734⟩,
 ⟨[s0,s13,s1,s2,s3,s4,s5],4,50,6,10,0,1,4010630751114176,35786839422,4134699221326765,54,785⟩,
 ⟨[s0,s13,s1,s2,s4,s5],5,12,8,10,1,2,1708851522105821,22276538284,1813823874862804,62,507⟩,
 ⟨[s0,s13,s1,s2,s4,s5],5,24,8,10,1,2,2616588147913840,27612857728,2733531884428347,62,595⟩,
 ⟨[s0,s13,s1,s2,s4,s5],5,34,8,10,1,2,3434335941652735,32059790598,3561255831298512,62,668⟩,
 ⟨[s0,s13,s1,s2,s8,s4,s5],5,42,8,10,1,2,4093113655412323,35617336894,4228014467563116,62,727⟩,
 ⟨[s0,s13,s1,s2,s4,s5],6,25,8,10,1,2,3164941460651792,31445594783,3301589541600946,69,602⟩,
 ⟨[s0,s13,s1,s2,s4,s5],7,4,8,10,1,2,1653893467518949,25495079524,1788119376673500,76,448⟩,
 ⟨[s9,s10,s13,s1,s2],2,15,8,10,1,1,505409406005823,7310229750,567686611928426,57,1134⟩,
 ⟨[s9,s10,s13,s1,s2],2,24,8,10,1,1,693881848405893,8804415600,766496605520810,57,1226⟩
]
theorem nBatch_55_ok : nBatch_55.all NormalEntry.ok = true := by decide +kernel
def nBatch_56 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2],3,15,8,10,1,1,751937640349631,9720189750,836802744432751,67,1134⟩,
 ⟨[s9,s10,s13,s1,s2],3,19,8,10,1,1,852903372371401,10384272350,942379989302577,67,1175⟩,
 ⟨[s9,s10,s13,s1,s2],4,14,8,10,1,1,969234560632289,11964129100,1075530423251044,77,1124⟩,
 ⟨[s9,s10,s13,s1,s2],4,15,8,10,1,1,998784021475950,12130149750,1106237023719587,77,1134⟩,
 ⟨[s9,s10,s13,s1,s2],5,9,8,10,1,1,1042187175515461,13543985850,1165259669693115,87,1073⟩,
 ⟨[s9,s10,s13,s1,s2],6,8,8,10,1,1,1222448944132393,15787925200,1366918105542738,98,1063⟩,
 ⟨[s9,s10,s13,s1,s2],2,30,8,10,1,1,827460085906545,9800539500,906966543816338,57,1287⟩,
 ⟨[s9,s10,s13,s1,s2],2,35,8,10,1,1,943231006038334,10630642750,1028480547943857,57,1338⟩,
 ⟨[s9,s10,s13,s1,s2],2,41,8,10,1,1,1087502931884491,11626766650,1179644174584890,57,1399⟩,
 ⟨[s9,s10,s13,s1,s2],2,48,8,10,1,1,1264856821293140,12788911200,1365038381587561,57,1470⟩,
 ⟨[s9,s10,s13,s1,s2],3,23,8,10,1,1,957337806091280,11048354950,1051425935870512,67,1216⟩,
 ⟨[s9,s10,s13,s1,s2],3,25,8,10,1,1,1010527155070380,11380396250,1106921041273640,67,1236⟩,
 ⟨[s9,s10,s13,s1,s2],3,26,8,10,1,1,1037364867148123,11546416900,1134911631563397,67,1246⟩,
 ⟨[s9,s10,s13,s1,s2],3,27,8,10,1,1,1064364604284663,11712437550,1163064246911951,67,1257⟩,
 ⟨[s9,s10,s13,s1,s2],3,28,8,10,1,1,1091526366479999,11878458200,1191378887319301,67,1267⟩,
 ⟨[s9,s10,s13,s1,s2],3,34,8,10,1,1,1257899504063063,12874582100,1364669294174449,67,1328⟩,
 ⟨[s9,s10,s13,s1,s2],3,39,8,10,1,1,1400999482001294,13704685350,1513533663172750,67,1379⟩,
 ⟨[s9,s10,s13,s1,s2],3,42,8,10,1,1,1488869936637852,14202747300,1604862752445350,67,1409⟩,
 ⟨[s9,s10,s13,s1,s2],3,44,8,10,1,1,1548843080123043,14534788600,1667141652354569,67,1429⟩,
 ⟨[s9,s10,s13,s1,s2],3,52,8,10,1,1,1795470731642628,15862953800,1922992329570266,67,1511⟩,
 ⟨[s9,s10,s13,s1,s2],4,19,8,10,1,1,1118784250913542,12794232350,1230865811656707,77,1175⟩,
 ⟨[s9,s10,s13,s1,s2],4,25,8,10,1,1,1305314268391549,13790356250,1424338666884006,77,1236⟩,
 ⟨[s9,s10,s13,s1,s2],4,33,8,10,1,1,1563094349363355,15118521450,1691375864854868,77,1318⟩,
 ⟨[s9,s10,s13,s1,s2],4,36,8,10,1,1,1662435277319123,15616583400,1794188211685282,77,1348⟩,
 ⟨[s9,s10,s13,s1,s2],4,37,8,10,1,1,1695872970088637,15782604050,1828783044079678,77,1358⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,50,8,10,1,1,2594097458011756,23312018000,2742055718271763,77,1410⟩,
 ⟨[s9,s10,s13,s1,s2],5,12,8,10,1,1,1143210315959501,14042047800,1269767013250405,87,1104⟩,
 ⟨[s9,s10,s13,s1,s2],5,24,8,10,1,1,1563790464714901,16034295600,1704283974458805,87,1226⟩,
 ⟨[s9,s10,s13,s1,s2],5,34,8,10,1,1,1934192609733181,17694502100,2086300129854585,87,1328⟩,
 ⟨[s9,s10,s13,s1,s2],7,5,8,10,1,1,1308710857731299,17699823250,1472228315821627,108,1033⟩,
 ⟨[s9,s10,s13,s1,s2],7,7,8,10,1,1,1393374349904881,18031864550,1559231655722181,108,1053⟩,
 ⟨[s9,s10,s13,s1,s2],6,24,8,10,1,1,1853760232871556,18444255600,2016879993491789,98,1226⟩
]
theorem nBatch_56_ok : nBatch_56.all NormalEntry.ok = true := by decide +kernel
def nBatch_57 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s5],2,15,8,10,1,1,891613355802194,16168604380,953899420099427,40,529⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,24,8,10,1,1,1315932523007294,20946079204,1388559421785815,40,595⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,15,8,10,1,1,1285986895712757,20271677550,1370862551283677,47,529⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,19,8,10,1,1,1511059249229473,22394999694,1600547876887993,47,558⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,14,8,10,1,1,1615280758566310,23843920184,1721588500976149,54,522⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,15,8,10,1,1,1680678314026335,24374750720,1788143560870942,54,529⟩,
 ⟨[s9,s10,s13,s1,s2,s5],5,9,8,10,1,1,1627909215809191,25292840674,1750993458841669,62,485⟩,
 ⟨[s9,s10,s13,s1,s2,s5],6,8,8,10,1,1,1876292498197700,28865083308,2020774736766153,69,478⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,30,8,10,1,1,1623789774081988,24131062420,1703310562514701,40,639⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,35,8,10,1,1,1895211441616390,26785215100,1980477138094263,40,676⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,41,8,10,1,1,2238766072424483,29970198316,2330925658556548,40,719⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,48,8,10,1,1,2665853796990562,33686012068,2766056254385851,40,771⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,23,8,10,1,1,1745661793824544,24518321838,1839763393570664,47,588⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,25,8,10,1,1,1866208226537204,25579982910,1962616312327124,47,602⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,26,8,10,1,1,1927292744746551,26110813446,2024854073558371,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,27,8,10,1,1,1988918130857908,26641643982,2087632702691628,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,28,8,10,1,1,2051084384871277,27172474518,2150952199726897,47,624⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,34,8,10,1,1,2435440237888208,30357457734,2542227510875228,47,668⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,39,8,10,1,1,2770610672540440,33011610414,2883164160636960,47,705⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,42,8,10,1,1,2978269476433080,34604102022,3094282693595300,47,727⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,44,8,10,1,1,3119995733638398,35665763094,3238315436844418,47,741⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,52,8,10,1,1,3708789627335070,39912407382,3836335274716290,47,800⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,19,8,10,1,1,1947859415289936,26498072864,2059954679873615,54,558⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,25,8,10,1,1,2366525999172409,29683056080,2485566290364696,54,602⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,33,8,10,1,1,2955036686399480,33929700368,3083337013069911,54,661⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,36,8,10,1,1,3184652473172137,35522191976,3316425313146872,54,683⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s5],4,37,8,10,1,1,3244126124628804,36053022512,3377056469038307,54,690⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s5],4,38,8,10,1,1,3317402341342092,36583853048,3451490190186363,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s5],4,43,8,10,1,1,3713737463949641,39238005728,3853612834967752,54,734⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s5],4,50,8,10,1,1,4177761576105219,42953819480,4325739478166706,54,785⟩,
 ⟨[s9,s10,s13,s1,s2,s5],5,12,8,10,1,1,1849236208180721,26885332282,1975805748756107,62,507⟩,
 ⟨[s9,s10,s13,s1,s2,s5],5,24,8,10,1,1,2785127770056758,33255298714,2925638500803776,62,595⟩
]
theorem nBatch_57_ok : nBatch_57.all NormalEntry.ok = true := by decide +kernel
def nBatch_58 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s11,s5],5,34,8,10,1,1,3626628770171782,38563604074,3778757159395160,62,668⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s5],5,42,8,10,1,1,4292048609270465,42810248362,4453471125274931,62,727⟩,
 ⟨[s9,s10,s13,s1,s2,s5],6,24,8,10,1,1,3274859636795123,37358371884,3437998311531640,69,595⟩,
 ⟨[s9,s10,s13,s1,s2,s5],7,5,8,10,1,1,1919650341326447,31375664870,2083181475258395,76,456⟩,
 ⟨[s9,s10,s13,s1,s2,s5],7,7,8,10,1,1,2104181057819858,32437325942,2270052769098550,76,470⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,15,8,10,1,1,891613355802194,16168604380,953899420099427,40,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,24,8,10,1,1,1315932523007294,20946079204,1388559421785815,40,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,15,8,10,1,1,1285986895712757,20271677550,1370862551283677,47,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,19,8,10,1,1,1511059249229473,22394999694,1600547876887993,47,558⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,14,8,10,1,1,1615280758566310,23843920184,1721588500976149,54,522⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,15,8,10,1,1,1680678314026335,24374750720,1788143560870942,54,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,9,8,10,1,1,1627909215809191,25292840674,1750993458841669,62,485⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,8,8,10,1,1,1876292498197700,28865083308,2020774736766153,69,478⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,30,8,10,1,1,1623789774081988,24131062420,1703310562514701,40,639⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,35,8,10,1,1,1895211441616390,26785215100,1980477138094263,40,676⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,41,8,10,1,1,2238766072424483,29970198316,2330925658556548,40,719⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,48,8,10,1,1,2665853796990562,33686012068,2766056254385851,40,771⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,23,8,10,1,1,1745661793824544,24518321838,1839763393570664,47,588⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,25,8,10,1,1,1866208226537204,25579982910,1962616312327124,47,602⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,26,8,10,1,1,1927292744746551,26110813446,2024854073558371,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,27,8,10,1,1,1988918130857908,26641643982,2087632702691628,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,28,8,10,1,1,2051084384871277,27172474518,2150952199726897,47,624⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,34,8,10,1,1,2435440237888208,30357457734,2542227510875228,47,668⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,39,8,10,1,1,2770610672540440,33011610414,2883164160636960,47,705⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,42,8,10,1,1,2978269476433080,34604102022,3094282693595300,47,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,44,8,10,1,1,3119995733638398,35665763094,3238315436844418,47,741⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,52,8,10,1,1,3708789627335070,39912407382,3836335274716290,47,800⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,19,8,10,1,1,1947859415289936,26498072864,2059954679873615,54,558⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,25,8,10,1,1,2366525999172409,29683056080,2485566290364696,54,602⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,33,8,10,1,1,2955036686399480,33929700368,3083337013069911,54,661⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,36,8,10,1,1,3184652473172137,35522191976,3316425313146872,54,683⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s4],4,37,8,10,1,1,3244126124628804,36053022512,3377056469038307,54,690⟩
]
theorem nBatch_58_ok : nBatch_58.all NormalEntry.ok = true := by decide +kernel
def nBatch_59 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s7,s4],4,38,8,10,1,1,3317402341342092,36583853048,3451490190186363,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s4],4,43,8,10,1,1,3713737463949641,39238005728,3853612834967752,54,734⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,50,8,10,1,1,4177761576105219,42953819480,4325739478166706,54,785⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,12,8,10,1,1,1849236208180721,26885332282,1975805748756107,62,507⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,24,8,10,1,1,2785127770056758,33255298714,2925638500803776,62,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,34,8,10,1,1,3626628770171782,38563604074,3778757159395160,62,668⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s4],5,42,8,10,1,1,4292048609270465,42810248362,4453471125274931,62,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,24,8,10,1,1,3274859636795123,37358371884,3437998311531640,69,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4],7,5,8,10,1,1,1919650341326447,31375664870,2083181475258395,76,456⟩,
 ⟨[s9,s10,s13,s1,s2,s4],7,7,8,10,1,1,2104181057819858,32437325942,2270052769098550,76,470⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,15,8,10,1,1,891613355802194,16168604380,953899420099427,40,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,24,8,10,1,1,1315932523007294,20946079204,1388559421785815,40,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,15,8,10,1,1,1285986895712757,20271677550,1370862551283677,47,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,19,8,10,1,1,1511059249229473,22394999694,1600547876887993,47,558⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,14,8,10,1,1,1615280758566310,23843920184,1721588500976149,54,522⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,15,8,10,1,1,1680678314026335,24374750720,1788143560870942,54,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],5,9,8,10,1,1,1627909215809191,25292840674,1750993458841669,62,485⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],6,8,8,10,1,1,1876292498197700,28865083308,2020774736766153,69,478⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,30,8,10,1,1,1623789774081988,24131062420,1703310562514701,40,639⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,35,8,10,1,1,1895211441616390,26785215100,1980477138094263,40,676⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,41,8,10,1,1,2238766072424483,29970198316,2330925658556548,40,719⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,48,8,10,1,1,2665853796990562,33686012068,2766056254385851,40,771⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,23,8,10,1,1,1745661793824544,24518321838,1839763393570664,47,588⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,25,8,10,1,1,1866208226537204,25579982910,1962616312327124,47,602⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,26,8,10,1,1,1927292744746551,26110813446,2024854073558371,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,27,8,10,1,1,1988918130857908,26641643982,2087632702691628,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,28,8,10,1,1,2051084384871277,27172474518,2150952199726897,47,624⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,34,8,10,1,1,2435440237888208,30357457734,2542227510875228,47,668⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,39,8,10,1,1,2770610672540440,33011610414,2883164160636960,47,705⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,42,8,10,1,1,2978269476433080,34604102022,3094282693595300,47,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,44,8,10,1,1,3119995733638398,35665763094,3238315436844418,47,741⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,52,8,10,1,1,3708789627335070,39912407382,3836335274716290,47,800⟩
]
theorem nBatch_59_ok : nBatch_59.all NormalEntry.ok = true := by decide +kernel
def nBatch_60 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,19,8,10,1,1,1947859415289936,26498072864,2059954679873615,54,558⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,25,8,10,1,1,2366525999172409,29683056080,2485566290364696,54,602⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,33,8,10,1,1,2955036686399480,33929700368,3083337013069911,54,661⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,36,8,10,1,1,3184652473172137,35522191976,3316425313146872,54,683⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s4,s5],4,37,8,10,1,1,3244126124628804,36053022512,3377056469038307,54,690⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s4,s5],4,38,8,10,1,1,3317402341342092,36583853048,3451490190186363,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s4,s5],4,43,8,10,1,1,3713737463949641,39238005728,3853612834967752,54,734⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4,s5],4,50,8,10,1,1,4177761576105219,42953819480,4325739478166706,54,785⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],5,12,8,10,1,1,1849236208180721,26885332282,1975805748756107,62,507⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],5,24,8,10,1,1,2785127770056758,33255298714,2925638500803776,62,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],5,34,8,10,1,1,3626628770171782,38563604074,3778757159395160,62,668⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s4,s5],5,42,8,10,1,1,4292048609270465,42810248362,4453471125274931,62,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],6,24,8,10,1,1,3274859636795123,37358371884,3437998311531640,69,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],7,5,8,10,1,1,1919650341326447,31375664870,2083181475258395,76,456⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],7,7,8,10,1,1,2104181057819858,32437325942,2270052769098550,76,470⟩,
 ⟨[s0,s14],6,6,8,10,0,1,3938512265718085,12853273968,4056114545724972,226,3084⟩,
 ⟨[s9,s10],2,14,6,10,1,2,955629873586736,7144209100,1016758462710193,217,4069⟩,
 ⟨[s9,s10],3,10,8,10,1,2,1272288991158215,8890086500,1351389704181265,256,3913⟩,
 ⟨[s9,s10],4,9,8,10,1,2,1689258276435449,11134025850,1789768440929794,295,3874⟩,
 ⟨[s9,s10],5,7,8,10,1,2,2014037218181125,13211944550,2134786910283279,334,3796⟩,
 ⟨[s9,s10,s14],6,6,8,10,1,2,2280208142596465,15538710420,2422346061932094,226,3084⟩,
 ⟨[s0,s10],2,14,8,10,1,2,890464019721306,5951581840,941444992152913,217,4069⟩,
 ⟨[s0,s10],3,10,8,10,1,2,1188961393832958,7378247600,1254645667290113,256,3913⟩,
 ⟨[s0,s10],4,9,8,10,1,2,1582246103518416,9227402040,1665578736807771,295,3874⟩,
 ⟨[s0,s10],5,7,8,10,1,2,1887228573882672,10935726920,1987203732729091,334,3796⟩,
 ⟨[s0,s10,s14],6,6,8,10,1,2,2131572564456688,12853273968,2249174844463575,226,3084⟩,
 ⟨[s12,s13],2,14,8,10,1,1,851166989492887,9608300780,933234364182674,119,2356⟩,
 ⟨[s12,s13],3,10,8,10,1,1,1120952256112515,12031701700,1227921489533390,140,2272⟩,
 ⟨[s12,s13],4,9,8,10,1,1,1474913848108554,15104397930,1611187629091749,161,2251⟩,
 ⟨[s12,s13],5,7,8,10,1,1,1756729996830160,17960662390,1920816614425679,182,2208⟩,
 ⟨[s12,s13],6,6,8,10,1,1,2074821379629589,21033358620,2268191237723088,203,2187⟩,
 ⟨[s0,s13],2,14,8,10,1,2,600674797510984,5951581840,651655769942591,119,2356⟩
]
theorem nBatch_60_ok : nBatch_60.all NormalEntry.ok = true := by decide +kernel
def nBatch_61 : List NormalEntry := [
 ⟨[s0,s13],3,10,8,10,1,2,793530496520395,7378247600,859214769977550,140,2272⟩,
 ⟨[s0,s13],4,9,8,10,1,2,1049621063001617,9227402040,1132953696290972,161,2251⟩,
 ⟨[s0,s13],5,7,8,10,1,2,1248546489755463,10935726920,1348521648601882,182,2208⟩,
 ⟨[s0,s13],6,6,8,10,1,2,1472344400268826,12784881360,1589946611883105,203,2187⟩,
 ⟨[s9,s10,s13],2,14,8,10,1,1,659853548045913,7144209100,720982137169370,119,2356⟩,
 ⟨[s9,s10,s13],3,10,8,10,1,1,873305746461513,8890086500,952406459484563,140,2272⟩,
 ⟨[s9,s10,s13],4,9,8,10,1,1,1154644230544320,11134025850,1255154395038665,161,2251⟩,
 ⟨[s9,s10,s13],5,7,8,10,1,1,1376088723373188,13211944550,1496838415475342,182,2208⟩,
 ⟨[s9,s10,s13],6,6,8,10,1,1,1623931148311428,15455883900,1766068984820537,203,2187⟩,
 ⟨[s0,s10,s13],2,14,8,10,1,2,592614202097843,5951581840,643595174529450,119,2356⟩,
 ⟨[s0,s10,s13],3,10,8,10,1,2,786227624266010,7378247600,851911897723165,140,2272⟩,
 ⟨[s0,s10,s13],4,9,8,10,1,2,1041657706967926,9227402040,1124990340257281,161,2251⟩,
 ⟨[s0,s10,s13],5,7,8,10,1,2,1241271057104030,10935726920,1341246215950449,182,2208⟩,
 ⟨[s0,s10,s13],6,6,8,10,1,2,1465181132962220,12784881360,1582783344576499,203,2187⟩,
 ⟨[s15,s1],2,14,8,10,1,1,1794255557953284,17693112020,1945319030544588,73,1448⟩,
 ⟨[s15,s1],3,10,8,10,1,1,2311902920895542,22144690300,2508700066445776,86,1395⟩,
 ⟨[s15,s1],4,9,8,10,1,1,2998693336611776,27794898870,3249353998876542,100,1382⟩,
 ⟨[s15,s1],5,7,8,10,1,1,3554309497463492,33045564010,3856099580518004,113,1356⟩,
 ⟨[s15,s1],6,6,8,10,1,1,4173625653969310,38695772580,4529257946674014,126,1342⟩,
 ⟨[s0,s1],2,14,8,10,0,1,519510404807992,5951581840,570491377239599,73,1448⟩,
 ⟨[s0,s1],3,10,1,1,0,1,675657948185916,7378247600,741342221643071,86,1395⟩,
 ⟨[s0,s1],4,9,1,1,0,1,894245997374706,9227402040,977578630664061,100,1382⟩,
 ⟨[s0,s1],5,7,1,1,0,1,1056214536117462,10935726920,1156189694963881,113,1356⟩,
 ⟨[s0,s1],6,6,1,1,0,1,1242240649278908,12784881360,1359842860893187,126,1342⟩,
 ⟨[s9,s10,s1],2,14,8,10,1,2,533243888982283,7144209100,594372478105740,73,1448⟩,
 ⟨[s9,s10,s1],3,10,8,10,1,2,697373417819963,8890086500,776474130843013,86,1395⟩,
 ⟨[s9,s10,s1],4,9,8,10,1,2,916244823856484,11134025850,1016754988350829,100,1382⟩,
 ⟨[s9,s10,s1],5,7,1,1,1,2,1087322668067329,13211944550,1208072360169483,113,1356⟩,
 ⟨[s9,s10,s1],6,6,1,1,1,2,1276610327642334,15455883900,1418748164151443,126,1342⟩,
 ⟨[s0,s10,s1],2,14,8,10,1,2,466076022669848,5951581840,517056995101455,73,1448⟩,
 ⟨[s0,s10,s1],3,10,8,10,1,2,611549012284219,7378247600,677233285741374,86,1395⟩,
 ⟨[s0,s10,s1],4,9,8,10,1,2,806090947807980,9227402040,889423581097335,100,1382⟩
]
theorem nBatch_61_ok : nBatch_61.all NormalEntry.ok = true := by decide +kernel
def nBatch_62 : List NormalEntry := [
 ⟨[s0,s10,s1],5,7,8,10,1,2,957098746076193,10935726920,1057073904922612,113,1356⟩,
 ⟨[s0,s10,s1],6,6,1,1,1,2,1124838964378870,12784881360,1242441175993149,126,1342⟩,
 ⟨[s12,s13,s1],2,14,8,10,1,1,710967368024593,9608300780,793034742714380,73,1448⟩,
 ⟨[s12,s13,s1],3,10,8,10,1,1,926961471085616,12031701700,1033930704506491,86,1395⟩,
 ⟨[s12,s13,s1],4,9,8,10,1,1,1212450955243301,15104397930,1348724736226496,100,1382⟩,
 ⟨[s12,s13,s1],5,7,8,10,1,1,1440053152590749,17960662390,1604139770186268,113,1356⟩,
 ⟨[s12,s13,s1],6,6,8,10,1,1,1696617199094963,21033358620,1889987057188462,126,1342⟩,
 ⟨[s0,s13,s1],2,14,8,10,1,2,458368227769451,5951581840,509349200201058,73,1448⟩,
 ⟨[s0,s13,s1],3,10,8,10,1,2,596873528251287,7378247600,662557801708442,86,1395⟩,
 ⟨[s0,s13,s1],4,9,8,10,1,2,783786818478094,9227402040,867119451767449,100,1382⟩,
 ⟨[s0,s13,s1],5,7,8,10,1,2,927871994580043,10935726920,1027847153426462,113,1356⟩,
 ⟨[s0,s13,s1],6,6,8,10,1,2,1090883305612852,12784881360,1208485517227131,126,1342⟩,
 ⟨[s9,s10,s13,s1],2,14,8,10,1,1,518234961410977,7144209100,579363550534434,73,1448⟩,
 ⟨[s9,s10,s13,s1],3,10,8,10,1,1,677517078686304,8890086500,756617791709354,86,1395⟩,
 ⟨[s9,s10,s13,s1],4,9,8,10,1,1,889907187656935,11134025850,990417352151280,100,1382⟩,
 ⟨[s9,s10,s13,s1],5,7,8,10,1,1,1056713431503940,13211944550,1177463123606094,113,1356⟩,
 ⟨[s9,s10,s13,s1],6,6,8,10,1,1,1243988198361871,15455883900,1386126034870980,126,1342⟩,
 ⟨[s0,s10,s13,s1],2,14,8,10,1,2,450307632356310,5951581840,501288604787917,73,1448⟩,
 ⟨[s0,s10,s13,s1],3,10,8,10,1,2,589570655996902,7378247600,655254929454057,86,1395⟩,
 ⟨[s0,s10,s13,s1],4,9,8,10,1,2,775823462444403,9227402040,859156095733758,100,1382⟩,
 ⟨[s0,s10,s13,s1],5,7,8,10,1,2,920596561928610,10935726920,1020571720775029,113,1356⟩,
 ⟨[s0,s10,s13,s1],6,6,8,10,1,2,1083720038306246,12784881360,1201322249920525,126,1342⟩,
 ⟨[s0,s10,s13,s1,s5],2,14,8,10,1,2,915968217321196,13001793554,966956239964517,40,522⟩,
 ⟨[s0,s10,s13,s1,s5],3,10,8,10,1,2,1088203596372695,14611064174,1153895102646424,47,492⟩,
 ⟨[s0,s10,s13,s1,s5],4,9,8,10,1,2,1383985185912624,17554414655,1467326146214594,54,485⟩,
 ⟨[s0,s10,s13,s1,s5],5,7,8,10,1,2,1573708998865272,20053071849,1673693275056620,62,470⟩,
 ⟨[s0,s10,s13,s1,s5],6,6,8,10,1,2,1810632748799982,22996422330,1928245171955231,69,463⟩,
 ⟨[s0,s10,s13,s1,s4],2,14,8,10,1,2,915968217321196,13001793554,966956239964517,40,522⟩,
 ⟨[s0,s10,s13,s1,s4],3,10,8,10,1,2,1088203596372695,14611064174,1153895102646424,47,492⟩,
 ⟨[s0,s10,s13,s1,s4],4,9,8,10,1,2,1383985185912624,17554414655,1467326146214594,54,485⟩,
 ⟨[s0,s10,s13,s1,s4],5,7,8,10,1,2,1573708998865272,20053071849,1673693275056620,62,470⟩,
 ⟨[s0,s10,s13,s1,s4],6,6,8,10,1,2,1810632748799982,22996422330,1928245171955231,69,463⟩
]
theorem nBatch_62_ok : nBatch_62.all NormalEntry.ok = true := by decide +kernel
def nBatch_63 : List NormalEntry := [
 ⟨[s16,s2],2,14,8,10,1,1,14339384265767415,53107575100,14792676985688755,57,1124⟩,
 ⟨[s16,s2],3,10,8,10,1,1,18289398261770137,66442776500,18879670387565809,67,1084⟩,
 ⟨[s16,s2],4,9,8,10,1,1,23585277868768258,83383046850,24336987123488940,77,1073⟩,
 ⟨[s16,s2],5,7,8,10,1,1,27875362522598874,99121627550,28780332183888088,87,1053⟩,
 ⟨[s16,s2],6,6,8,10,1,1,32668312771843946,116061897900,33734698254993830,98,1043⟩,
 ⟨[s0,s2],2,14,6,10,0,1,983586058158886,5951581840,1034567030590493,57,1124⟩,
 ⟨[s0,s2],3,10,6,10,0,1,1243316284110122,7378247600,1309000557567277,67,1084⟩,
 ⟨[s0,s2],4,9,8,10,0,1,1626896811040019,9227402040,1710229444329374,77,1073⟩,
 ⟨[s0,s2],5,7,8,10,0,1,1898669859431852,10935726920,1998645018278271,87,1053⟩,
 ⟨[s0,s2],6,6,8,10,0,1,2218642318082519,12784881360,2336244529696798,98,1043⟩,
 ⟨[s9,s10,s2],2,14,6,10,1,2,647664772572506,7144209100,708793361695963,57,1124⟩,
 ⟨[s9,s10,s2],3,10,8,10,1,2,828765883936787,8890086500,907866596959837,67,1084⟩,
 ⟨[s9,s10,s2],4,9,8,10,1,2,1082416917277664,11134025850,1182927081772009,77,1073⟩,
 ⟨[s9,s10,s2],5,7,8,10,1,2,1272796494979003,13211944550,1393546187081157,87,1053⟩,
 ⟨[s9,s10,s2],6,6,8,10,1,2,1491255992824788,15455883900,1633393829333897,98,1043⟩,
 ⟨[s0,s10,s2],2,14,8,10,1,2,582498918707076,5951581840,633479891138683,57,1124⟩,
 ⟨[s0,s10,s2],3,10,8,10,1,2,745438286611530,7378247600,811122560068685,67,1084⟩,
 ⟨[s0,s10,s2],4,9,8,10,1,2,975404744360631,9227402040,1058737377649986,77,1073⟩,
 ⟨[s0,s10,s2],5,7,8,10,1,2,1145987850680550,10935726920,1245963009526969,87,1053⟩,
 ⟨[s0,s10,s2],6,6,8,10,1,2,1342620414685011,12784881360,1460222626299290,98,1043⟩,
 ⟨[s12,s13,s2],2,14,8,10,1,1,726492070107525,9608300780,808559444797312,57,1124⟩,
 ⟨[s12,s13,s2],3,10,8,10,1,1,938468108278727,12031701700,1045437341699602,67,1084⟩,
 ⟨[s12,s13,s2],4,9,8,10,1,1,1223848417212403,15104397930,1360122198195598,77,1073⟩,
 ⟨[s12,s13,s2],5,7,8,10,1,1,1449129728519394,17960662390,1613216346114913,87,1053⟩,
 ⟨[s12,s13,s2],6,6,8,10,1,1,1705557993369209,21033358620,1898927851462708,98,1043⟩,
 ⟨[s0,s13,s2],2,14,8,10,1,2,475999878125622,5951581840,526980850557229,57,1124⟩,
 ⟨[s0,s13,s2],3,10,8,10,1,2,611046348686607,7378247600,676730622143762,67,1084⟩,
 ⟨[s0,s13,s2],4,9,8,10,1,2,798555632105467,9227402040,881888265394822,77,1073⟩,
 ⟨[s0,s13,s2],5,7,8,10,1,2,940011155027871,10935726920,1039986313874290,87,1053⟩,
 ⟨[s0,s13,s2],6,6,8,10,1,2,1101876853335312,12784881360,1219479064949591,98,1043⟩,
 ⟨[s9,s10,s13,s2],2,14,8,10,1,1,535178628660550,7144209100,596307217784007,57,1124⟩,
 ⟨[s9,s10,s13,s2],3,10,8,10,1,1,690821598627725,8890086500,769922311650775,67,1084⟩
]
theorem nBatch_63_ok : nBatch_63.all NormalEntry.ok = true := by decide +kernel
def nBatch_64 : List NormalEntry := [
 ⟨[s9,s10,s13,s2],4,9,8,10,1,1,903578799648170,11134025850,1004088964142515,77,1073⟩,
 ⟨[s9,s10,s13,s2],5,7,8,10,1,1,1067553388645596,13211944550,1188303080747750,87,1053⟩,
 ⟨[s9,s10,s13,s2],6,6,8,10,1,1,1253463601377915,15455883900,1395601437887024,98,1043⟩,
 ⟨[s0,s10,s13,s2],2,14,8,10,1,2,467939282712481,5951581840,518920255144088,57,1124⟩,
 ⟨[s0,s10,s13,s2],3,10,8,10,1,2,603743476432222,7378247600,669427749889377,67,1084⟩,
 ⟨[s0,s10,s13,s2],4,9,8,10,1,2,790592276071776,9227402040,873924909361131,77,1073⟩,
 ⟨[s0,s10,s13,s2],5,7,8,10,1,2,932735722376438,10935726920,1032710881222857,87,1053⟩,
 ⟨[s0,s10,s13,s2],6,6,8,10,1,2,1094713586028706,12784881360,1212315797642985,98,1043⟩,
 ⟨[s0,s10,s13,s2,s4],2,14,8,10,1,2,829832266758899,13001793554,880820289402220,40,522⟩,
 ⟨[s0,s10,s13,s2,s4],3,10,8,10,1,2,991183490807308,14611064174,1056874997081037,47,492⟩,
 ⟨[s0,s10,s13,s2,s4],4,9,8,10,1,2,1263080643572202,17554414655,1346421603874172,54,485⟩,
 ⟨[s0,s10,s13,s2,s4],5,7,8,10,1,2,1440149342437629,20053071849,1540133618628977,62,470⟩,
 ⟨[s0,s10,s13,s2,s4],6,6,8,10,1,2,1659469277167594,22996422330,1777081700322843,69,463⟩,
 ⟨[s15,s1,s2],2,14,8,10,1,1,1761610560939622,17693112020,1912674033530926,57,1124⟩,
 ⟨[s15,s1,s2],3,10,8,10,1,1,2264147022260278,22144690300,2460944167810512,67,1084⟩,
 ⟨[s15,s1,s2],4,9,8,10,1,1,2932933579542878,27794898870,3183594241807644,77,1073⟩,
 ⟨[s15,s1,s2],5,7,8,10,1,1,3473521330487477,33045564010,3775311413541989,87,1053⟩,
 ⟨[s15,s1,s2],6,6,8,10,1,1,4076646436411270,38695772580,4432278729115974,98,1043⟩,
 ⟨[s0,s1,s2],2,14,8,10,0,1,486680306825575,5951581840,537661279257182,57,1124⟩,
 ⟨[s0,s1,s2],3,10,1,1,0,1,627612945278148,7378247600,693297218735303,67,1084⟩,
 ⟨[s0,s1,s2],4,9,1,1,0,1,828154637694479,9227402040,911487270983834,77,1073⟩,
 ⟨[s0,s1,s2],5,7,1,1,0,1,975115666050338,10935726920,1075090824896757,87,1053⟩,
 ⟨[s0,s1,s2],6,6,1,1,0,1,1144947508869535,12784881360,1262549720483814,98,1043⟩,
 ⟨[s9,s10,s1,s2],2,14,8,10,1,2,500413790999867,7144209100,561542380123324,57,1124⟩,
 ⟨[s9,s10,s1,s2],3,10,8,10,1,2,649328414912195,8890086500,728429127935245,67,1084⟩,
 ⟨[s9,s10,s1,s2],4,9,8,10,1,2,850153464176257,11134025850,950663628670602,77,1073⟩,
 ⟨[s9,s10,s1,s2],5,7,1,1,1,2,1006223798000205,13211944550,1126973490102359,87,1053⟩,
 ⟨[s9,s10,s1,s2],6,6,1,1,1,2,1179317187232961,15455883900,1321455023742070,98,1043⟩,
 ⟨[s0,s10,s1,s2],2,14,8,10,1,2,433245924687432,5951581840,484226897119039,57,1124⟩,
 ⟨[s0,s10,s1,s2],3,10,8,10,1,2,563504009376451,7378247600,629188282833606,67,1084⟩,
 ⟨[s0,s10,s1,s2],4,9,8,10,1,2,739999588127753,9227402040,823332221417108,77,1073⟩,
 ⟨[s0,s10,s1,s2],5,7,8,10,1,2,875999876009069,10935726920,975975034855488,87,1053⟩
]
theorem nBatch_64_ok : nBatch_64.all NormalEntry.ok = true := by decide +kernel
def nBatch_65 : List NormalEntry := [
 ⟨[s0,s10,s1,s2],6,6,1,1,1,2,1027545823969497,12784881360,1145148035583776,98,1043⟩,
 ⟨[s0,s10,s1,s2,s4],2,14,8,10,1,2,795138908733850,13001793554,846126931377171,40,522⟩,
 ⟨[s0,s10,s1,s2,s4],3,10,8,10,1,2,950944023751537,14611064174,1016635530025266,47,492⟩,
 ⟨[s0,s10,s1,s2,s4],4,9,8,10,1,2,1212487955628179,17554414655,1295828915930149,54,485⟩,
 ⟨[s0,s10,s1,s2,s4],5,7,8,10,1,2,1383413496070259,20053071849,1483397772261607,62,470⟩,
 ⟨[s0,s10,s1,s2,s4],6,6,1,1,1,2,1592301515108385,22996422330,1709913938263634,69,463⟩,
 ⟨[s12,s13,s1,s2],2,14,8,10,1,1,678137270042176,9608300780,760204644731963,57,1124⟩,
 ⟨[s12,s13,s1,s2],3,10,8,10,1,1,878916468177848,12031701700,985885701598723,67,1084⟩,
 ⟨[s12,s13,s1,s2],4,9,8,10,1,1,1146359595563073,15104397930,1282633376546268,77,1073⟩,
 ⟨[s12,s13,s1,s2],5,7,8,10,1,1,1359198049062362,17960662390,1523284666657881,87,1053⟩,
 ⟨[s12,s13,s1,s2],6,6,8,10,1,1,1599637981536924,21033358620,1793007839630423,98,1043⟩,
 ⟨[s0,s13,s1,s2],2,14,8,10,1,2,425538129787034,5951581840,476519102218641,57,1124⟩,
 ⟨[s0,s13,s1,s2],3,10,8,10,1,2,548828525343519,7378247600,614512798800674,67,1084⟩,
 ⟨[s0,s13,s1,s2],4,9,8,10,1,2,717695458797867,9227402040,801028092087222,77,1073⟩,
 ⟨[s0,s13,s1,s2],5,7,8,10,1,2,846773124512919,10935726920,946748283359338,87,1053⟩,
 ⟨[s0,s13,s1,s2],6,6,8,10,1,2,993590165203479,12784881360,1111192376817758,98,1043⟩,
 ⟨[s0,s13,s1,s2,s4],2,14,8,10,1,2,787431113833453,13001793554,838419136476774,40,522⟩,
 ⟨[s0,s13,s1,s2,s4],3,10,8,10,1,2,936268539718605,14611064174,1001960045992334,47,492⟩,
 ⟨[s0,s13,s1,s2,s4],4,9,8,10,1,2,1190183826298293,17554414655,1273524786600263,54,485⟩,
 ⟨[s0,s13,s1,s2,s4],5,7,8,10,1,2,1354186744574110,20053071849,1454171020765458,62,470⟩,
 ⟨[s0,s13,s1,s2,s4],6,6,8,10,1,2,1558345856342367,22996422330,1675958279497616,69,463⟩,
 ⟨[s9,s10,s13,s1,s2],2,14,8,10,1,1,485404863428561,7144209100,546533452552018,57,1124⟩,
 ⟨[s9,s10,s13,s1,s2],3,10,8,10,1,1,629472075778536,8890086500,708572788801586,67,1084⟩,
 ⟨[s9,s10,s13,s1,s2],4,9,8,10,1,1,823815827976708,11134025850,924325992471053,77,1073⟩,
 ⟨[s9,s10,s13,s1,s2],5,7,8,10,1,1,975614561436816,13211944550,1096364253538970,87,1053⟩,
 ⟨[s9,s10,s13,s1,s2],6,6,8,10,1,1,1146695057952498,15455883900,1288832894461607,98,1043⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,14,8,10,1,1,847297847474979,15637773844,908434930163180,40,522⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,10,8,10,1,1,1016912090153621,17617524870,1096021530615041,47,492⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,9,8,10,1,1,1296304195477134,21189767504,1396824415713133,54,485⟩,
 ⟨[s9,s10,s13,s1,s2,s5],5,7,8,10,1,1,1483028181498007,24231179602,1603788892835213,62,470⟩,
 ⟨[s9,s10,s13,s1,s2,s5],6,6,8,10,1,1,1711450749091386,27803422236,1853600933138831,69,463⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,14,8,10,1,1,847297847474979,15637773844,908434930163180,40,522⟩
]
theorem nBatch_65_ok : nBatch_65.all NormalEntry.ok = true := by decide +kernel
def nBatch_66 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s4],3,10,8,10,1,1,1016912090153621,17617524870,1096021530615041,47,492⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,9,8,10,1,1,1296304195477134,21189767504,1396824415713133,54,485⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,7,8,10,1,1,1483028181498007,24231179602,1603788892835213,62,470⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,6,8,10,1,1,1711450749091386,27803422236,1853600933138831,69,463⟩,
 ⟨[s0,s17,s18,s19,s20,s21,s22],4,14,6,10,0,1,13158598435172480,42295284968,13246928682379623,267,6381⟩,
 ⟨[s0,s23,s24,s25,s26,s27,s28,s29],4,15,6,10,0,1,14631493577477337,57855079518,14720832293686002,237,4957⟩,
 ⟨[s0,s30,s31,s32,s33,s34,s35,s36],5,9,1,1,0,1,4276898054861512,30954268441,4378887573489132,196,2342⟩,
 ⟨[s37,s38,s39,s40,s41,s42,s43],6,8,8,10,1,2,2116478975039203,19522710688,2283494745318909,227,1557⟩,
 ⟨[s37,s38,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,2,3998287509908602,52805114128,4165336562591748,207,1455⟩,
 ⟨[s0,s38,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,0,1,3654789557209859,37843575016,3774419691583210,207,1455⟩,
 ⟨[s46,s47,s48,s49,s50,s51],2,41,6,10,1,4,10976803722388149,50225688794,11269431902890034,308,4418⟩,
 ⟨[s0,s47,s48,s49,s50,s51],2,41,6,10,0,1,6757153711975286,16483669448,6834723648787873,308,4418⟩,
 ⟨[s0,s14],2,44,6,10,0,1,4353676256001039,10678014432,4434193546302318,130,3990⟩,
 ⟨[s52,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,3082334384536067,20691980586,3223199033543473,131,1874⟩,
 ⟨[s0,s53,s54,s55,s56,s57,s58],2,51,6,10,0,1,2684752795781835,17056660536,2772167169397870,131,1874⟩,
 ⟨[s52,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,5195596322535640,34881849327,5336475161411787,120,1725⟩,
 ⟨[s0,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,0,1,4798014733781408,33133825207,4885445184562114,120,1725⟩,
 ⟨[s61,s62,s63,s64,s65,s66,s67],2,54,6,10,1,4,2968164364134106,16817218992,3079148372723168,131,1902⟩,
 ⟨[s0,s62,s63,s64,s65,s66,s67],2,54,6,10,0,1,2859354156239749,17825877744,2949722458216700,131,1902⟩,
 ⟨[s61,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,4,5169678133631080,27779597184,5280673104598334,120,1745⟩,
 ⟨[s0,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,0,1,5060867925736723,33871296448,5151252273132378,120,1745⟩,
 ⟨[s0,s70],3,25,6,10,0,1,9813655898672136,22677313234,9894185188106485,659,11228⟩,
 ⟨[s0,s71],3,26,6,10,0,1,4635682326951151,10016617376,4717187603483746,659,11328⟩,
 ⟨[s0,s71],3,27,6,10,0,1,4763985011885791,10172258352,4846479091853466,659,11428⟩,
 ⟨[s0,s72,s73,s74,s75,s76,s77],3,28,6,10,0,1,10403297568458607,18727988544,10486788851950578,659,9566⟩,
 ⟨[s0,s78,s79,s80,s81,s82],3,30,6,10,0,1,12906080132778981,26109353940,12991556093224556,463,7209⟩,
 ⟨[s83,s84,s85,s86,s87,s88],3,31,6,10,1,4,13412769760342684,68055783392,13760611721214703,363,4882⟩,
 ⟨[s0,s84,s85,s86,s87,s88,s89],3,31,6,10,0,1,10941038119616042,29915739885,11027506534241666,363,4641⟩,
 ⟨[s90,s91,s92,s93,s94,s95,s96],3,32,6,10,1,4,12799713491132537,83597033477,13109088304162174,308,4009⟩,
 ⟨[s0,s91,s92,s93,s94,s95,s96],3,32,6,10,0,1,8351354228587122,26025473656,8438807400740621,308,4009⟩,
 ⟨[s97,s98,s99,s100,s101,s102],3,34,6,10,1,4,9146662883866472,45266893624,9446259907587174,308,3700⟩,
 ⟨[s0,s98,s99,s100,s101,s102],3,34,6,10,0,1,5165383163346727,15307068448,5254802912683226,308,3700⟩
]
theorem nBatch_66_ok : nBatch_66.all NormalEntry.ok = true := by decide +kernel
def nBatch_67 : List NormalEntry := [
 ⟨[s103,s104,s105,s106,s107,s108],3,39,6,10,1,4,6279092167564919,34624927620,6524360450093421,231,3094⟩,
 ⟨[s0,s104,s105,s106,s107,s108],3,39,6,10,0,1,3996389586878919,15022805160,4090752290922650,231,3094⟩,
 ⟨[s109,s110,s111,s112,s113,s114],3,42,6,10,0,1,3104952996412530,20407997184,3258115799038547,165,2029⟩,
 ⟨[s109,s110,s111,s112,s113,s114,s115],3,42,6,10,0,1,3555905931520142,23120530644,3709071446679619,155,1942⟩,
 ⟨[s0,s110,s111,s112,s113,s114,s115],3,42,6,10,0,1,2994359478919609,16738992912,3091689842533404,155,1942⟩,
 ⟨[s109,s110,s111,s112,s113,s114,s115,s116],3,42,6,10,0,1,4500347179318029,30197775780,4653519771722642,149,1900⟩,
 ⟨[s0,s110,s111,s112,s113,s114,s115,s116],3,42,6,10,0,1,3938800726717496,22637598570,4036136988936949,149,1900⟩,
 ⟨[s117,s118,s119,s120,s121,s122,s123],3,44,6,10,1,2,3160155384931288,21025341092,3305019703271487,155,1799⟩,
 ⟨[s0,s118,s119,s120,s121,s122,s123],3,44,6,10,0,1,2750067998301090,17251804384,2849376170314565,155,1799⟩,
 ⟨[s117,s118,s119,s120,s121,s122,s123,s124,s125],3,44,6,10,1,2,5406286338330248,38377161738,5551168008491093,141,1670⟩,
 ⟨[s0,s118,s119,s120,s121,s122,s123,s124,s125],3,44,6,10,0,1,4996198951700050,34048765288,5095523920674429,141,1670⟩,
 ⟨[s126,s127,s128,s129,s130,s131],3,48,6,10,1,2,2943937421365557,19393788960,3094190795434208,165,1945⟩,
 ⟨[s126,s127,s128,s129,s130,s131,s132],3,48,6,10,1,2,3383841832139590,21642201360,3534097454620641,155,1839⟩,
 ⟨[s0,s127,s128,s129,s130,s131,s132],3,48,6,10,0,1,2980050807663736,18277427328,3083314596476571,155,1839⟩,
 ⟨[s126,s127,s128,s129,s130,s131,s132,s133,s134],3,48,6,10,1,2,5734337192556830,37297314582,5884608470151103,141,1696⟩,
 ⟨[s0,s127,s128,s129,s130,s131,s132,s133,s134],3,48,6,10,0,1,5330546168080975,34914692304,5433826594158786,141,1696⟩,
 ⟨[s135,s136,s137,s138,s139,s140],3,52,6,10,0,1,2796939828139594,15708689632,2916869564510891,165,1978⟩,
 ⟨[s135,s136,s137,s138,s139,s140,s141],3,52,6,10,0,1,3276840486332844,17666355212,3396772180369721,155,1867⟩,
 ⟨[s0,s136,s137,s138,s139,s140,s141],3,52,6,10,0,1,3199625066441409,19303050272,3306844472053604,155,1867⟩,
 ⟨[s135,s136,s137,s138,s139,s140,s141,s142,s143],3,52,6,10,0,1,5693223302627132,28997726039,5813166328034836,141,1714⟩,
 ⟨[s0,s136,s137,s138,s139,s140,s141,s142,s143],3,52,6,10,0,1,5616007882735696,35479475924,5723243464773543,141,1714⟩,
 ⟨[s0,s144,s145,s146,s147,s148],4,19,6,10,0,1,6544502200564808,20384504369,6637775083026212,267,5199⟩,
 ⟨[s149,s150,s151,s152,s153,s154,s155],4,25,8,10,1,2,13188677288555172,113810870017,13552685929313603,237,4223⟩,
 ⟨[s0,s150,s151,s152,s153,s154,s155],4,25,6,10,0,1,8413366071924457,30653981664,8512606679104988,237,4223⟩,
 ⟨[s156,s157,s158,s159,s160,s161],4,30,8,10,1,2,6533735375137254,37000793700,6796641890719457,264,3197⟩,
 ⟨[s0,s157,s158,s159,s160,s161],4,30,6,10,0,1,4190648751816187,14923669200,4294838174719114,264,3197⟩,
 ⟨[s0,s157,s158,s159,s160,s161,s162],4,30,6,10,0,1,5704352011922549,22220936614,5808548732092890,237,3015⟩,
 ⟨[s163,s164,s165,s166,s167,s168],4,33,6,10,1,4,4044727558512027,26487858528,4245044713070813,190,2351⟩,
 ⟨[s0,s164,s165,s166,s167,s168],4,33,6,10,0,1,2936640109227785,14418118368,3043807754200796,190,2351⟩,
 ⟨[s0,s164,s165,s166,s167,s168,s169],4,33,6,10,0,1,3590362738794152,16976129185,3697532941777980,179,2274⟩,
 ⟨[s163,s164,s165,s166,s167,s168],4,36,6,10,1,4,4361686051725176,27665640576,4568716109377624,190,2427⟩,
 ⟨[s0,s164,s165,s166,s167,s168],4,36,6,10,0,1,3177444178571630,15005225856,3287591138273045,190,2427⟩
]
theorem nBatch_67_ok : nBatch_67.all NormalEntry.ok = true := by decide +kernel
def nBatch_68 : List NormalEntry := [
 ⟨[s163,s164,s165,s166,s167,s168],4,37,6,10,1,4,4469183376605388,28058234592,4678451068622390,190,2453⟩,
 ⟨[s170,s171,s172,s173,s174,s175,s176],4,43,6,10,1,2,3848292544356533,27558481126,4022057905986989,179,1847⟩,
 ⟨[s0,s171,s172,s173,s174,s175,s176],4,43,6,10,0,1,3258237634528951,18985382648,3375338938835962,179,1847⟩,
 ⟨[s170,s171,s172,s173,s174,s175,s176,s177,s178],4,43,6,10,1,2,6630751611745668,55140140339,6804544555035337,163,1718⟩,
 ⟨[s0,s171,s172,s173,s174,s175,s176,s177,s178],4,43,6,10,0,1,6040696701918086,38308198633,6157817329041082,163,1718⟩,
 ⟨[s179,s180,s181,s182,s183,s184,s185],4,50,6,10,0,1,3652953208862865,19216714200,3785434183461849,179,1859⟩,
 ⟨[s0,s180,s181,s182,s183,s184,s185],4,50,6,10,0,1,3574745561139442,20780222800,3698799024735409,179,1859⟩,
 ⟨[s179,s180,s181,s182,s183,s184,s185,s186,s187],4,50,6,10,0,1,6386514042343213,32384187222,6519008184415219,163,1709⟩,
 ⟨[s0,s180,s181,s182,s183,s184,s185,s186,s187],4,50,6,10,0,1,6308306394619790,37909693498,6432376987686455,163,1709⟩,
 ⟨[s188,s30,s31,s32,s33,s34],5,12,8,10,1,2,4099199393539082,31679367840,4368153924343425,216,2593⟩,
 ⟨[s0,s30,s31,s32,s33,s34,s35,s36],5,12,1,1,0,1,4852865196232109,32545245268,4957847817696076,196,2411⟩,
 ⟨[s189,s190,s191,s192,s193,s194],5,16,8,10,1,2,3712808096131588,28679339808,3950259263023967,216,2352⟩,
 ⟨[s0,s190,s191,s192,s193,s194,s195,s196],5,16,8,10,0,1,4563663358507155,30080842808,4672632198048022,196,2183⟩,
 ⟨[s189,s190,s191,s192,s193,s194],5,24,8,10,1,2,4597609692691884,31727879712,4848257242521967,216,2555⟩,
 ⟨[s0,s190,s191,s192,s193,s194],5,24,8,10,0,1,3143337222496676,14646779904,3260267992933359,216,2555⟩,
 ⟨[s197,s198,s199,s200,s201,s202,s203],5,29,6,10,1,4,3635745565506640,24678693059,3810724680549371,203,1860⟩,
 ⟨[s0,s198,s199,s200,s201,s202,s203],5,29,8,10,0,1,3100630683783172,17385686344,3222550046225495,203,1860⟩,
 ⟨[s0,s198,s199,s200,s201,s202,s203,s204],5,29,8,10,0,1,4287766406922434,25567629948,4409693951308361,196,1803⟩,
 ⟨[s205,s206,s207,s208,s209,s210,s211],5,34,6,10,1,4,3451666578215681,21986770450,3606571746696816,203,1760⟩,
 ⟨[s0,s206,s207,s208,s209,s210,s211],5,34,6,10,0,1,3152768374318137,18667715024,3279674871888340,203,1760⟩,
 ⟨[s0,s206,s207,s208,s209,s210,s211,s212],5,34,6,10,0,1,4165773694540830,24005849414,4292685530245423,196,1703⟩,
 ⟨[s213,s214,s215,s216,s217,s218,s219],5,42,6,10,0,1,3712748560631140,20899943532,3859357802127281,203,1792⟩,
 ⟨[s0,s220,s221,s8],5,42,6,10,0,1,5937547938533199,18960862416,6072432094209514,119,1420⟩,
 ⟨[s222,s223,s224,s225,s226,s227,s228],6,24,8,10,1,2,3827529966465680,24732959592,4014370778423350,227,1881⟩,
 ⟨[s0,s223,s224,s225,s226,s227,s228],6,24,8,10,0,1,3344305906482623,18093641664,3479939203445950,227,1881⟩,
 ⟨[s0,s229,s230,s231,s232,s233],2,68,6,10,0,1,3219800649273301,17287737728,3323949822447540,140,2339⟩,
 ⟨[s0,s229,s230,s231,s232,s233,s234,s235,s236],2,68,6,10,0,1,7083905414687300,40714292608,7188078014416419,120,2020⟩,
 ⟨[s0,s237,s238,s239,s240,s241],3,66,6,10,0,1,3594502892867070,18886316736,3715562950863185,165,2290⟩,
 ⟨[s0,s237,s238,s239,s240,s241,s242,s243,s244],3,66,6,10,0,1,7678662549401556,41954551728,7799745675632663,141,1978⟩,
 ⟨[s245,s246,s247,s248,s249,s250],4,62,6,10,0,1,3972400364849333,18280615360,4115227113795361,190,2190⟩,
 ⟨[s245,s246,s247,s248,s249,s250,s251],4,62,6,10,0,1,4563066264643351,20346111260,4705895079085279,179,2066⟩,
 ⟨[s0,s246,s247,s248,s249,s250,s251],4,62,6,10,0,1,4520798856530432,23857091632,4656770307478895,179,2066⟩
]
theorem nBatch_68_ok : nBatch_68.all NormalEntry.ok = true := by decide +kernel
def nBatch_69 : List NormalEntry := [
 ⟨[s245,s246,s247,s248,s249,s250,s251,s252,s253],4,62,6,10,0,1,7906263418748183,31395796160,8049103282875011,163,1891⟩,
 ⟨[s0,s246,s247,s248,s249,s250,s251,s252,s253],4,62,6,10,0,1,7863996010635263,42103919704,7999985708411798,163,1891⟩,
 ⟨[s0,s254,s255,s256,s257,s258,s259],5,51,6,10,0,1,4093229422844908,23026612536,4237092179849903,203,1860⟩,
 ⟨[s0,s220,s221,s8],5,51,6,10,0,1,7143319689486401,20891778648,7287180311657508,119,1547⟩,
 ⟨[s0,s260,s261,s262,s263,s264,s265],6,32,6,10,0,1,3330796306459398,20144887552,3474443110930277,227,1656⟩,
 ⟨[s0,s260,s261,s262,s263,s264,s265,s266,s267],6,32,6,10,0,1,6105217440221650,40117524928,6248884217329905,207,1530⟩,
 ⟨[s268,s269,s270,s271,s272,s273,s274,s275,s276],7,8,8,10,1,2,3335305509600268,38828687956,3486479607140443,228,1211⟩,
 ⟨[s0,s269,s270,s271,s272,s273,s274,s275,s276],7,8,8,10,1,2,3217276623635275,35610542464,3355535422035070,228,1211⟩,
 ⟨[s0,s14,s5],2,44,6,10,0,1,7654804839884077,26342592164,7735337794763088,40,741⟩,
 ⟨[s0,s14,s5],2,48,6,10,0,1,8432235177863774,28121365312,8516707457040877,40,771⟩,
 ⟨[s0,s14,s5],2,51,6,10,0,1,9032013185677005,29455445173,9119439958077677,40,793⟩,
 ⟨[s0,s5],3,25,6,10,0,1,12126058026198856,21281463479,12206585919783450,47,602⟩,
 ⟨[s0,s5],3,26,6,10,0,1,12561062996044262,21726156766,12642579982116247,47,610⟩,
 ⟨[s0,s5],3,27,6,10,0,1,13000343623390067,22170850053,13082849701949443,47,617⟩,
 ⟨[s0,s5],3,28,6,10,0,1,13443899908236273,22615543340,13527395079283040,47,624⟩,
 ⟨[s0,s5],3,30,6,10,0,1,14343839450429885,23504929914,14429312806451434,47,639⟩,
 ⟨[s0,s5],3,31,6,10,0,1,14800223518460338,23949623201,14886685966969278,47,646⟩,
 ⟨[s0,s5],3,32,6,10,0,1,15260882438794327,24394316488,15348333979790658,47,654⟩,
 ⟨[s0,s5],3,34,6,10,0,1,16195027251963507,25283703062,16284456977934620,47,668⟩,
 ⟨[s0,s5],3,39,6,10,0,1,18605214145715975,27507169497,18699589334124043,47,705⟩,
 ⟨[s0,s14,s5],3,42,6,10,0,1,9618342036932807,28841249358,9715684502803048,47,727⟩,
 ⟨[s0,s14,s5],3,44,6,10,0,1,10071775638346264,29730635932,10171096289191287,47,741⟩,
 ⟨[s0,s14,s5],3,48,6,10,0,1,10997735272033105,31509409080,11101012292827692,47,771⟩,
 ⟨[s0,s14,s5],3,52,6,10,0,1,11949150534165557,33288182228,12056383924909708,47,800⟩,
 ⟨[s0,s14,s5],5,29,6,10,0,1,10546110828504705,29836324163,10668042641584847,62,632⟩,
 ⟨[s0,s14,s5],2,68,6,10,0,1,12701226344696636,37015231052,12805395245364199,40,917⟩,
 ⟨[s0,s14,s5],3,66,6,10,0,1,15479571073135889,39513888246,15600651758703514,47,903⟩,
 ⟨[s0,s14,s5],4,62,6,10,0,1,17524407286335955,41123158866,17660396003351652,54,873⟩,
 ⟨[s0,s14,s5],5,51,6,10,0,1,17062695397052242,39619576477,17206574747021178,62,793⟩,
 ⟨[s0,s14,s5],6,32,6,10,0,1,13360772179930742,34558447792,13504433397961861,69,654⟩,
 ⟨[s0,s14,s5],7,8,6,10,0,1,7204482559252926,27273852672,7342733020962929,76,478⟩,
 ⟨[s0,s14,s4],2,44,6,10,0,1,7654804839884077,26342592164,7735337794763088,40,741⟩
]
theorem nBatch_69_ok : nBatch_69.all NormalEntry.ok = true := by decide +kernel
def nBatch_70 : List NormalEntry := [
 ⟨[s0,s14,s4],2,48,6,10,0,1,8432235177863774,28121365312,8516707457040877,40,771⟩,
 ⟨[s0,s14,s4],2,51,6,10,0,1,9032013185677005,29455445173,9119439958077677,40,793⟩,
 ⟨[s0,s4],3,26,6,10,0,1,12561062996044262,21726156766,12642579982116247,47,610⟩,
 ⟨[s0,s4],3,30,6,10,0,1,14343839450429885,23504929914,14429312806451434,47,639⟩,
 ⟨[s0,s4],3,31,6,10,0,1,14800223518460338,23949623201,14886685966969278,47,646⟩,
 ⟨[s0,s4],3,32,6,10,0,1,15260882438794327,24394316488,15348333979790658,47,654⟩,
 ⟨[s0,s4],3,34,6,10,0,1,16195027251963507,25283703062,16284456977934620,47,668⟩,
 ⟨[s0,s4],3,39,6,10,0,1,18605214145715975,27507169497,18699589334124043,47,705⟩,
 ⟨[s0,s14,s4],3,42,6,10,0,1,9618342036932807,28841249358,9715684502803048,47,727⟩,
 ⟨[s0,s14,s4],3,44,6,10,0,1,10071775638346264,29730635932,10171096289191287,47,741⟩,
 ⟨[s0,s14,s4],3,48,6,10,0,1,10997735272033105,31509409080,11101012292827692,47,771⟩,
 ⟨[s0,s14,s4],3,52,6,10,0,1,11949150534165557,33288182228,12056383924909708,47,800⟩,
 ⟨[s0,s14,s4],5,29,6,10,0,1,10546110828504705,29836324163,10668042641584847,62,632⟩,
 ⟨[s0,s14,s4],2,68,6,10,0,1,12701226344696636,37015231052,12805395245364199,40,917⟩,
 ⟨[s0,s14,s4],3,66,6,10,0,1,15479571073135889,39513888246,15600651758703514,47,903⟩,
 ⟨[s0,s14,s4],4,62,6,10,0,1,17524407286335955,41123158866,17660396003351652,54,873⟩,
 ⟨[s0,s14,s4],5,51,6,10,0,1,17062695397052242,39619576477,17206574747021178,62,793⟩,
 ⟨[s0,s14,s4],6,32,6,10,0,1,13360772179930742,34558447792,13504433397961861,69,654⟩,
 ⟨[s0,s14,s4],7,8,6,10,0,1,7204482559252926,27273852672,7342733020962929,76,478⟩,
 ⟨[s9,s10,s30,s31,s32,s33,s34,s35,s36],5,9,8,10,1,2,4155559324182723,37379724316,4278655654098843,196,2342⟩,
 ⟨[s9,s10,s38,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,2,3757358339817838,45732292892,3901857445595875,207,1455⟩,
 ⟨[s9,s10,s47,s48,s49,s50,s51],2,41,6,10,1,2,4442741777758878,19776722870,4534891170415497,217,4418⟩,
 ⟨[s9,s10,s14],2,44,6,10,1,2,2277361524250196,12732223080,2372949224742513,130,3990⟩,
 ⟨[s9,s10,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,2745824757609234,20425338090,2849459306666033,131,1874⟩,
 ⟨[s9,s10,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,4859086695608807,39826948360,4962740646275876,120,1725⟩,
 ⟨[s9,s10,s62,s63,s64,s65,s66,s67],2,54,6,10,1,2,2923538162783353,21343303860,3030618982141410,131,1902⟩,
 ⟨[s9,s10,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,2,5125051932280327,40725498760,5232152133833284,120,1745⟩,
 ⟨[s9,s10],3,30,6,10,1,2,2338045632330845,12210499500,2440203909594175,256,4693⟩,
 ⟨[s9,s10],3,31,6,10,1,2,2394322634781842,12376520150,2497633790257186,256,4732⟩,
 ⟨[s9,s10,s91,s92,s93,s94,s95,s96],3,32,6,10,1,2,6865554564917126,31264244026,6970037320307710,256,4009⟩,
 ⟨[s9,s10,s98,s99,s100,s101,s102],3,34,6,10,1,2,4018331625038532,18383518120,4125106924085938,256,3700⟩,
 ⟨[s9,s10,s104,s105,s106,s107,s108],3,39,6,10,1,2,3478257978737290,18016611150,3590796471834546,231,3094⟩
]
theorem nBatch_70_ok : nBatch_70.all NormalEntry.ok = true := by decide +kernel
def nBatch_71 : List NormalEntry := [
 ⟨[s9,s10,s110,s111,s112,s113,s114,s115],3,42,6,10,1,2,2885469794754708,20081400780,3001468489215686,155,1942⟩,
 ⟨[s9,s10,s110,s111,s112,s113,s114,s115,s116],3,42,6,10,1,2,3829911042552595,27196163694,3945916851776487,149,1900⟩,
 ⟨[s9,s10,s118,s119,s120,s121,s122,s123],3,44,6,10,1,2,2826487005030843,20693377960,2944791735851729,155,1799⟩,
 ⟨[s9,s10,s118,s119,s120,s121,s122,s123,s124,s125],3,44,6,10,1,2,5072617958429803,40935126164,5190942930998893,141,1670⟩,
 ⟨[s9,s10,s127,s128,s129,s130,s131,s132],3,48,6,10,1,2,3065387883349170,21917332320,3188304686889872,155,1839⟩,
 ⟨[s9,s10,s14,s277],3,48,6,10,1,2,8467897093564505,37286297826,8590829266070713,116,1538⟩,
 ⟨[s9,s10],4,19,6,10,1,2,2311919360342632,12794232350,2424000921085797,295,4264⟩,
 ⟨[s9,s10,s150,s151,s152,s153,s154,s155],4,25,6,10,1,2,7040108413062557,36848714710,7159155869913474,237,4223⟩,
 ⟨[s9,s10,s157,s158,s159,s160,s161],4,30,6,10,1,2,3684697941926170,17937325500,3809511355409037,264,3197⟩,
 ⟨[s9,s10,s157,s158,s159,s160,s161,s162],4,30,6,10,1,2,5198401202032532,26712050620,5323223390240519,237,3015⟩,
 ⟨[s9,s10,s164,s165,s166,s167,s168],4,33,6,10,1,2,2766491282639088,17311489920,2894774991099071,190,2351⟩,
 ⟨[s9,s10,s164,s165,s166,s167,s168,s169],4,33,6,10,1,2,3420213912205454,20402088814,3548500711264331,179,2274⟩,
 ⟨[s9,s10,s164,s165,s166,s167,s168],4,36,6,10,1,2,2976669690212561,18008912640,3108425016907960,190,2427⟩,
 ⟨[s9,s10,s171,s172,s173,s174,s175,s176],4,43,6,10,1,2,3341810175432791,22797349370,3481669105794544,179,1847⟩,
 ⟨[s9,s10,s171,s172,s173,s174,s175,s176,s177,s178],4,43,6,10,1,2,6124269242821926,46071532244,6264151447366553,163,1718⟩,
 ⟨[s9,s10,s30,s31,s32,s33,s34,s35,s36],5,12,8,10,1,2,4699103824107753,39270707038,4825685750057895,196,2411⟩,
 ⟨[s9,s10,s190,s191,s192,s193,s194,s195,s196],5,16,8,10,1,2,4481151286786750,36267117190,4612375149215444,196,2183⟩,
 ⟨[s9,s10,s190,s191,s192,s193,s194],5,24,6,10,1,2,2992768446841088,17629181760,3133263551471152,216,2555⟩,
 ⟨[s9,s10,s198,s199,s200,s201,s202,s203],5,29,6,10,1,2,3155239173411717,20923469110,3301543747414631,203,1860⟩,
 ⟨[s9,s10,s198,s199,s200,s201,s202,s203,s204],5,29,6,10,1,2,4342374896550980,30779667534,4488689326752318,196,1803⟩,
 ⟨[s9,s10,s206,s207,s208,s209,s210,s211],5,34,6,10,1,2,3249385757047811,22453412060,3401498036079175,203,1760⟩,
 ⟨[s9,s10,s206,s207,s208,s209,s210,s211,s212],5,34,6,10,1,2,4262391077270504,28897273078,4414509800162886,196,1703⟩,
 ⟨[s9,s10,s220,s221,s8],5,42,6,10,1,2,4814546626466944,22772184540,4975949104407588,119,1420⟩,
 ⟨[s9,s10,s223,s224,s225,s226,s227,s228],6,24,6,10,1,2,3404257906403132,21803486160,3567381026253925,227,1881⟩,
 ⟨[s278,s229,s230,s231,s232,s233],2,66,6,10,0,1,3237403676329666,17048869056,3366038688700940,140,2289⟩,
 ⟨[s9,s10,s229,s230,s231,s232,s233],2,66,6,10,1,2,3131092282572020,20163219840,3251953331188009,140,2289⟩,
 ⟨[s278,s229,s230,s231,s232,s233,s234,s235,s236],2,66,6,10,0,1,6909113432981008,30733923336,7037762130406562,120,1977⟩,
 ⟨[s9,s10,s229,s230,s231,s232,s233,s234,s235,s236],2,66,6,10,1,2,6802802039223362,47677453464,6923690602072975,120,1977⟩,
 ⟨[s279,s237,s238,s239,s240,s241],3,64,6,10,0,1,3552630073134378,17680526656,3688471766312509,165,2240⟩,
 ⟨[s9,s10,s237,s238,s239,s240,s241],3,64,6,10,1,2,3538981206515902,22108231360,3680341596017468,165,2240⟩,
 ⟨[s279,s237,s238,s239,s240,s241,s242,s243,s244],3,64,6,10,0,1,7429482301110671,31116003824,7565337429765970,141,1934⟩,
 ⟨[s9,s10,s237,s238,s239,s240,s241,s242,s243,s244],3,64,6,10,1,2,7415833434492194,49188243728,7557220904006128,141,1934⟩
]
theorem nBatch_71_ok : nBatch_71.all NormalEntry.ok = true := by decide +kernel
def nBatch_72 : List NormalEntry := [
 ⟨[s280,s254,s255,s256,s257,s258,s259],5,49,6,10,0,1,3911361466397853,19321107867,4049814915495616,203,1813⟩,
 ⟨[s280,s254,s255,s256,s257,s258,s259,s281,s282],5,49,6,10,0,1,6791753159372117,31065929154,6930218353291167,185,1663⟩,
 ⟨[s9,s10,s220,s221,s8],5,49,6,10,1,2,5544195344676586,24559248630,5713728254801020,119,1518⟩,
 ⟨[s283,s260,s261,s262,s263,s264,s265],6,31,6,10,0,1,3379944022474304,20146199813,3530029823061946,227,1632⟩,
 ⟨[s283,s260,s261,s262,s263,s264,s265,s266,s267],6,31,6,10,0,1,6058815718277979,39457189382,6208920829855190,207,1509⟩,
 ⟨[s9,s10,s14,s5],2,44,6,10,1,2,5578490108133233,31562689924,5674096639092394,40,741⟩,
 ⟨[s9,s10,s14,s5],2,48,6,10,1,2,6146912320075564,33686012068,6247114777470853,40,771⟩,
 ⟨[s9,s10,s14,s5],2,51,6,10,1,2,6585668363069435,35278503676,6689317765291820,40,793⟩,
 ⟨[s9,s10,s5],3,30,6,10,1,2,6108475339753055,28234135590,6210649640652475,47,639⟩,
 ⟨[s9,s10,s5],3,31,6,10,1,2,6298118962401009,28764966126,6401446506322329,47,646⟩,
 ⟨[s9,s10,s5],3,32,6,10,1,2,6489488675174597,29295796662,6593969462117817,47,654⟩,
 ⟨[s9,s10,s14,s5],3,44,6,10,1,2,7275043866437659,35665763094,7393363569643679,47,741⟩,
 ⟨[s9,s10,s14,s5],3,48,6,10,1,2,7948881831214168,37789085238,8071814506507788,47,771⟩,
 ⟨[s9,s10,s5],4,30,6,10,1,2,7650187052735372,32337208760,7775014866101499,54,639⟩,
 ⟨[s9,s10,s7,s5],4,43,6,10,1,2,6884563078506167,39238005728,7024438449524278,54,734⟩,
 ⟨[s9,s10,s3,s5],4,50,6,10,1,2,7387508829222230,42953819480,7535486731283717,54,785⟩,
 ⟨[s9,s10,s5],5,16,6,10,1,2,5830845815125178,29008654426,5962062419091108,62,536⟩,
 ⟨[s9,s10,s11,s5],5,29,6,10,1,2,6276616278987787,35909451394,6422935838972985,62,632⟩,
 ⟨[s9,s10,s11,s5],5,34,6,10,1,2,7145786294841760,38563604074,7297914684065138,62,668⟩,
 ⟨[s9,s10,s8,s5],5,42,6,10,1,2,7518562074394315,42810248362,7679984590398781,62,727⟩,
 ⟨[s9,s10,s14,s5],7,2,8,10,1,2,3706047908136143,29783173262,3866068176047975,76,434⟩,
 ⟨[s9,s10,s14,s5],2,66,6,10,1,2,8939386437068058,43240961716,9060270563425923,40,903⟩,
 ⟨[s9,s10,s14,s5],3,64,6,10,1,2,10833788515103101,46282373814,10975173078747121,47,888⟩,
 ⟨[s9,s10,s3,s5],4,62,6,10,1,2,9400607878706702,49323785912,9562475833985405,54,873⟩,
 ⟨[s9,s10,s8,s5],5,49,6,10,1,2,8715029725092345,46526062114,8884584602030263,62,778⟩,
 ⟨[s9,s10,s14,s5],6,31,6,10,1,2,9277834836619556,41074185636,9449135702179601,69,646⟩,
 ⟨[s9,s10,s14,s5],7,8,6,10,1,2,5054746902231585,32968156478,5221788902183649,76,478⟩,
 ⟨[s9,s10,s14,s4],2,44,6,10,1,2,5578490108133233,31562689924,5674096639092394,40,741⟩,
 ⟨[s9,s10,s14,s4],2,48,6,10,1,2,6146912320075564,33686012068,6247114777470853,40,771⟩,
 ⟨[s9,s10,s14,s4],2,51,6,10,1,2,6585668363069435,35278503676,6689317765291820,40,793⟩,
 ⟨[s9,s10,s4],3,30,6,10,1,2,6108475339753055,28234135590,6210649640652475,47,639⟩,
 ⟨[s9,s10,s4],3,31,6,10,1,2,6298118962401009,28764966126,6401446506322329,47,646⟩
]
theorem nBatch_72_ok : nBatch_72.all NormalEntry.ok = true := by decide +kernel
def nBatch_73 : List NormalEntry := [
 ⟨[s9,s10,s4],3,32,6,10,1,2,6489488675174597,29295796662,6593969462117817,47,654⟩,
 ⟨[s9,s10,s14,s4],3,44,6,10,1,2,7275043866437659,35665763094,7393363569643679,47,741⟩,
 ⟨[s9,s10,s14,s4],3,48,6,10,1,2,7948881831214168,37789085238,8071814506507788,47,771⟩,
 ⟨[s9,s10,s4],4,30,6,10,1,2,7650187052735372,32337208760,7775014866101499,54,639⟩,
 ⟨[s9,s10,s7,s4],4,43,6,10,1,2,6884563078506167,39238005728,7024438449524278,54,734⟩,
 ⟨[s9,s10,s3,s4],4,50,6,10,1,2,7387508829222230,42953819480,7535486731283717,54,785⟩,
 ⟨[s9,s10,s4],5,16,6,10,1,2,5830845815125178,29008654426,5962062419091108,62,536⟩,
 ⟨[s9,s10,s11,s4],5,29,6,10,1,2,6276616278987787,35909451394,6422935838972985,62,632⟩,
 ⟨[s9,s10,s11,s4],5,34,6,10,1,2,7145786294841760,38563604074,7297914684065138,62,668⟩,
 ⟨[s9,s10,s8,s4],5,42,6,10,1,2,7518562074394315,42810248362,7679984590398781,62,727⟩,
 ⟨[s9,s10,s14,s4],7,2,8,10,1,2,3706047908136143,29783173262,3866068176047975,76,434⟩,
 ⟨[s9,s10,s14,s4],2,66,6,10,1,2,8939386437068058,43240961716,9060270563425923,40,903⟩,
 ⟨[s9,s10,s14,s4],3,64,6,10,1,2,10833788515103101,46282373814,10975173078747121,47,888⟩,
 ⟨[s9,s10,s3,s4],4,62,6,10,1,2,9400607878706702,49323785912,9562475833985405,54,873⟩,
 ⟨[s9,s10,s8,s4],5,49,6,10,1,2,8715029725092345,46526062114,8884584602030263,62,778⟩,
 ⟨[s9,s10,s14,s4],6,31,6,10,1,2,9277834836619556,41074185636,9449135702179601,69,646⟩,
 ⟨[s9,s10,s14,s4],7,8,6,10,1,2,5054746902231585,32968156478,5221788902183649,76,478⟩,
 ⟨[s0,s10],2,15,8,10,1,2,929370022446921,6092411400,981335522089324,217,4108⟩,
 ⟨[s0,s10],2,24,8,10,1,2,1291440089152012,7359877440,1352266333691579,217,4459⟩,
 ⟨[s0,s10],3,15,8,10,1,2,1432358079501862,8082395400,1502986296077337,256,4108⟩,
 ⟨[s0,s10],3,19,8,10,1,2,1631841871759327,8645713640,1706425242829458,256,4264⟩,
 ⟨[s0,s10],4,14,8,10,1,2,1875833385241671,9931549840,1964131268713686,295,4069⟩,
 ⟨[s0,s10],4,15,8,10,1,2,1935345234010275,10072379400,2024636167518822,295,4108⟩,
 ⟨[s0,s10,s30,s31,s32,s33,s34,s35,s36],5,9,8,10,1,2,4022448638631249,30954268441,4124438157258869,196,2342⟩,
 ⟨[s0,s10,s38,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,2,3599634406958832,37843575016,3719264541332183,207,1455⟩,
 ⟨[s0,s10],2,30,8,10,1,2,1544735919552782,8204854800,1611469327357125,217,4693⟩,
 ⟨[s0,s10],2,35,8,10,1,2,1763097789841526,8909002600,1834753833699849,217,4888⟩,
 ⟨[s0,s10,s47,s48,s49,s50,s51],2,41,8,10,1,2,4313096724002292,16483669448,4390666660814879,217,4418⟩,
 ⟨[s0,s10,s14],2,44,8,10,1,2,2139657787190111,10678014432,2220175077491390,130,3990⟩,
 ⟨[s0,s10,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,2588904635511949,17056660536,2676319009127984,131,1874⟩,
 ⟨[s0,s10,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,4702166573511522,33133825207,4789597024292228,120,1725⟩,
 ⟨[s0,s10,s62,s63,s64,s65,s66,s67],2,54,6,10,1,2,2757980639768458,17825877744,2848348941745409,131,1902⟩
]
theorem nBatch_73_ok : nBatch_73.all NormalEntry.ok = true := by decide +kernel
def nBatch_74 : List NormalEntry := [
 ⟨[s0,s10,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,2,4959494409265432,33871296448,5049878756661087,120,1745⟩,
 ⟨[s0,s10],3,23,8,10,1,2,1835562425910045,9209031880,1914100951474832,256,4420⟩,
 ⟨[s0,s10],3,25,8,10,1,2,1939011443243998,9490691000,2019527546056113,256,4498⟩,
 ⟨[s0,s10],3,26,8,10,1,2,1991133148122950,9631520560,2072638039558729,256,4537⟩,
 ⟨[s0,s10],3,27,8,10,1,2,2043519650476553,9772350120,2126013330535996,256,4576⟩,
 ⟨[s0,s10],3,28,8,10,1,2,2096170950304807,9913179680,2179653418987914,256,4615⟩,
 ⟨[s0,s10],3,30,8,10,1,2,2202267942385268,10194838800,2287727988315703,256,4693⟩,
 ⟨[s0,s10],3,31,8,10,1,2,2255713727264360,10335668360,2342162561818459,256,4732⟩,
 ⟨[s0,s10,s91,s92,s93,s94,s95,s96],3,32,8,10,1,2,6724094567040973,26025473656,6811547739194472,256,4009⟩,
 ⟨[s0,s10,s98,s99,s100,s101,s102],3,34,8,10,1,2,3871109824564927,15307068448,3960529573901426,256,3700⟩,
 ⟨[s0,s10,s104,s105,s106,s107,s108],3,39,8,10,1,2,3316283876296155,15022805160,3410646580339886,231,3094⟩,
 ⟨[s0,s10,s110,s111,s112,s113,s114,s115],3,42,8,10,1,2,2714405824316581,16738992912,2811736187930376,155,1942⟩,
 ⟨[s0,s10,s110,s111,s112,s113,s114,s115,s116],3,42,8,10,1,2,3658847072114468,22637598570,3756183334333921,149,1900⟩,
 ⟨[s0,s10,s118,s119,s120,s121,s122,s123],3,44,8,10,1,2,2649065885331854,17251804384,2748374057345329,155,1799⟩,
 ⟨[s0,s10,s118,s119,s120,s121,s122,s123,s124,s125],3,44,8,10,1,2,4895196838730814,34048765288,4994521807705193,141,1670⟩,
 ⟨[s0,s10,s127,s128,s129,s130,s131,s132],3,48,6,10,1,2,2875783080500272,18277427328,2979046869313107,155,1839⟩,
 ⟨[s0,s10,s14,s277],3,48,6,10,1,2,8278292290715608,31039952808,8381568842053923,116,1538⟩,
 ⟨[s0,s10,s136,s137,s138,s139,s140,s141],3,52,6,10,1,2,3092082365845561,19303050272,3199301771457756,155,1867⟩,
 ⟨[s0,s10,s136,s137,s138,s139,s140,s141,s142,s143],3,52,6,10,1,2,5508465182139849,35479475924,5615700764177696,141,1714⟩,
 ⟨[s0,s10],4,19,8,10,1,2,2176040705717593,10635697640,2269303839372268,295,4264⟩,
 ⟨[s0,s10,s150,s151,s152,s153,s154,s155],4,25,8,10,1,2,6885955175040253,30653981664,6985195782220784,237,4223⟩,
 ⟨[s0,s10,s157,s158,s159,s160,s161],4,30,8,10,1,2,3514769351632619,14923669200,3618958774535546,264,3197⟩,
 ⟨[s0,s10,s157,s158,s159,s160,s161,s162],4,30,8,10,1,2,5028472611738980,22220936614,5132669331909321,237,3015⟩,
 ⟨[s0,s10,s164,s165,s166,s167,s168],4,33,8,10,1,2,2586858992109393,14418118368,2694026637082404,190,2351⟩,
 ⟨[s0,s10,s164,s165,s166,s167,s168,s169],4,33,8,10,1,2,3240581621675760,16976129185,3347751824659588,179,2274⟩,
 ⟨[s0,s10,s164,s165,s166,s167,s168],4,36,8,10,1,2,2787154835159358,15005225856,2897301794860773,190,2427⟩,
 ⟨[s0,s10,s14,s6],4,37,8,10,1,2,3913427067560450,16452628288,4024568383871269,158,1649⟩,
 ⟨[s0,s10,s171,s172,s173,s174,s175,s176],4,43,8,10,1,2,3128069120599101,18985382648,3245170424906112,179,1847⟩,
 ⟨[s0,s10,s171,s172,s173,s174,s175,s176,s177,s178],4,43,8,10,1,2,5910528187988236,38308198633,6027648815111232,163,1718⟩,
 ⟨[s0,s10,s180,s181,s182,s183,s184,s185],4,50,6,10,1,2,3454160724794527,20780222800,3578214188390494,179,1859⟩,
 ⟨[s0,s10,s180,s181,s182,s183,s184,s185,s186,s187],4,50,6,10,1,2,6187721558274875,37909693498,6311792151341540,163,1709⟩,
 ⟨[s0,s10,s30,s31,s32,s33,s34,s35,s36],5,12,6,10,1,2,4556386406469282,32545245268,4661369027933249,196,2411⟩
]
theorem nBatch_74_ok : nBatch_74.all NormalEntry.ok = true := by decide +kernel
def nBatch_75 : List NormalEntry := [
 ⟨[s0,s10,s190,s191,s192,s193,s194,s195,s196],5,16,8,10,1,2,4325357430940186,30080842808,4434326270481053,196,2183⟩,
 ⟨[s0,s10,s190,s191,s192,s193,s194],5,24,6,10,1,2,2809854507722608,14646779904,2926785278159291,216,2555⟩,
 ⟨[s0,s10,s198,s199,s200,s201,s202,s203],5,29,6,10,1,2,2954731731600727,17385686344,3076651094043050,203,1860⟩,
 ⟨[s0,s10,s198,s199,s200,s201,s202,s203,s204],5,29,6,10,1,2,4141867454739989,25567629948,4263794999125916,196,1803⟩,
 ⟨[s0,s10,s206,s207,s208,s209,s210,s211],5,34,8,10,1,2,3028414249290047,18667715024,3155320746860250,203,1760⟩,
 ⟨[s0,s10,s206,s207,s208,s209,s210,s211,s212],5,34,8,10,1,2,4041419569512740,24005849414,4168331405217333,196,1703⟩,
 ⟨[s0,s10,s220,s221,s8],5,42,6,10,1,2,4565972073525894,18960862416,4700856229202209,119,1420⟩,
 ⟨[s0,s10,s223,s224,s225,s226,s227,s228],6,24,6,10,1,2,3189448586031116,18093641664,3325081882994443,227,1881⟩,
 ⟨[s0,s10,s229,s230,s231,s232,s233],2,68,6,10,1,2,3051850128574085,17287737728,3155999301748324,140,2339⟩,
 ⟨[s0,s10,s229,s230,s231,s232,s233,s234,s235,s236],2,68,6,10,1,2,6915954893988083,40714292608,7020127493717202,120,2020⟩,
 ⟨[s0,s10,s237,s238,s239,s240,s241],3,66,6,10,1,2,3421588476779650,18886316736,3542648534775765,165,2290⟩,
 ⟨[s0,s10,s237,s238,s239,s240,s241,s242,s243,s244],3,66,6,10,1,2,7505748133314136,41954551728,7626831259545243,141,1978⟩,
 ⟨[s0,s10,s246,s247,s248,s249,s250,s251],4,64,6,10,1,2,4537951757597738,24369903104,4675909539771617,179,2114⟩,
 ⟨[s0,s10,s246,s247,s248,s249,s250,s251,s252,s253],4,64,6,10,1,2,8047407996379047,43168674176,8185384577323998,163,1935⟩,
 ⟨[s0,s10,s220,s221,s8],5,54,6,10,1,2,5786955291895522,21535417392,5933808069564893,119,1589⟩,
 ⟨[s0,s10,s260,s261,s262,s263,s264,s265],6,34,6,10,1,2,3397207131076040,20657699024,3542857312423807,227,1704⟩,
 ⟨[s0,s10,s260,s261,s262,s263,s264,s265,s266,s267],6,34,6,10,1,2,6366209157794468,41311467704,6511879992910915,207,1574⟩,
 ⟨[s0,s10,s269,s270,s271,s272,s273,s274,s275,s276],7,8,8,10,1,2,3190017720571135,35610542464,3328276518970930,228,1211⟩,
 ⟨[s0,s10,s5],2,15,8,10,1,2,2337336074849583,13446486841,2389308928567427,40,529⟩,
 ⟨[s0,s10,s5],2,24,8,10,1,2,3567938655883525,17448726424,3628774989272076,40,595⟩,
 ⟨[s0,s10,s5],3,15,8,10,1,2,3375300754870559,16834530609,3445937723581243,47,529⟩,
 ⟨[s0,s10,s5],3,19,8,10,1,2,4030396159277544,18613303757,4104989497937792,47,558⟩,
 ⟨[s0,s10,s5],4,14,8,10,1,2,4222449610979448,19777881090,4310757340782713,54,522⟩,
 ⟨[s0,s10,s5],4,15,8,10,1,2,4413263563721464,20222574377,4502564647424988,54,529⟩,
 ⟨[s0,s10,s5],2,30,8,10,1,2,4465134371671391,20116886146,4531879691507080,40,639⟩,
 ⟨[s0,s10,s5],2,35,8,10,1,2,5259727631229029,22340352581,5331397106437333,40,676⟩,
 ⟨[s0,s10,s5],2,41,8,10,1,2,6269555351909536,25008512303,6347133813564978,40,719⟩,
 ⟨[s0,s10,s14,s5],2,44,8,10,1,2,5440786371073149,26342592164,5521319325952160,40,741⟩,
 ⟨[s0,s10,s14,s5],2,48,6,10,1,2,5998450828589676,28121365312,6082923107766779,40,771⟩,
 ⟨[s0,s10,s14,s5],2,51,6,10,1,2,6428748240972149,29455445173,6516175013372821,40,793⟩,
 ⟨[s0,s10,s5],3,23,8,10,1,2,4712796231661759,20392076905,4791345940271571,47,588⟩,
 ⟨[s0,s10,s5],3,25,8,10,1,2,5064235362018008,21281463479,5144763255602602,47,602⟩
]
theorem nBatch_75_ok : nBatch_75.all NormalEntry.ok = true := by decide +kernel
def nBatch_76 : List NormalEntry := [
 ⟨[s0,s10,s5],3,26,8,10,1,2,5242514738216033,21726156766,5324031724288018,47,610⟩,
 ⟨[s0,s10,s5],3,27,8,10,1,2,5422500655093993,22170850053,5505006733653369,47,617⟩,
 ⟨[s0,s10,s5],3,28,8,10,1,2,5604193112651887,22615543340,5687688283698654,47,624⟩,
 ⟨[s0,s10,s5],3,30,8,10,1,2,5972697649807478,23504929914,6058171005829027,47,639⟩,
 ⟨[s0,s10,s5],3,31,8,10,1,2,6159510054883527,23949623201,6245972503392467,47,646⟩,
 ⟨[s0,s10,s5],3,32,8,10,1,2,6348028677298444,24394316488,6435480218294775,47,654⟩,
 ⟨[s0,s10,s5],3,34,8,10,1,2,6730185544168079,25283703062,6819615270139192,47,668⟩,
 ⟨[s0,s10,s5],3,39,8,10,1,2,7715442515817652,27507169497,7809817704225720,47,705⟩,
 ⟨[s0,s10,s14,s5],3,42,8,10,1,2,6774169380375648,28841249358,6871511846245889,47,727⟩,
 ⟨[s0,s10,s14,s5],3,44,8,10,1,2,7097820614201357,29730635932,7197141265046380,47,741⟩,
 ⟨[s0,s10,s14,s5],3,48,6,10,1,2,7759277028365270,31509409080,7862554049159857,47,771⟩,
 ⟨[s0,s10,s5],4,19,8,10,1,2,5193585120977736,22001347525,5286859620282296,54,558⟩,
 ⟨[s0,s10,s5],4,25,8,10,1,2,6415263533163161,24669507247,6514498155869275,54,602⟩,
 ⟨[s0,s10,s5],4,30,8,10,1,2,7480258462441820,26892973682,7584459854649229,54,639⟩,
 ⟨[s0,s10,s5],4,33,8,10,1,2,8139734277579085,28227053543,8246915731487271,54,661⟩,
 ⟨[s0,s10,s7,s5],4,43,8,10,1,2,6671293316277221,32673986413,6788408309187997,54,734⟩,
 ⟨[s0,s10,s3,s5],4,50,6,10,1,2,7149600094064900,35786839422,7273668564277489,54,785⟩,
 ⟨[s0,s10,s5],5,16,6,10,1,2,5675048592485486,24055311432,5784011406494977,62,536⟩,
 ⟨[s0,s10,s11,s5],5,29,6,10,1,2,6076108837176796,29836324163,6198040650256938,62,632⟩,
 ⟨[s0,s10,s11,s5],5,34,6,10,1,2,6927188767381628,32059790598,7054108657027405,62,668⟩,
 ⟨[s0,s10,s8,s5],5,42,6,10,1,2,7269987521453266,35617336894,7404888333604059,62,727⟩,
 ⟨[s0,s10,s14,s5],2,68,6,10,1,2,9065126580728348,37015231052,9169295481395911,40,917⟩,
 ⟨[s0,s10,s14,s5],3,66,6,10,1,2,10965752550875495,39513888246,11086833236443120,47,903⟩,
 ⟨[s0,s10,s3,s5],4,64,6,10,1,2,9462813270931321,42012545440,9600788695747536,54,888⟩,
 ⟨[s0,s10,s8,s5],5,54,6,10,1,2,9306664217341791,40953656338,9453536413250108,62,815⟩,
 ⟨[s0,s10,s14,s5],6,34,6,10,1,2,9718070692831693,35447834366,9863735664314802,69,668⟩,
 ⟨[s0,s10,s14,s5],7,8,6,10,1,2,4873335119146232,27273852672,5011585580856235,76,478⟩,
 ⟨[s0,s10,s4],2,15,8,10,1,2,2337336074849583,13446486841,2389308928567427,40,529⟩,
 ⟨[s0,s10,s4],2,24,8,10,1,2,3567938655883525,17448726424,3628774989272076,40,595⟩,
 ⟨[s0,s10,s4],3,15,8,10,1,2,3375300754870559,16834530609,3445937723581243,47,529⟩,
 ⟨[s0,s10,s4],3,19,8,10,1,2,4030396159277544,18613303757,4104989497937792,47,558⟩,
 ⟨[s0,s10,s4],4,14,8,10,1,2,4222449610979448,19777881090,4310757340782713,54,522⟩
]
theorem nBatch_76_ok : nBatch_76.all NormalEntry.ok = true := by decide +kernel
def nBatch_77 : List NormalEntry := [
 ⟨[s0,s10,s4],4,15,8,10,1,2,4413263563721464,20222574377,4502564647424988,54,529⟩,
 ⟨[s0,s10,s4],2,30,8,10,1,2,4465134371671391,20116886146,4531879691507080,40,639⟩,
 ⟨[s0,s10,s4],2,35,8,10,1,2,5259727631229029,22340352581,5331397106437333,40,676⟩,
 ⟨[s0,s10,s4],2,41,8,10,1,2,6269555351909536,25008512303,6347133813564978,40,719⟩,
 ⟨[s0,s10,s14,s4],2,44,8,10,1,2,5440786371073149,26342592164,5521319325952160,40,741⟩,
 ⟨[s0,s10,s14,s4],2,48,6,10,1,2,5998450828589676,28121365312,6082923107766779,40,771⟩,
 ⟨[s0,s10,s14,s4],2,51,6,10,1,2,6428748240972149,29455445173,6516175013372821,40,793⟩,
 ⟨[s0,s10,s4],3,23,8,10,1,2,4712796231661759,20392076905,4791345940271571,47,588⟩,
 ⟨[s0,s10,s4],3,25,8,10,1,2,5064235362018008,21281463479,5144763255602602,47,602⟩,
 ⟨[s0,s10,s4],3,26,8,10,1,2,5242514738216033,21726156766,5324031724288018,47,610⟩,
 ⟨[s0,s10,s4],3,27,8,10,1,2,5422500655093993,22170850053,5505006733653369,47,617⟩,
 ⟨[s0,s10,s4],3,28,8,10,1,2,5604193112651887,22615543340,5687688283698654,47,624⟩,
 ⟨[s0,s10,s4],3,30,8,10,1,2,5972697649807478,23504929914,6058171005829027,47,639⟩,
 ⟨[s0,s10,s4],3,31,8,10,1,2,6159510054883527,23949623201,6245972503392467,47,646⟩,
 ⟨[s0,s10,s4],3,32,8,10,1,2,6348028677298444,24394316488,6435480218294775,47,654⟩,
 ⟨[s0,s10,s4],3,34,8,10,1,2,6730185544168079,25283703062,6819615270139192,47,668⟩,
 ⟨[s0,s10,s4],3,39,8,10,1,2,7715442515817652,27507169497,7809817704225720,47,705⟩,
 ⟨[s0,s10,s14,s4],3,42,8,10,1,2,6774169380375648,28841249358,6871511846245889,47,727⟩,
 ⟨[s0,s10,s14,s4],3,44,8,10,1,2,7097820614201357,29730635932,7197141265046380,47,741⟩,
 ⟨[s0,s10,s14,s4],3,48,6,10,1,2,7759277028365270,31509409080,7862554049159857,47,771⟩,
 ⟨[s0,s10,s4],4,19,8,10,1,2,5193585120977736,22001347525,5286859620282296,54,558⟩,
 ⟨[s0,s10,s4],4,25,8,10,1,2,6415263533163161,24669507247,6514498155869275,54,602⟩,
 ⟨[s0,s10,s4],4,30,8,10,1,2,7480258462441820,26892973682,7584459854649229,54,639⟩,
 ⟨[s0,s10,s4],4,33,8,10,1,2,8139734277579085,28227053543,8246915731487271,54,661⟩,
 ⟨[s0,s10,s7,s4],4,43,8,10,1,2,6671293316277221,32673986413,6788408309187997,54,734⟩,
 ⟨[s0,s10,s3,s4],4,50,6,10,1,2,7149600094064900,35786839422,7273668564277489,54,785⟩,
 ⟨[s0,s10,s4],5,16,6,10,1,2,5675048592485486,24055311432,5784011406494977,62,536⟩,
 ⟨[s0,s10,s11,s4],5,29,6,10,1,2,6076108837176796,29836324163,6198040650256938,62,632⟩,
 ⟨[s0,s10,s11,s4],5,34,6,10,1,2,6927188767381628,32059790598,7054108657027405,62,668⟩,
 ⟨[s0,s10,s8,s4],5,42,6,10,1,2,7269987521453266,35617336894,7404888333604059,62,727⟩,
 ⟨[s0,s10,s14,s4],2,68,6,10,1,2,9065126580728348,37015231052,9169295481395911,40,917⟩,
 ⟨[s0,s10,s14,s4],3,66,6,10,1,2,10965752550875495,39513888246,11086833236443120,47,903⟩
]
theorem nBatch_77_ok : nBatch_77.all NormalEntry.ok = true := by decide +kernel
def nBatch_78 : List NormalEntry := [
 ⟨[s0,s10,s3,s4],4,64,6,10,1,2,9462813270931321,42012545440,9600788695747536,54,888⟩,
 ⟨[s0,s10,s8,s4],5,54,6,10,1,2,9306664217341791,40953656338,9453536413250108,62,815⟩,
 ⟨[s0,s10,s14,s4],6,34,6,10,1,2,9718070692831693,35447834366,9863735664314802,69,668⟩,
 ⟨[s0,s10,s14,s4],7,8,6,10,1,2,4873335119146232,27273852672,5011585580856235,76,478⟩,
 ⟨[s12,s13,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,1,4096507268129464,62196105140,4292892755180199,203,1455⟩,
 ⟨[s12,s13],2,44,8,10,1,1,1973320958059436,16101253880,2099500449318903,119,2991⟩,
 ⟨[s12,s13],2,48,8,10,1,1,2139666684839644,16966980960,2271727791641735,119,3075⟩,
 ⟨[s12,s13,s54,s55,s56,s57,s58],2,51,8,10,1,1,3008849259580538,27358759962,3145331320523289,119,1874⟩,
 ⟨[s12,s13,s54,s55,s56,s57,s58,s59,s60],2,51,8,10,1,1,5116633733869711,53684527739,5253142120580239,119,1725⟩,
 ⟨[s12,s13],3,30,8,10,1,1,1985881163097965,16360337100,2122343702489320,140,2695⟩,
 ⟨[s12,s13],3,31,8,10,1,1,2031710226784458,16576768870,2169647431474337,140,2716⟩,
 ⟨[s12,s13],3,32,8,10,1,1,2077785187704782,16793200640,2217197057693185,140,2737⟩,
 ⟨[s12,s13,s111,s112,s113,s114],3,42,8,10,1,1,2698736371081846,22766761344,2852898703298493,140,2029⟩,
 ⟨[s12,s13,s111,s112,s113,s114,s115],3,42,8,10,1,1,3161752067505681,26980740204,3315918613701188,140,1942⟩,
 ⟨[s12,s13,s119,s120,s121,s122,s123],3,44,8,10,1,1,3166155648181048,27795661928,3323271907031787,140,1799⟩,
 ⟨[s12,s13,s119,s120,s121,s122,s123,s124,s125],3,44,8,10,1,1,5395877090069604,55197298892,5553020750557307,140,1670⟩,
 ⟨[s12,s13,s128,s129,s130,s131,s132],3,48,8,10,1,1,3434740530899181,29425505376,3597756215060384,140,1839⟩,
 ⟨[s12,s13,s277],3,48,8,10,1,1,6845495962943923,50206101090,7008532427700840,116,1538⟩,
 ⟨[s12,s13,s277],3,52,8,10,1,1,7471282664094461,53238578542,7640219956795846,116,1609⟩,
 ⟨[s12,s13],4,30,8,10,1,1,2549660200596306,19649465100,2716991442518733,161,2695⟩,
 ⟨[s12,s13,s165,s166,s167,s168],4,33,8,10,1,1,2960523486628220,23291737056,3132294501661469,161,2351⟩,
 ⟨[s12,s13,s165,s166,s167,s168,s169],4,33,8,10,1,1,3610081729023305,27493516571,3781856945836069,161,2274⟩,
 ⟨[s12,s13,s165,s166,s167,s168],4,36,8,10,1,1,3163065906131858,24213121152,3339273973388069,161,2427⟩,
 ⟨[s12,s13,s284],4,36,8,10,1,1,6848493976207583,54617049084,7024732447391726,161,1910⟩,
 ⟨[s12,s13,s6],4,37,8,10,1,1,3526232055524368,26589110696,3703921209049745,158,1649⟩,
 ⟨[s12,s13,s172,s173,s174,s175,s176],4,43,8,10,1,1,3757853870997868,30677329066,3944419374419347,161,1847⟩,
 ⟨[s12,s13,s191,s192,s193,s194,s195],5,16,8,10,1,1,3128313177315026,28930347244,3305757509827809,182,2244⟩,
 ⟨[s12,s13],5,24,8,10,1,1,2746971533535913,21640002480,2936272349243852,182,2568⟩,
 ⟨[s12,s13,s199,s200,s201,s202,s203],5,29,8,10,1,1,3514790455943267,28262004998,3711512752116174,182,1860⟩,
 ⟨[s12,s13,s199,s200,s201,s202,s203,s204],5,29,8,10,1,1,4680373584550994,41596123842,4877109214842745,182,1803⟩,
 ⟨[s12,s13,s207,s208,s209,s210,s211,s212],5,34,8,10,1,1,4695897854849388,39047175100,4900045794654847,182,1703⟩,
 ⟨[s12,s13,s220,s221,s8],5,42,8,10,1,1,4545204352855146,30653138172,4761207672163597,119,1420⟩
]
theorem nBatch_78_ok : nBatch_78.all NormalEntry.ok = true := by decide +kernel
def nBatch_79 : List NormalEntry := [
 ⟨[s12,s13,s224,s225,s226,s227,s228],6,24,6,10,1,1,3773920886450962,29513828688,3994069420910973,203,1881⟩,
 ⟨[s12,s13],7,2,1,1,1,1,2165606181336279,23456759540,2383775624252034,225,2103⟩,
 ⟨[s12,s13,s230,s231,s232,s233],2,66,8,10,1,1,3406047803783598,26848706112,3564582166480789,119,2289⟩,
 ⟨[s12,s13,s277],3,64,8,10,1,1,9466788180640057,62336010898,9653427957174846,116,1821⟩,
 ⟨[s12,s13,s220,s221,s8],5,49,8,10,1,1,5193600131064240,33021054534,5419986620136483,119,1518⟩,
 ⟨[s0,s13,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,2,3470617803792679,37843575016,3590247938166030,203,1455⟩,
 ⟨[s0,s13],2,44,6,10,1,4,1462546278356130,10176468640,1543063067111617,119,2991⟩,
 ⟨[s0,s13],2,48,6,10,1,4,1588376836350842,10739786880,1672831733949513,119,3075⟩,
 ⟨[s0,s13,s54,s55,s56,s57,s58],2,51,6,10,1,4,2426439240610891,17056660536,2513853614226926,119,1874⟩,
 ⟨[s0,s13,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,4,4534223714900063,33133825207,4621654165680769,119,1725⟩,
 ⟨[s0,s13,s63,s64,s65,s66],2,54,6,10,1,4,2064616179709027,14547902784,2154981203711018,119,2015⟩,
 ⟨[s0,s13,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,4,4789228164920822,33871296448,4879612512316477,119,1745⟩,
 ⟨[s0,s13],3,30,8,10,1,2,1458886280745013,10194838800,1544346326675448,140,2695⟩,
 ⟨[s0,s13],3,31,8,10,1,2,1493986324690995,10335668360,1580435159245094,140,2716⟩,
 ⟨[s0,s13],3,32,8,10,1,2,1529260807745228,10476497920,1616698430922991,140,2737⟩,
 ⟨[s0,s13,s111,s112,s113,s114],3,42,8,10,1,2,2052583433403618,14189456832,2149911247481333,140,2029⟩,
 ⟨[s0,s13,s111,s112,s113,s114,s115],3,42,8,10,1,2,2515599129827454,16738992912,2612929493441249,140,1942⟩,
 ⟨[s0,s13,s119,s120,s121,s122,s123],3,44,8,10,1,2,2500071705919984,17251804384,2599379877933459,140,1799⟩,
 ⟨[s0,s13,s119,s120,s121,s122,s123,s124,s125],3,44,8,10,1,2,4729793147808540,34048765288,4829118116782919,140,1670⟩,
 ⟨[s0,s13,s128,s129,s130,s131,s132],3,48,8,10,1,2,2728301501989003,18277427328,2831565290801838,140,1839⟩,
 ⟨[s0,s13,s277],3,48,8,10,1,2,6139056934033746,31039952808,6242333485372061,116,1538⟩,
 ⟨[s0,s13,s137,s138,s139,s140],3,52,6,10,1,4,2444408279104708,16146481792,2551624528148423,140,1978⟩,
 ⟨[s0,s13,s277],3,52,6,10,1,4,6722804596217463,32930018588,6830037628797974,116,1609⟩,
 ⟨[s0,s13],4,30,8,10,1,2,1884241187623372,12184822800,1988427871679899,161,2695⟩,
 ⟨[s0,s13,s165,s166,s167,s168],4,33,8,10,1,2,2259314506584844,14418118368,2366482151557855,161,2351⟩,
 ⟨[s0,s13,s165,s166,s167,s168,s169],4,33,8,10,1,2,2908872748979929,16976129185,3016042951963757,161,2274⟩,
 ⟨[s0,s13,s165,s166,s167,s168],4,36,8,10,1,2,2429374977407279,15005225856,2539521937108694,161,2427⟩,
 ⟨[s0,s13,s6],4,37,8,10,1,2,2781631630850529,16452628288,2892772947161348,158,1649⟩,
 ⟨[s0,s13,s172,s173,s174,s175,s176],4,43,8,10,1,2,2946933584422412,18985382648,3064034888729423,161,1847⟩,
 ⟨[s0,s13,s181,s182,s183,s184,s185],4,50,8,10,1,2,3302225473766937,20780222800,3426278937362904,161,1859⟩,
 ⟨[s0,s13,s191,s192,s193,s194,s195],5,16,8,10,1,2,2508938826303218,17711329520,2617895296330797,182,2244⟩,
 ⟨[s0,s13],5,24,8,10,1,2,2023901411141612,13329829440,2140830864627831,182,2568⟩
]
theorem nBatch_79_ok : nBatch_79.all NormalEntry.ok = true := by decide +kernel

end Koala6978.Band78A2.RescuePlansN1
