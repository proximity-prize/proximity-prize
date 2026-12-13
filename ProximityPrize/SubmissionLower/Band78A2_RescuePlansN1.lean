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
 ⟨[s0,s1,s2],3,27,8,10,0,1,1158486051264653,9772350120,1240979731324096,67,1257⟩,
 ⟨[s0,s1,s2],3,28,8,10,0,1,1191751763260560,9913179680,1275234231943667,67,1267⟩,
 ⟨[s0,s1,s2],3,39,6,10,0,1,1572721740519402,11462304840,1667080884062813,67,1379⟩,
 ⟨[s0,s1,s2],3,42,6,10,0,1,1681412180635495,11884793520,1778737690049898,67,1409⟩,
 ⟨[s0,s1,s2],3,44,6,10,0,1,1755012642973834,12166452640,1854315729635565,67,1429⟩,
 ⟨[s0,s1,s2],3,52,6,10,0,1,2058535947513204,13293089120,2165749343164247,67,1511⟩,
 ⟨[s0,s1,s2],4,19,8,10,0,1,1193163461469308,10635697640,1286426595123983,77,1175⟩,
 ⟨[s0,s1,s2],4,25,8,10,0,1,1422919608465899,11480675000,1522141042339766,77,1236⟩,
 ⟨[s0,s1,s2],4,36,6,10,0,1,1865456683198672,13029800160,1975601667474391,77,1348⟩,
 ⟨[s0,s1,s2],4,37,6,10,0,1,1907055933241837,13170629720,2018193967554088,77,1358⟩,
 ⟨[s0,s1,s2],4,43,6,10,0,1,2161439944428512,14015607080,2278536278959955,77,1419⟩,
 ⟨[s0,s1,s2,s3],4,50,6,10,0,1,2914363905646268,19436547200,3038416025566635,77,1410⟩,
 ⟨[s0,s1,s2],5,12,10,10,0,1,1184119157168332,11639874720,1289080873261751,87,1104⟩,
 ⟨[s0,s1,s2],5,24,8,10,0,1,1708055786487880,13329829440,1824985239974099,87,1226⟩,
 ⟨[s0,s1,s2],7,3,10,10,0,1,1196902230611650,14352376680,1330111303617781,108,1012⟩,
 ⟨[s0,s1,s2],6,24,8,10,0,1,2032054727916247,15319813440,2167685251051350,98,1226⟩,
 ⟨[s0,s1,s2,s4,s5],2,30,8,10,0,1,1693926296193715,20116886146,1760671616029404,40,639⟩,
 ⟨[s0,s1,s2,s4,s5],2,41,6,10,0,1,2365894935266180,25008512303,2443473396921622,40,719⟩,
 ⟨[s0,s1,s2,s4,s5],2,48,6,10,0,1,2831755117254970,28121365312,2916227396432073,40,771⟩,
 ⟨[s0,s1,s2,s4,s5],2,54,6,10,0,1,3254738109526961,30789525034,3345119375151202,40,815⟩,
 ⟨[s0,s1,s2,s4,s5],3,23,8,10,0,1,1816339596651887,20392076905,1894889305261699,47,588⟩,
 ⟨[s0,s1,s2,s4,s5],3,25,8,10,0,1,1948658462258349,21281463479,2029186355842943,47,602⟩,
 ⟨[s0,s1,s2,s4,s5],3,26,8,10,0,1,2015728502600320,21726156766,2097245488672305,47,610⟩,
 ⟨[s0,s1,s2,s4,s5],3,27,8,10,0,1,2083405452411429,22170850053,2165911530970805,47,617⟩,
 ⟨[s0,s1,s2,s4,s5],3,28,8,10,0,1,2151689555805295,22615543340,2235184726852062,47,624⟩,
 ⟨[s0,s1,s2,s4,s5],3,39,6,10,0,1,2942874940980399,27507169497,3037250129388467,47,705⟩,
 ⟨[s0,s1,s2,s4,s5],3,42,6,10,0,1,3171401224222191,28841249358,3268743690092432,47,727⟩,
 ⟨[s0,s1,s2,s4,s5],3,44,6,10,0,1,3326787191470282,29730635932,3426107842315305,47,741⟩,
 ⟨[s0,s1,s2,s4,s5],3,52,6,10,0,1,3972612164018091,33288182228,4079845554762242,47,800⟩,
 ⟨[s0,s1,s2,s4,s5],4,19,8,10,0,1,2022566963696383,22001347525,2115841463000943,54,558⟩,
 ⟨[s0,s1,s2,s4,s5],4,25,8,10,0,1,2484551547309360,24669507247,2583786170015474,54,602⟩,
 ⟨[s0,s1,s2,s4,s5],4,36,6,10,0,1,3388276688306887,29561133404,3498438203915850,54,683⟩
]
theorem nBatch_40_ok : nBatch_40.all NormalEntry.ok = true := by decide +kernel
def nBatch_41 : List NormalEntry := [
 ⟨[s0,s1,s2,s6,s4,s5],4,37,6,10,0,1,3455922257405515,30005826691,3567077126914737,54,690⟩,
 ⟨[s0,s1,s2,s7,s4,s5],4,38,6,10,0,1,3537441661651376,30450519978,3649589885060857,54,698⟩,
 ⟨[s0,s1,s2,s7,s4,s5],4,43,6,10,0,1,3975547343328707,32673986413,4092662336239483,54,734⟩,
 ⟨[s0,s1,s2,s3,s4,s5],4,50,6,10,0,1,4498655156078646,35786839422,4622723626291235,54,785⟩,
 ⟨[s0,s1,s2,s4,s5],5,12,10,10,0,1,1890424592534426,22276538284,1995396945291409,62,507⟩,
 ⟨[s0,s1,s2,s4,s5],5,24,8,10,0,1,2929876622706859,27612857728,3046820359221366,62,595⟩,
 ⟨[s0,s1,s2,s8,s4,s5],5,42,6,10,0,1,4606121294716662,35617336894,4741022106867455,62,727⟩,
 ⟨[s0,s1,s2,s4,s5],6,24,8,10,0,1,3453716660709841,31000901496,3589362864933000,69,595⟩,
 ⟨[s0,s1,s2,s4,s5],7,3,10,10,0,1,1709692874187229,25050386237,1842912645202917,76,441⟩,
 ⟨[s9,s10,s1,s2],2,15,8,10,1,2,521503938235666,7310229750,583781144158269,57,1134⟩,
 ⟨[s9,s10,s1,s2],2,24,8,10,1,2,720494853968029,8804415600,793109611082946,57,1226⟩,
 ⟨[s9,s10,s1,s2],3,15,8,10,1,2,777314147846189,9720189750,862179251929309,67,1134⟩,
 ⟨[s9,s10,s1,s2],3,19,8,10,1,2,882946969362555,10384272350,972423586293731,67,1175⟩,
 ⟨[s9,s10,s1,s2],4,14,8,10,1,2,1002286981081248,11964129100,1108582843700003,77,1124⟩,
 ⟨[s9,s10,s1,s2],4,15,8,10,1,2,1033124947736041,12130149750,1140577949979678,77,1134⟩,
 ⟨[s9,s10,s1,s2],5,9,8,10,1,2,1076461911811736,13543985850,1199534405989390,87,1073⟩,
 ⟨[s9,s10,s1,s2],6,8,8,10,1,2,1262606921519280,15787925200,1407076082929625,98,1063⟩,
 ⟨[s9,s10,s1,s2],2,30,8,10,1,2,862537068681916,9800539500,942043526591709,57,1287⟩,
 ⟨[s9,s10,s1,s2],2,35,8,10,1,2,985878766947800,10630642750,1071128308853323,57,1338⟩,
 ⟨[s9,s10,s1,s2],2,48,6,10,1,2,1327725144033112,12788911200,1427906704327533,57,1470⟩,
 ⟨[s9,s10,s1,s2],2,54,6,10,1,2,1495808772442054,13785035100,1602882033531351,57,1531⟩,
 ⟨[s9,s10,s1,s2],3,23,8,10,1,2,994008701754664,11048354950,1088096831533896,67,1216⟩,
 ⟨[s9,s10,s1,s2],3,25,8,10,1,2,1050624651509494,11380396250,1147018537712754,67,1236⟩,
 ⟨[s9,s10,s1,s2],3,26,8,10,1,2,1079203913305875,11546416900,1176750677721149,67,1246⟩,
 ⟨[s9,s10,s1,s2],3,27,8,10,1,2,1107963976534499,11712437550,1206663619161787,67,1257⟩,
 ⟨[s9,s10,s1,s2],3,28,8,10,1,2,1136904926120008,11878458200,1236757446959310,67,1267⟩,
 ⟨[s9,s10,s1,s2],3,34,8,10,1,2,1314348172565841,12874582100,1421117962677227,67,1328⟩,
 ⟨[s9,s10,s1,s2],3,52,6,10,1,2,1885738892532160,15862953800,2013260490459798,67,1511⟩,
 ⟨[s9,s10,s1,s2],4,19,8,10,1,2,1158794940058783,12794232350,1270876500801948,77,1175⟩,
 ⟨[s9,s10,s1,s2],4,25,8,10,1,2,1357533475011058,13790356250,1476557873503515,77,1236⟩,
 ⟨[s9,s10,s1,s2],4,33,8,10,1,2,1632645504893069,15118521450,1760927020384582,77,1318⟩,
 ⟨[s9,s10,s1,s2],4,36,8,10,1,2,1738796414217766,15616583400,1870549348583925,77,1348⟩
]
theorem nBatch_41_ok : nBatch_41.all NormalEntry.ok = true := by decide +kernel
def nBatch_42 : List NormalEntry := [
 ⟨[s9,s10,s1,s2],4,37,8,10,1,2,1774541771455129,15782604050,1907451845446170,77,1358⟩,
 ⟨[s9,s10,s1,s2,s3],4,50,6,10,1,2,2701452753830728,23312018000,2849411014090735,77,1410⟩,
 ⟨[s9,s10,s1,s2],5,12,8,10,1,2,1181980828792796,14042047800,1308537526083700,87,1104⟩,
 ⟨[s9,s10,s1,s2],5,24,8,10,1,2,1625690012128004,16034295600,1766183521871908,87,1226⟩,
 ⟨[s9,s10,s1,s2],5,34,8,10,1,2,2021348034549886,17694502100,2173455554671290,87,1328⟩,
 ⟨[s9,s10,s1,s2],7,3,10,10,1,2,1246606316628571,17367781950,1407783926991927,108,1012⟩,
 ⟨[s9,s10,s1,s2],6,24,8,10,1,2,1927421880821493,18444255600,2090541641441726,98,1226⟩,
 ⟨[s9,s10,s1,s2,s5],2,30,8,10,1,2,1659182400128281,24131062420,1738703188560994,40,639⟩,
 ⟨[s9,s10,s1,s2,s5],2,35,8,10,1,2,1938236478230345,26785215100,2023502174708218,40,676⟩,
 ⟨[s9,s10,s1,s2,s5],2,48,6,10,1,2,2729277205337526,33686012068,2829479662732815,40,771⟩,
 ⟨[s9,s10,s1,s2,s5],2,54,6,10,1,2,3126283946834490,36870995284,3233380293883971,40,815⟩,
 ⟨[s9,s10,s1,s2,s5],3,23,8,10,1,2,1782644591597072,24518321838,1876746191343192,47,588⟩,
 ⟨[s9,s10,s1,s2,s5],3,25,8,10,1,2,1906644310907215,25579982910,2003052396697135,47,602⟩,
 ⟨[s9,s10,s1,s2,s5],3,26,8,10,1,2,1969483977518584,26110813446,2067045306330404,47,610⟩,
 ⟨[s9,s10,s1,s2,s5],3,27,8,10,1,2,2032883377681275,26641643982,2131597949514995,47,617⟩,
 ⟨[s9,s10,s1,s2,s5],3,28,8,10,1,2,2096842718664743,27172474518,2196710533520363,47,624⟩,
 ⟨[s9,s10,s1,s2,s5],3,34,8,10,1,2,2492354918450938,30357457734,2599142191437958,47,668⟩,
 ⟨[s9,s10,s1,s2,s5],3,52,6,10,1,2,3799815109037047,39912407382,3927360756418267,47,800⟩,
 ⟨[s9,s10,s1,s2,s5],4,19,8,10,1,2,1988198442285858,26498072864,2100293706869537,54,558⟩,
 ⟨[s9,s10,s1,s2,s5],4,25,8,10,1,2,2419165413854520,29683056080,2538205705046807,54,602⟩,
 ⟨[s9,s10,s1,s2,s5],4,33,8,10,1,2,3025139056508628,33929700368,3153439383179059,54,661⟩,
 ⟨[s9,s10,s1,s2,s5],4,36,8,10,1,2,3261616419325982,35522191976,3393389259300717,54,683⟩,
 ⟨[s9,s10,s1,s2,s6,s5],4,37,8,10,1,2,3323408095618806,36053022512,3456338440028309,54,690⟩,
 ⟨[s9,s10,s1,s2,s7,s5],4,38,8,10,1,2,3399026434904954,36583853048,3533114283749225,54,698⟩,
 ⟨[s9,s10,s1,s2,s7,s5],4,43,6,10,1,2,3809822376477673,39238005728,3949697747495784,54,734⟩,
 ⟨[s9,s10,s1,s2,s3,s5],4,50,6,10,1,2,4285744004263107,42953819480,4433721906324594,54,785⟩,
 ⟨[s9,s10,s1,s2,s5],5,12,8,10,1,2,1888286264158891,26885332282,2014855804734277,62,507⟩,
 ⟨[s9,s10,s1,s2,s5],5,24,8,10,1,2,2847510848346983,33255298714,2988021579094001,62,595⟩,
 ⟨[s9,s10,s1,s2,s11,s5],5,34,8,10,1,2,3714454251292014,38563604074,3866582640515392,62,668⟩,
 ⟨[s9,s10,s1,s2,s8,s5],5,42,6,10,1,2,4405997275573281,42810248362,4567419791577747,62,727⟩,
 ⟨[s9,s10,s1,s2,s5],6,24,8,10,1,2,3349083813615087,37358371884,3512222488351604,69,595⟩,
 ⟨[s9,s10,s1,s2,s5],7,3,10,10,1,2,1759396960204150,30314003798,1920587516789354,76,441⟩
]
theorem nBatch_42_ok : nBatch_42.all NormalEntry.ok = true := by decide +kernel
def nBatch_43 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s4],2,30,8,10,1,2,1659182400128281,24131062420,1738703188560994,40,639⟩,
 ⟨[s9,s10,s1,s2,s4],2,35,8,10,1,2,1938236478230345,26785215100,2023502174708218,40,676⟩,
 ⟨[s9,s10,s1,s2,s4],2,48,6,10,1,2,2729277205337526,33686012068,2829479662732815,40,771⟩,
 ⟨[s9,s10,s1,s2,s4],2,54,6,10,1,2,3126283946834490,36870995284,3233380293883971,40,815⟩,
 ⟨[s9,s10,s1,s2,s4],3,23,8,10,1,2,1782644591597072,24518321838,1876746191343192,47,588⟩,
 ⟨[s9,s10,s1,s2,s4],3,25,8,10,1,2,1906644310907215,25579982910,2003052396697135,47,602⟩,
 ⟨[s9,s10,s1,s2,s4],3,26,8,10,1,2,1969483977518584,26110813446,2067045306330404,47,610⟩,
 ⟨[s9,s10,s1,s2,s4],3,27,8,10,1,2,2032883377681275,26641643982,2131597949514995,47,617⟩,
 ⟨[s9,s10,s1,s2,s4],3,28,8,10,1,2,2096842718664743,27172474518,2196710533520363,47,624⟩,
 ⟨[s9,s10,s1,s2,s4],3,34,8,10,1,2,2492354918450938,30357457734,2599142191437958,47,668⟩,
 ⟨[s9,s10,s1,s2,s4],3,52,6,10,1,2,3799815109037047,39912407382,3927360756418267,47,800⟩,
 ⟨[s9,s10,s1,s2,s4],4,19,8,10,1,2,1988198442285858,26498072864,2100293706869537,54,558⟩,
 ⟨[s9,s10,s1,s2,s4],4,25,8,10,1,2,2419165413854520,29683056080,2538205705046807,54,602⟩,
 ⟨[s9,s10,s1,s2,s4],4,33,8,10,1,2,3025139056508628,33929700368,3153439383179059,54,661⟩,
 ⟨[s9,s10,s1,s2,s4],4,36,8,10,1,2,3261616419325982,35522191976,3393389259300717,54,683⟩,
 ⟨[s9,s10,s1,s2,s6,s4],4,37,8,10,1,2,3323408095618806,36053022512,3456338440028309,54,690⟩,
 ⟨[s9,s10,s1,s2,s7,s4],4,38,8,10,1,2,3399026434904954,36583853048,3533114283749225,54,698⟩,
 ⟨[s9,s10,s1,s2,s7,s4],4,43,6,10,1,2,3809822376477673,39238005728,3949697747495784,54,734⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,50,6,10,1,2,4285744004263107,42953819480,4433721906324594,54,785⟩,
 ⟨[s9,s10,s1,s2,s4],5,12,8,10,1,2,1888286264158891,26885332282,2014855804734277,62,507⟩,
 ⟨[s9,s10,s1,s2,s4],5,24,8,10,1,2,2847510848346983,33255298714,2988021579094001,62,595⟩,
 ⟨[s9,s10,s1,s2,s4],5,34,8,10,1,2,3714454251292014,38563604074,3866582640515392,62,668⟩,
 ⟨[s9,s10,s1,s2,s8,s4],5,42,6,10,1,2,4405997275573281,42810248362,4567419791577747,62,727⟩,
 ⟨[s9,s10,s1,s2,s4],6,24,8,10,1,2,3349083813615087,37358371884,3512222488351604,69,595⟩,
 ⟨[s9,s10,s1,s2,s4],7,3,10,10,1,2,1759396960204150,30314003798,1920587516789354,76,441⟩,
 ⟨[s9,s10,s1,s2,s4,s5],2,30,8,10,1,2,1659182400128281,24131062420,1738703188560994,40,639⟩,
 ⟨[s9,s10,s1,s2,s4,s5],2,35,8,10,1,2,1938236478230345,26785215100,2023502174708218,40,676⟩,
 ⟨[s9,s10,s1,s2,s4,s5],2,48,6,10,1,2,2729277205337526,33686012068,2829479662732815,40,771⟩,
 ⟨[s9,s10,s1,s2,s4,s5],2,54,6,10,1,2,3126283946834490,36870995284,3233380293883971,40,815⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,23,8,10,1,2,1782644591597072,24518321838,1876746191343192,47,588⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,25,8,10,1,2,1906644310907215,25579982910,2003052396697135,47,602⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,26,8,10,1,2,1969483977518584,26110813446,2067045306330404,47,610⟩
]
theorem nBatch_43_ok : nBatch_43.all NormalEntry.ok = true := by decide +kernel
def nBatch_44 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s4,s5],3,27,8,10,1,2,2032883377681275,26641643982,2131597949514995,47,617⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,28,8,10,1,2,2096842718664743,27172474518,2196710533520363,47,624⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,34,8,10,1,2,2492354918450938,30357457734,2599142191437958,47,668⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,52,6,10,1,2,3799815109037047,39912407382,3927360756418267,47,800⟩,
 ⟨[s9,s10,s1,s2,s4,s5],4,19,8,10,1,2,1988198442285858,26498072864,2100293706869537,54,558⟩,
 ⟨[s9,s10,s1,s2,s4,s5],4,25,8,10,1,2,2419165413854520,29683056080,2538205705046807,54,602⟩,
 ⟨[s9,s10,s1,s2,s4,s5],4,33,8,10,1,2,3025139056508628,33929700368,3153439383179059,54,661⟩,
 ⟨[s9,s10,s1,s2,s4,s5],4,36,8,10,1,2,3261616419325982,35522191976,3393389259300717,54,683⟩,
 ⟨[s9,s10,s1,s2,s6,s4,s5],4,37,8,10,1,2,3323408095618806,36053022512,3456338440028309,54,690⟩,
 ⟨[s9,s10,s1,s2,s7,s4,s5],4,38,8,10,1,2,3399026434904954,36583853048,3533114283749225,54,698⟩,
 ⟨[s9,s10,s1,s2,s7,s4,s5],4,43,6,10,1,2,3809822376477673,39238005728,3949697747495784,54,734⟩,
 ⟨[s9,s10,s1,s2,s3,s4,s5],4,50,6,10,1,2,4285744004263107,42953819480,4433721906324594,54,785⟩,
 ⟨[s9,s10,s1,s2,s4,s5],5,12,8,10,1,2,1888286264158891,26885332282,2014855804734277,62,507⟩,
 ⟨[s9,s10,s1,s2,s4,s5],5,24,8,10,1,2,2847510848346983,33255298714,2988021579094001,62,595⟩,
 ⟨[s9,s10,s1,s2,s4,s5],5,34,8,10,1,2,3714454251292014,38563604074,3866582640515392,62,668⟩,
 ⟨[s9,s10,s1,s2,s8,s4,s5],5,42,6,10,1,2,4405997275573281,42810248362,4567419791577747,62,727⟩,
 ⟨[s9,s10,s1,s2,s4,s5],6,24,8,10,1,2,3349083813615087,37358371884,3512222488351604,69,595⟩,
 ⟨[s9,s10,s1,s2,s4,s5],7,3,10,10,1,2,1759396960204150,30314003798,1920587516789354,76,441⟩,
 ⟨[s0,s10,s1,s2],2,15,8,10,1,2,452316010512535,6092411400,504281510154938,57,1134⟩,
 ⟨[s0,s10,s1,s2],2,24,8,10,1,2,633102129225091,7359877440,693928373764658,57,1226⟩,
 ⟨[s0,s10,s1,s2],3,15,8,10,1,2,679045703047492,8082395400,749673919622967,67,1134⟩,
 ⟨[s0,s10,s1,s2],3,19,8,10,1,2,776958181906534,8645713640,851541552976665,67,1175⟩,
 ⟨[s0,s10,s1,s2],4,14,8,10,1,2,877572770436643,9931549840,965870653908658,77,1124⟩,
 ⟨[s0,s10,s1,s2],4,15,8,10,1,2,905775876742821,10072379400,995066810251368,77,1134⟩,
 ⟨[s0,s10,s1,s2],5,9,8,10,1,2,939452540542933,11217386040,1041422322288152,87,1073⟩,
 ⟨[s0,s10,s1,s2],6,8,8,10,1,2,1102406660321635,13066540480,1222012017660450,98,1063⟩,
 ⟨[s0,s10,s1,s2],2,30,8,10,1,2,760869509115049,8204854800,827602916919392,57,1287⟩,
 ⟨[s0,s10,s1,s2],2,48,6,10,1,2,1179204858404898,10739786880,1263659756003569,57,1470⟩,
 ⟨[s0,s10,s1,s2],2,54,6,10,1,2,1330185684556365,11584764240,1420547745419812,57,1531⟩,
 ⟨[s0,s10,s1,s2],3,23,8,10,1,2,877446011821631,9209031880,955984537386418,67,1216⟩,
 ⟨[s0,s10,s1,s2],3,25,8,10,1,2,928655718773293,9490691000,1009171821585408,67,1236⟩,
 ⟨[s0,s10,s1,s2],3,26,8,10,1,2,954502035836949,9631520560,1036006927272728,67,1246⟩
]
theorem nBatch_44_ok : nBatch_44.all NormalEntry.ok = true := by decide +kernel
def nBatch_45 : List NormalEntry := [
 ⟨[s0,s10,s1,s2],3,27,8,10,1,2,980509273676447,9772350120,1063002953735890,67,1257⟩,
 ⟨[s0,s10,s1,s2],3,28,8,10,1,2,1006677514869889,9913179680,1090159983552996,67,1267⟩,
 ⟨[s0,s10,s1,s2],3,52,6,10,1,2,1683194674495066,13293089120,1790408070146109,67,1511⟩,
 ⟨[s0,s10,s1,s2],4,19,8,10,1,2,1022861082807175,10635697640,1116124216461850,77,1175⟩,
 ⟨[s0,s10,s1,s2],4,25,8,10,1,2,1203317704846226,11480675000,1302539138720093,77,1236⟩,
 ⟨[s0,s10,s1,s2,s3],4,50,6,10,1,2,2463449811409476,19436547200,2587501931329843,77,1410⟩,
 ⟨[s0,s10,s1,s2],5,12,8,10,1,2,1035154096727258,11639874720,1140115812820677,87,1104⟩,
 ⟨[s0,s10,s1,s2],5,24,8,10,1,2,1442707669080677,13329829440,1559637122566896,87,1226⟩,
 ⟨[s0,s10,s1,s2],7,3,10,10,1,2,1082721203859092,14352376680,1215930276865223,108,1012⟩,
 ⟨[s0,s10,s1,s2],6,24,8,10,1,2,1712576217169072,15319813440,1848206740304175,98,1226⟩,
 ⟨[s0,s10,s1,s2,s5],2,15,8,10,1,2,838673096952130,13446486841,890645950669974,40,529⟩,
 ⟨[s0,s10,s1,s2,s5],2,24,8,10,1,2,1255399340724899,17448726424,1316235674113450,40,595⟩,
 ⟨[s0,s10,s1,s2,s5],3,15,8,10,1,2,1213306292188299,16834530609,1283943260898983,47,529⟩,
 ⟨[s0,s10,s1,s2,s5],3,19,8,10,1,2,1435374506746185,18613303757,1509967845406433,47,558⟩,
 ⟨[s0,s10,s1,s2,s5],4,14,8,10,1,2,1523874859026806,19777881090,1612182588830071,54,522⟩,
 ⟨[s0,s10,s1,s2,s5],4,15,8,10,1,2,1587940236964336,20222574377,1677241320667860,54,529⟩,
 ⟨[s0,s10,s1,s2,s5],5,9,8,10,1,2,1525406416860855,20942458423,1627385923678457,62,485⟩,
 ⟨[s0,s10,s1,s2,s5],6,8,8,10,1,2,1756508978544122,23885808904,1876125155151361,69,478⟩,
 ⟨[s0,s10,s1,s2,s5],2,30,8,10,1,2,1557514840561414,20116886146,1624260160397103,40,639⟩,
 ⟨[s0,s10,s1,s2,s5],2,48,6,10,1,2,2580756919709312,28121365312,2665229198886415,40,771⟩,
 ⟨[s0,s10,s1,s2,s5],2,54,6,10,1,2,2960660858948800,30789525034,3051042124573041,40,815⟩,
 ⟨[s0,s10,s1,s2,s5],3,23,8,10,1,2,1666081901664038,20392076905,1744631610273850,47,588⟩,
 ⟨[s0,s10,s1,s2,s5],3,25,8,10,1,2,1784675378171014,21281463479,1865203271755608,47,602⟩,
 ⟨[s0,s10,s1,s2,s5],3,26,8,10,1,2,1844782100049658,21726156766,1926299086121643,47,610⟩,
 ⟨[s0,s10,s1,s2,s5],3,27,8,10,1,2,1905428674823223,22170850053,1987934753382599,47,617⟩,
 ⟨[s0,s10,s1,s2,s5],3,28,8,10,1,2,1966615307414623,22615543340,2050110478461390,47,624⟩,
 ⟨[s0,s10,s1,s2,s5],3,52,6,10,1,2,3597270890999953,33288182228,3704504281744104,47,800⟩,
 ⟨[s0,s10,s1,s2,s5],4,19,8,10,1,2,1852264585034250,22001347525,1945539084338810,54,558⟩,
 ⟨[s0,s10,s1,s2,s5],4,25,8,10,1,2,2264949643689688,24669507247,2364184266395802,54,602⟩,
 ⟨[s0,s10,s1,s2,s6,s5],4,37,6,10,1,2,3130544845955429,30005826691,3241699715464651,54,690⟩,
 ⟨[s0,s10,s1,s2,s7,s5],4,38,6,10,1,2,3202809983541182,30450519978,3314958206950663,54,698⟩,
 ⟨[s0,s10,s1,s2,s7,s5],4,43,6,10,1,2,3593638304498380,32673986413,3710753297409156,54,734⟩
]
theorem nBatch_45_ok : nBatch_45.all NormalEntry.ok = true := by decide +kernel
def nBatch_46 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s3,s5],4,50,6,10,1,2,4047741061841855,35786839422,4171809532054444,54,785⟩,
 ⟨[s0,s10,s1,s2,s5],5,12,8,10,1,2,1741459532093352,22276538284,1846431884850335,62,507⟩,
 ⟨[s0,s10,s1,s2,s5],5,24,8,10,1,2,2664528505299656,27612857728,2781472241814163,62,595⟩,
 ⟨[s0,s10,s1,s2,s8,s5],5,42,6,10,1,2,4152809142193820,35617336894,4287709954344613,62,727⟩,
 ⟨[s0,s10,s1,s2,s5],6,24,8,10,1,2,3134238149962666,31000901496,3269884354185825,69,595⟩,
 ⟨[s0,s10,s1,s2,s5],7,3,10,10,1,2,1595511847434671,25050386237,1728731618450359,76,441⟩,
 ⟨[s0,s10,s1,s2,s4],2,15,8,10,1,2,838673096952130,13446486841,890645950669974,40,529⟩,
 ⟨[s0,s10,s1,s2,s4],2,24,8,10,1,2,1255399340724899,17448726424,1316235674113450,40,595⟩,
 ⟨[s0,s10,s1,s2,s4],3,15,8,10,1,2,1213306292188299,16834530609,1283943260898983,47,529⟩,
 ⟨[s0,s10,s1,s2,s4],3,19,8,10,1,2,1435374506746185,18613303757,1509967845406433,47,558⟩,
 ⟨[s0,s10,s1,s2,s4],4,14,8,10,1,2,1523874859026806,19777881090,1612182588830071,54,522⟩,
 ⟨[s0,s10,s1,s2,s4],4,15,8,10,1,2,1587940236964336,20222574377,1677241320667860,54,529⟩,
 ⟨[s0,s10,s1,s2,s4],5,9,8,10,1,2,1525406416860855,20942458423,1627385923678457,62,485⟩,
 ⟨[s0,s10,s1,s2,s4],6,8,8,10,1,2,1756508978544122,23885808904,1876125155151361,69,478⟩,
 ⟨[s0,s10,s1,s2,s4],2,30,8,10,1,2,1557514840561414,20116886146,1624260160397103,40,639⟩,
 ⟨[s0,s10,s1,s2,s4],2,48,6,10,1,2,2580756919709312,28121365312,2665229198886415,40,771⟩,
 ⟨[s0,s10,s1,s2,s4],2,54,6,10,1,2,2960660858948800,30789525034,3051042124573041,40,815⟩,
 ⟨[s0,s10,s1,s2,s4],3,23,8,10,1,2,1666081901664038,20392076905,1744631610273850,47,588⟩,
 ⟨[s0,s10,s1,s2,s4],3,25,8,10,1,2,1784675378171014,21281463479,1865203271755608,47,602⟩,
 ⟨[s0,s10,s1,s2,s4],3,26,8,10,1,2,1844782100049658,21726156766,1926299086121643,47,610⟩,
 ⟨[s0,s10,s1,s2,s4],3,27,8,10,1,2,1905428674823223,22170850053,1987934753382599,47,617⟩,
 ⟨[s0,s10,s1,s2,s4],3,28,8,10,1,2,1966615307414623,22615543340,2050110478461390,47,624⟩,
 ⟨[s0,s10,s1,s2,s4],3,52,6,10,1,2,3597270890999953,33288182228,3704504281744104,47,800⟩,
 ⟨[s0,s10,s1,s2,s4],4,19,8,10,1,2,1852264585034250,22001347525,1945539084338810,54,558⟩,
 ⟨[s0,s10,s1,s2,s4],4,25,8,10,1,2,2264949643689688,24669507247,2364184266395802,54,602⟩,
 ⟨[s0,s10,s1,s2,s6,s4],4,37,6,10,1,2,3130544845955429,30005826691,3241699715464651,54,690⟩,
 ⟨[s0,s10,s1,s2,s7,s4],4,38,6,10,1,2,3202809983541182,30450519978,3314958206950663,54,698⟩,
 ⟨[s0,s10,s1,s2,s7,s4],4,43,6,10,1,2,3593638304498380,32673986413,3710753297409156,54,734⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,50,6,10,1,2,4047741061841855,35786839422,4171809532054444,54,785⟩,
 ⟨[s0,s10,s1,s2,s4],5,12,8,10,1,2,1741459532093352,22276538284,1846431884850335,62,507⟩,
 ⟨[s0,s10,s1,s2,s4],5,24,8,10,1,2,2664528505299656,27612857728,2781472241814163,62,595⟩,
 ⟨[s0,s10,s1,s2,s8,s4],5,42,6,10,1,2,4152809142193820,35617336894,4287709954344613,62,727⟩
]
theorem nBatch_46_ok : nBatch_46.all NormalEntry.ok = true := by decide +kernel
def nBatch_47 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s4],6,24,8,10,1,2,3134238149962666,31000901496,3269884354185825,69,595⟩,
 ⟨[s0,s10,s1,s2,s4],7,3,10,10,1,2,1595511847434671,25050386237,1728731618450359,76,441⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,15,8,10,1,2,838673096952130,13446486841,890645950669974,40,529⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,24,8,10,1,2,1255399340724899,17448726424,1316235674113450,40,595⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,15,8,10,1,2,1213306292188299,16834530609,1283943260898983,47,529⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,19,8,10,1,2,1435374506746185,18613303757,1509967845406433,47,558⟩,
 ⟨[s0,s10,s1,s2,s4,s5],4,14,8,10,1,2,1523874859026806,19777881090,1612182588830071,54,522⟩,
 ⟨[s0,s10,s1,s2,s4,s5],4,15,8,10,1,2,1587940236964336,20222574377,1677241320667860,54,529⟩,
 ⟨[s0,s10,s1,s2,s4,s5],5,9,8,10,1,2,1525406416860855,20942458423,1627385923678457,62,485⟩,
 ⟨[s0,s10,s1,s2,s4,s5],6,8,8,10,1,2,1756508978544122,23885808904,1876125155151361,69,478⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,30,8,10,1,2,1557514840561414,20116886146,1624260160397103,40,639⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,48,6,10,1,2,2580756919709312,28121365312,2665229198886415,40,771⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,54,6,10,1,2,2960660858948800,30789525034,3051042124573041,40,815⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,23,8,10,1,2,1666081901664038,20392076905,1744631610273850,47,588⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,25,8,10,1,2,1784675378171014,21281463479,1865203271755608,47,602⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,26,8,10,1,2,1844782100049658,21726156766,1926299086121643,47,610⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,27,8,10,1,2,1905428674823223,22170850053,1987934753382599,47,617⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,28,8,10,1,2,1966615307414623,22615543340,2050110478461390,47,624⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,52,6,10,1,2,3597270890999953,33288182228,3704504281744104,47,800⟩,
 ⟨[s0,s10,s1,s2,s4,s5],4,19,8,10,1,2,1852264585034250,22001347525,1945539084338810,54,558⟩,
 ⟨[s0,s10,s1,s2,s4,s5],4,25,8,10,1,2,2264949643689688,24669507247,2364184266395802,54,602⟩,
 ⟨[s0,s10,s1,s2,s6,s4,s5],4,37,6,10,1,2,3130544845955429,30005826691,3241699715464651,54,690⟩,
 ⟨[s0,s10,s1,s2,s7,s4,s5],4,38,6,10,1,2,3202809983541182,30450519978,3314958206950663,54,698⟩,
 ⟨[s0,s10,s1,s2,s7,s4,s5],4,43,6,10,1,2,3593638304498380,32673986413,3710753297409156,54,734⟩,
 ⟨[s0,s10,s1,s2,s3,s4,s5],4,50,6,10,1,2,4047741061841855,35786839422,4171809532054444,54,785⟩,
 ⟨[s0,s10,s1,s2,s4,s5],5,12,8,10,1,2,1741459532093352,22276538284,1846431884850335,62,507⟩,
 ⟨[s0,s10,s1,s2,s4,s5],5,24,8,10,1,2,2664528505299656,27612857728,2781472241814163,62,595⟩,
 ⟨[s0,s10,s1,s2,s8,s4,s5],5,42,6,10,1,2,4152809142193820,35617336894,4287709954344613,62,727⟩,
 ⟨[s0,s10,s1,s2,s4,s5],6,24,8,10,1,2,3134238149962666,31000901496,3269884354185825,69,595⟩,
 ⟨[s0,s10,s1,s2,s4,s5],7,3,10,10,1,2,1595511847434671,25050386237,1728731618450359,76,441⟩,
 ⟨[s12,s13,s1,s2],2,15,8,10,1,1,704973281694760,9824732550,788511060270203,57,1134⟩,
 ⟨[s12,s13,s1,s2],2,24,8,10,1,1,953353168290752,11772618480,1050124581837099,57,1226⟩
]
theorem nBatch_47_ok : nBatch_47.all NormalEntry.ok = true := by decide +kernel
def nBatch_48 : List NormalEntry := [
 ⟨[s12,s13,s1,s2],3,15,8,10,1,1,1039991481782486,13113860550,1154334041695981,67,1134⟩,
 ⟨[s12,s13,s1,s2],3,19,8,10,1,1,1172283171137642,13979587630,1292524392245233,67,1175⟩,
 ⟨[s12,s13,s1,s2],4,14,8,10,1,1,1336462357704285,16186556780,1480130772244440,77,1124⟩,
 ⟨[s12,s13,s1,s2],4,15,8,10,1,1,1375010418246923,16402988550,1520157759498470,77,1134⟩,
 ⟨[s12,s13,s1,s2],5,9,8,10,1,1,1445889945884553,18393525930,1612942939728592,87,1073⟩,
 ⟨[s12,s13,s1,s2],6,8,8,10,1,1,1695674489328875,21466222160,1892019246496630,98,1063⟩,
 ⟨[s12,s13,s1,s2],2,30,8,10,1,1,1129056960488053,13071209100,1234650797348336,57,1287⟩,
 ⟨[s12,s13,s1,s2],2,35,8,10,1,1,1281743271424659,14153367950,1394689127713222,57,1338⟩,
 ⟨[s12,s13,s1,s2],2,41,8,10,1,1,1471980403459566,15451958570,1593748683062065,57,1399⟩,
 ⟨[s12,s13,s1,s2],2,48,8,10,1,1,1703593980416135,16966980960,1835655087218226,57,1470⟩,
 ⟨[s12,s13,s1,s2],2,54,8,10,1,1,1910408690177160,18265571580,2051292220293187,57,1531⟩,
 ⟨[s12,s13,s1,s2],3,23,8,10,1,1,1307872532870537,14845314710,1434012415172224,67,1216⟩,
 ⟨[s12,s13,s1,s2],3,25,8,10,1,1,1376903876607360,15278178250,1505993089506095,67,1236⟩,
 ⟨[s12,s13,s1,s2],3,26,8,10,1,1,1411728729801300,15494610020,1542292607998559,67,1246⟩,
 ⟨[s12,s13,s1,s2],3,27,8,10,1,1,1446941239414322,15711041790,1578979782910105,67,1257⟩,
 ⟨[s12,s13,s1,s2],3,28,8,10,1,1,1482474293827102,15927473560,1615987502621409,67,1267⟩,
 ⟨[s12,s13,s1,s2],3,34,8,10,1,1,1700135633808072,17226064180,1842496834393523,67,1328⟩,
 ⟨[s12,s13,s1,s2],3,39,8,10,1,1,1887364743094813,18308223030,2037099270172884,67,1379⟩,
 ⟨[s12,s13,s1,s2],3,42,8,10,1,1,2002252634577105,18957518340,2156411157550748,67,1409⟩,
 ⟨[s12,s13,s1,s2],3,44,8,10,1,1,2079907210495783,19390381880,2237015064066474,67,1429⟩,
 ⟨[s12,s13,s1,s2],3,52,8,10,1,1,2399026771796776,21121836040,2567931947755659,67,1511⟩,
 ⟨[s12,s13,s1,s2],4,19,8,10,1,1,1531263823035903,17268715630,1682326871133018,77,1175⟩,
 ⟨[s12,s13,s1,s2],4,25,8,10,1,1,1771827095937460,18567306250,1931763704302927,77,1236⟩,
 ⟨[s12,s13,s1,s2],4,33,8,10,1,1,2106624532028613,20298760410,2278392554085216,77,1318⟩,
 ⟨[s12,s13,s1,s2],4,36,8,10,1,1,2235862098997472,20948055720,2412066901188251,77,1348⟩,
 ⟨[s12,s13,s1,s2],4,37,8,10,1,1,2279366386063654,21164487490,2457050114965825,77,1358⟩,
 ⟨[s12,s13,s1,s2],4,43,8,10,1,1,2544855094100979,22463078110,2731412383271502,77,1419⟩,
 ⟨[s12,s13,s1,s2,s3],4,50,8,10,1,1,3310029020178923,31308672400,3506946126901090,77,1410⟩,
 ⟨[s12,s13,s1,s2],5,12,8,10,1,1,1577032205650861,19042821240,1748534763867680,87,1104⟩,
 ⟨[s12,s13,s1,s2],5,24,8,10,1,1,2120150728128117,21640002480,2309451543836056,87,1226⟩,
 ⟨[s12,s13,s1,s2],5,34,8,10,1,1,2598846597655292,23804320180,2802979294605831,87,1328⟩,
 ⟨[s12,s13,s1,s2],7,4,8,10,1,1,1778460456464903,23889623080,1999613321280650,108,1023⟩
]
theorem nBatch_48_ok : nBatch_48.all NormalEntry.ok = true := by decide +kernel
def nBatch_49 : List NormalEntry := [
 ⟨[s12,s13,s1,s2],6,24,8,10,1,1,2509083870908780,24929130480,2729227820670583,98,1226⟩,
 ⟨[s12,s13,s1,s2,s5],2,30,8,10,1,1,1925702291934418,32415578702,2031315473164303,40,639⟩,
 ⟨[s12,s13,s1,s2,s5],2,35,8,10,1,1,2234100982707205,35951542117,2347068637169935,40,676⟩,
 ⟨[s12,s13,s1,s2,s5],2,41,8,10,1,1,2623699713607981,40194698215,2745492735950125,40,719⟩,
 ⟨[s12,s13,s1,s2,s5],2,48,8,10,1,1,3105146041720549,45145046996,3237235326588676,40,771⟩,
 ⟨[s12,s13,s1,s2,s5],2,54,8,10,1,1,3540883864569596,49388203094,3681798517317137,40,815⟩,
 ⟨[s12,s13,s1,s2,s5],3,23,8,10,1,1,2096508422712945,33065129027,2222666524828949,47,588⟩,
 ⟨[s12,s13,s1,s2,s5],3,25,8,10,1,1,2232923536005082,34479514393,2362031950239960,47,602⟩,
 ⟨[s12,s13,s1,s2,s5],3,26,8,10,1,1,2302008794014008,35186707076,2432592364308323,47,610⟩,
 ⟨[s12,s13,s1,s2,s5],3,27,8,10,1,1,2371860640561098,35893899759,2503919366914850,47,617⟩,
 ⟨[s12,s13,s1,s2,s5],3,28,8,10,1,1,2442412086371836,36601092442,2575945968785025,47,624⟩,
 ⟨[s12,s13,s1,s2,s5],3,34,8,10,1,1,2878142379693169,40844248540,3020527198462980,47,668⟩,
 ⟨[s12,s13,s1,s2,s5],3,39,8,10,1,1,3257517943555811,44380211955,3407278542622807,47,705⟩,
 ⟨[s12,s13,s1,s2,s5],3,42,8,10,1,1,3492241678163801,46501790004,3646427745409108,47,727⟩,
 ⟨[s12,s13,s1,s2,s5],3,44,8,10,1,1,3651681758992232,47916175370,3808818138356413,47,741⟩,
 ⟨[s12,s13,s1,s2,s5],3,52,8,10,1,1,4313102988301663,53573716834,4482040616141340,47,800⟩,
 ⟨[s12,s13,s1,s2,s5],4,19,8,10,1,1,2360667325262978,35836257401,2511748940901864,54,558⟩,
 ⟨[s12,s13,s1,s2,s5],4,25,8,10,1,1,2833459034780921,40079413499,2993417155253637,54,602⟩,
 ⟨[s12,s13,s1,s2,s5],4,33,8,10,1,1,3499118083644172,45736954963,3670911543895328,54,661⟩,
 ⟨[s12,s13,s1,s2,s5],4,36,8,10,1,1,3758682104105688,47858533012,3934913816773759,54,683⟩,
 ⟨[s12,s13,s1,s2,s6,s5],4,37,8,10,1,1,3828232710227332,48565725695,4005943840367708,54,690⟩,
 ⟨[s12,s13,s1,s2,s7,s5],4,38,8,10,1,1,3911641668481643,49272918378,4090832216094324,54,698⟩,
 ⟨[s12,s13,s1,s2,s7,s5],4,43,8,10,1,1,4358962493001174,52808881793,4545550127975380,54,734⟩,
 ⟨[s12,s13,s1,s2,s3,s5],4,50,8,10,1,1,4894320270611302,57759230574,5091263827891643,54,785⟩,
 ⟨[s12,s13,s1,s2,s5],5,12,8,10,1,1,2283337641016955,36485807726,2454857642220260,62,507⟩,
 ⟨[s12,s13,s1,s2,s5],5,24,8,10,1,1,3341971564347096,44972119922,3531295712172477,62,595⟩,
 ⟨[s12,s13,s1,s2,s11,s5],5,34,8,10,1,1,4291952814397421,52044046752,4496113751074532,62,668⟩,
 ⟨[s12,s13,s1,s2,s8,s5],5,42,8,10,1,1,5048487708717102,57701588216,5264518076475597,62,727⟩,
 ⟨[s12,s13,s1,s2,s5],6,24,8,10,1,1,3930745803702374,50572019028,4150915396352725,69,595⟩,
 ⟨[s12,s13,s1,s2,s5],7,4,8,10,1,1,2333625151388265,42028064474,2554796154645406,76,448⟩,
 ⟨[s12,s13,s1,s2,s4],2,30,8,10,1,1,1925702291934418,32415578702,2031315473164303,40,639⟩,
 ⟨[s12,s13,s1,s2,s4],2,35,8,10,1,1,2234100982707205,35951542117,2347068637169935,40,676⟩
]
theorem nBatch_49_ok : nBatch_49.all NormalEntry.ok = true := by decide +kernel
def nBatch_50 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s4],2,41,8,10,1,1,2623699713607981,40194698215,2745492735950125,40,719⟩,
 ⟨[s12,s13,s1,s2,s4],2,48,8,10,1,1,3105146041720549,45145046996,3237235326588676,40,771⟩,
 ⟨[s12,s13,s1,s2,s4],2,54,8,10,1,1,3540883864569596,49388203094,3681798517317137,40,815⟩,
 ⟨[s12,s13,s1,s2,s4],3,23,8,10,1,1,2096508422712945,33065129027,2222666524828949,47,588⟩,
 ⟨[s12,s13,s1,s2,s4],3,25,8,10,1,1,2232923536005082,34479514393,2362031950239960,47,602⟩,
 ⟨[s12,s13,s1,s2,s4],3,26,8,10,1,1,2302008794014008,35186707076,2432592364308323,47,610⟩,
 ⟨[s12,s13,s1,s2,s4],3,27,8,10,1,1,2371860640561098,35893899759,2503919366914850,47,617⟩,
 ⟨[s12,s13,s1,s2,s4],3,28,8,10,1,1,2442412086371836,36601092442,2575945968785025,47,624⟩,
 ⟨[s12,s13,s1,s2,s4],3,34,8,10,1,1,2878142379693169,40844248540,3020527198462980,47,668⟩,
 ⟨[s12,s13,s1,s2,s4],3,39,8,10,1,1,3257517943555811,44380211955,3407278542622807,47,705⟩,
 ⟨[s12,s13,s1,s2,s4],3,42,8,10,1,1,3492241678163801,46501790004,3646427745409108,47,727⟩,
 ⟨[s12,s13,s1,s2,s4],3,44,8,10,1,1,3651681758992232,47916175370,3808818138356413,47,741⟩,
 ⟨[s12,s13,s1,s2,s4],3,52,8,10,1,1,4313102988301663,53573716834,4482040616141340,47,800⟩,
 ⟨[s12,s13,s1,s2,s4],4,19,8,10,1,1,2360667325262978,35836257401,2511748940901864,54,558⟩,
 ⟨[s12,s13,s1,s2,s4],4,25,8,10,1,1,2833459034780921,40079413499,2993417155253637,54,602⟩,
 ⟨[s12,s13,s1,s2,s4],4,33,8,10,1,1,3499118083644172,45736954963,3670911543895328,54,661⟩,
 ⟨[s12,s13,s1,s2,s4],4,36,8,10,1,1,3758682104105688,47858533012,3934913816773759,54,683⟩,
 ⟨[s12,s13,s1,s2,s6,s4],4,37,8,10,1,1,3828232710227332,48565725695,4005943840367708,54,690⟩,
 ⟨[s12,s13,s1,s2,s7,s4],4,38,8,10,1,1,3911641668481643,49272918378,4090832216094324,54,698⟩,
 ⟨[s12,s13,s1,s2,s7,s4],4,43,8,10,1,1,4358962493001174,52808881793,4545550127975380,54,734⟩,
 ⟨[s12,s13,s1,s2,s3,s4],4,50,8,10,1,1,4894320270611302,57759230574,5091263827891643,54,785⟩,
 ⟨[s12,s13,s1,s2,s4],5,12,8,10,1,1,2283337641016955,36485807726,2454857642220260,62,507⟩,
 ⟨[s12,s13,s1,s2,s4],5,24,8,10,1,1,3341971564347096,44972119922,3531295712172477,62,595⟩,
 ⟨[s12,s13,s1,s2,s4],5,34,8,10,1,1,4291952814397421,52044046752,4496113751074532,62,668⟩,
 ⟨[s12,s13,s1,s2,s8,s4],5,42,8,10,1,1,5048487708717102,57701588216,5264518076475597,62,727⟩,
 ⟨[s12,s13,s1,s2,s4],6,24,8,10,1,1,3930745803702374,50572019028,4150915396352725,69,595⟩,
 ⟨[s12,s13,s1,s2,s4],7,4,8,10,1,1,2333625151388265,42028064474,2554796154645406,76,448⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,30,8,10,1,1,1925702291934418,32415578702,2031315473164303,40,639⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,35,8,10,1,1,2234100982707205,35951542117,2347068637169935,40,676⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,41,8,10,1,1,2623699713607981,40194698215,2745492735950125,40,719⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,48,8,10,1,1,3105146041720549,45145046996,3237235326588676,40,771⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,54,8,10,1,1,3540883864569596,49388203094,3681798517317137,40,815⟩
]
theorem nBatch_50_ok : nBatch_50.all NormalEntry.ok = true := by decide +kernel
def nBatch_51 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s4,s5],3,23,8,10,1,1,2096508422712945,33065129027,2222666524828949,47,588⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,25,8,10,1,1,2232923536005082,34479514393,2362031950239960,47,602⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,26,8,10,1,1,2302008794014008,35186707076,2432592364308323,47,610⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,27,8,10,1,1,2371860640561098,35893899759,2503919366914850,47,617⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,28,8,10,1,1,2442412086371836,36601092442,2575945968785025,47,624⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,34,8,10,1,1,2878142379693169,40844248540,3020527198462980,47,668⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,39,8,10,1,1,3257517943555811,44380211955,3407278542622807,47,705⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,42,8,10,1,1,3492241678163801,46501790004,3646427745409108,47,727⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,44,8,10,1,1,3651681758992232,47916175370,3808818138356413,47,741⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,52,8,10,1,1,4313102988301663,53573716834,4482040616141340,47,800⟩,
 ⟨[s12,s13,s1,s2,s4,s5],4,19,8,10,1,1,2360667325262978,35836257401,2511748940901864,54,558⟩,
 ⟨[s12,s13,s1,s2,s4,s5],4,25,8,10,1,1,2833459034780921,40079413499,2993417155253637,54,602⟩,
 ⟨[s12,s13,s1,s2,s4,s5],4,33,8,10,1,1,3499118083644172,45736954963,3670911543895328,54,661⟩,
 ⟨[s12,s13,s1,s2,s4,s5],4,36,8,10,1,1,3758682104105688,47858533012,3934913816773759,54,683⟩,
 ⟨[s12,s13,s1,s2,s6,s4,s5],4,37,8,10,1,1,3828232710227332,48565725695,4005943840367708,54,690⟩,
 ⟨[s12,s13,s1,s2,s7,s4,s5],4,38,8,10,1,1,3911641668481643,49272918378,4090832216094324,54,698⟩,
 ⟨[s12,s13,s1,s2,s7,s4,s5],4,43,8,10,1,1,4358962493001174,52808881793,4545550127975380,54,734⟩,
 ⟨[s12,s13,s1,s2,s3,s4,s5],4,50,8,10,1,1,4894320270611302,57759230574,5091263827891643,54,785⟩,
 ⟨[s12,s13,s1,s2,s4,s5],5,12,8,10,1,1,2283337641016955,36485807726,2454857642220260,62,507⟩,
 ⟨[s12,s13,s1,s2,s4,s5],5,24,8,10,1,1,3341971564347096,44972119922,3531295712172477,62,595⟩,
 ⟨[s12,s13,s1,s2,s4,s5],5,34,8,10,1,1,4291952814397421,52044046752,4496113751074532,62,668⟩,
 ⟨[s12,s13,s1,s2,s8,s4,s5],5,42,8,10,1,1,5048487708717102,57701588216,5264518076475597,62,727⟩,
 ⟨[s12,s13,s1,s2,s4,s5],6,24,8,10,1,1,3930745803702374,50572019028,4150915396352725,69,595⟩,
 ⟨[s12,s13,s1,s2,s4,s5],7,4,8,10,1,1,2333625151388265,42028064474,2554796154645406,76,448⟩,
 ⟨[s0,s13,s1,s2],2,15,8,10,1,2,444189326044860,6092411400,496154825687263,57,1134⟩,
 ⟨[s0,s13,s1,s2],2,24,8,10,1,2,618066868482869,7359877440,678893113022436,57,1226⟩,
 ⟨[s0,s13,s1,s2],3,15,8,10,1,2,662338898847705,8082395400,732967115423180,67,1134⟩,
 ⟨[s0,s13,s1,s2],3,19,8,10,1,2,756472127366131,8645713640,831055498436262,67,1175⟩,
 ⟨[s0,s13,s1,s2],4,14,8,10,1,2,852973449708012,9931549840,941271333180027,77,1124⟩,
 ⟨[s0,s13,s1,s2],4,15,8,10,1,2,880488931995583,10072379400,969779865504130,77,1134⟩,
 ⟨[s0,s13,s1,s2],5,9,8,10,1,2,909151918012193,11217386040,1011121699757412,87,1073⟩,
 ⟨[s0,s13,s1,s2],6,8,8,10,1,2,1064743329286743,13066540480,1184348686625558,98,1063⟩
]
theorem nBatch_51_ok : nBatch_51.all NormalEntry.ok = true := by decide +kernel
def nBatch_52 : List NormalEntry := [
 ⟨[s0,s13,s1,s2],2,30,8,10,1,2,740332106882115,8204854800,807065514686458,57,1287⟩,
 ⟨[s0,s13,s1,s2],2,35,8,10,1,2,849016659284420,8909002600,920672703142743,57,1338⟩,
 ⟨[s0,s13,s1,s2],2,41,8,10,1,2,987939629827573,9753979960,1065502836950672,57,1399⟩,
 ⟨[s0,s13,s1,s2],3,23,8,10,1,2,852861982189983,9209031880,931400507754770,67,1216⟩,
 ⟨[s0,s13,s1,s2],3,25,8,10,1,2,901903176877043,9490691000,982419279689158,67,1236⟩,
 ⟨[s0,s13,s1,s2],3,26,8,10,1,2,926635355255157,9631520560,1008140246690936,67,1246⟩,
 ⟨[s0,s13,s1,s2],3,27,8,10,1,2,951508537465740,9772350120,1034002217525183,67,1257⟩,
 ⟨[s0,s13,s1,s2],3,28,8,10,1,2,976522798908611,9913179680,1060005267591718,67,1267⟩,
 ⟨[s0,s13,s1,s2],3,34,8,10,1,2,1131838193703096,10758157040,1221253394128187,67,1328⟩,
 ⟨[s0,s13,s1,s2],3,39,8,10,1,2,1270556012692404,11462304840,1364915156235815,67,1379⟩,
 ⟨[s0,s13,s1,s2],3,42,8,10,1,2,1355843856965171,11884793520,1453169366379574,67,1409⟩,
 ⟨[s0,s13,s1,s2],3,44,8,10,1,2,1413559537401851,12166452640,1512862624063582,67,1429⟩,
 ⟨[s0,s13,s1,s2],4,19,8,10,1,2,992886909277098,10635697640,1086150042931773,77,1175⟩,
 ⟨[s0,s13,s1,s2],4,25,8,10,1,2,1165715076684536,11480675000,1264936510558403,77,1236⟩,
 ⟨[s0,s13,s1,s2],4,33,8,10,1,2,1405137887248869,12607311480,1512303721414992,77,1318⟩,
 ⟨[s0,s13,s1,s2],4,36,8,10,1,2,1501880643281864,13029800160,1612025627557583,77,1348⟩,
 ⟨[s0,s13,s1,s2],4,37,8,10,1,2,1534471114817122,13170629720,1645609149129373,77,1358⟩,
 ⟨[s0,s13,s1,s2],4,43,8,10,1,2,1733613698961519,14015607080,1850710033492962,77,1419⟩,
 ⟨[s0,s13,s1,s2,s3],4,50,6,10,0,1,2427927701725829,19436547200,2551979821646196,77,1410⟩,
 ⟨[s0,s13,s1,s2],5,12,8,10,1,2,1003222672574856,11639874720,1108184388668275,87,1104⟩,
 ⟨[s0,s13,s1,s2],5,24,8,10,1,2,1395803234527873,13329829440,1512732688014092,87,1226⟩,
 ⟨[s0,s13,s1,s2],5,34,8,10,1,2,1742589424815888,14738125040,1869491992796107,87,1328⟩,
 ⟨[s0,s13,s1,s2],7,4,8,10,1,2,1092894442720461,14493206240,1227109350001728,108,1023⟩,
 ⟨[s0,s13,s1,s2],6,25,8,10,1,2,1693338435572634,15460643000,1829970531570005,98,1236⟩,
 ⟨[s0,s13,s1,s2,s5],2,15,8,10,1,2,830546412484455,13446486841,882519266202299,40,529⟩,
 ⟨[s0,s13,s1,s2,s5],2,24,8,10,1,2,1240364079982677,17448726424,1301200413371228,40,595⟩,
 ⟨[s0,s13,s1,s2,s5],3,15,8,10,1,2,1196599487988512,16834530609,1267236456699196,47,529⟩,
 ⟨[s0,s13,s1,s2,s5],3,19,8,10,1,2,1414888452205782,18613303757,1489481790866030,47,558⟩,
 ⟨[s0,s13,s1,s2,s5],4,14,8,10,1,2,1499275538298175,19777881090,1587583268101440,54,522⟩,
 ⟨[s0,s13,s1,s2,s5],4,15,8,10,1,2,1562653292217098,20222574377,1651954375920622,54,529⟩,
 ⟨[s0,s13,s1,s2,s5],5,9,8,10,1,2,1495105794330115,20942458423,1597085301147717,62,485⟩,
 ⟨[s0,s13,s1,s2,s5],6,8,8,10,1,2,1718845647509230,23885808904,1838461824116469,69,478⟩
]
theorem nBatch_52_ok : nBatch_52.all NormalEntry.ok = true := by decide +kernel
def nBatch_53 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s5],2,30,8,10,1,2,1536977438328480,20116886146,1603722758164169,40,639⟩,
 ⟨[s0,s13,s1,s2,s5],2,35,8,10,1,2,1801374370566966,22340352581,1873043845775270,40,676⟩,
 ⟨[s0,s13,s1,s2,s5],2,41,8,10,1,2,2139658939975989,25008512303,2217237401631431,40,719⟩,
 ⟨[s0,s13,s1,s2,s5],3,23,8,10,1,2,1641497872032391,20392076905,1720047580642203,47,588⟩,
 ⟨[s0,s13,s1,s2,s5],3,25,8,10,1,2,1757922836274765,21281463479,1838450729859359,47,602⟩,
 ⟨[s0,s13,s1,s2,s5],3,26,8,10,1,2,1816915419467865,21726156766,1898432405539850,47,610⟩,
 ⟨[s0,s13,s1,s2,s5],3,27,8,10,1,2,1876427938612516,22170850053,1958934017171892,47,617⟩,
 ⟨[s0,s13,s1,s2,s5],3,28,8,10,1,2,1936460591453346,22615543340,2019955762500113,47,624⟩,
 ⟨[s0,s13,s1,s2,s5],3,34,8,10,1,2,2309844939588193,25283703062,2399274665559306,47,668⟩,
 ⟨[s0,s13,s1,s2,s5],3,39,8,10,1,2,2640709213153401,27507169497,2735084401561469,47,705⟩,
 ⟨[s0,s13,s1,s2,s5],3,42,8,10,1,2,2845832900551866,28841249358,2943175366422107,47,727⟩,
 ⟨[s0,s13,s1,s2,s5],3,44,8,10,1,2,2985334085898299,29730635932,3084654736743322,47,741⟩,
 ⟨[s0,s13,s1,s2,s5],4,19,8,10,1,2,1822290411504173,22001347525,1915564910808733,54,558⟩,
 ⟨[s0,s13,s1,s2,s5],4,25,8,10,1,2,2227347015527998,24669507247,2326581638234112,54,602⟩,
 ⟨[s0,s13,s1,s2,s5],4,33,8,10,1,2,2797631438864428,28227053543,2904812892772614,54,661⟩,
 ⟨[s0,s13,s1,s2,s5],4,36,8,10,1,2,3024700648390080,29561133404,3134862163999043,54,683⟩,
 ⟨[s0,s13,s1,s2,s6,s5],4,37,8,10,1,2,3083337438980799,30005826691,3194492308490021,54,690⟩,
 ⟨[s0,s13,s1,s2,s7,s5],4,38,8,10,1,2,3155791475037130,30450519978,3267939698446611,54,698⟩,
 ⟨[s0,s13,s1,s2,s7,s5],4,43,8,10,1,2,3547721097861714,32673986413,3664836090772490,54,734⟩,
 ⟨[s0,s13,s1,s2,s3,s5],4,50,6,10,0,1,4012218952158208,35786839422,4136287422370797,54,785⟩,
 ⟨[s0,s13,s1,s2,s5],5,12,8,10,1,2,1709528107940950,22276538284,1814500460697933,62,507⟩,
 ⟨[s0,s13,s1,s2,s5],5,24,8,10,1,2,2617624070746852,27612857728,2734567807261359,62,595⟩,
 ⟨[s0,s13,s1,s2,s11,s5],5,34,8,10,1,2,3435695641558016,32059790598,3562615531203793,62,668⟩,
 ⟨[s0,s13,s1,s2,s8,s5],5,42,8,10,1,2,4094734280531443,35617336894,4229635092682236,62,727⟩,
 ⟨[s0,s13,s1,s2,s5],6,25,8,10,1,2,3166194248513407,31445594783,3302842329462561,69,602⟩,
 ⟨[s0,s13,s1,s2,s5],7,4,8,10,1,2,1654548429510231,25495079524,1788774338664782,76,448⟩,
 ⟨[s0,s13,s1,s2,s4],2,15,8,10,1,2,830546412484455,13446486841,882519266202299,40,529⟩,
 ⟨[s0,s13,s1,s2,s4],2,24,8,10,1,2,1240364079982677,17448726424,1301200413371228,40,595⟩,
 ⟨[s0,s13,s1,s2,s4],3,15,8,10,1,2,1196599487988512,16834530609,1267236456699196,47,529⟩,
 ⟨[s0,s13,s1,s2,s4],3,19,8,10,1,2,1414888452205782,18613303757,1489481790866030,47,558⟩,
 ⟨[s0,s13,s1,s2,s4],4,14,8,10,1,2,1499275538298175,19777881090,1587583268101440,54,522⟩,
 ⟨[s0,s13,s1,s2,s4],4,15,8,10,1,2,1562653292217098,20222574377,1651954375920622,54,529⟩
]
theorem nBatch_53_ok : nBatch_53.all NormalEntry.ok = true := by decide +kernel
def nBatch_54 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s4],5,9,8,10,1,2,1495105794330115,20942458423,1597085301147717,62,485⟩,
 ⟨[s0,s13,s1,s2,s4],6,8,8,10,1,2,1718845647509230,23885808904,1838461824116469,69,478⟩,
 ⟨[s0,s13,s1,s2,s4],2,30,8,10,1,2,1536977438328480,20116886146,1603722758164169,40,639⟩,
 ⟨[s0,s13,s1,s2,s4],2,35,8,10,1,2,1801374370566966,22340352581,1873043845775270,40,676⟩,
 ⟨[s0,s13,s1,s2,s4],2,41,8,10,1,2,2139658939975989,25008512303,2217237401631431,40,719⟩,
 ⟨[s0,s13,s1,s2,s4],3,23,8,10,1,2,1641497872032391,20392076905,1720047580642203,47,588⟩,
 ⟨[s0,s13,s1,s2,s4],3,25,8,10,1,2,1757922836274765,21281463479,1838450729859359,47,602⟩,
 ⟨[s0,s13,s1,s2,s4],3,26,8,10,1,2,1816915419467865,21726156766,1898432405539850,47,610⟩,
 ⟨[s0,s13,s1,s2,s4],3,27,8,10,1,2,1876427938612516,22170850053,1958934017171892,47,617⟩,
 ⟨[s0,s13,s1,s2,s4],3,28,8,10,1,2,1936460591453346,22615543340,2019955762500113,47,624⟩,
 ⟨[s0,s13,s1,s2,s4],3,34,8,10,1,2,2309844939588193,25283703062,2399274665559306,47,668⟩,
 ⟨[s0,s13,s1,s2,s4],3,39,8,10,1,2,2640709213153401,27507169497,2735084401561469,47,705⟩,
 ⟨[s0,s13,s1,s2,s4],3,42,8,10,1,2,2845832900551866,28841249358,2943175366422107,47,727⟩,
 ⟨[s0,s13,s1,s2,s4],3,44,8,10,1,2,2985334085898299,29730635932,3084654736743322,47,741⟩,
 ⟨[s0,s13,s1,s2,s4],4,19,8,10,1,2,1822290411504173,22001347525,1915564910808733,54,558⟩,
 ⟨[s0,s13,s1,s2,s4],4,25,8,10,1,2,2227347015527998,24669507247,2326581638234112,54,602⟩,
 ⟨[s0,s13,s1,s2,s4],4,33,8,10,1,2,2797631438864428,28227053543,2904812892772614,54,661⟩,
 ⟨[s0,s13,s1,s2,s4],4,36,8,10,1,2,3024700648390080,29561133404,3134862163999043,54,683⟩,
 ⟨[s0,s13,s1,s2,s6,s4],4,37,8,10,1,2,3083337438980799,30005826691,3194492308490021,54,690⟩,
 ⟨[s0,s13,s1,s2,s7,s4],4,38,8,10,1,2,3155791475037130,30450519978,3267939698446611,54,698⟩,
 ⟨[s0,s13,s1,s2,s7,s4],4,43,8,10,1,2,3547721097861714,32673986413,3664836090772490,54,734⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,50,6,10,0,1,4012218952158208,35786839422,4136287422370797,54,785⟩,
 ⟨[s0,s13,s1,s2,s4],5,12,8,10,1,2,1709528107940950,22276538284,1814500460697933,62,507⟩,
 ⟨[s0,s13,s1,s2,s4],5,24,8,10,1,2,2617624070746852,27612857728,2734567807261359,62,595⟩,
 ⟨[s0,s13,s1,s2,s4],5,34,8,10,1,2,3435695641558016,32059790598,3562615531203793,62,668⟩,
 ⟨[s0,s13,s1,s2,s8,s4],5,42,8,10,1,2,4094734280531443,35617336894,4229635092682236,62,727⟩,
 ⟨[s0,s13,s1,s2,s4],6,25,8,10,1,2,3166194248513407,31445594783,3302842329462561,69,602⟩,
 ⟨[s0,s13,s1,s2,s4],7,4,8,10,1,2,1654548429510231,25495079524,1788774338664782,76,448⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,15,8,10,1,2,830546412484455,13446486841,882519266202299,40,529⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,24,8,10,1,2,1240364079982677,17448726424,1301200413371228,40,595⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,15,8,10,1,2,1196599487988512,16834530609,1267236456699196,47,529⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,19,8,10,1,2,1414888452205782,18613303757,1489481790866030,47,558⟩
]
theorem nBatch_54_ok : nBatch_54.all NormalEntry.ok = true := by decide +kernel
def nBatch_55 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s4,s5],4,14,8,10,1,2,1499275538298175,19777881090,1587583268101440,54,522⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,15,8,10,1,2,1562653292217098,20222574377,1651954375920622,54,529⟩,
 ⟨[s0,s13,s1,s2,s4,s5],5,9,8,10,1,2,1495105794330115,20942458423,1597085301147717,62,485⟩,
 ⟨[s0,s13,s1,s2,s4,s5],6,8,8,10,1,2,1718845647509230,23885808904,1838461824116469,69,478⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,30,8,10,1,2,1536977438328480,20116886146,1603722758164169,40,639⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,35,8,10,1,2,1801374370566966,22340352581,1873043845775270,40,676⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,41,8,10,1,2,2139658939975989,25008512303,2217237401631431,40,719⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,23,8,10,1,2,1641497872032391,20392076905,1720047580642203,47,588⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,25,8,10,1,2,1757922836274765,21281463479,1838450729859359,47,602⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,26,8,10,1,2,1816915419467865,21726156766,1898432405539850,47,610⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,27,8,10,1,2,1876427938612516,22170850053,1958934017171892,47,617⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,28,8,10,1,2,1936460591453346,22615543340,2019955762500113,47,624⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,34,8,10,1,2,2309844939588193,25283703062,2399274665559306,47,668⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,39,8,10,1,2,2640709213153401,27507169497,2735084401561469,47,705⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,42,8,10,1,2,2845832900551866,28841249358,2943175366422107,47,727⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,44,8,10,1,2,2985334085898299,29730635932,3084654736743322,47,741⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,19,8,10,1,2,1822290411504173,22001347525,1915564910808733,54,558⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,25,8,10,1,2,2227347015527998,24669507247,2326581638234112,54,602⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,33,8,10,1,2,2797631438864428,28227053543,2904812892772614,54,661⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,36,8,10,1,2,3024700648390080,29561133404,3134862163999043,54,683⟩,
 ⟨[s0,s13,s1,s2,s6,s4,s5],4,37,8,10,1,2,3083337438980799,30005826691,3194492308490021,54,690⟩,
 ⟨[s0,s13,s1,s2,s7,s4,s5],4,38,8,10,1,2,3155791475037130,30450519978,3267939698446611,54,698⟩,
 ⟨[s0,s13,s1,s2,s7,s4,s5],4,43,8,10,1,2,3547721097861714,32673986413,3664836090772490,54,734⟩,
 ⟨[s0,s13,s1,s2,s3,s4,s5],4,50,6,10,0,1,4012218952158208,35786839422,4136287422370797,54,785⟩,
 ⟨[s0,s13,s1,s2,s4,s5],5,12,8,10,1,2,1709528107940950,22276538284,1814500460697933,62,507⟩,
 ⟨[s0,s13,s1,s2,s4,s5],5,24,8,10,1,2,2617624070746852,27612857728,2734567807261359,62,595⟩,
 ⟨[s0,s13,s1,s2,s4,s5],5,34,8,10,1,2,3435695641558016,32059790598,3562615531203793,62,668⟩,
 ⟨[s0,s13,s1,s2,s8,s4,s5],5,42,8,10,1,2,4094734280531443,35617336894,4229635092682236,62,727⟩,
 ⟨[s0,s13,s1,s2,s4,s5],6,25,8,10,1,2,3166194248513407,31445594783,3302842329462561,69,602⟩,
 ⟨[s0,s13,s1,s2,s4,s5],7,4,8,10,1,2,1654548429510231,25495079524,1788774338664782,76,448⟩,
 ⟨[s9,s10,s13,s1,s2],2,15,8,10,1,1,505609808013109,7310229750,567887013935712,57,1134⟩,
 ⟨[s9,s10,s13,s1,s2],2,24,8,10,1,1,694156873470909,8804415600,766771630585826,57,1226⟩
]
theorem nBatch_55_ok : nBatch_55.all NormalEntry.ok = true := by decide +kernel
def nBatch_56 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2],3,15,8,10,1,1,752235197246762,9720189750,837100301329882,67,1134⟩,
 ⟨[s9,s10,s13,s1,s2],3,19,8,10,1,1,853240889838788,10384272350,942717506769964,67,1175⟩,
 ⟨[s9,s10,s13,s1,s2],4,14,8,10,1,1,969618416438085,11964129100,1075914279056840,77,1124⟩,
 ⟨[s9,s10,s13,s1,s2],4,15,8,10,1,1,999179566589295,12130149750,1106632568832932,77,1134⟩,
 ⟨[s9,s10,s13,s1,s2],5,9,8,10,1,1,1042599758651453,13543985850,1165672252829107,87,1073⟩,
 ⟨[s9,s10,s13,s1,s2],6,8,8,10,1,1,1222932825696670,15787925200,1367401987107015,98,1063⟩,
 ⟨[s9,s10,s13,s1,s2],2,30,8,10,1,1,827788064790528,9800539500,907294522700321,57,1287⟩,
 ⟨[s9,s10,s13,s1,s2],2,35,8,10,1,1,943604829047670,10630642750,1028854370953193,57,1338⟩,
 ⟨[s9,s10,s13,s1,s2],2,41,8,10,1,1,1087933877539274,11626766650,1180075120239673,57,1399⟩,
 ⟨[s9,s10,s13,s1,s2],2,48,8,10,1,1,1265358015308828,12788911200,1365539575603249,57,1470⟩,
 ⟨[s9,s10,s13,s1,s2],3,23,8,10,1,1,957716620129531,11048354950,1051804749908763,67,1216⟩,
 ⟨[s9,s10,s13,s1,s2],3,25,8,10,1,1,1010927039080803,11380396250,1107320925284063,67,1236⟩,
 ⟨[s9,s10,s13,s1,s2],3,26,8,10,1,1,1037775401081916,11546416900,1135322165497190,67,1246⟩,
 ⟨[s9,s10,s13,s1,s2],3,27,8,10,1,1,1064785815080265,11712437550,1163485457707553,67,1257⟩,
 ⟨[s9,s10,s13,s1,s2],3,28,8,10,1,1,1091958355719412,11878458200,1191810876558714,67,1267⟩,
 ⟨[s9,s10,s13,s1,s2],3,34,8,10,1,1,1258397323744711,12874582100,1365167113856097,67,1328⟩,
 ⟨[s9,s10,s13,s1,s2],3,39,8,10,1,1,1401553930342993,13704685350,1514088111514449,67,1379⟩,
 ⟨[s9,s10,s13,s1,s2],3,42,8,10,1,1,1489459213185778,14202747300,1605452028993276,67,1409⟩,
 ⟨[s9,s10,s13,s1,s2],3,44,8,10,1,1,1549456114488030,14534788600,1667754686719556,67,1429⟩,
 ⟨[s9,s10,s13,s1,s2],3,52,8,10,1,1,1796181383194343,15862953800,1923702981121981,67,1511⟩,
 ⟨[s9,s10,s13,s1,s2],4,19,8,10,1,1,1119227307227614,12794232350,1231308867970779,77,1175⟩,
 ⟨[s9,s10,s13,s1,s2],4,25,8,10,1,1,1305831154778449,13790356250,1424855553270906,77,1236⟩,
 ⟨[s9,s10,s13,s1,s2],4,33,8,10,1,1,1563713339067306,15118521450,1691994854558819,77,1318⟩,
 ⟨[s9,s10,s13,s1,s2],4,36,8,10,1,1,1663093609201014,15616583400,1794846543567173,77,1348⟩,
 ⟨[s9,s10,s13,s1,s2],4,37,8,10,1,1,1696544573500873,15782604050,1829454647491914,77,1358⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,50,8,10,1,1,2595124694678372,23312018000,2743082954938379,77,1410⟩,
 ⟨[s9,s10,s13,s1,s2],5,12,8,10,1,1,1143662947412450,14042047800,1270219644703354,87,1104⟩,
 ⟨[s9,s10,s13,s1,s2],5,24,8,10,1,1,1564409594324572,16034295600,1704903104068476,87,1226⟩,
 ⟨[s9,s10,s13,s1,s2],5,34,8,10,1,1,1934958397681967,17694502100,2087065917803371,87,1328⟩,
 ⟨[s9,s10,s13,s1,s2],7,5,8,10,1,1,1309229155471515,17699823250,1472746613561843,108,1033⟩,
 ⟨[s9,s10,s13,s1,s2],7,7,8,10,1,1,1393926196727775,18031864550,1559783502545075,108,1053⟩,
 ⟨[s9,s10,s13,s1,s2],6,24,8,10,1,1,1854494063996111,18444255600,2017613824616344,98,1226⟩
]
theorem nBatch_56_ok : nBatch_56.all NormalEntry.ok = true := by decide +kernel
def nBatch_57 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s5],2,15,8,10,1,1,891966894452704,16168604380,954252958749937,40,529⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,24,8,10,1,1,1316454084970717,20946079204,1389080983749238,40,595⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,15,8,10,1,1,1286495786387569,20271677550,1371371441958489,47,529⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,19,8,10,1,1,1511657214678439,22394999694,1601145842336959,47,558⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,14,8,10,1,1,1615920505028248,23843920184,1722228247438087,54,522⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,15,8,10,1,1,1681343926810810,24374750720,1788809173655417,54,529⟩,
 ⟨[s9,s10,s13,s1,s2,s5],5,9,8,10,1,1,1628553634969375,25292840674,1751637878001853,62,485⟩,
 ⟨[s9,s10,s13,s1,s2,s5],6,8,8,10,1,1,1877035143919158,28865083308,2021517382487611,69,478⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,30,8,10,1,1,1624433396236892,24131062420,1703954184669605,40,639⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,35,8,10,1,1,1895962540330216,26785215100,1981228236808089,40,676⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,41,8,10,1,1,2239653187687689,29970198316,2331812773819754,40,719⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,48,8,10,1,1,2666910076613242,33686012068,2767112534008531,40,771⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,23,8,10,1,1,1746352509971938,24518321838,1840454109718058,47,588⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,25,8,10,1,1,1866946698478524,25579982910,1963354784268444,47,602⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,26,8,10,1,1,1928055465294624,26110813446,2025616794106444,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,27,8,10,1,1,1989705216227041,26641643982,2088419788060761,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,28,8,10,1,1,2051896148264147,27172474518,2151763963119767,47,624⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,34,8,10,1,1,2436404069629808,30357457734,2543191342616828,47,668⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,39,8,10,1,1,2771707130803990,33011610414,2884260618900510,47,705⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,42,8,10,1,1,2979448256772473,34604102022,3095461473934693,47,727⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,44,8,10,1,1,3121230662984478,35665763094,3239550366190498,47,741⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,52,8,10,1,1,3710257599699229,39912407382,3837803247080449,47,800⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,19,8,10,1,1,1948630809454689,26498072864,2060726074038368,54,558⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,25,8,10,1,1,2367463093621910,29683056080,2486503384814197,54,602⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,33,8,10,1,1,2956206890682865,33929700368,3084507217353296,54,661⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,36,8,10,1,1,3185913614309229,35522191976,3317686454283964,54,683⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s5],4,37,8,10,1,1,3245410897664550,36053022512,3378341242074053,54,690⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s5],4,38,8,10,1,1,3318716095642069,36583853048,3452803944486340,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s5],4,43,8,10,1,1,3715208102997832,39238005728,3855083474015943,54,734⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s5],4,50,8,10,1,1,4179415945110751,42953819480,4327393847172238,54,785⟩,
 ⟨[s9,s10,s13,s1,s2,s5],5,12,8,10,1,1,1849968382778545,26885332282,1976537923353931,62,507⟩,
 ⟨[s9,s10,s13,s1,s2,s5],5,24,8,10,1,1,2786230430543551,33255298714,2926741161290569,62,595⟩
]
theorem nBatch_57_ok : nBatch_57.all NormalEntry.ok = true := by decide +kernel
def nBatch_58 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s11,s5],5,34,8,10,1,1,3628064614424096,38563604074,3780193003647474,62,668⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s5],5,42,8,10,1,1,4293748005055598,42810248362,4455170521060064,62,727⟩,
 ⟨[s9,s10,s13,s1,s2,s5],6,24,8,10,1,1,3276155996789705,37358371884,3439294671526222,69,595⟩,
 ⟨[s9,s10,s13,s1,s2,s5],7,5,8,10,1,1,1920410631615799,31375664870,2083941765547747,76,456⟩,
 ⟨[s9,s10,s13,s1,s2,s5],7,7,8,10,1,1,2105014477634505,32437325942,2270886188913197,76,470⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,15,8,10,1,1,891966894452704,16168604380,954252958749937,40,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,24,8,10,1,1,1316454084970717,20946079204,1389080983749238,40,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,15,8,10,1,1,1286495786387569,20271677550,1371371441958489,47,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,19,8,10,1,1,1511657214678439,22394999694,1601145842336959,47,558⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,14,8,10,1,1,1615920505028248,23843920184,1722228247438087,54,522⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,15,8,10,1,1,1681343926810810,24374750720,1788809173655417,54,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,9,8,10,1,1,1628553634969375,25292840674,1751637878001853,62,485⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,8,8,10,1,1,1877035143919158,28865083308,2021517382487611,69,478⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,30,8,10,1,1,1624433396236892,24131062420,1703954184669605,40,639⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,35,8,10,1,1,1895962540330216,26785215100,1981228236808089,40,676⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,41,8,10,1,1,2239653187687689,29970198316,2331812773819754,40,719⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,48,8,10,1,1,2666910076613242,33686012068,2767112534008531,40,771⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,23,8,10,1,1,1746352509971938,24518321838,1840454109718058,47,588⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,25,8,10,1,1,1866946698478524,25579982910,1963354784268444,47,602⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,26,8,10,1,1,1928055465294624,26110813446,2025616794106444,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,27,8,10,1,1,1989705216227041,26641643982,2088419788060761,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,28,8,10,1,1,2051896148264147,27172474518,2151763963119767,47,624⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,34,8,10,1,1,2436404069629808,30357457734,2543191342616828,47,668⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,39,8,10,1,1,2771707130803990,33011610414,2884260618900510,47,705⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,42,8,10,1,1,2979448256772473,34604102022,3095461473934693,47,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,44,8,10,1,1,3121230662984478,35665763094,3239550366190498,47,741⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,52,8,10,1,1,3710257599699229,39912407382,3837803247080449,47,800⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,19,8,10,1,1,1948630809454689,26498072864,2060726074038368,54,558⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,25,8,10,1,1,2367463093621910,29683056080,2486503384814197,54,602⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,33,8,10,1,1,2956206890682865,33929700368,3084507217353296,54,661⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,36,8,10,1,1,3185913614309229,35522191976,3317686454283964,54,683⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s4],4,37,8,10,1,1,3245410897664550,36053022512,3378341242074053,54,690⟩
]
theorem nBatch_58_ok : nBatch_58.all NormalEntry.ok = true := by decide +kernel
def nBatch_59 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s7,s4],4,38,8,10,1,1,3318716095642069,36583853048,3452803944486340,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s4],4,43,8,10,1,1,3715208102997832,39238005728,3855083474015943,54,734⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,50,8,10,1,1,4179415945110751,42953819480,4327393847172238,54,785⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,12,8,10,1,1,1849968382778545,26885332282,1976537923353931,62,507⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,24,8,10,1,1,2786230430543551,33255298714,2926741161290569,62,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,34,8,10,1,1,3628064614424096,38563604074,3780193003647474,62,668⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s4],5,42,8,10,1,1,4293748005055598,42810248362,4455170521060064,62,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,24,8,10,1,1,3276155996789705,37358371884,3439294671526222,69,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4],7,5,8,10,1,1,1920410631615799,31375664870,2083941765547747,76,456⟩,
 ⟨[s9,s10,s13,s1,s2,s4],7,7,8,10,1,1,2105014477634505,32437325942,2270886188913197,76,470⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,15,8,10,1,1,891966894452704,16168604380,954252958749937,40,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,24,8,10,1,1,1316454084970717,20946079204,1389080983749238,40,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,15,8,10,1,1,1286495786387569,20271677550,1371371441958489,47,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,19,8,10,1,1,1511657214678439,22394999694,1601145842336959,47,558⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,14,8,10,1,1,1615920505028248,23843920184,1722228247438087,54,522⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,15,8,10,1,1,1681343926810810,24374750720,1788809173655417,54,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],5,9,8,10,1,1,1628553634969375,25292840674,1751637878001853,62,485⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],6,8,8,10,1,1,1877035143919158,28865083308,2021517382487611,69,478⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,30,8,10,1,1,1624433396236892,24131062420,1703954184669605,40,639⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,35,8,10,1,1,1895962540330216,26785215100,1981228236808089,40,676⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,41,8,10,1,1,2239653187687689,29970198316,2331812773819754,40,719⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,48,8,10,1,1,2666910076613242,33686012068,2767112534008531,40,771⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,23,8,10,1,1,1746352509971938,24518321838,1840454109718058,47,588⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,25,8,10,1,1,1866946698478524,25579982910,1963354784268444,47,602⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,26,8,10,1,1,1928055465294624,26110813446,2025616794106444,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,27,8,10,1,1,1989705216227041,26641643982,2088419788060761,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,28,8,10,1,1,2051896148264147,27172474518,2151763963119767,47,624⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,34,8,10,1,1,2436404069629808,30357457734,2543191342616828,47,668⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,39,8,10,1,1,2771707130803990,33011610414,2884260618900510,47,705⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,42,8,10,1,1,2979448256772473,34604102022,3095461473934693,47,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,44,8,10,1,1,3121230662984478,35665763094,3239550366190498,47,741⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,52,8,10,1,1,3710257599699229,39912407382,3837803247080449,47,800⟩
]
theorem nBatch_59_ok : nBatch_59.all NormalEntry.ok = true := by decide +kernel
def nBatch_60 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,19,8,10,1,1,1948630809454689,26498072864,2060726074038368,54,558⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,25,8,10,1,1,2367463093621910,29683056080,2486503384814197,54,602⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,33,8,10,1,1,2956206890682865,33929700368,3084507217353296,54,661⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,36,8,10,1,1,3185913614309229,35522191976,3317686454283964,54,683⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s4,s5],4,37,8,10,1,1,3245410897664550,36053022512,3378341242074053,54,690⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s4,s5],4,38,8,10,1,1,3318716095642069,36583853048,3452803944486340,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s4,s5],4,43,8,10,1,1,3715208102997832,39238005728,3855083474015943,54,734⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4,s5],4,50,8,10,1,1,4179415945110751,42953819480,4327393847172238,54,785⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],5,12,8,10,1,1,1849968382778545,26885332282,1976537923353931,62,507⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],5,24,8,10,1,1,2786230430543551,33255298714,2926741161290569,62,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],5,34,8,10,1,1,3628064614424096,38563604074,3780193003647474,62,668⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s4,s5],5,42,8,10,1,1,4293748005055598,42810248362,4455170521060064,62,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],6,24,8,10,1,1,3276155996789705,37358371884,3439294671526222,69,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],7,5,8,10,1,1,1920410631615799,31375664870,2083941765547747,76,456⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],7,7,8,10,1,1,2105014477634505,32437325942,2270886188913197,76,470⟩,
 ⟨[s0,s14],6,6,8,10,0,1,3940070997605709,12853273968,4057673277612596,226,3084⟩,
 ⟨[s9,s10],2,14,6,10,1,2,956009022960939,7144209100,1017137612084396,217,4069⟩,
 ⟨[s9,s10],3,10,8,10,1,2,1272792219597262,8890086500,1351892932620312,256,3913⟩,
 ⟨[s9,s10],4,9,8,10,1,2,1689927193905063,11134025850,1790437358399408,295,3874⟩,
 ⟨[s9,s10],5,7,8,10,1,2,2014834640001423,13211944550,2135584332103577,334,3796⟩,
 ⟨[s9,s10,s14],6,6,8,10,1,2,2281110644880954,15538710420,2423248564216583,226,3084⟩,
 ⟨[s0,s10],2,14,8,10,1,2,890817361983804,5951581840,941798334415411,217,4069⟩,
 ⟨[s0,s10],3,10,8,10,1,2,1189431627731990,7378247600,1255115901189145,256,3913⟩,
 ⟨[s0,s10],4,9,8,10,1,2,1582872647390084,9227402040,1666205280679439,295,3874⟩,
 ⟨[s0,s10],5,7,8,10,1,2,1887975781369676,10935726920,1987950940216095,334,3796⟩,
 ⟨[s0,s10,s14],6,6,8,10,1,2,2132416210894105,12853273968,2250018490900992,226,3084⟩,
 ⟨[s12,s13],2,14,8,10,1,1,851504480045207,9608300780,933571854734994,119,2356⟩,
 ⟨[s12,s13],3,10,8,10,1,1,1121395788984803,12031701700,1228365022405678,140,2272⟩,
 ⟨[s12,s13],4,9,8,10,1,1,1475497881364118,15104397930,1611771662347313,161,2251⟩,
 ⟨[s12,s13],5,7,8,10,1,1,1757425574624049,17960662390,1921512192219568,182,2208⟩,
 ⟨[s12,s13],6,6,8,10,1,1,2075642705198247,21033358620,2269012563291746,203,2187⟩,
 ⟨[s0,s13],2,14,8,10,1,2,600913087395369,5951581840,651894059826976,119,2356⟩
]
theorem nBatch_60_ok : nBatch_60.all NormalEntry.ok = true := by decide +kernel
def nBatch_61 : List NormalEntry := [
 ⟨[s0,s13],3,10,8,10,1,2,793844382907794,7378247600,859528656364949,140,2272⟩,
 ⟨[s0,s13],4,9,8,10,1,2,1050036693153094,9227402040,1133369326442449,161,2251⟩,
 ⟨[s0,s13],5,7,8,10,1,2,1249040834531014,10935726920,1349015993377433,182,2208⟩,
 ⟨[s0,s13],6,6,8,10,1,2,1472927163032838,12784881360,1590529374647117,203,2187⟩,
 ⟨[s9,s10,s13],2,14,8,10,1,1,660115289542559,7144209100,721243878666016,119,2356⟩,
 ⟨[s9,s10,s13],3,10,8,10,1,1,873651221760012,8890086500,952751934783062,140,2272⟩,
 ⟨[s9,s10,s13],4,9,8,10,1,1,1155101447851770,11134025850,1255611612346115,161,2251⟩,
 ⟨[s9,s10,s13],5,7,8,10,1,1,1376633571416573,13211944550,1497383263518727,182,2208⟩,
 ⟨[s9,s10,s13],6,6,8,10,1,1,1624573935587646,15455883900,1766711772096755,203,2187⟩,
 ⟨[s0,s10,s13],2,14,8,10,1,2,592849297596440,5951581840,643830270028047,119,2356⟩,
 ⟨[s0,s10,s13],3,10,8,10,1,2,786538619905750,7378247600,852222893362905,140,2272⟩,
 ⟨[s0,s10,s13],4,9,8,10,1,2,1042070184976870,9227402040,1125402818266225,161,2251⟩,
 ⟨[s0,s10,s13],5,7,8,10,1,2,1241762519434457,10935726920,1341737678280876,182,2208⟩,
 ⟨[s0,s10,s13],6,6,8,10,1,2,1465761059321825,12784881360,1583363270936104,203,2187⟩,
 ⟨[s15,s1],2,14,8,10,1,1,1794966401033812,17693112020,1946029873625116,73,1448⟩,
 ⟨[s15,s1],3,10,8,10,1,1,2312818137617532,22144690300,2509615283167766,86,1395⟩,
 ⟨[s15,s1],4,9,8,10,1,1,2999880727445971,27794898870,3250541389710737,100,1382⟩,
 ⟨[s15,s1],5,7,8,10,1,1,3555716923544996,33045564010,3857507006599508,113,1356⟩,
 ⟨[s15,s1],6,6,8,10,1,1,4175278147014353,38695772580,4530910439719057,126,1342⟩,
 ⟨[s0,s1],2,14,8,10,0,1,519716574890018,5951581840,570697547321625,73,1448⟩,
 ⟨[s0,s1],3,10,1,1,0,1,675925144282588,7378247600,741609417739743,86,1395⟩,
 ⟨[s0,s1],4,9,1,1,0,1,894600100053654,9227402040,977932733343009,100,1382⟩,
 ⟨[s0,s1],5,7,1,1,0,1,1056632723106075,10935726920,1156607881952494,113,1356⟩,
 ⟨[s0,s1],6,6,1,1,0,1,1242732286683394,12784881360,1360334498297673,126,1342⟩,
 ⟨[s9,s10,s1],2,14,8,10,1,2,533455371716073,7144209100,594583960839530,73,1448⟩,
 ⟨[s9,s10,s1],3,10,8,10,1,2,697649310893439,8890086500,776750023916489,86,1395⟩,
 ⟨[s9,s10,s1],4,9,8,10,1,2,916607638562932,11134025850,1017117803057277,100,1382⟩,
 ⟨[s9,s10,s1],5,7,1,1,1,2,1087753192772999,13211944550,1208502884875153,113,1356⟩,
 ⟨[s9,s10,s1],6,6,1,1,1,2,1277115650526840,15455883900,1419253487035949,126,1342⟩,
 ⟨[s0,s10,s1],2,14,8,10,1,2,466260905547299,5951581840,517241877978906,73,1448⟩,
 ⟨[s0,s10,s1],3,10,8,10,1,2,611790922152178,7378247600,677475195609333,86,1395⟩,
 ⟨[s0,s10,s1],4,9,8,10,1,2,806410144898085,9227402040,889742778187440,100,1382⟩
]
theorem nBatch_61_ok : nBatch_61.all NormalEntry.ok = true := by decide +kernel
def nBatch_62 : List NormalEntry := [
 ⟨[s0,s10,s1],5,7,8,10,1,2,957477696189728,10935726920,1057452855036147,113,1356⟩,
 ⟨[s0,s10,s1],6,6,1,1,1,2,1125284189015818,12784881360,1242886400630097,126,1342⟩,
 ⟨[s12,s13,s1],2,14,8,10,1,1,711249200748666,9608300780,793316575438453,73,1448⟩,
 ⟨[s12,s13,s1],3,10,8,10,1,1,927328298766350,12031701700,1034297532187225,86,1395⟩,
 ⟨[s12,s13,s1],4,9,8,10,1,1,1212931055712572,15104397930,1349204836695767,100,1382⟩,
 ⟨[s12,s13,s1],5,7,8,10,1,1,1440623353414970,17960662390,1604709971010489,113,1356⟩,
 ⟨[s12,s13,s1],6,6,8,10,1,1,1697288850459071,21033358620,1890658708552570,126,1342⟩,
 ⟨[s0,s13,s1],2,14,8,10,1,2,458550025529115,5951581840,509530997960722,73,1448⟩,
 ⟨[s0,s13,s1],3,10,8,10,1,2,597109653713947,7378247600,662793927171102,86,1395⟩,
 ⟨[s0,s13,s1],4,9,8,10,1,2,784097180891190,9227402040,867429814180545,100,1382⟩,
 ⟨[s0,s13,s1],5,7,8,10,1,2,928239379447970,10935726920,1028214538294389,113,1356⟩,
 ⟨[s0,s13,s1],6,6,8,10,1,2,1091315103589865,12784881360,1208917315204144,126,1342⟩,
 ⟨[s9,s10,s13,s1],2,14,8,10,1,1,518440483206241,7144209100,579569072329698,73,1448⟩,
 ⟨[s9,s10,s13,s1],3,10,8,10,1,1,677785136882527,8890086500,756885849905577,86,1395⟩,
 ⟨[s9,s10,s13,s1],4,9,8,10,1,1,890259571684310,11134025850,990769736178655,100,1382⟩,
 ⟨[s9,s10,s13,s1],5,7,8,10,1,1,1057131834081419,13211944550,1177881526183573,113,1356⟩,
 ⟨[s9,s10,s13,s1],6,6,8,10,1,1,1244480621982724,15455883900,1386618458491833,126,1342⟩,
 ⟨[s0,s10,s13,s1],2,14,8,10,1,2,450486235730186,5951581840,501467208161793,73,1448⟩,
 ⟨[s0,s10,s13,s1],3,10,8,10,1,2,589803890711903,7378247600,655488164169058,86,1395⟩,
 ⟨[s0,s10,s13,s1],4,9,8,10,1,2,776130672714966,9227402040,859463306004321,100,1382⟩,
 ⟨[s0,s10,s13,s1],5,7,8,10,1,2,920961064351412,10935726920,1020936223197831,113,1356⟩,
 ⟨[s0,s10,s13,s1],6,6,8,10,1,2,1084148999878852,12784881360,1201751211493131,126,1342⟩,
 ⟨[s0,s10,s13,s1,s5],2,14,8,10,1,2,916331491981038,13001793554,967319514624359,40,522⟩,
 ⟨[s0,s10,s13,s1,s5],3,10,8,10,1,2,1088634095434155,14611064174,1154325601707884,47,492⟩,
 ⟨[s0,s10,s13,s1,s5],4,9,8,10,1,2,1384533184174981,17554414655,1467874144476951,54,485⟩,
 ⟨[s0,s10,s13,s1,s5],5,7,8,10,1,2,1574332137017270,20053071849,1674316413208618,62,470⟩,
 ⟨[s0,s10,s13,s1,s5],6,6,8,10,1,2,1811349434752152,22996422330,1928961857907401,69,463⟩,
 ⟨[s0,s10,s13,s1,s4],2,14,8,10,1,2,916331491981038,13001793554,967319514624359,40,522⟩,
 ⟨[s0,s10,s13,s1,s4],3,10,8,10,1,2,1088634095434155,14611064174,1154325601707884,47,492⟩,
 ⟨[s0,s10,s13,s1,s4],4,9,8,10,1,2,1384533184174981,17554414655,1467874144476951,54,485⟩,
 ⟨[s0,s10,s13,s1,s4],5,7,8,10,1,2,1574332137017270,20053071849,1674316413208618,62,470⟩,
 ⟨[s0,s10,s13,s1,s4],6,6,8,10,1,2,1811349434752152,22996422330,1928961857907401,69,463⟩
]
theorem nBatch_62_ok : nBatch_62.all NormalEntry.ok = true := by decide +kernel
def nBatch_63 : List NormalEntry := [
 ⟨[s16,s2],2,14,8,10,1,1,14345063454654372,53107575100,14798356174575712,57,1124⟩,
 ⟨[s16,s2],3,10,8,10,1,1,18296639893952083,66442776500,18886912019747755,67,1084⟩,
 ⟨[s16,s2],4,9,8,10,1,1,23594616804471421,83383046850,24346326059192103,77,1073⟩,
 ⟨[s16,s2],5,7,8,10,1,1,27886400886345003,99121627550,28791370547634217,87,1053⟩,
 ⟨[s16,s2],6,6,8,10,1,1,32681248447621861,116061897900,33747633930771745,98,1043⟩,
 ⟨[s0,s2],2,14,6,10,0,1,983976361473637,5951581840,1034957333905244,57,1124⟩,
 ⟨[s0,s2],3,10,6,10,0,1,1243807993207904,7378247600,1309492266665059,67,1084⟩,
 ⟨[s0,s2],4,9,8,10,0,1,1627541017074165,9227402040,1710873650363520,77,1073⟩,
 ⟨[s0,s2],5,7,8,10,0,1,1899421616815523,10935726920,1999396775661942,87,1053⟩,
 ⟨[s0,s2],6,6,8,10,0,1,2219520395381658,12784881360,2337122606995937,98,1043⟩,
 ⟨[s9,s10,s2],2,14,6,10,1,2,647921650118734,7144209100,709050239242191,57,1124⟩,
 ⟨[s9,s10,s2],3,10,8,10,1,2,829093744631771,8890086500,908194457654821,67,1084⟩,
 ⟨[s9,s10,s2],4,9,8,10,1,2,1082845526570082,11134025850,1183355691064427,77,1073⟩,
 ⟨[s9,s10,s2],5,7,8,10,1,2,1273300455543858,13211944550,1394050147646012,87,1053⟩,
 ⟨[s9,s10,s2],6,6,8,10,1,2,1491846265456327,15455883900,1633984101965436,98,1043⟩,
 ⟨[s0,s10,s2],2,14,8,10,1,2,582729989141599,5951581840,633710961573206,57,1124⟩,
 ⟨[s0,s10,s2],3,10,8,10,1,2,745733152766498,7378247600,811417426223653,67,1084⟩,
 ⟨[s0,s10,s2],4,9,8,10,1,2,975790980055103,9227402040,1059123613344458,77,1073⟩,
 ⟨[s0,s10,s2],5,7,8,10,1,2,1146441596912111,10935726920,1246416755758530,87,1053⟩,
 ⟨[s0,s10,s2],6,6,8,10,1,2,1343151831469478,12784881360,1460754043083757,98,1043⟩,
 ⟨[s12,s13,s2],2,14,8,10,1,1,726780056958715,9608300780,808847431648502,57,1124⟩,
 ⟨[s12,s13,s2],3,10,8,10,1,1,938839489624658,12031701700,1045808723045533,67,1084⟩,
 ⟨[s12,s13,s2],4,9,8,10,1,1,1224333028049624,15104397930,1360606809032819,77,1073⟩,
 ⟨[s12,s13,s2],5,7,8,10,1,1,1449703522895575,17960662390,1613790140491094,87,1053⟩,
 ⟨[s12,s13,s2],6,6,8,10,1,1,1706233183898908,21033358620,1899603041992407,98,1043⟩,
 ⟨[s0,s13,s2],2,14,8,10,1,2,476188664308876,5951581840,527169636740483,57,1124⟩,
 ⟨[s0,s13,s2],3,10,8,10,1,2,611288083547649,7378247600,676972357004804,67,1084⟩,
 ⟨[s0,s13,s2],4,9,8,10,1,2,798871839838599,9227402040,882204473127954,77,1073⟩,
 ⟨[s0,s13,s2],5,7,8,10,1,2,940383350435381,10935726920,1040358509281800,87,1053⟩,
 ⟨[s0,s13,s2],6,6,8,10,1,2,1102313004145672,12784881360,1219915215759951,98,1043⟩,
 ⟨[s9,s10,s13,s2],2,14,8,10,1,1,535390866456066,7144209100,596519455579523,57,1124⟩,
 ⟨[s9,s10,s13,s2],3,10,8,10,1,1,691094922399868,8890086500,770195635422918,67,1084⟩
]
theorem nBatch_63_ok : nBatch_63.all NormalEntry.ok = true := by decide +kernel
def nBatch_64 : List NormalEntry := [
 ⟨[s9,s10,s13,s2],4,9,8,10,1,1,903936594537275,11134025850,1004446759031620,77,1073⟩,
 ⟨[s9,s10,s13,s2],5,7,8,10,1,1,1067976087320939,13211944550,1188725779423093,87,1053⟩,
 ⟨[s9,s10,s13,s2],6,6,8,10,1,1,1253959776700480,15455883900,1396097613209589,98,1043⟩,
 ⟨[s0,s10,s13,s2],2,14,8,10,1,2,468124874509947,5951581840,519105846941554,57,1124⟩,
 ⟨[s0,s10,s13,s2],3,10,8,10,1,2,603982320545605,7378247600,669666594002760,67,1084⟩,
 ⟨[s0,s10,s13,s2],4,9,8,10,1,2,790905331662376,9227402040,874237964951731,77,1073⟩,
 ⟨[s0,s10,s13,s2],5,7,8,10,1,2,933105035338823,10935726920,1033080194185242,87,1053⟩,
 ⟨[s0,s10,s13,s2],6,6,8,10,1,2,1095146900434659,12784881360,1212749112048938,98,1043⟩,
 ⟨[s0,s10,s13,s2,s4],2,14,8,10,1,2,830161377668032,13001793554,881149400311353,40,522⟩,
 ⟨[s0,s10,s13,s2,s4],3,10,8,10,1,2,991575610228520,14611064174,1057267116502249,47,492⟩,
 ⟨[s0,s10,s13,s2,s4],4,9,8,10,1,2,1263580770328607,17554414655,1346921730630577,54,485⟩,
 ⟨[s0,s10,s13,s2,s4],5,7,8,10,1,2,1440719593672911,20053071849,1540703869864259,62,470⟩,
 ⟨[s0,s10,s13,s2,s4],6,6,8,10,1,2,1660126131437289,22996422330,1777738554592538,69,463⟩,
 ⟨[s15,s1,s2],2,14,8,10,1,1,1762308441276277,17693112020,1913371913867581,57,1124⟩,
 ⟨[s15,s1,s2],3,10,8,10,1,1,2265043357086012,22144690300,2461840502636246,67,1084⟩,
 ⟨[s15,s1,s2],4,9,8,10,1,1,2934094929360035,27794898870,3184755591624801,77,1073⟩,
 ⟨[s15,s1,s2],5,7,8,10,1,1,3474896772486676,33045564010,3776686855541188,87,1053⟩,
 ⟨[s15,s1,s2],6,6,8,10,1,1,4078260550083179,38695772580,4433892842787883,98,1043⟩,
 ⟨[s0,s1,s2],2,14,8,10,0,1,486873441350932,5951581840,537854413782539,57,1124⟩,
 ⟨[s0,s1,s2],3,10,1,1,0,1,627861145001832,7378247600,693545418458987,67,1084⟩,
 ⟨[s0,s1,s2],4,9,1,1,0,1,828482568117781,9227402040,911815201407136,77,1073⟩,
 ⟨[s0,s1,s2],5,7,1,1,0,1,975501745824942,10935726920,1075476904671361,87,1053⟩,
 ⟨[s0,s1,s2],6,6,1,1,0,1,1145400642569954,12784881360,1263002854184233,98,1043⟩,
 ⟨[s9,s10,s1,s2],2,14,8,10,1,2,500612238176987,7144209100,561740827300444,57,1124⟩,
 ⟨[s9,s10,s1,s2],3,10,8,10,1,2,649585311612683,8890086500,728686024635733,67,1084⟩,
 ⟨[s9,s10,s1,s2],4,9,8,10,1,2,850490106627059,11134025850,951000271121404,77,1073⟩,
 ⟨[s9,s10,s1,s2],5,7,1,1,1,2,1006622215491867,13211944550,1127371907594021,87,1053⟩,
 ⟨[s9,s10,s1,s2],6,6,1,1,1,2,1179784006413400,15455883900,1321921842922509,98,1043⟩,
 ⟨[s0,s10,s1,s2],2,14,8,10,1,2,433417772008213,5951581840,484398744439820,57,1124⟩,
 ⟨[s0,s10,s1,s2],3,10,8,10,1,2,563726922871422,7378247600,629411196328577,67,1084⟩,
 ⟨[s0,s10,s1,s2],4,9,8,10,1,2,740292612962213,9227402040,823625246251568,77,1073⟩,
 ⟨[s0,s10,s1,s2],5,7,8,10,1,2,876346718908595,10935726920,976321877755014,87,1053⟩
]
theorem nBatch_64_ok : nBatch_64.all NormalEntry.ok = true := by decide +kernel
def nBatch_65 : List NormalEntry := [
 ⟨[s0,s10,s1,s2],6,6,1,1,1,2,1027952544902378,12784881360,1145554756516657,98,1043⟩,
 ⟨[s0,s10,s1,s2,s4],2,14,8,10,1,2,795454275166297,13001793554,846442297809618,40,522⟩,
 ⟨[s0,s10,s1,s2,s4],3,10,8,10,1,2,951320212554336,14611064174,1017011718828065,47,492⟩,
 ⟨[s0,s10,s1,s2,s4],4,9,8,10,1,2,1212968051628444,17554414655,1296309011930414,54,485⟩,
 ⟨[s0,s10,s1,s2,s4],5,7,8,10,1,2,1383961277242683,20053071849,1483945553434031,62,470⟩,
 ⟨[s0,s10,s1,s2,s4],6,6,1,1,1,2,1592931775905008,22996422330,1710544199060257,69,463⟩,
 ⟨[s12,s13,s1,s2],2,14,8,10,1,1,678406067209581,9608300780,760473441899368,57,1124⟩,
 ⟨[s12,s13,s1,s2],3,10,8,10,1,1,879264299485594,12031701700,986233532906469,67,1084⟩,
 ⟨[s12,s13,s1,s2],4,9,8,10,1,1,1146813523776699,15104397930,1283087304759894,77,1073⟩,
 ⟨[s12,s13,s1,s2],5,7,8,10,1,1,1359736238073763,17960662390,1523822855669282,87,1053⟩,
 ⟨[s12,s13,s1,s2],6,6,8,10,1,1,1600271253527897,21033358620,1793641111621396,98,1043⟩,
 ⟨[s0,s13,s1,s2],2,14,8,10,1,2,425706891990029,5951581840,476687864421636,57,1124⟩,
 ⟨[s0,s13,s1,s2],3,10,8,10,1,2,549045654433191,7378247600,614729927890346,67,1084⟩,
 ⟨[s0,s13,s1,s2],4,9,8,10,1,2,717979648955317,9227402040,801312282244672,77,1073⟩,
 ⟨[s0,s13,s1,s2],5,7,8,10,1,2,847108402166837,10935726920,947083561013256,87,1053⟩,
 ⟨[s0,s13,s1,s2],6,6,8,10,1,2,993983459476424,12784881360,1111585671090703,98,1043⟩,
 ⟨[s0,s13,s1,s2,s4],2,14,8,10,1,2,787743395148113,13001793554,838731417791434,40,522⟩,
 ⟨[s0,s13,s1,s2,s4],3,10,8,10,1,2,936638944116106,14611064174,1002330450389835,47,492⟩,
 ⟨[s0,s13,s1,s2,s4],4,9,8,10,1,2,1190655087621549,17554414655,1273996047923519,54,485⟩,
 ⟨[s0,s13,s1,s2,s4],5,7,8,10,1,2,1354722960500925,20053071849,1454707236692273,62,470⟩,
 ⟨[s0,s13,s1,s2,s4],6,6,8,10,1,2,1558962690479054,22996422330,1676575113634303,69,463⟩,
 ⟨[s9,s10,s13,s1,s2],2,14,8,10,1,1,485597349667155,7144209100,546725938790612,57,1124⟩,
 ⟨[s9,s10,s13,s1,s2],3,10,8,10,1,1,629721137601771,8890086500,708821850624821,67,1084⟩,
 ⟨[s9,s10,s13,s1,s2],4,9,8,10,1,1,824142039748437,11134025850,924652204242782,77,1073⟩,
 ⟨[s9,s10,s13,s1,s2],5,7,8,10,1,1,976000856800287,13211944550,1096750548902441,87,1053⟩,
 ⟨[s9,s10,s13,s1,s2],6,6,8,10,1,1,1147148977869283,15455883900,1289286814378392,98,1043⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,14,8,10,1,1,847633852825239,15637773844,908770935513440,40,522⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,10,8,10,1,1,1017314427284685,17617524870,1096423867746105,47,492⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,9,8,10,1,1,1296817478414669,21189767504,1397337698650668,54,485⟩,
 ⟨[s9,s10,s13,s1,s2,s5],5,7,8,10,1,1,1483615415134375,24231179602,1604376126471581,62,470⟩,
 ⟨[s9,s10,s13,s1,s2,s5],6,6,8,10,1,1,1712128208871913,27803422236,1854278392919358,69,463⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,14,8,10,1,1,847633852825239,15637773844,908770935513440,40,522⟩
]
theorem nBatch_65_ok : nBatch_65.all NormalEntry.ok = true := by decide +kernel
def nBatch_66 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s4],3,10,8,10,1,1,1017314427284685,17617524870,1096423867746105,47,492⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,9,8,10,1,1,1296817478414669,21189767504,1397337698650668,54,485⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,7,8,10,1,1,1483615415134375,24231179602,1604376126471581,62,470⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,6,8,10,1,1,1712128208871913,27803422236,1854278392919358,69,463⟩,
 ⟨[s0,s17,s18,s19,s20,s21,s22],4,14,6,10,0,1,13163810195309125,42295284968,13252140442516268,267,6381⟩,
 ⟨[s0,s23,s24,s25,s26,s27,s28,s29],4,15,6,10,0,1,14637288447765509,57855079518,14726627163974174,237,4957⟩,
 ⟨[s0,s30,s31,s32,s33,s34,s35,s36],5,9,1,1,0,1,4278590944722952,30954268441,4380580463350572,196,2342⟩,
 ⟨[s37,s38,s39,s40,s41,s42,s43],6,8,8,10,1,2,2117316705215430,19522710688,2284332475495136,227,1557⟩,
 ⟨[s37,s38,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,2,3999869968440079,52805114128,4166919021123225,207,1455⟩,
 ⟨[s0,s38,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,0,1,3656235954231981,37843575016,3775866088605332,207,1455⟩,
 ⟨[s46,s47,s48,s49,s50,s51],2,41,6,10,1,4,10981188534840822,50225688794,11273816715342707,308,4418⟩,
 ⟨[s0,s47,s48,s49,s50,s51],2,41,6,10,0,1,6759867448471259,16483669448,6837437385283846,308,4418⟩,
 ⟨[s0,s14],2,44,6,10,0,1,4355402253477068,10678014432,4435919543778347,130,3990⟩,
 ⟨[s52,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,3083555337434268,20691980586,3224419986441674,131,1874⟩,
 ⟨[s0,s53,s54,s55,s56,s57,s58],2,51,6,10,0,1,2685816398160444,17056660536,2773230771776479,131,1874⟩,
 ⟨[s52,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,5197654526741902,34881849327,5338533365618049,120,1725⟩,
 ⟨[s0,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,0,1,4799915587468078,33133825207,4887346038248784,120,1725⟩,
 ⟨[s61,s62,s63,s64,s65,s66,s67],2,54,6,10,1,4,2969340033661797,16817218992,3080324042250859,131,1902⟩,
 ⟨[s0,s62,s63,s64,s65,s66,s67],2,54,6,10,0,1,2860486775336301,17825877744,2950855077313252,131,1902⟩,
 ⟨[s61,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,4,5171725896898405,27779597184,5282720867865659,120,1745⟩,
 ⟨[s0,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,0,1,5062872638572909,33871296448,5153256985968564,120,1745⟩,
 ⟨[s0,s70],3,25,6,10,0,1,9817537563902404,22677313234,9898066853336753,659,11228⟩,
 ⟨[s0,s71],3,26,6,10,0,1,4637516234304213,10016617376,4719021510836808,659,11328⟩,
 ⟨[s0,s71],3,27,6,10,0,1,4765869631837843,10172258352,4848363711805518,659,11428⟩,
 ⟨[s0,s72,s73,s74,s75,s76,s77],3,28,6,10,0,1,10407414268488392,18727988544,10490905551980363,659,9566⟩,
 ⟨[s0,s78,s79,s80,s81,s82],3,30,6,10,0,1,12911187650091270,26109353940,12996663610536845,463,7209⟩,
 ⟨[s83,s84,s85,s86,s87,s88],3,31,6,10,1,4,13418078643994232,68055783392,13765920604866251,363,4882⟩,
 ⟨[s0,s84,s85,s86,s87,s88,s89],3,31,6,10,0,1,10945367780268621,29915739885,11031836194894245,363,4641⟩,
 ⟨[s90,s91,s92,s93,s94,s95,s96],3,32,6,10,1,4,12804779384991229,83597033477,13114154198020866,308,4009⟩,
 ⟨[s0,s91,s92,s93,s94,s95,s96],3,32,6,10,0,1,8354658915735961,26025473656,8442112087889460,308,4009⟩,
 ⟨[s97,s98,s99,s100,s101,s102],3,34,6,10,1,4,9150283465362959,45266893624,9449880489083661,308,3700⟩,
 ⟨[s0,s98,s99,s100,s101,s102],3,34,6,10,0,1,5167427415323616,15307068448,5256847164660115,308,3700⟩
]
theorem nBatch_66_ok : nBatch_66.all NormalEntry.ok = true := by decide +kernel
def nBatch_67 : List NormalEntry := [
 ⟨[s103,s104,s105,s106,s107,s108],3,39,6,10,1,4,6281577599466677,34624927620,6526845881995179,231,3094⟩,
 ⟨[s0,s104,s105,s106,s107,s108],3,39,6,10,0,1,3997971167379825,15022805160,4092333871423556,231,3094⟩,
 ⟨[s109,s110,s111,s112,s113,s114],3,42,6,10,0,1,3106182025274403,20407997184,3259344827900420,165,2029⟩,
 ⟨[s109,s110,s111,s112,s113,s114,s115],3,42,6,10,0,1,3557313593869427,23120530644,3710479109028904,155,1942⟩,
 ⟨[s0,s110,s111,s112,s113,s114,s115],3,42,6,10,0,1,2995544728777909,16738992912,3092875092391704,155,1942⟩,
 ⟨[s109,s110,s111,s112,s113,s114,s115,s116],3,42,6,10,0,1,4502128637152088,30197775780,4655301229556701,149,1900⟩,
 ⟨[s0,s110,s111,s112,s113,s114,s115,s116],3,42,6,10,0,1,3940359772060570,22637598570,4037696034280023,149,1900⟩,
 ⟨[s117,s118,s119,s120,s121,s122,s123],3,44,6,10,1,2,3161406496080439,21025341092,3306270814420638,155,1799⟩,
 ⟨[s0,s118,s119,s120,s121,s122,s123],3,44,6,10,0,1,2751156665201336,17251804384,2850464837214811,155,1799⟩,
 ⟨[s117,s118,s119,s120,s121,s122,s123,s124,s125],3,44,6,10,1,2,5408426569101551,38377161738,5553308239262396,141,1670⟩,
 ⟨[s0,s118,s119,s120,s121,s122,s123,s124,s125],3,44,6,10,0,1,4998176738222448,34048765288,5097501707196827,141,1670⟩,
 ⟨[s126,s127,s128,s129,s130,s131],3,48,6,10,1,2,2945102685463147,19393788960,3095356059531798,165,1945⟩,
 ⟨[s126,s127,s128,s129,s130,s131,s132],3,48,6,10,1,2,3385181377669587,21642201360,3535437000150638,155,1839⟩,
 ⟨[s0,s127,s128,s129,s130,s131,s132],3,48,6,10,0,1,2981230390380666,18277427328,3084494179193501,155,1839⟩,
 ⟨[s126,s127,s128,s129,s130,s131,s132,s133,s134],3,48,6,10,1,2,5736607075595124,37297314582,5886878353189397,141,1696⟩,
 ⟨[s0,s127,s128,s129,s130,s131,s132,s133,s134],3,48,6,10,0,1,5332656088306204,34914692304,5435936514384015,141,1696⟩,
 ⟨[s135,s136,s137,s138,s139,s140],3,52,6,10,0,1,2798046967272476,15708689632,2917976703643773,165,1978⟩,
 ⟨[s135,s136,s137,s138,s139,s140,s141],3,52,6,10,0,1,3278137784926825,17666355212,3398069478963702,155,1867⟩,
 ⟨[s0,s136,s137,s138,s139,s140,s141],3,52,6,10,0,1,3200891715959328,19303050272,3308111121571523,155,1867⟩,
 ⟨[s135,s136,s137,s138,s139,s140,s141,s142,s143],3,52,6,10,0,1,5695477132710192,28997726039,5815420158117896,141,1714⟩,
 ⟨[s0,s136,s137,s138,s139,s140,s141,s142,s143],3,52,6,10,0,1,5618231063742694,35479475924,5725466645780541,141,1714⟩,
 ⟨[s0,s144,s145,s146,s147,s148],4,19,6,10,0,1,6547094063960310,20384504369,6640366946421714,267,5199⟩,
 ⟨[s149,s150,s151,s152,s153,s154,s155],4,25,8,10,1,2,13193899779080471,113810870017,13557908419838902,237,4223⟩,
 ⟨[s0,s150,s151,s152,s153,s154,s155],4,25,6,10,0,1,8416697665271703,30653981664,8515938272452234,237,4223⟩,
 ⟨[s156,s157,s158,s159,s160,s161],4,30,8,10,1,2,6536322984235113,37000793700,6799229499817316,264,3197⟩,
 ⟨[s0,s157,s158,s159,s160,s161],4,30,6,10,0,1,4192308480369481,14923669200,4296497903272408,264,3197⟩,
 ⟨[s0,s157,s158,s159,s160,s161,s162],4,30,6,10,0,1,5706611250511699,22220936614,5810807970682040,237,3015⟩,
 ⟨[s163,s164,s165,s166,s167,s168],4,33,6,10,1,4,4046329272014589,26487858528,4246646426573375,190,2351⟩,
 ⟨[s0,s164,s165,s166,s167,s168],4,33,6,10,0,1,2937803047501277,14418118368,3044970692474288,190,2351⟩,
 ⟨[s0,s164,s165,s166,s167,s168,s169],4,33,6,10,0,1,3591784546234300,16976129185,3698954749218128,179,2274⟩,
 ⟨[s163,s164,s165,s166,s167,s168],4,36,6,10,1,4,4363413318476207,27665640576,4570443376128655,190,2427⟩,
 ⟨[s0,s164,s165,s166,s167,s168],4,36,6,10,0,1,3178702486555593,15005225856,3288849446257008,190,2427⟩
]
theorem nBatch_67_ok : nBatch_67.all NormalEntry.ok = true := by decide +kernel
def nBatch_68 : List NormalEntry := [
 ⟨[s163,s164,s165,s166,s167,s168],4,37,6,10,1,4,4470953319878609,28058234592,4680221011895611,190,2453⟩,
 ⟨[s170,s171,s172,s173,s174,s175,s176],4,43,6,10,1,2,3849816436333110,27558481126,4023581797963566,179,1847⟩,
 ⟨[s0,s171,s172,s173,s174,s175,s176],4,43,6,10,0,1,3259527882778663,18985382648,3376629187085674,179,1847⟩,
 ⟨[s170,s171,s172,s173,s174,s175,s176,s177,s178],4,43,6,10,1,2,6633377353271240,55140140339,6807170296560909,163,1718⟩,
 ⟨[s0,s171,s172,s173,s174,s175,s176,s177,s178],4,43,6,10,0,1,6043088799716794,38308198633,6160209426839790,163,1718⟩,
 ⟨[s179,s180,s181,s182,s183,s184,s185],4,50,6,10,0,1,3654399722719538,19216714200,3786880697318522,179,1859⟩,
 ⟨[s0,s180,s181,s182,s183,s184,s185],4,50,6,10,0,1,3576161115852493,20780222800,3700214579448460,179,1859⟩,
 ⟨[s179,s180,s181,s182,s183,s184,s185,s186,s187],4,50,6,10,0,1,6389043021148273,32384187222,6521537163220279,163,1709⟩,
 ⟨[s0,s180,s181,s182,s183,s184,s185,s186,s187],4,50,6,10,0,1,6310804414281227,37909693498,6434875007347892,163,1709⟩,
 ⟨[s188,s30,s31,s32,s33,s34],5,12,8,10,1,2,4100822421282421,31679367840,4369776952086764,216,2593⟩,
 ⟨[s0,s30,s31,s32,s33,s34,s35,s36],5,12,1,1,0,1,4854786491455010,32545245268,4959769112918977,196,2411⟩,
 ⟨[s189,s190,s191,s192,s193,s194],5,16,8,10,1,2,3714277965104755,28679339808,3951729131997134,216,2352⟩,
 ⟨[s0,s190,s191,s192,s193,s194,s195,s196],5,16,8,10,0,1,4565469844813586,30080842808,4674438684354453,196,2183⟩,
 ⟨[s189,s190,s191,s192,s193,s194],5,24,8,10,1,2,4599429972687295,31727879712,4850077522517378,216,2555⟩,
 ⟨[s0,s190,s191,s192,s193,s194],5,24,8,10,0,1,3144581635179080,14646779904,3261512405615763,216,2555⟩,
 ⟨[s197,s198,s199,s200,s201,s202,s203],5,29,6,10,1,4,3637185079769814,24678693059,3812164194812545,203,1860⟩,
 ⟨[s0,s198,s199,s200,s201,s202,s203],5,29,8,10,0,1,3101858350451991,17385686344,3223777712894314,203,1860⟩,
 ⟨[s0,s198,s199,s200,s201,s202,s203,s204],5,29,8,10,0,1,4289464094834475,25567629948,4411391639220402,196,1803⟩,
 ⟨[s205,s206,s207,s208,s209,s210,s211],5,34,6,10,1,4,3453033158646965,21986770450,3607938327128100,203,1760⟩,
 ⟨[s0,s206,s207,s208,s209,s210,s211],5,34,6,10,0,1,3154016609828985,18667715024,3280923107399188,203,1760⟩,
 ⟨[s0,s206,s207,s208,s209,s210,s211,s212],5,34,6,10,0,1,4167422986539747,24005849414,4294334822244340,196,1703⟩,
 ⟨[s213,s214,s215,s216,s217,s218,s219],5,42,6,10,0,1,3714218655584062,20899943532,3860827897080203,203,1792⟩,
 ⟨[s0,s220,s221,s8],5,42,6,10,0,1,5939898806411841,18960862416,6074782962088156,119,1420⟩,
 ⟨[s222,s223,s224,s225,s226,s227,s228],6,24,8,10,1,2,3829045142665079,24732959592,4015885954622749,227,1881⟩,
 ⟨[s0,s223,s224,s225,s226,s227,s228],6,24,8,10,0,1,3345629692650487,18093641664,3481262989613814,227,1881⟩,
 ⟨[s0,s229,s230,s231,s232,s233],2,68,6,10,0,1,3221076044359221,17287737728,3325225217533460,140,2339⟩,
 ⟨[s0,s229,s230,s231,s232,s233,s234,s235,s236],2,68,6,10,0,1,7086711498754938,40714292608,7190884098484057,120,2020⟩,
 ⟨[s0,s237,s238,s239,s240,s241],3,66,6,10,0,1,3595925674314227,18886316736,3716985732310342,165,2290⟩,
 ⟨[s0,s237,s238,s239,s240,s241,s242,s243,s244],3,66,6,10,0,1,7681702352899453,41954551728,7802785479130560,141,1978⟩,
 ⟨[s245,s246,s247,s248,s249,s250],4,62,6,10,0,1,3973973323886526,18280615360,4116800072832554,190,2190⟩,
 ⟨[s245,s246,s247,s248,s249,s250,s251],4,62,6,10,0,1,4564873065853747,20346111260,4707701880295675,179,2066⟩,
 ⟨[s0,s246,s247,s248,s249,s250,s251],4,62,6,10,0,1,4522588930355064,23857091632,4658560381303527,179,2066⟩
]
theorem nBatch_68_ok : nBatch_68.all NormalEntry.ok = true := by decide +kernel
def nBatch_69 : List NormalEntry := [
 ⟨[s245,s246,s247,s248,s249,s250,s251,s252,s253],4,62,6,10,0,1,7909394017375149,31395796160,8052233881501977,163,1891⟩,
 ⟨[s0,s246,s247,s248,s249,s250,s251,s252,s253],4,62,6,10,0,1,7867109881876466,42103919704,8003099579653001,163,1891⟩,
 ⟨[s0,s254,s255,s256,s257,s258,s259],5,51,6,10,0,1,4094850209892177,23026612536,4238712966897172,203,1860⟩,
 ⟨[s0,s220,s221,s8],5,51,6,10,0,1,7146148043033190,20891778648,7290008665204297,119,1547⟩,
 ⟨[s0,s260,s261,s262,s263,s264,s265],6,32,6,10,0,1,3332114742722448,20144887552,3475761547193327,227,1656⟩,
 ⟨[s0,s260,s261,s262,s263,s264,s265,s266,s267],6,32,6,10,0,1,6107634142904459,40117524928,6251300920012714,207,1530⟩,
 ⟨[s268,s269,s270,s271,s272,s273,s274,s275,s276],7,8,8,10,1,2,3336626237863061,38828687956,3487800335403236,228,1211⟩,
 ⟨[s0,s269,s270,s271,s272,s273,s274,s275,s276],7,8,8,10,1,2,3218550619215886,35610542464,3356809417615681,228,1211⟩,
 ⟨[s0,s14,s5],2,44,6,10,0,1,7657839064492832,26342592164,7738372019371843,40,741⟩,
 ⟨[s0,s14,s5],2,48,6,10,0,1,8435576948017010,28121365312,8520049227194113,40,771⟩,
 ⟨[s0,s14,s5],2,51,6,10,0,1,9035592951872765,29455445173,9123019724273437,40,793⟩,
 ⟨[s0,s5],3,25,6,10,0,1,12130855681182894,21281463479,12211383574767488,47,602⟩,
 ⟨[s0,s5],3,26,6,10,0,1,12566033386809976,21726156766,12647550372881961,47,610⟩,
 ⟨[s0,s5],3,27,6,10,0,1,13005487661916187,22170850053,13087993740475563,47,617⟩,
 ⟨[s0,s5],3,28,6,10,0,1,13449220078491964,22615543340,13532715249538731,47,624⟩,
 ⟨[s0,s5],3,30,6,10,0,1,14349516181098977,23504929914,14434989537120526,47,639⟩,
 ⟨[s0,s5],3,31,6,10,0,1,14806079856157843,23949623201,14892542304666783,47,646⟩,
 ⟨[s0,s5],3,32,6,10,0,1,15266920878461782,24394316488,15354372419458113,47,654⟩,
 ⟨[s0,s5],3,34,6,10,0,1,16201435791946474,25283703062,16290865517917587,47,668⟩,
 ⟨[s0,s5],3,39,6,10,0,1,18612576321168926,27507169497,18706951509576994,47,705⟩,
 ⟨[s0,s14,s5],3,42,6,10,0,1,9622148359208625,28841249358,9719490825078866,47,727⟩,
 ⟨[s0,s14,s5],3,44,6,10,0,1,10075761611629492,29730635932,10175082262474515,47,741⟩,
 ⟨[s0,s14,s5],3,48,6,10,0,1,11002087299131356,31509409080,11105364319925943,47,771⟩,
 ⟨[s0,s14,s5],3,52,6,10,0,1,11953879509547682,33288182228,12061112900291833,47,800⟩,
 ⟨[s0,s14,s5],5,29,6,10,0,1,10550286231514617,29836324163,10672218044594759,62,632⟩,
 ⟨[s0,s14,s5],2,68,6,10,0,1,12706259561231299,37015231052,12810428461898862,40,917⟩,
 ⟨[s0,s14,s5],3,66,6,10,0,1,15485697512147597,39513888246,15606778197715222,47,903⟩,
 ⟨[s0,s14,s5],4,62,6,10,0,1,17531346630298454,41123158866,17667335347314151,54,873⟩,
 ⟨[s0,s14,s5],5,51,6,10,0,1,17069451182471084,39619576477,17213330532440020,62,793⟩,
 ⟨[s0,s14,s5],6,32,6,10,0,1,13366060566301500,34558447792,13509721784332619,69,654⟩,
 ⟨[s0,s14,s5],7,8,6,10,0,1,7207335587450544,27273852672,7345586049160547,76,478⟩,
 ⟨[s0,s14,s4],2,44,6,10,0,1,7657839064492832,26342592164,7738372019371843,40,741⟩
]
theorem nBatch_69_ok : nBatch_69.all NormalEntry.ok = true := by decide +kernel
def nBatch_70 : List NormalEntry := [
 ⟨[s0,s14,s4],2,48,6,10,0,1,8435576948017010,28121365312,8520049227194113,40,771⟩,
 ⟨[s0,s14,s4],2,51,6,10,0,1,9035592951872765,29455445173,9123019724273437,40,793⟩,
 ⟨[s0,s4],3,26,6,10,0,1,12566033386809976,21726156766,12647550372881961,47,610⟩,
 ⟨[s0,s4],3,30,6,10,0,1,14349516181098977,23504929914,14434989537120526,47,639⟩,
 ⟨[s0,s4],3,31,6,10,0,1,14806079856157843,23949623201,14892542304666783,47,646⟩,
 ⟨[s0,s4],3,32,6,10,0,1,15266920878461782,24394316488,15354372419458113,47,654⟩,
 ⟨[s0,s4],3,34,6,10,0,1,16201435791946474,25283703062,16290865517917587,47,668⟩,
 ⟨[s0,s4],3,39,6,10,0,1,18612576321168926,27507169497,18706951509576994,47,705⟩,
 ⟨[s0,s14,s4],3,42,6,10,0,1,9622148359208625,28841249358,9719490825078866,47,727⟩,
 ⟨[s0,s14,s4],3,44,6,10,0,1,10075761611629492,29730635932,10175082262474515,47,741⟩,
 ⟨[s0,s14,s4],3,48,6,10,0,1,11002087299131356,31509409080,11105364319925943,47,771⟩,
 ⟨[s0,s14,s4],3,52,6,10,0,1,11953879509547682,33288182228,12061112900291833,47,800⟩,
 ⟨[s0,s14,s4],5,29,6,10,0,1,10550286231514617,29836324163,10672218044594759,62,632⟩,
 ⟨[s0,s14,s4],2,68,6,10,0,1,12706259561231299,37015231052,12810428461898862,40,917⟩,
 ⟨[s0,s14,s4],3,66,6,10,0,1,15485697512147597,39513888246,15606778197715222,47,903⟩,
 ⟨[s0,s14,s4],4,62,6,10,0,1,17531346630298454,41123158866,17667335347314151,54,873⟩,
 ⟨[s0,s14,s4],5,51,6,10,0,1,17069451182471084,39619576477,17213330532440020,62,793⟩,
 ⟨[s0,s14,s4],6,32,6,10,0,1,13366060566301500,34558447792,13509721784332619,69,654⟩,
 ⟨[s0,s14,s4],7,8,6,10,0,1,7207335587450544,27273852672,7345586049160547,76,478⟩,
 ⟨[s9,s10,s30,s31,s32,s33,s34,s35,s36],5,9,8,10,1,2,4157204234898064,37379724316,4280300564814184,196,2342⟩,
 ⟨[s9,s10,s38,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,2,3758845409851892,45732292892,3903344515629929,207,1455⟩,
 ⟨[s9,s10,s47,s48,s49,s50,s51],2,41,6,10,1,2,4444524022962179,19776722870,4536673415618798,217,4418⟩,
 ⟨[s9,s10,s14],2,44,6,10,1,2,2278264284040843,12732223080,2373851984533160,130,3990⟩,
 ⟨[s9,s10,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,2746912465355704,20425338090,2850547014412503,131,1874⟩,
 ⟨[s9,s10,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,4861011654663338,39826948360,4964665605330407,120,1725⟩,
 ⟨[s9,s10,s62,s63,s64,s65,s66,s67],2,54,6,10,1,2,2924696134021038,21343303860,3031776953379095,131,1902⟩,
 ⟨[s9,s10,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,2,5127081997257646,40725498760,5234182198810603,120,1745⟩,
 ⟨[s9,s10],3,30,6,10,1,2,2338970808198733,12210499500,2441129085462063,256,4693⟩,
 ⟨[s9,s10],3,31,6,10,1,2,2395269965287762,12376520150,2498581120763106,256,4732⟩,
 ⟨[s9,s10,s91,s92,s93,s94,s95,s96],3,32,6,10,1,2,6868271317757720,31264244026,6972754073148304,256,4009⟩,
 ⟨[s9,s10,s98,s99,s100,s101,s102],3,34,6,10,1,2,4019921948850938,18383518120,4126697247898344,256,3700⟩,
 ⟨[s9,s10,s104,s105,s106,s107,s108],3,39,6,10,1,2,3479634592209777,18016611150,3592173085307033,231,3094⟩
]
theorem nBatch_70_ok : nBatch_70.all NormalEntry.ok = true := by decide +kernel
def nBatch_71 : List NormalEntry := [
 ⟨[s9,s10,s110,s111,s112,s113,s114,s115],3,42,6,10,1,2,2886612014351775,20081400780,3002610708812753,155,1942⟩,
 ⟨[s9,s10,s110,s111,s112,s113,s114,s115,s116],3,42,6,10,1,2,3831427057634436,27196163694,3947432866858328,149,1900⟩,
 ⟨[s9,s10,s118,s119,s120,s121,s122,s123],3,44,6,10,1,2,2827605987324891,20693377960,2945910718145777,155,1799⟩,
 ⟨[s9,s10,s118,s119,s120,s121,s122,s123,s124,s125],3,44,6,10,1,2,5074626060346003,40935126164,5192951032915093,141,1670⟩,
 ⟨[s9,s10,s127,s128,s129,s130,s131,s132],3,48,6,10,1,2,3066601327707626,21917332320,3189518131248328,155,1839⟩,
 ⟨[s9,s10,s14,s277],3,48,6,10,1,2,8471248363397249,37286297826,8594180535903457,116,1538⟩,
 ⟨[s9,s10],4,19,6,10,1,2,2312834947580578,12794232350,2424916508323743,295,4264⟩,
 ⟨[s9,s10,s150,s151,s152,s153,s154,s155],4,25,6,10,1,2,7042896207826934,36848714710,7161943664677851,237,4223⟩,
 ⟨[s9,s10,s157,s158,s159,s160,s161],4,30,6,10,1,2,3686157255286752,17937325500,3810970668769619,264,3197⟩,
 ⟨[s9,s10,s157,s158,s159,s160,s161,s162],4,30,6,10,1,2,5200460025428970,26712050620,5325282213636957,237,3015⟩,
 ⟨[s9,s10,s164,s165,s166,s167,s168],4,33,6,10,1,2,2767586828609325,17311489920,2895870537069308,190,2351⟩,
 ⟨[s9,s10,s164,s165,s166,s167,s168,s169],4,33,6,10,1,2,3421568327342347,20402088814,3549855126401224,179,2274⟩,
 ⟨[s9,s10,s164,s165,s166,s167,s168],4,36,6,10,1,2,2977848475370060,18008912640,3109603802065459,190,2427⟩,
 ⟨[s9,s10,s171,s172,s173,s174,s175,s176],4,43,6,10,1,2,3343133506527229,22797349370,3482992436888982,179,1847⟩,
 ⟨[s9,s10,s171,s172,s173,s174,s175,s176,s177,s178],4,43,6,10,1,2,6126694423465360,46071532244,6266576628009987,163,1718⟩,
 ⟨[s9,s10,s30,s31,s32,s33,s34,s35,s36],5,12,8,10,1,2,4700964271588942,39270707038,4827546197539084,196,2411⟩,
 ⟨[s9,s10,s190,s191,s192,s193,s194,s195,s196],5,16,8,10,1,2,4482925161937594,36267117190,4614149024366288,196,2183⟩,
 ⟨[s9,s10,s190,s191,s192,s193,s194],5,24,6,10,1,2,2993953289540873,17629181760,3134448394170937,216,2555⟩,
 ⟨[s9,s10,s198,s199,s200,s201,s202,s203],5,29,6,10,1,2,3156488464561929,20923469110,3302793038564843,203,1860⟩,
 ⟨[s9,s10,s198,s199,s200,s201,s202,s203,s204],5,29,6,10,1,2,4344094208944412,30779667534,4490408639145750,196,1803⟩,
 ⟨[s9,s10,s206,s207,s208,s209,s210,s211],5,34,6,10,1,2,3250672277142709,22453412060,3402784556174073,203,1760⟩,
 ⟨[s9,s10,s206,s207,s208,s209,s210,s211,s212],5,34,6,10,1,2,4264078653853471,28897273078,4416197376745853,196,1703⟩,
 ⟨[s9,s10,s220,s221,s8],5,42,6,10,1,2,4816452890447635,22772184540,4977855368388279,119,1420⟩,
 ⟨[s9,s10,s223,s224,s225,s226,s227,s228],6,24,6,10,1,2,3405605502779897,21803486160,3568728622630690,227,1881⟩,
 ⟨[s278,s229,s230,s231,s232,s233],2,66,6,10,0,1,3238685888063509,17048869056,3367320900434783,140,2289⟩,
 ⟨[s9,s10,s229,s230,s231,s232,s233],2,66,6,10,1,2,3132332422732851,20163219840,3253193471348840,140,2289⟩,
 ⟨[s278,s229,s230,s231,s232,s233,s234,s235,s236],2,66,6,10,0,1,6911850083100241,30733923336,7040498780525795,120,1977⟩,
 ⟨[s9,s10,s229,s230,s231,s232,s233,s234,s235,s236],2,66,6,10,1,2,6805496617769583,47677453464,6926385180619196,120,1977⟩,
 ⟨[s279,s237,s238,s239,s240,s241],3,64,6,10,0,1,3554036281236131,17680526656,3689877974414262,165,2240⟩,
 ⟨[s9,s10,s237,s238,s239,s240,s241],3,64,6,10,1,2,3540382042099145,22108231360,3681742431600711,165,2240⟩,
 ⟨[s279,s237,s238,s239,s240,s241,s242,s243,s244],3,64,6,10,0,1,7432423391333657,31116003824,7568278519988956,141,1934⟩,
 ⟨[s9,s10,s237,s238,s239,s240,s241,s242,s243,s244],3,64,6,10,1,2,7418769152196671,49188243728,7560156621710605,141,1934⟩
]
theorem nBatch_71_ok : nBatch_71.all NormalEntry.ok = true := by decide +kernel
def nBatch_72 : List NormalEntry := [
 ⟨[s280,s254,s255,s256,s257,s258,s259],5,49,6,10,0,1,3912910188973197,19321107867,4051363638070960,203,1813⟩,
 ⟨[s280,s254,s255,s256,s257,s258,s259,s281,s282],5,49,6,10,0,1,6794442357564693,31065929154,6932907551483743,185,1663⟩,
 ⟨[s9,s10,s220,s221,s8],5,49,6,10,1,2,5546390494175830,24559248630,5715923404300264,119,1518⟩,
 ⟨[s283,s260,s261,s262,s263,s264,s265],6,31,6,10,0,1,3381281962867444,20146199813,3531367763455086,227,1632⟩,
 ⟨[s283,s260,s261,s262,s263,s264,s265,s266,s267],6,31,6,10,0,1,6061214140682342,39457189382,6211319252259553,207,1509⟩,
 ⟨[s9,s10,s14,s5],2,44,6,10,1,2,5580701095056607,31562689924,5676307626015768,40,741⟩,
 ⟨[s9,s10,s14,s5],2,48,6,10,1,2,6149348180904040,33686012068,6249550638299329,40,771⟩,
 ⟨[s9,s10,s14,s5],2,51,6,10,1,2,6588278307080481,35278503676,6691927709302866,40,793⟩,
 ⟨[s9,s10,s5],3,30,6,10,1,2,6110892898551923,28234135590,6213067199451343,47,639⟩,
 ⟨[s9,s10,s5],3,31,6,10,1,2,6300611167940829,28764966126,6403938711862149,47,646⟩,
 ⟨[s9,s10,s5],3,32,6,10,1,2,6492056534297844,29295796662,6596537321241064,47,654⟩,
 ⟨[s9,s10,s14,s5],3,44,6,10,1,2,7277923180296860,35665763094,7396242883502880,47,741⟩,
 ⟨[s9,s10,s14,s5],3,48,6,10,1,2,7952027549363909,37789085238,8074960224657529,47,771⟩,
 ⟨[s9,s10,s5],4,30,6,10,1,2,7653216918710428,32337208760,7778044732076555,54,639⟩,
 ⟨[s9,s10,s7,s5],4,43,6,10,1,2,6887289366775469,39238005728,7027164737793580,54,734⟩,
 ⟨[s9,s10,s3,s5],4,50,6,10,1,2,7390434237844032,42953819480,7538412139905519,54,785⟩,
 ⟨[s9,s10,s5],5,16,6,10,1,2,5833153955246334,29008654426,5964370559212264,62,536⟩,
 ⟨[s9,s10,s11,s5],5,29,6,10,1,2,6279101361323200,35909451394,6425420921308398,62,632⟩,
 ⟨[s9,s10,s11,s5],5,34,6,10,1,2,7148615379181625,38563604074,7300743768405003,62,668⟩,
 ⟨[s9,s10,s8,s5],5,42,6,10,1,2,7521538954364052,42810248362,7682961470368518,62,727⟩,
 ⟨[s9,s10,s14,s5],7,2,8,10,1,2,3707515444829979,29783173262,3867535712741811,76,434⟩,
 ⟨[s9,s10,s14,s5],2,66,6,10,1,2,8942928607174755,43240961716,9063812733532620,40,903⟩,
 ⟨[s9,s10,s14,s5],3,64,6,10,1,2,10838076306950340,46282373814,10979460870594360,47,888⟩,
 ⟨[s9,s10,s3,s5],4,62,6,10,1,2,9404330284249620,49323785912,9566198239528323,54,873⟩,
 ⟨[s9,s10,s8,s5],5,49,6,10,1,2,8718480315259890,46526062114,8888035192197808,62,778⟩,
 ⟨[s9,s10,s14,s5],6,31,6,10,1,2,9281507351293206,41074185636,9452808216853251,69,646⟩,
 ⟨[s9,s10,s14,s5],7,8,6,10,1,2,5056748587152671,32968156478,5223790587104735,76,478⟩,
 ⟨[s9,s10,s14,s4],2,44,6,10,1,2,5580701095056607,31562689924,5676307626015768,40,741⟩,
 ⟨[s9,s10,s14,s4],2,48,6,10,1,2,6149348180904040,33686012068,6249550638299329,40,771⟩,
 ⟨[s9,s10,s14,s4],2,51,6,10,1,2,6588278307080481,35278503676,6691927709302866,40,793⟩,
 ⟨[s9,s10,s4],3,30,6,10,1,2,6110892898551923,28234135590,6213067199451343,47,639⟩,
 ⟨[s9,s10,s4],3,31,6,10,1,2,6300611167940829,28764966126,6403938711862149,47,646⟩
]
theorem nBatch_72_ok : nBatch_72.all NormalEntry.ok = true := by decide +kernel
def nBatch_73 : List NormalEntry := [
 ⟨[s9,s10,s4],3,32,6,10,1,2,6492056534297844,29295796662,6596537321241064,47,654⟩,
 ⟨[s9,s10,s14,s4],3,44,6,10,1,2,7277923180296860,35665763094,7396242883502880,47,741⟩,
 ⟨[s9,s10,s14,s4],3,48,6,10,1,2,7952027549363909,37789085238,8074960224657529,47,771⟩,
 ⟨[s9,s10,s4],4,30,6,10,1,2,7653216918710428,32337208760,7778044732076555,54,639⟩,
 ⟨[s9,s10,s7,s4],4,43,6,10,1,2,6887289366775469,39238005728,7027164737793580,54,734⟩,
 ⟨[s9,s10,s3,s4],4,50,6,10,1,2,7390434237844032,42953819480,7538412139905519,54,785⟩,
 ⟨[s9,s10,s4],5,16,6,10,1,2,5833153955246334,29008654426,5964370559212264,62,536⟩,
 ⟨[s9,s10,s11,s4],5,29,6,10,1,2,6279101361323200,35909451394,6425420921308398,62,632⟩,
 ⟨[s9,s10,s11,s4],5,34,6,10,1,2,7148615379181625,38563604074,7300743768405003,62,668⟩,
 ⟨[s9,s10,s8,s4],5,42,6,10,1,2,7521538954364052,42810248362,7682961470368518,62,727⟩,
 ⟨[s9,s10,s14,s4],7,2,8,10,1,2,3707515444829979,29783173262,3867535712741811,76,434⟩,
 ⟨[s9,s10,s14,s4],2,66,6,10,1,2,8942928607174755,43240961716,9063812733532620,40,903⟩,
 ⟨[s9,s10,s14,s4],3,64,6,10,1,2,10838076306950340,46282373814,10979460870594360,47,888⟩,
 ⟨[s9,s10,s3,s4],4,62,6,10,1,2,9404330284249620,49323785912,9566198239528323,54,873⟩,
 ⟨[s9,s10,s8,s4],5,49,6,10,1,2,8718480315259890,46526062114,8888035192197808,62,778⟩,
 ⟨[s9,s10,s14,s4],6,31,6,10,1,2,9281507351293206,41074185636,9452808216853251,69,646⟩,
 ⟨[s9,s10,s14,s4],7,8,6,10,1,2,5056748587152671,32968156478,5223790587104735,76,478⟩,
 ⟨[s0,s10],2,15,8,10,1,2,929738756847353,6092411400,981704256489756,217,4108⟩,
 ⟨[s0,s10],2,24,8,10,1,2,1291952219207374,7359877440,1352778463746941,217,4459⟩,
 ⟨[s0,s10],3,15,8,10,1,2,1432924697336076,8082395400,1503552913911551,256,4108⟩,
 ⟨[s0,s10],3,19,8,10,1,2,1632487431611729,8645713640,1707070802681860,256,4264⟩,
 ⟨[s0,s10],4,14,8,10,1,2,1876576337082115,9931549840,1964874220554130,295,4069⟩,
 ⟨[s0,s10],4,15,8,10,1,2,1936111722076651,10072379400,2025402655585198,295,4108⟩,
 ⟨[s0,s10,s30,s31,s32,s33,s34,s35,s36],5,9,8,10,1,2,4024040842101143,30954268441,4126030360728763,196,2342⟩,
 ⟨[s0,s10,s38,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,2,3601059023650238,37843575016,3720689158023589,207,1455⟩,
 ⟨[s0,s10],2,30,8,10,1,2,1545348495776394,8204854800,1612081903580737,217,4693⟩,
 ⟨[s0,s10],2,35,8,10,1,2,1763796836203742,8909002600,1835452880062065,217,4888⟩,
 ⟨[s0,s10,s47,s48,s49,s50,s51],2,41,8,10,1,2,4314827626883315,16483669448,4392397563695902,217,4418⟩,
 ⟨[s0,s10,s14],2,44,8,10,1,2,2140506012064920,10678014432,2221023302366199,130,3990⟩,
 ⟨[s0,s10,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,2589930198152563,17056660536,2677344571768598,131,1874⟩,
 ⟨[s0,s10,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,4704029387460197,33133825207,4791459838240903,120,1725⟩,
 ⟨[s0,s10,s62,s63,s64,s65,s66,s67],2,54,6,10,1,2,2759073046135348,17825877744,2849441348112299,131,1902⟩
]
theorem nBatch_73_ok : nBatch_73.all NormalEntry.ok = true := by decide +kernel
def nBatch_74 : List NormalEntry := [
 ⟨[s0,s10,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,2,4961458909371956,33871296448,5051843256767611,120,1745⟩,
 ⟨[s0,s10],3,23,8,10,1,2,1836288514630812,9209031880,1914827040195599,256,4420⟩,
 ⟨[s0,s10],3,25,8,10,1,2,1939778515381470,9490691000,2020294618193585,256,4498⟩,
 ⟨[s0,s10],3,26,8,10,1,2,1991920915014805,9631520560,2073425806450584,256,4537⟩,
 ⟨[s0,s10],3,27,8,10,1,2,2044328125899998,9772350120,2126821805959441,256,4576⟩,
 ⟨[s0,s10],3,28,8,10,1,2,2097000330704622,9913179680,2180482799387729,256,4615⟩,
 ⟨[s0,s10],3,30,8,10,1,2,2203139356162308,10194838800,2288599402092743,256,4693⟩,
 ⟨[s0,s10],3,31,8,10,1,2,2256606176240659,10335668360,2343055010794758,256,4732⟩,
 ⟨[s0,s10,s91,s92,s93,s94,s95,s96],3,32,8,10,1,2,6726755309870268,26025473656,6814208482023767,256,4009⟩,
 ⟨[s0,s10,s98,s99,s100,s101,s102],3,34,8,10,1,2,3872641856620505,15307068448,3962061605957004,256,3700⟩,
 ⟨[s0,s10,s104,s105,s106,s107,s108],3,39,8,10,1,2,3317596357689284,15022805160,3411959061733015,231,3094⟩,
 ⟨[s0,s10,s110,s111,s112,s113,s114,s115],3,42,8,10,1,2,2715480311562577,16738992912,2812810675176372,155,1942⟩,
 ⟨[s0,s10,s110,s111,s112,s113,s114,s115,s116],3,42,8,10,1,2,3660295354845238,22637598570,3757631617064691,149,1900⟩,
 ⟨[s0,s10,s118,s119,s120,s121,s122,s123],3,44,8,10,1,2,2650114618048756,17251804384,2749422790062231,155,1799⟩,
 ⟨[s0,s10,s118,s119,s120,s121,s122,s123,s124,s125],3,44,8,10,1,2,4897134691069868,34048765288,4996459660044247,141,1670⟩,
 ⟨[s0,s10,s127,s128,s129,s130,s131,s132],3,48,6,10,1,2,2876921452499001,18277427328,2980185241311836,155,1839⟩,
 ⟨[s0,s10,s14,s277],3,48,6,10,1,2,8281568488188624,31039952808,8384845039526939,116,1538⟩,
 ⟨[s0,s10,s136,s137,s138,s139,s140,s141],3,52,6,10,1,2,3093306492788024,19303050272,3200525898400219,155,1867⟩,
 ⟨[s0,s10,s136,s137,s138,s139,s140,s141,s142,s143],3,52,6,10,1,2,5510645840571390,35479475924,5617881422609237,141,1714⟩,
 ⟨[s0,s10],4,19,8,10,1,2,2176902487373707,10635697640,2270165621028382,295,4264⟩,
 ⟨[s0,s10,s150,s151,s152,s153,s154,s155],4,25,8,10,1,2,6888681928889630,30653981664,6987922536070161,237,4223⟩,
 ⟨[s0,s10,s157,s158,s159,s160,s161],4,30,8,10,1,2,3516161375287522,14923669200,3620350798190449,264,3197⟩,
 ⟨[s0,s10,s157,s158,s159,s160,s161,s162],4,30,8,10,1,2,5030464145429740,22220936614,5134660865600081,237,3015⟩,
 ⟨[s0,s10,s164,s165,s166,s167,s168],4,33,8,10,1,2,2587883407099255,14418118368,2695051052072266,190,2351⟩,
 ⟨[s0,s10,s164,s165,s166,s167,s168,s169],4,33,8,10,1,2,3241864905832277,16976129185,3349035108816105,179,2274⟩,
 ⟨[s0,s10,s164,s165,s166,s167,s168],4,36,8,10,1,2,2788258575882111,15005225856,2898405535583526,190,2427⟩,
 ⟨[s0,s10,s14,s6],4,37,8,10,1,2,3914976928454000,16452628288,4026118244764819,158,1649⟩,
 ⟨[s0,s10,s171,s172,s173,s174,s175,s176],4,43,8,10,1,2,3129307814282424,18985382648,3246409118589435,179,1847⟩,
 ⟨[s0,s10,s171,s172,s173,s174,s175,s176,s177,s178],4,43,8,10,1,2,5912868731220555,38308198633,6029989358343551,163,1718⟩,
 ⟨[s0,s10,s180,s181,s182,s183,s184,s185],4,50,6,10,1,2,3455528522991866,20780222800,3579581986587833,179,1859⟩,
 ⟨[s0,s10,s180,s181,s182,s183,s184,s185,s186,s187],4,50,6,10,1,2,6190171821420601,37909693498,6314242414487266,163,1709⟩,
 ⟨[s0,s10,s30,s31,s32,s33,s34,s35,s36],5,12,6,10,1,2,4558190341121703,32545245268,4663172962585670,196,2411⟩
]
theorem nBatch_74_ok : nBatch_74.all NormalEntry.ok = true := by decide +kernel
def nBatch_75 : List NormalEntry := [
 ⟨[s0,s10,s190,s191,s192,s193,s194,s195,s196],5,16,8,10,1,2,4327069617329978,30080842808,4436038456870845,196,2183⟩,
 ⟨[s0,s10,s190,s191,s192,s193,s194],5,24,6,10,1,2,2810966922206333,14646779904,2927897692643016,216,2555⟩,
 ⟨[s0,s10,s198,s199,s200,s201,s202,s203],5,29,6,10,1,2,2955901627391765,17385686344,3077820989834088,203,1860⟩,
 ⟨[s0,s10,s198,s199,s200,s201,s202,s203,s204],5,29,6,10,1,2,4143507371774249,25567629948,4265434916160176,196,1803⟩,
 ⟨[s0,s10,s206,s207,s208,s209,s210,s211],5,34,8,10,1,2,3029613271567034,18667715024,3156519769137237,203,1760⟩,
 ⟨[s0,s10,s206,s207,s208,s209,s210,s211,s212],5,34,8,10,1,2,4043019648277796,24005849414,4169931483982389,196,1703⟩,
 ⟨[s0,s10,s220,s221,s8],5,42,6,10,1,2,4567779909163091,18960862416,4702664064839406,119,1420⟩,
 ⟨[s0,s10,s223,s224,s225,s226,s227,s228],6,24,6,10,1,2,3190711126041408,18093641664,3326344423004735,227,1881⟩,
 ⟨[s0,s10,s229,s230,s231,s232,s233],2,68,6,10,1,2,3053058926173418,17287737728,3157208099347657,140,2339⟩,
 ⟨[s0,s10,s229,s230,s231,s232,s233,s234,s235,s236],2,68,6,10,1,2,6918694380569136,40714292608,7022866980298255,120,2020⟩,
 ⟨[s0,s10,s237,s238,s239,s240,s241],3,66,6,10,1,2,3422942861346078,18886316736,3544002919342193,165,2290⟩,
 ⟨[s0,s10,s237,s238,s239,s240,s241,s242,s243,s244],3,66,6,10,1,2,7508719539931304,41954551728,7629802666162411,141,1978⟩,
 ⟨[s0,s10,s246,s247,s248,s249,s250,s251],4,64,6,10,1,2,4539748681988043,24369903104,4677706464161922,179,2114⟩,
 ⟨[s0,s10,s246,s247,s248,s249,s250,s251,s252,s253],4,64,6,10,1,2,8050594597228500,43168674176,8188571178173451,163,1935⟩,
 ⟨[s0,s10,s220,s221,s8],5,54,6,10,1,2,5789246473366420,21535417392,5936099251035791,119,1589⟩,
 ⟨[s0,s10,s260,s261,s262,s263,s264,s265],6,34,6,10,1,2,3398551963114961,20657699024,3544202144462728,227,1704⟩,
 ⟨[s0,s10,s260,s261,s262,s263,s264,s265,s266,s267],6,34,6,10,1,2,6368729354200838,41311467704,6514400189317285,207,1574⟩,
 ⟨[s0,s10,s269,s270,s271,s272,s273,s274,s275,s276],7,8,8,10,1,2,3191280922618441,35610542464,3329539721018236,228,1211⟩,
 ⟨[s0,s10,s5],2,15,8,10,1,2,2338263085992014,13446486841,2390235939709858,40,529⟩,
 ⟨[s0,s10,s5],2,24,8,10,1,2,3569353018543617,17448726424,3630189351932168,40,595⟩,
 ⟨[s0,s10,s5],3,15,8,10,1,2,3376636238482165,16834530609,3447273207192849,47,529⟩,
 ⟨[s0,s10,s5],3,19,8,10,1,2,4031990890337276,18613303757,4106584228997524,47,558⟩,
 ⟨[s0,s10,s5],4,14,8,10,1,2,4224122028030517,19777881090,4312429757833782,54,522⟩,
 ⟨[s0,s10,s5],4,15,8,10,1,2,4415011443847709,20222574377,4504312527551233,54,529⟩,
 ⟨[s0,s10,s5],2,30,8,10,1,2,4466904501526866,20116886146,4533649821362555,40,639⟩,
 ⟨[s0,s10,s5],2,35,8,10,1,2,5261812398577193,22340352581,5333481873785497,40,676⟩,
 ⟨[s0,s10,s5],2,41,8,10,1,2,6272039908153074,25008512303,6349618369808516,40,719⟩,
 ⟨[s0,s10,s14,s5],2,44,8,10,1,2,5442942823080683,26342592164,5523475777959694,40,741⟩,
 ⟨[s0,s10,s14,s5],2,48,6,10,1,2,6000827895275826,28121365312,6085300174452929,40,771⟩,
 ⟨[s0,s10,s14,s5],2,51,6,10,1,2,6431296039877340,29455445173,6518722812278012,40,793⟩,
 ⟨[s0,s10,s5],3,23,8,10,1,2,4714660710223896,20392076905,4793210418833708,47,588⟩,
 ⟨[s0,s10,s5],3,25,8,10,1,2,5066239073737012,21281463479,5146766967321606,47,602⟩
]
theorem nBatch_75_ok : nBatch_75.all NormalEntry.ok = true := by decide +kernel
def nBatch_76 : List NormalEntry := [
 ⟨[s0,s10,s5],3,26,8,10,1,2,5244589238803118,21726156766,5326106224875103,47,610⟩,
 ⟨[s0,s10,s5],3,27,8,10,1,2,5424646306353022,22170850053,5507152384912398,47,617⟩,
 ⟨[s0,s10,s5],3,28,8,10,1,2,5606410908107861,22615543340,5689906079154628,47,624⟩,
 ⟨[s0,s10,s5],3,30,8,10,1,2,5975061446515498,23504929914,6060534802537047,47,639⟩,
 ⟨[s0,s10,s5],3,31,8,10,1,2,6161947378893726,23949623201,6248409827402666,47,646⟩,
 ⟨[s0,s10,s5],3,32,8,10,1,2,6350540526410392,24394316488,6437992067406723,47,654⟩,
 ⟨[s0,s10,s5],3,34,8,10,1,2,6732848798749248,25283703062,6822278524720361,47,668⟩,
 ⟨[s0,s10,s5],3,39,8,10,1,2,7718495610633232,27507169497,7812870799041300,47,705⟩,
 ⟨[s0,s10,s14,s5],3,42,8,10,1,2,6776850293664679,28841249358,6874192759534920,47,727⟩,
 ⟨[s0,s10,s14,s5],3,44,8,10,1,2,7100629756571261,29730635932,7199950407416284,47,741⟩,
 ⟨[s0,s10,s14,s5],3,48,6,10,1,2,7762347674155284,31509409080,7865624694949871,47,771⟩,
 ⟨[s0,s10,s5],4,19,8,10,1,2,5195641937478587,22001347525,5288916436783147,54,558⟩,
 ⟨[s0,s10,s5],4,25,8,10,1,2,6417803843884036,24669507247,6517038466590150,54,602⟩,
 ⟨[s0,s10,s5],4,30,8,10,1,2,7483221038711198,26892973682,7587422430918607,54,639⟩,
 ⟨[s0,s10,s5],4,33,8,10,1,2,8142957672516976,28227053543,8250139126425162,54,661⟩,
 ⟨[s0,s10,s7,s5],4,43,8,10,1,2,6673935153732012,32673986413,6791050146642788,54,734⟩,
 ⟨[s0,s10,s3,s5],4,50,6,10,1,2,7152431295422780,35786839422,7276499765635369,54,785⟩,
 ⟨[s0,s10,s5],5,16,6,10,1,2,5677295042512408,24055311432,5786257856521899,62,536⟩,
 ⟨[s0,s10,s11,s5],5,29,6,10,1,2,6078514524153036,29836324163,6200446337233178,62,632⟩,
 ⟨[s0,s10,s11,s5],5,34,6,10,1,2,6929931294116940,32059790598,7056851183762717,62,668⟩,
 ⟨[s0,s10,s8,s5],5,42,6,10,1,2,7272865973079509,35617336894,7407766785230302,62,727⟩,
 ⟨[s0,s10,s14,s5],2,68,6,10,1,2,9068718686956712,37015231052,9172887587624275,40,917⟩,
 ⟨[s0,s10,s14,s5],3,66,6,10,1,2,10970092687410235,39513888246,11091173372977860,47,903⟩,
 ⟨[s0,s10,s3,s5],4,64,6,10,1,2,9466560415557309,42012545440,9604535840373524,54,888⟩,
 ⟨[s0,s10,s8,s5],5,54,6,10,1,2,9310348920428015,40953656338,9457221116336332,62,815⟩,
 ⟨[s0,s10,s14,s5],6,34,6,10,1,2,9721917516284122,35447834366,9867582487767231,69,668⟩,
 ⟨[s0,s10,s14,s5],7,8,6,10,1,2,4875264969820613,27273852672,5013515431530616,76,478⟩,
 ⟨[s0,s10,s4],2,15,8,10,1,2,2338263085992014,13446486841,2390235939709858,40,529⟩,
 ⟨[s0,s10,s4],2,24,8,10,1,2,3569353018543617,17448726424,3630189351932168,40,595⟩,
 ⟨[s0,s10,s4],3,15,8,10,1,2,3376636238482165,16834530609,3447273207192849,47,529⟩,
 ⟨[s0,s10,s4],3,19,8,10,1,2,4031990890337276,18613303757,4106584228997524,47,558⟩,
 ⟨[s0,s10,s4],4,14,8,10,1,2,4224122028030517,19777881090,4312429757833782,54,522⟩
]
theorem nBatch_76_ok : nBatch_76.all NormalEntry.ok = true := by decide +kernel
def nBatch_77 : List NormalEntry := [
 ⟨[s0,s10,s4],4,15,8,10,1,2,4415011443847709,20222574377,4504312527551233,54,529⟩,
 ⟨[s0,s10,s4],2,30,8,10,1,2,4466904501526866,20116886146,4533649821362555,40,639⟩,
 ⟨[s0,s10,s4],2,35,8,10,1,2,5261812398577193,22340352581,5333481873785497,40,676⟩,
 ⟨[s0,s10,s4],2,41,8,10,1,2,6272039908153074,25008512303,6349618369808516,40,719⟩,
 ⟨[s0,s10,s14,s4],2,44,8,10,1,2,5442942823080683,26342592164,5523475777959694,40,741⟩,
 ⟨[s0,s10,s14,s4],2,48,6,10,1,2,6000827895275826,28121365312,6085300174452929,40,771⟩,
 ⟨[s0,s10,s14,s4],2,51,6,10,1,2,6431296039877340,29455445173,6518722812278012,40,793⟩,
 ⟨[s0,s10,s4],3,23,8,10,1,2,4714660710223896,20392076905,4793210418833708,47,588⟩,
 ⟨[s0,s10,s4],3,25,8,10,1,2,5066239073737012,21281463479,5146766967321606,47,602⟩,
 ⟨[s0,s10,s4],3,26,8,10,1,2,5244589238803118,21726156766,5326106224875103,47,610⟩,
 ⟨[s0,s10,s4],3,27,8,10,1,2,5424646306353022,22170850053,5507152384912398,47,617⟩,
 ⟨[s0,s10,s4],3,28,8,10,1,2,5606410908107861,22615543340,5689906079154628,47,624⟩,
 ⟨[s0,s10,s4],3,30,8,10,1,2,5975061446515498,23504929914,6060534802537047,47,639⟩,
 ⟨[s0,s10,s4],3,31,8,10,1,2,6161947378893726,23949623201,6248409827402666,47,646⟩,
 ⟨[s0,s10,s4],3,32,8,10,1,2,6350540526410392,24394316488,6437992067406723,47,654⟩,
 ⟨[s0,s10,s4],3,34,8,10,1,2,6732848798749248,25283703062,6822278524720361,47,668⟩,
 ⟨[s0,s10,s4],3,39,8,10,1,2,7718495610633232,27507169497,7812870799041300,47,705⟩,
 ⟨[s0,s10,s14,s4],3,42,8,10,1,2,6776850293664679,28841249358,6874192759534920,47,727⟩,
 ⟨[s0,s10,s14,s4],3,44,8,10,1,2,7100629756571261,29730635932,7199950407416284,47,741⟩,
 ⟨[s0,s10,s14,s4],3,48,6,10,1,2,7762347674155284,31509409080,7865624694949871,47,771⟩,
 ⟨[s0,s10,s4],4,19,8,10,1,2,5195641937478587,22001347525,5288916436783147,54,558⟩,
 ⟨[s0,s10,s4],4,25,8,10,1,2,6417803843884036,24669507247,6517038466590150,54,602⟩,
 ⟨[s0,s10,s4],4,30,8,10,1,2,7483221038711198,26892973682,7587422430918607,54,639⟩,
 ⟨[s0,s10,s4],4,33,8,10,1,2,8142957672516976,28227053543,8250139126425162,54,661⟩,
 ⟨[s0,s10,s7,s4],4,43,8,10,1,2,6673935153732012,32673986413,6791050146642788,54,734⟩,
 ⟨[s0,s10,s3,s4],4,50,6,10,1,2,7152431295422780,35786839422,7276499765635369,54,785⟩,
 ⟨[s0,s10,s4],5,16,6,10,1,2,5677295042512408,24055311432,5786257856521899,62,536⟩,
 ⟨[s0,s10,s11,s4],5,29,6,10,1,2,6078514524153036,29836324163,6200446337233178,62,632⟩,
 ⟨[s0,s10,s11,s4],5,34,6,10,1,2,6929931294116940,32059790598,7056851183762717,62,668⟩,
 ⟨[s0,s10,s8,s4],5,42,6,10,1,2,7272865973079509,35617336894,7407766785230302,62,727⟩,
 ⟨[s0,s10,s14,s4],2,68,6,10,1,2,9068718686956712,37015231052,9172887587624275,40,917⟩,
 ⟨[s0,s10,s14,s4],3,66,6,10,1,2,10970092687410235,39513888246,11091173372977860,47,903⟩
]
theorem nBatch_77_ok : nBatch_77.all NormalEntry.ok = true := by decide +kernel
def nBatch_78 : List NormalEntry := [
 ⟨[s0,s10,s3,s4],4,64,6,10,1,2,9466560415557309,42012545440,9604535840373524,54,888⟩,
 ⟨[s0,s10,s8,s4],5,54,6,10,1,2,9310348920428015,40953656338,9457221116336332,62,815⟩,
 ⟨[s0,s10,s14,s4],6,34,6,10,1,2,9721917516284122,35447834366,9867582487767231,69,668⟩,
 ⟨[s0,s10,s14,s4],7,8,6,10,1,2,4875264969820613,27273852672,5013515431530616,76,478⟩,
 ⟨[s12,s13,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,1,4098128666534152,62196105140,4294514153584887,203,1455⟩,
 ⟨[s12,s13],2,44,8,10,1,1,1974102973026284,16101253880,2100282464285751,119,2991⟩,
 ⟨[s12,s13],2,48,8,10,1,1,2140514525919163,16966980960,2272575632721254,119,3075⟩,
 ⟨[s12,s13,s54,s55,s56,s57,s58],2,51,8,10,1,1,3010041119668130,27358759962,3146523180610881,119,1874⟩,
 ⟨[s12,s13,s54,s55,s56,s57,s58,s59,s60],2,51,8,10,1,1,5118660676156949,53684527739,5255169062867477,119,1725⟩,
 ⟨[s12,s13],3,30,8,10,1,1,1986667142792919,16360337100,2123129682184274,140,2695⟩,
 ⟨[s12,s13],3,31,8,10,1,1,2032514268872427,16576768870,2170451473562306,140,2716⟩,
 ⟨[s12,s13],3,32,8,10,1,1,2078607450617299,16793200640,2218019320605702,140,2737⟩,
 ⟨[s12,s13,s111,s112,s113,s114],3,42,8,10,1,1,2699804595140191,22766761344,2853966927356838,140,2029⟩,
 ⟨[s12,s13,s111,s112,s113,s114,s115],3,42,8,10,1,1,3163003701846725,26980740204,3317170248042232,140,1942⟩,
 ⟨[s12,s13,s119,s120,s121,s122,s123],3,44,8,10,1,1,3167409128175006,27795661928,3324525387025745,140,1799⟩,
 ⟨[s12,s13,s119,s120,s121,s122,s123,s124,s125],3,44,8,10,1,1,5398013191233526,55197298892,5555156851721229,140,1670⟩,
 ⟨[s12,s13,s128,s129,s130,s131,s132],3,48,8,10,1,1,3436100233103401,29425505376,3599115917264604,140,1839⟩,
 ⟨[s12,s13,s277],3,48,8,10,1,1,6848205357758672,50206101090,7011241822515589,116,1538⟩,
 ⟨[s12,s13,s277],3,52,8,10,1,1,7474239982240047,53238578542,7643177274941432,116,1609⟩,
 ⟨[s12,s13],4,30,8,10,1,1,2550669937325739,19649465100,2718001179248166,161,2695⟩,
 ⟨[s12,s13,s165,s166,s167,s168],4,33,8,10,1,1,2961695857817489,23291737056,3133466872850738,161,2351⟩,
 ⟨[s12,s13,s165,s166,s167,s168,s169],4,33,8,10,1,1,3611511320371569,27493516571,3783286537184333,161,2274⟩,
 ⟨[s12,s13,s165,s166,s167,s168],4,36,8,10,1,1,3164318490804380,24213121152,3340526558060591,161,2427⟩,
 ⟨[s12,s13,s284],4,36,8,10,1,1,6851206020722079,54617049084,7027444491906222,161,1910⟩,
 ⟨[s12,s13,s6],4,37,8,10,1,1,3527628525170749,26589110696,3705317678696126,158,1649⟩,
 ⟨[s12,s13,s172,s173,s174,s175,s176],4,43,8,10,1,1,3759341945150054,30677329066,3945907448571533,161,1847⟩,
 ⟨[s12,s13,s191,s192,s193,s194,s195],5,16,8,10,1,1,3129551608664892,28930347244,3306995941177675,182,2244⟩,
 ⟨[s12,s13],5,24,8,10,1,1,2748059107750150,21640002480,2937359923458089,182,2568⟩,
 ⟨[s12,s13,s199,s200,s201,s202,s203],5,29,8,10,1,1,3516182126105695,28262004998,3712904422278602,182,1860⟩,
 ⟨[s12,s13,s199,s200,s201,s202,s203,s204],5,29,8,10,1,1,4682226741188836,41596123842,4878962371480587,182,1803⟩,
 ⟨[s12,s13,s207,s208,s209,s210,s211,s212],5,34,8,10,1,1,4697757097759442,39047175100,4901905037564901,182,1703⟩,
 ⟨[s12,s13,s220,s221,s8],5,42,8,10,1,1,4547004013704655,30653138172,4763007333013106,119,1420⟩
]
theorem nBatch_78_ok : nBatch_78.all NormalEntry.ok = true := by decide +kernel
def nBatch_79 : List NormalEntry := [
 ⟨[s12,s13,s224,s225,s226,s227,s228],6,24,6,10,1,1,3775414893421242,29513828688,3995563427881253,203,1881⟩,
 ⟨[s12,s13],7,2,1,1,1,1,2166463740150130,23456759540,2384633183065885,225,2103⟩,
 ⟨[s12,s13,s230,s231,s232,s233],2,66,8,10,1,1,3407396835214607,26848706112,3565931197911798,119,2289⟩,
 ⟨[s12,s13,s277],3,64,8,10,1,1,9470535329455286,62336010898,9657175105990075,116,1821⟩,
 ⟨[s12,s13,s220,s221,s8],5,49,8,10,1,1,5195656511435116,33021054534,5422043000507359,119,1518⟩,
 ⟨[s0,s13,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,2,3471991370954495,37843575016,3591621505327846,203,1455⟩,
 ⟨[s0,s13],2,44,6,10,1,4,1463126009353998,10176468640,1543642798109485,119,2991⟩,
 ⟨[s0,s13],2,48,6,10,1,4,1589006352839241,10739786880,1673461250437912,119,3075⟩,
 ⟨[s0,s13,s54,s55,s56,s57,s58],2,51,6,10,1,4,2427400447110930,17056660536,2514814820726965,119,1874⟩,
 ⟨[s0,s13,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,4,4536020003599749,33133825207,4623450454380455,119,1725⟩,
 ⟨[s0,s13,s63,s64,s65,s66],2,54,6,10,1,4,2065433933453002,14547902784,2155798957454993,119,2015⟩,
 ⟨[s0,s13,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,4,4791125232827164,33871296448,4881509580222819,119,1745⟩,
 ⟨[s0,s13],3,30,8,10,1,2,1459463593316938,10194838800,1544923639247373,140,2695⟩,
 ⟨[s0,s13],3,31,8,10,1,2,1494577457808863,10335668360,1581026292362962,140,2716⟩,
 ⟨[s0,s13],3,32,8,10,1,2,1529865886868919,10476497920,1617303510046682,140,2737⟩,
 ⟨[s0,s13,s111,s112,s113,s114],3,42,8,10,1,2,2053395817528256,14189456832,2150723631605971,140,2029⟩,
 ⟨[s0,s13,s111,s112,s113,s114,s115],3,42,8,10,1,2,2516594924234790,16738992912,2613925287848585,140,1942⟩,
 ⟨[s0,s13,s119,s120,s121,s122,s123],3,44,8,10,1,2,2501061455081074,17251804384,2600369627094549,140,1799⟩,
 ⟨[s0,s13,s119,s120,s121,s122,s123,s124,s125],3,44,8,10,1,2,4731665518139594,34048765288,4830990487113973,140,1670⟩,
 ⟨[s0,s13,s128,s129,s130,s131,s132],3,48,8,10,1,2,2729381494869447,18277427328,2832645283682282,140,1839⟩,
 ⟨[s0,s13,s277],3,48,8,10,1,2,6141486619524719,31039952808,6244763170863034,116,1538⟩,
 ⟨[s0,s13,s137,s138,s139,s140],3,52,6,10,1,4,2445375728340087,16146481792,2552591977383802,140,1978⟩,
 ⟨[s0,s13,s277],3,52,6,10,1,4,6725465465851803,32930018588,6832698498432314,116,1609⟩,
 ⟨[s0,s13],4,30,8,10,1,2,1884987426303139,12184822800,1989174110359666,161,2695⟩,
 ⟨[s0,s13,s165,s166,s167,s168],4,33,8,10,1,2,2260209213037745,14418118368,2367376858010756,161,2351⟩,
 ⟨[s0,s13,s165,s166,s167,s168,s169],4,33,8,10,1,2,2910024675591825,16976129185,3017194878575653,161,2274⟩,
 ⟨[s0,s13,s165,s166,s167,s168],4,36,8,10,1,2,2430337035088772,15005225856,2540483994790187,161,2427⟩,
 ⟨[s0,s13,s6],4,37,8,10,1,2,2782733253924217,16452628288,2893874570235036,158,1649⟩,
 ⟨[s0,s13,s172,s173,s174,s175,s176],4,43,8,10,1,2,2948100550010594,18985382648,3065201854317605,161,1847⟩,
 ⟨[s0,s13,s181,s182,s183,s184,s185],4,50,8,10,1,2,3303533108459738,20780222800,3427586572055705,161,1859⟩,
 ⟨[s0,s13,s191,s192,s193,s194,s195],5,16,8,10,1,2,2509932007664773,17711329520,2618888477692352,182,2244⟩,
 ⟨[s0,s13],5,24,8,10,1,2,2024702672142227,13329829440,2141632125628446,182,2568⟩
]
theorem nBatch_79_ok : nBatch_79.all NormalEntry.ok = true := by decide +kernel

end Koala6978.Band78A2.RescuePlansN1
