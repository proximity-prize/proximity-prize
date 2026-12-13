import ProximityPrize.SubmissionLower.Band78B_RescuePlansCore

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78B.RescuePlansN1
open Koala6978.Band78B.RescuePlans (StageId NormalEntry)

private abbrev s0 : StageId := .h0 ⟨3, by decide⟩
private abbrev s1 : StageId := .hR ⟨3, by decide⟩
private abbrev s2 : StageId := .hR ⟨4, by decide⟩
private abbrev s3 : StageId := .solo ⟨17, by decide⟩
private abbrev s4 : StageId := .solo ⟨18, by decide⟩
private abbrev s5 : StageId := .solo ⟨33, by decide⟩
private abbrev s6 : StageId := .h0 ⟨0, by decide⟩
private abbrev s7 : StageId := .wd
private abbrev s8 : StageId := .dd
private abbrev s9 : StageId := .solo ⟨15, by decide⟩
private abbrev s10 : StageId := .solo ⟨16, by decide⟩
private abbrev s11 : StageId := .h0 ⟨1, by decide⟩
private abbrev s12 : StageId := .hR ⟨1, by decide⟩
private abbrev s13 : StageId := .solo ⟨32, by decide⟩
private abbrev s14 : StageId := .h0 ⟨2, by decide⟩
private abbrev s15 : StageId := .hR ⟨2, by decide⟩
private abbrev s16 : StageId := .k3
private abbrev s17 : StageId := .h0 ⟨4, by decide⟩
private abbrev s18 : StageId := .solo ⟨165, by decide⟩
private abbrev s19 : StageId := .solo ⟨166, by decide⟩
private abbrev s20 : StageId := .solo ⟨167, by decide⟩
private abbrev s21 : StageId := .solo ⟨168, by decide⟩
private abbrev s22 : StageId := .solo ⟨169, by decide⟩
private abbrev s23 : StageId := .solo ⟨170, by decide⟩
private abbrev s24 : StageId := .solo ⟨171, by decide⟩
private abbrev s25 : StageId := .solo ⟨172, by decide⟩
private abbrev s26 : StageId := .solo ⟨173, by decide⟩
private abbrev s27 : StageId := .solo ⟨174, by decide⟩
private abbrev s28 : StageId := .solo ⟨175, by decide⟩
private abbrev s29 : StageId := .solo ⟨231, by decide⟩
private abbrev s30 : StageId := .solo ⟨232, by decide⟩
private abbrev s31 : StageId := .solo ⟨233, by decide⟩
private abbrev s32 : StageId := .solo ⟨234, by decide⟩
private abbrev s33 : StageId := .solo ⟨235, by decide⟩
private abbrev s34 : StageId := .solo ⟨236, by decide⟩
private abbrev s35 : StageId := .solo ⟨237, by decide⟩
private abbrev s36 : StageId := .solo ⟨279, by decide⟩
private abbrev s37 : StageId := .solo ⟨280, by decide⟩
private abbrev s38 : StageId := .solo ⟨281, by decide⟩
private abbrev s39 : StageId := .solo ⟨282, by decide⟩
private abbrev s40 : StageId := .solo ⟨283, by decide⟩
private abbrev s41 : StageId := .solo ⟨284, by decide⟩
private abbrev s42 : StageId := .solo ⟨285, by decide⟩
private abbrev s43 : StageId := .solo ⟨286, by decide⟩
private abbrev s44 : StageId := .solo ⟨287, by decide⟩
private abbrev s45 : StageId := .solo ⟨36, by decide⟩
private abbrev s46 : StageId := .solo ⟨37, by decide⟩
private abbrev s47 : StageId := .solo ⟨38, by decide⟩
private abbrev s48 : StageId := .solo ⟨39, by decide⟩
private abbrev s49 : StageId := .solo ⟨40, by decide⟩
private abbrev s50 : StageId := .solo ⟨41, by decide⟩
private abbrev s51 : StageId := .solo ⟨55, by decide⟩
private abbrev s52 : StageId := .solo ⟨56, by decide⟩
private abbrev s53 : StageId := .solo ⟨57, by decide⟩
private abbrev s54 : StageId := .solo ⟨58, by decide⟩
private abbrev s55 : StageId := .solo ⟨59, by decide⟩
private abbrev s56 : StageId := .solo ⟨60, by decide⟩
private abbrev s57 : StageId := .solo ⟨61, by decide⟩
private abbrev s58 : StageId := .solo ⟨62, by decide⟩
private abbrev s59 : StageId := .solo ⟨63, by decide⟩
private abbrev s60 : StageId := .solo ⟨64, by decide⟩
private abbrev s61 : StageId := .solo ⟨65, by decide⟩
private abbrev s62 : StageId := .solo ⟨66, by decide⟩
private abbrev s63 : StageId := .solo ⟨67, by decide⟩
private abbrev s64 : StageId := .solo ⟨68, by decide⟩
private abbrev s65 : StageId := .solo ⟨69, by decide⟩
private abbrev s66 : StageId := .solo ⟨70, by decide⟩
private abbrev s67 : StageId := .solo ⟨71, by decide⟩
private abbrev s68 : StageId := .solo ⟨72, by decide⟩
private abbrev s69 : StageId := .solo ⟨82, by decide⟩
private abbrev s70 : StageId := .solo ⟨83, by decide⟩
private abbrev s71 : StageId := .solo ⟨84, by decide⟩
private abbrev s72 : StageId := .solo ⟨85, by decide⟩
private abbrev s73 : StageId := .cls ⟨0, by decide⟩
private abbrev s74 : StageId := .cls ⟨1, by decide⟩
private abbrev s75 : StageId := .cls ⟨2, by decide⟩
private abbrev s76 : StageId := .cls ⟨3, by decide⟩
private abbrev s77 : StageId := .solo ⟨86, by decide⟩
private abbrev s78 : StageId := .solo ⟨87, by decide⟩
private abbrev s79 : StageId := .solo ⟨88, by decide⟩
private abbrev s80 : StageId := .solo ⟨89, by decide⟩
private abbrev s81 : StageId := .solo ⟨90, by decide⟩
private abbrev s82 : StageId := .solo ⟨91, by decide⟩
private abbrev s83 : StageId := .solo ⟨92, by decide⟩
private abbrev s84 : StageId := .solo ⟨93, by decide⟩
private abbrev s85 : StageId := .solo ⟨94, by decide⟩
private abbrev s86 : StageId := .solo ⟨95, by decide⟩
private abbrev s87 : StageId := .solo ⟨96, by decide⟩
private abbrev s88 : StageId := .solo ⟨97, by decide⟩
private abbrev s89 : StageId := .solo ⟨98, by decide⟩
private abbrev s90 : StageId := .solo ⟨99, by decide⟩
private abbrev s91 : StageId := .solo ⟨100, by decide⟩
private abbrev s92 : StageId := .solo ⟨101, by decide⟩
private abbrev s93 : StageId := .solo ⟨102, by decide⟩
private abbrev s94 : StageId := .solo ⟨103, by decide⟩
private abbrev s95 : StageId := .solo ⟨104, by decide⟩
private abbrev s96 : StageId := .solo ⟨105, by decide⟩
private abbrev s97 : StageId := .solo ⟨106, by decide⟩
private abbrev s98 : StageId := .solo ⟨107, by decide⟩
private abbrev s99 : StageId := .solo ⟨108, by decide⟩
private abbrev s100 : StageId := .solo ⟨109, by decide⟩
private abbrev s101 : StageId := .solo ⟨110, by decide⟩
private abbrev s102 : StageId := .solo ⟨111, by decide⟩
private abbrev s103 : StageId := .solo ⟨112, by decide⟩
private abbrev s104 : StageId := .solo ⟨113, by decide⟩
private abbrev s105 : StageId := .solo ⟨114, by decide⟩
private abbrev s106 : StageId := .solo ⟨115, by decide⟩
private abbrev s107 : StageId := .solo ⟨116, by decide⟩
private abbrev s108 : StageId := .solo ⟨117, by decide⟩
private abbrev s109 : StageId := .solo ⟨118, by decide⟩
private abbrev s110 : StageId := .solo ⟨119, by decide⟩
private abbrev s111 : StageId := .solo ⟨120, by decide⟩
private abbrev s112 : StageId := .solo ⟨121, by decide⟩
private abbrev s113 : StageId := .solo ⟨122, by decide⟩
private abbrev s114 : StageId := .solo ⟨123, by decide⟩
private abbrev s115 : StageId := .solo ⟨124, by decide⟩
private abbrev s116 : StageId := .solo ⟨125, by decide⟩
private abbrev s117 : StageId := .solo ⟨126, by decide⟩
private abbrev s118 : StageId := .solo ⟨127, by decide⟩
private abbrev s119 : StageId := .solo ⟨128, by decide⟩
private abbrev s120 : StageId := .solo ⟨129, by decide⟩
private abbrev s121 : StageId := .solo ⟨130, by decide⟩
private abbrev s122 : StageId := .solo ⟨131, by decide⟩
private abbrev s123 : StageId := .solo ⟨132, by decide⟩
private abbrev s124 : StageId := .solo ⟨133, by decide⟩
private abbrev s125 : StageId := .solo ⟨134, by decide⟩
private abbrev s126 : StageId := .solo ⟨135, by decide⟩
private abbrev s127 : StageId := .solo ⟨136, by decide⟩
private abbrev s128 : StageId := .solo ⟨137, by decide⟩
private abbrev s129 : StageId := .solo ⟨138, by decide⟩
private abbrev s130 : StageId := .solo ⟨139, by decide⟩
private abbrev s131 : StageId := .solo ⟨140, by decide⟩
private abbrev s132 : StageId := .solo ⟨141, by decide⟩
private abbrev s133 : StageId := .solo ⟨142, by decide⟩
private abbrev s134 : StageId := .solo ⟨143, by decide⟩
private abbrev s135 : StageId := .solo ⟨144, by decide⟩
private abbrev s136 : StageId := .solo ⟨145, by decide⟩
private abbrev s137 : StageId := .solo ⟨146, by decide⟩
private abbrev s138 : StageId := .solo ⟨147, by decide⟩
private abbrev s139 : StageId := .solo ⟨148, by decide⟩
private abbrev s140 : StageId := .solo ⟨149, by decide⟩
private abbrev s141 : StageId := .solo ⟨150, by decide⟩
private abbrev s142 : StageId := .solo ⟨151, by decide⟩
private abbrev s143 : StageId := .solo ⟨152, by decide⟩
private abbrev s144 : StageId := .solo ⟨153, by decide⟩
private abbrev s145 : StageId := .solo ⟨154, by decide⟩
private abbrev s146 : StageId := .solo ⟨155, by decide⟩
private abbrev s147 : StageId := .solo ⟨176, by decide⟩
private abbrev s148 : StageId := .solo ⟨177, by decide⟩
private abbrev s149 : StageId := .solo ⟨178, by decide⟩
private abbrev s150 : StageId := .solo ⟨179, by decide⟩
private abbrev s151 : StageId := .solo ⟨180, by decide⟩
private abbrev s152 : StageId := .solo ⟨181, by decide⟩
private abbrev s153 : StageId := .solo ⟨182, by decide⟩
private abbrev s154 : StageId := .solo ⟨183, by decide⟩
private abbrev s155 : StageId := .solo ⟨184, by decide⟩
private abbrev s156 : StageId := .solo ⟨185, by decide⟩
private abbrev s157 : StageId := .solo ⟨186, by decide⟩
private abbrev s158 : StageId := .solo ⟨187, by decide⟩
private abbrev s159 : StageId := .solo ⟨188, by decide⟩
private abbrev s160 : StageId := .solo ⟨189, by decide⟩
private abbrev s161 : StageId := .solo ⟨190, by decide⟩
private abbrev s162 : StageId := .solo ⟨191, by decide⟩
private abbrev s163 : StageId := .solo ⟨192, by decide⟩
private abbrev s164 : StageId := .solo ⟨193, by decide⟩
private abbrev s165 : StageId := .solo ⟨194, by decide⟩
private abbrev s166 : StageId := .solo ⟨195, by decide⟩
private abbrev s167 : StageId := .solo ⟨196, by decide⟩
private abbrev s168 : StageId := .solo ⟨197, by decide⟩
private abbrev s169 : StageId := .solo ⟨198, by decide⟩
private abbrev s170 : StageId := .solo ⟨199, by decide⟩
private abbrev s171 : StageId := .solo ⟨200, by decide⟩
private abbrev s172 : StageId := .solo ⟨201, by decide⟩
private abbrev s173 : StageId := .solo ⟨202, by decide⟩
private abbrev s174 : StageId := .solo ⟨203, by decide⟩
private abbrev s175 : StageId := .solo ⟨204, by decide⟩
private abbrev s176 : StageId := .solo ⟨205, by decide⟩
private abbrev s177 : StageId := .solo ⟨206, by decide⟩
private abbrev s178 : StageId := .solo ⟨207, by decide⟩
private abbrev s179 : StageId := .solo ⟨208, by decide⟩
private abbrev s180 : StageId := .solo ⟨209, by decide⟩
private abbrev s181 : StageId := .solo ⟨210, by decide⟩
private abbrev s182 : StageId := .solo ⟨211, by decide⟩
private abbrev s183 : StageId := .solo ⟨212, by decide⟩
private abbrev s184 : StageId := .solo ⟨213, by decide⟩
private abbrev s185 : StageId := .solo ⟨214, by decide⟩
private abbrev s186 : StageId := .solo ⟨215, by decide⟩
private abbrev s187 : StageId := .solo ⟨216, by decide⟩
private abbrev s188 : StageId := .solo ⟨217, by decide⟩
private abbrev s189 : StageId := .solo ⟨218, by decide⟩
private abbrev s190 : StageId := .solo ⟨219, by decide⟩
private abbrev s191 : StageId := .solo ⟨220, by decide⟩
private abbrev s192 : StageId := .solo ⟨230, by decide⟩
private abbrev s193 : StageId := .solo ⟨238, by decide⟩
private abbrev s194 : StageId := .solo ⟨239, by decide⟩
private abbrev s195 : StageId := .solo ⟨240, by decide⟩
private abbrev s196 : StageId := .solo ⟨241, by decide⟩
private abbrev s197 : StageId := .solo ⟨242, by decide⟩
private abbrev s198 : StageId := .solo ⟨243, by decide⟩
private abbrev s199 : StageId := .solo ⟨244, by decide⟩
private abbrev s200 : StageId := .solo ⟨245, by decide⟩
private abbrev s201 : StageId := .solo ⟨246, by decide⟩
private abbrev s202 : StageId := .solo ⟨247, by decide⟩
private abbrev s203 : StageId := .solo ⟨248, by decide⟩
private abbrev s204 : StageId := .solo ⟨249, by decide⟩
private abbrev s205 : StageId := .solo ⟨250, by decide⟩
private abbrev s206 : StageId := .solo ⟨251, by decide⟩
private abbrev s207 : StageId := .solo ⟨252, by decide⟩
private abbrev s208 : StageId := .solo ⟨253, by decide⟩
private abbrev s209 : StageId := .solo ⟨254, by decide⟩
private abbrev s210 : StageId := .solo ⟨255, by decide⟩
private abbrev s211 : StageId := .solo ⟨256, by decide⟩
private abbrev s212 : StageId := .solo ⟨257, by decide⟩
private abbrev s213 : StageId := .solo ⟨258, by decide⟩
private abbrev s214 : StageId := .solo ⟨259, by decide⟩
private abbrev s215 : StageId := .solo ⟨260, by decide⟩
private abbrev s216 : StageId := .solo ⟨261, by decide⟩
private abbrev s217 : StageId := .solo ⟨262, by decide⟩
private abbrev s218 : StageId := .solo ⟨263, by decide⟩
private abbrev s219 : StageId := .solo ⟨264, by decide⟩
private abbrev s220 : StageId := .solo ⟨265, by decide⟩
private abbrev s221 : StageId := .solo ⟨266, by decide⟩
private abbrev s222 : StageId := .solo ⟨267, by decide⟩
private abbrev s223 : StageId := .solo ⟨268, by decide⟩
private abbrev s224 : StageId := .solo ⟨269, by decide⟩
private abbrev s225 : StageId := .solo ⟨19, by decide⟩
private abbrev s226 : StageId := .solo ⟨20, by decide⟩
private abbrev s227 : StageId := .solo ⟨288, by decide⟩
private abbrev s228 : StageId := .solo ⟨289, by decide⟩
private abbrev s229 : StageId := .solo ⟨290, by decide⟩
private abbrev s230 : StageId := .solo ⟨291, by decide⟩
private abbrev s231 : StageId := .solo ⟨292, by decide⟩
private abbrev s232 : StageId := .solo ⟨293, by decide⟩
private abbrev s233 : StageId := .solo ⟨294, by decide⟩
private abbrev s234 : StageId := .solo ⟨73, by decide⟩
private abbrev s235 : StageId := .solo ⟨74, by decide⟩
private abbrev s236 : StageId := .solo ⟨75, by decide⟩
private abbrev s237 : StageId := .solo ⟨76, by decide⟩
private abbrev s238 : StageId := .solo ⟨77, by decide⟩
private abbrev s239 : StageId := .solo ⟨78, by decide⟩
private abbrev s240 : StageId := .solo ⟨79, by decide⟩
private abbrev s241 : StageId := .solo ⟨80, by decide⟩
private abbrev s242 : StageId := .solo ⟨81, by decide⟩
private abbrev s243 : StageId := .solo ⟨156, by decide⟩
private abbrev s244 : StageId := .solo ⟨157, by decide⟩
private abbrev s245 : StageId := .solo ⟨158, by decide⟩
private abbrev s246 : StageId := .solo ⟨159, by decide⟩
private abbrev s247 : StageId := .solo ⟨160, by decide⟩
private abbrev s248 : StageId := .solo ⟨161, by decide⟩
private abbrev s249 : StageId := .solo ⟨162, by decide⟩
private abbrev s250 : StageId := .solo ⟨163, by decide⟩
private abbrev s251 : StageId := .solo ⟨164, by decide⟩
private abbrev s252 : StageId := .solo ⟨221, by decide⟩
private abbrev s253 : StageId := .solo ⟨222, by decide⟩
private abbrev s254 : StageId := .solo ⟨223, by decide⟩
private abbrev s255 : StageId := .solo ⟨224, by decide⟩
private abbrev s256 : StageId := .solo ⟨225, by decide⟩
private abbrev s257 : StageId := .solo ⟨226, by decide⟩
private abbrev s258 : StageId := .solo ⟨227, by decide⟩
private abbrev s259 : StageId := .solo ⟨228, by decide⟩
private abbrev s260 : StageId := .solo ⟨229, by decide⟩
private abbrev s261 : StageId := .solo ⟨270, by decide⟩
private abbrev s262 : StageId := .solo ⟨271, by decide⟩
private abbrev s263 : StageId := .solo ⟨272, by decide⟩
private abbrev s264 : StageId := .solo ⟨273, by decide⟩
private abbrev s265 : StageId := .solo ⟨274, by decide⟩
private abbrev s266 : StageId := .solo ⟨275, by decide⟩
private abbrev s267 : StageId := .solo ⟨276, by decide⟩
private abbrev s268 : StageId := .solo ⟨296, by decide⟩
private abbrev s269 : StageId := .solo ⟨297, by decide⟩
private abbrev s270 : StageId := .solo ⟨298, by decide⟩
private abbrev s271 : StageId := .solo ⟨299, by decide⟩
private abbrev s272 : StageId := .solo ⟨300, by decide⟩
private abbrev s273 : StageId := .solo ⟨301, by decide⟩
private abbrev s274 : StageId := .solo ⟨302, by decide⟩
private abbrev s275 : StageId := .solo ⟨303, by decide⟩
private abbrev s276 : StageId := .solo ⟨31, by decide⟩
private abbrev s277 : StageId := .solo ⟨14, by decide⟩
private abbrev s278 : StageId := .solo ⟨277, by decide⟩
private abbrev s279 : StageId := .solo ⟨278, by decide⟩
private abbrev s280 : StageId := .solo ⟨295, by decide⟩
private abbrev s281 : StageId := .solo ⟨30, by decide⟩

def nBatch_40 : List NormalEntry := [
 ⟨[s0,s1,s2],3,42,8,10,1,1,5361007398284251,39928122360,5651581934048808,71,1431⟩,
 ⟨[s0,s1,s2],3,44,8,10,1,1,5568661490565076,40837713520,5864913137914577,71,1453⟩,
 ⟨[s0,s1,s2],3,52,8,10,1,1,6423510175681131,44476078160,6742470269370408,71,1542⟩,
 ⟨[s0,s1,s2],4,19,8,10,1,1,4076391176760082,36410060020,4358878293635510,82,1175⟩,
 ⟨[s0,s1,s2],4,25,8,10,1,1,4714347077028139,39138833500,5013891097135607,82,1242⟩,
 ⟨[s0,s1,s2],4,33,8,10,1,1,5598879806883958,42777198140,5921166364634146,82,1331⟩,
 ⟨[s0,s1,s2],4,36,8,10,1,1,5940575401338386,44141584880,6271390410704594,82,1364⟩,
 ⟨[s0,s1,s2],4,37,8,10,1,1,6055685509720286,44596380460,6389343336291834,82,1375⟩,
 ⟨[s0,s1,s2],4,43,8,10,1,1,6759068225877329,47325153940,7109782955680917,82,1442⟩,
 ⟨[s0,s1,s2,s3],4,50,8,10,1,1,7948616490100237,61828052200,8319242259670405,82,1387⟩,
 ⟨[s0,s1,s2],5,12,8,10,1,1,4186151511056009,40168726960,4505908441941708,93,1098⟩,
 ⟨[s4,s1,s2],5,24,8,10,1,1,4986071753852297,40867598160,5304881219449836,93,1231⟩,
 ⟨[s0,s1,s2],5,34,8,10,1,1,6869723540028998,50174229720,7252116200515273,93,1342⟩,
 ⟨[s0,s1,s2,s5],5,42,8,10,1,1,8255482908331737,63320830888,8660661706000204,93,1393⟩,
 ⟨[s6,s1,s2],2,15,8,10,0,1,557876514464874,7103522750,611747876776664,60,1131⟩,
 ⟨[s6,s1,s2],2,24,8,10,0,1,805863689859819,8528032400,868711012263437,60,1231⟩,
 ⟨[s6,s1,s2],3,15,8,10,0,1,852523886112144,9468192750,925914884029479,71,1131⟩,
 ⟨[s6,s1,s2],3,19,8,10,0,1,988482852601720,10101308150,1065880211766895,71,1175⟩,
 ⟨[s6,s1,s2],4,15,8,10,0,1,1147171257759414,11832862750,1240081891282294,82,1131⟩,
 ⟨[s6,s1,s2],5,9,10,10,0,1,1160657532122961,13247859650,1267027122425210,93,1064⟩,
 ⟨[s6,s1,s2],6,8,10,10,0,1,1359948372935551,15454250800,1484797655815573,104,1053⟩,
 ⟨[s6,s1,s2],2,30,8,10,0,1,982270165664954,9477705500,1051101461463124,60,1298⟩,
 ⟨[s6,s1,s2],2,35,6,10,0,1,1136046254235904,10269099750,1209864194529534,60,1353⟩,
 ⟨[s6,s1,s2],2,41,6,10,0,1,1328705523722308,11218772850,1408507437410490,60,1420⟩,
 ⟨[s6,s1,s2],2,48,6,10,0,1,1564679506090448,12326724800,1651462722072274,60,1497⟩,
 ⟨[s6,s1,s2],2,54,6,10,0,1,1776547039346493,13276397900,1869314228722871,60,1564⟩,
 ⟨[s6,s1,s2],3,23,8,10,0,1,1128381962657064,10734423550,1209785683070079,71,1220⟩,
 ⟨[s6,s1,s2],3,25,8,10,0,1,1199809104671420,11050981250,1283216005708355,71,1242⟩,
 ⟨[s6,s1,s2],3,26,8,10,0,1,1235892031067378,11209260100,1320300522416273,71,1253⟩,
 ⟨[s6,s1,s2],3,27,8,10,0,1,1272221216278175,11367538950,1357631297939030,71,1264⟩,
 ⟨[s6,s1,s2],3,28,8,10,0,1,1308796660303811,11525817800,1395208332276626,71,1275⟩,
 ⟨[s6,s1,s2],3,34,6,10,0,1,1533418123923742,12475490900,1625839337768317,71,1342⟩
]
theorem nBatch_40_ok : nBatch_40.all NormalEntry.ok = true := by decide +kernel
def nBatch_41 : List NormalEntry := [
 ⟨[s6,s1,s2],3,39,6,10,0,1,1727376865909156,13266885150,1824806031313531,71,1397⟩,
 ⟨[s6,s1,s2],3,42,6,10,0,1,1846707247064189,13741721700,1947141183404444,71,1431⟩,
 ⟨[s6,s1,s2],3,44,6,10,0,1,1927492081425975,14058279400,2029929198390150,71,1453⟩,
 ⟨[s6,s1,s2],3,52,6,10,0,1,2260481921131087,15324510200,2370931760590942,71,1542⟩,
 ⟨[s6,s1,s2],4,19,8,10,0,1,1311335251743465,12465978150,1408269292165657,82,1175⟩,
 ⟨[s6,s1,s2],4,25,8,10,0,1,1564969049579586,13415651250,1667938200350746,82,1242⟩,
 ⟨[s6,s1,s2],4,36,6,10,0,1,2052985156905709,15156718600,2167018676649977,82,1364⟩,
 ⟨[s6,s1,s2],4,37,6,10,0,1,2098828145769326,15314997450,2213867517238422,82,1375⟩,
 ⟨[s6,s1,s2],4,43,6,10,0,1,2379057676137124,16264670550,2500132157955188,82,1442⟩,
 ⟨[s6,s1,s2,s3],4,50,6,10,0,1,3058567937058644,21228221500,3186687236549504,82,1387⟩,
 ⟨[s6,s1,s2],5,12,10,10,0,1,1300132307734901,13722696200,1409532237450238,93,1098⟩,
 ⟨[s6,s1,s2],5,24,8,10,0,1,1880189733602265,15622042400,2001711020969954,93,1231⟩,
 ⟨[s6,s1,s2],5,34,6,10,0,1,2390657787322242,17204830900,2522280206066891,93,1342⟩,
 ⟨[s6,s1,s2,s5],5,42,6,10,0,1,3152609369517405,21709764860,3292315932066782,93,1393⟩,
 ⟨[s6,s1,s2],6,24,8,10,0,1,2238298414849746,17986712400,2379377690538792,104,1231⟩,
 ⟨[s6,s1,s2,s7,s8],2,30,8,10,0,1,1744759374420854,20712093680,1813601904607204,40,634⟩,
 ⟨[s6,s1,s2,s7,s8],2,35,6,10,0,1,2053116448506600,22997392680,2126947117093160,40,670⟩,
 ⟨[s6,s1,s2,s7,s8],2,41,6,10,0,1,2444583345000373,25739751480,2524399779667185,40,714⟩,
 ⟨[s6,s1,s2,s7,s8],2,48,6,10,0,1,2930851906124239,28939170080,3017651734551345,40,766⟩,
 ⟨[s6,s1,s2,s7,s8],2,54,6,10,0,1,3372988211575457,31681528880,3465773806082815,40,810⟩,
 ⟨[s6,s1,s2,s7,s8],3,23,8,10,0,1,1864519982309117,21012824920,1945933981123502,47,582⟩,
 ⟨[s6,s1,s2,s7,s8],3,25,8,10,0,1,2001910674787227,21926944520,2085328451787432,47,597⟩,
 ⟨[s6,s1,s2,s7,s8],3,26,8,10,0,1,2071580368041883,22384004320,2156000034134998,47,604⟩,
 ⟨[s6,s1,s2,s7,s8],3,27,8,10,0,1,2141899667066911,22841064120,2227321222252936,47,612⟩,
 ⟨[s6,s1,s2,s7,s8],3,28,8,10,0,1,2212868571862313,23298123920,2299292016141248,47,619⟩,
 ⟨[s6,s1,s2,s7,s8],3,34,6,10,0,1,2652321212781195,26040482720,2744755991617590,47,663⟩,
 ⟨[s6,s1,s2,s7,s8],3,39,6,10,0,1,3036397942686237,28325781720,3133842166987182,47,700⟩,
 ⟨[s6,s1,s2,s7,s8],3,42,6,10,0,1,3274639309523454,29696961120,3375089201103129,47,722⟩,
 ⟨[s6,s1,s2,s7,s8],3,44,6,10,0,1,3436714825187498,30611080720,3539168494952993,47,736⟩,
 ⟨[s6,s1,s2,s7,s8],3,52,6,10,0,1,4111001413572415,34267559120,4221470196081190,47,795⟩,
 ⟨[s6,s1,s2,s7,s8],4,19,8,10,0,1,2071531987495328,22684735560,2168476246674930,54,553⟩,
 ⟨[s6,s1,s2,s7,s8],4,25,8,10,0,1,2551180287505282,25427094360,2654161449719552,54,597⟩
]
theorem nBatch_41_ok : nBatch_41.all NormalEntry.ok = true := by decide +kernel
def nBatch_42 : List NormalEntry := [
 ⟨[s6,s1,s2,s7,s8],4,36,6,10,0,1,3491269169103734,30454752160,3605317986881562,54,678⟩,
 ⟨[s6,s1,s2,s9,s7,s8],4,37,6,10,0,1,3579037577794296,30911811960,3694092546077902,54,685⟩,
 ⟨[s6,s1,s2,s10,s7,s8],4,38,6,10,0,1,3646141201570635,31368871760,3762202320360019,54,692⟩,
 ⟨[s6,s1,s2,s10,s7,s8],4,43,6,10,0,1,4102712856659020,33654170760,4223804727977294,54,729⟩,
 ⟨[s6,s1,s2,s3,s7,s8],4,50,6,10,0,1,4622233970470772,36853589360,4750368895329492,54,780⟩,
 ⟨[s6,s1,s2,s7,s8],5,12,10,10,0,1,1927685284939390,22985466800,2037094477425327,62,502⟩,
 ⟨[s6,s1,s2,s7,s8],5,24,8,10,0,1,3006339126568522,28470184400,3127873262078211,62,590⟩,
 ⟨[s6,s1,s2,s7,s8],5,34,6,10,0,1,3976672425707027,33040782400,4108310680403176,62,663⟩,
 ⟨[s6,s1,s2,s5,s7,s8],5,42,6,10,0,1,4719446825570317,36697260800,4859168375615634,62,722⟩,
 ⟨[s6,s1,s2,s7,s8],6,24,8,10,0,1,3543063458258114,31970334240,3684156717569000,69,590⟩,
 ⟨[s11,s12,s1,s2],2,15,8,10,1,2,562484807134930,8352994400,625798579152088,60,1131⟩,
 ⟨[s11,s12,s1,s2],2,24,8,10,1,2,778932644703104,10018096640,852699196978184,60,1231⟩,
 ⟨[s11,s12,s1,s2],3,15,8,10,1,2,840961600655232,11141906400,927285529658844,71,1131⟩,
 ⟨[s11,s12,s1,s2],3,19,8,10,1,2,957096722195395,11881951840,1048083376965111,71,1175⟩,
 ⟨[s11,s12,s1,s2],4,14,8,10,1,2,1085670771940415,13745807040,1193834915076087,82,1120⟩,
 ⟨[s11,s12,s1,s2],4,15,8,10,1,2,1119438598587042,13930818400,1228772684577108,82,1131⟩,
 ⟨[s11,s12,s1,s2],5,9,8,10,1,2,1164513632707808,15609662240,1289812650080756,93,1064⟩,
 ⟨[s11,s12,s1,s2],6,8,8,10,1,2,1365790682612861,18213562880,1512895822814925,104,1053⟩,
 ⟨[s11,s12,s1,s2],2,30,8,10,1,2,932807257429062,11128164800,1013542329876090,60,1298⟩,
 ⟨[s11,s12,s1,s2],2,35,8,10,1,2,1066325685495259,12053221600,1152867858085577,60,1353⟩,
 ⟨[s11,s12,s1,s2],2,48,6,10,1,2,1435977761659576,14458369280,1537618394622448,60,1497⟩,
 ⟨[s11,s12,s1,s2],2,54,6,10,1,2,1617550610488832,15568437440,1726159763623652,60,1564⟩,
 ⟨[s11,s12,s1,s2],3,23,8,10,1,2,1078189806642929,12621997280,1173839187178749,71,1220⟩,
 ⟨[s11,s12,s1,s2],3,25,8,10,1,2,1139890469038660,12992020000,1237871212457532,71,1242⟩,
 ⟨[s11,s12,s1,s2],3,26,8,10,1,2,1171029301303938,13177031360,1270175726164336,71,1253⟩,
 ⟨[s11,s12,s1,s2],3,27,8,10,1,2,1202360482979858,13362042720,1302672589281782,71,1264⟩,
 ⟨[s11,s12,s1,s2],3,28,8,10,1,2,1233884014066419,13547054080,1335361801809869,71,1275⟩,
 ⟨[s11,s12,s1,s2],3,34,8,10,1,2,1427064634031074,14657122240,1535536510423680,71,1342⟩,
 ⟨[s11,s12,s1,s2],3,44,6,10,1,2,1764418989060308,16507235840,1884547679868174,71,1453⟩,
 ⟨[s11,s12,s1,s2],3,52,6,10,1,2,2048152524292464,17987326720,2177606666632538,71,1542⟩,
 ⟨[s11,s12,s1,s2],4,19,8,10,1,2,1258200160481188,14670863840,1372214017888830,82,1175⟩,
 ⟨[s11,s12,s1,s2],4,25,8,10,1,2,1475683526399269,15780932000,1596717040933275,82,1242⟩
]
theorem nBatch_42_ok : nBatch_42.all NormalEntry.ok = true := by decide +kernel
def nBatch_43 : List NormalEntry := [
 ⟨[s11,s12,s1,s2],4,33,8,10,1,2,1776432830291610,17261022880,1906825887660768,82,1331⟩,
 ⟨[s11,s12,s1,s2],4,36,8,10,1,2,1892387619447539,17816056960,2026290505379879,82,1364⟩,
 ⟨[s11,s12,s1,s2],4,37,8,10,1,2,1931423896557400,18001068320,2066496725344134,82,1375⟩,
 ⟨[s11,s12,s1,s2],4,43,6,10,1,2,2169679224362894,19111136480,2311771710275992,82,1442⟩,
 ⟨[s11,s12,s1,s2,s3],4,50,6,10,1,2,2797768681925831,24953542400,2948055315146087,82,1387⟩,
 ⟨[s11,s12,s1,s2],5,12,8,10,1,2,1280452178163569,16164696320,1409273808338303,93,1098⟩,
 ⟨[s11,s12,s1,s2],5,24,8,10,1,2,1768966994159187,18384832640,1911879075541065,93,1231⟩,
 ⟨[s11,s12,s1,s2],5,34,8,10,1,2,2202719747488171,20234946240,2357373871542669,93,1342⟩,
 ⟨[s11,s12,s1,s2],6,24,8,10,1,2,2098978753177412,21173744640,2264939344261556,104,1231⟩,
 ⟨[s11,s12,s1,s2,s8],2,30,8,10,1,2,1695296466184962,24354126368,1776044764593558,40,634⟩,
 ⟨[s11,s12,s1,s2,s8],2,35,8,10,1,2,1983395879765955,27037111888,2069953036246561,40,670⟩,
 ⟨[s11,s12,s1,s2,s8],2,48,6,10,1,2,2802150161693367,34012874240,2903810349161199,40,766⟩,
 ⟨[s11,s12,s1,s2,s8],2,54,6,10,1,2,3213991782717796,37232456864,3322622599872040,40,810⟩,
 ⟨[s11,s12,s1,s2,s8],3,23,8,10,1,2,1814327826294982,24726053264,1909989310886786,47,582⟩,
 ⟨[s11,s12,s1,s2,s8],3,25,8,10,1,2,1941992039154467,25799247472,2039985589800811,47,597⟩,
 ⟨[s11,s12,s1,s2,s8],3,26,8,10,1,2,2006717638278443,26335844576,2105877221952057,47,604⟩,
 ⟨[s11,s12,s1,s2,s8],3,27,8,10,1,2,2072038933768595,26872441680,2172364550469479,47,612⟩,
 ⟨[s11,s12,s1,s2,s8],3,28,8,10,1,2,2137955925624921,27409038784,2239447575353075,47,619⟩,
 ⟨[s11,s12,s1,s2,s8],3,34,8,10,1,2,2545967722888527,30628621408,2654455570780301,47,663⟩,
 ⟨[s11,s12,s1,s2,s8],3,44,6,10,1,2,3273641732821831,35994592448,3393789910986305,47,736⟩,
 ⟨[s11,s12,s1,s2,s8],3,52,6,10,1,2,3898672016733793,40287369280,4028148459116427,47,795⟩,
 ⟨[s11,s12,s1,s2,s8],4,19,8,10,1,2,2018396896233052,26707771472,2132422790548326,54,553⟩,
 ⟨[s11,s12,s1,s2,s8],4,25,8,10,1,2,2461894764324964,29927354096,2582942425281066,54,597⟩,
 ⟨[s11,s12,s1,s2,s8],4,33,8,10,1,2,3086584070217264,34220130928,3216994086694470,54,656⟩,
 ⟨[s11,s12,s1,s2,s8],4,36,8,10,1,2,3330671631645564,35829922240,3464592531443184,54,678⟩,
 ⟨[s11,s12,s1,s2,s9,s8],4,37,8,10,1,2,3411633328582369,36366519344,3546724522820127,54,685⟩,
 ⟨[s11,s12,s1,s2,s10,s8],4,38,8,10,1,2,3471876306858386,36903116448,3608137795536282,54,692⟩,
 ⟨[s11,s12,s1,s2,s10,s8],4,43,6,10,1,2,3893334404884790,39586101968,4035447365763376,54,729⟩,
 ⟨[s11,s12,s1,s2,s3,s8],4,50,6,10,1,2,4361434715337959,43342281696,4511739737297511,54,780⟩,
 ⟨[s11,s12,s1,s2,s8],5,12,8,10,1,2,1908005155368058,27079698368,2036837700544840,62,502⟩,
 ⟨[s11,s12,s1,s2,s8],5,24,8,10,1,2,2895116387125444,33518863616,3038043602538298,62,590⟩,
 ⟨[s11,s12,s1,s2,s13,s8],5,34,8,10,1,2,3788734385872956,38884834656,3943407159815870,62,663⟩
]
theorem nBatch_43_ok : nBatch_43.all NormalEntry.ok = true := by decide +kernel
def nBatch_44 : List NormalEntry := [
 ⟨[s11,s12,s1,s2,s5,s8],5,42,6,10,1,2,4467255126050411,43177611488,4631324346817373,62,722⟩,
 ⟨[s11,s12,s1,s2,s8],6,24,8,10,1,2,3403743796585779,37646970240,3569720860895523,69,590⟩,
 ⟨[s11,s12,s1,s2,s7],2,30,8,10,1,2,1695296466184962,24354126368,1776044764593558,40,634⟩,
 ⟨[s11,s12,s1,s2,s7],2,35,8,10,1,2,1983395879765955,27037111888,2069953036246561,40,670⟩,
 ⟨[s11,s12,s1,s2,s7],2,48,6,10,1,2,2802150161693367,34012874240,2903810349161199,40,766⟩,
 ⟨[s11,s12,s1,s2,s7],2,54,6,10,1,2,3213991782717796,37232456864,3322622599872040,40,810⟩,
 ⟨[s11,s12,s1,s2,s7],3,23,8,10,1,2,1814327826294982,24726053264,1909989310886786,47,582⟩,
 ⟨[s11,s12,s1,s2,s7],3,25,8,10,1,2,1941992039154467,25799247472,2039985589800811,47,597⟩,
 ⟨[s11,s12,s1,s2,s7],3,26,8,10,1,2,2006717638278443,26335844576,2105877221952057,47,604⟩,
 ⟨[s11,s12,s1,s2,s7],3,27,8,10,1,2,2072038933768595,26872441680,2172364550469479,47,612⟩,
 ⟨[s11,s12,s1,s2,s7],3,28,8,10,1,2,2137955925624921,27409038784,2239447575353075,47,619⟩,
 ⟨[s11,s12,s1,s2,s7],3,34,8,10,1,2,2545967722888527,30628621408,2654455570780301,47,663⟩,
 ⟨[s11,s12,s1,s2,s7],3,44,6,10,1,2,3273641732821831,35994592448,3393789910986305,47,736⟩,
 ⟨[s11,s12,s1,s2,s7],3,52,6,10,1,2,3898672016733793,40287369280,4028148459116427,47,795⟩,
 ⟨[s11,s12,s1,s2,s7],4,19,8,10,1,2,2018396896233052,26707771472,2132422790548326,54,553⟩,
 ⟨[s11,s12,s1,s2,s7],4,25,8,10,1,2,2461894764324964,29927354096,2582942425281066,54,597⟩,
 ⟨[s11,s12,s1,s2,s7],4,33,8,10,1,2,3086584070217264,34220130928,3216994086694470,54,656⟩,
 ⟨[s11,s12,s1,s2,s7],4,36,8,10,1,2,3330671631645564,35829922240,3464592531443184,54,678⟩,
 ⟨[s11,s12,s1,s2,s9,s7],4,37,8,10,1,2,3411633328582369,36366519344,3546724522820127,54,685⟩,
 ⟨[s11,s12,s1,s2,s10,s7],4,38,8,10,1,2,3471876306858386,36903116448,3608137795536282,54,692⟩,
 ⟨[s11,s12,s1,s2,s10,s7],4,43,6,10,1,2,3893334404884790,39586101968,4035447365763376,54,729⟩,
 ⟨[s11,s12,s1,s2,s3,s7],4,50,6,10,1,2,4361434715337959,43342281696,4511739737297511,54,780⟩,
 ⟨[s11,s12,s1,s2,s7],5,12,8,10,1,2,1908005155368058,27079698368,2036837700544840,62,502⟩,
 ⟨[s11,s12,s1,s2,s7],5,24,8,10,1,2,2895116387125444,33518863616,3038043602538298,62,590⟩,
 ⟨[s11,s12,s1,s2,s7],5,34,8,10,1,2,3788734385872956,38884834656,3943407159815870,62,663⟩,
 ⟨[s11,s12,s1,s2,s5,s7],5,42,6,10,1,2,4467255126050411,43177611488,4631324346817373,62,722⟩,
 ⟨[s11,s12,s1,s2,s7],6,24,8,10,1,2,3403743796585779,37646970240,3569720860895523,69,590⟩,
 ⟨[s11,s12,s1,s2,s7,s8],2,30,8,10,1,2,1695296466184962,24354126368,1776044764593558,40,634⟩,
 ⟨[s11,s12,s1,s2,s7,s8],2,35,8,10,1,2,1983395879765955,27037111888,2069953036246561,40,670⟩,
 ⟨[s11,s12,s1,s2,s7,s8],2,48,6,10,1,2,2802150161693367,34012874240,2903810349161199,40,766⟩,
 ⟨[s11,s12,s1,s2,s7,s8],2,54,6,10,1,2,3213991782717796,37232456864,3322622599872040,40,810⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,23,8,10,1,2,1814327826294982,24726053264,1909989310886786,47,582⟩
]
theorem nBatch_44_ok : nBatch_44.all NormalEntry.ok = true := by decide +kernel
def nBatch_45 : List NormalEntry := [
 ⟨[s11,s12,s1,s2,s7,s8],3,25,8,10,1,2,1941992039154467,25799247472,2039985589800811,47,597⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,26,8,10,1,2,2006717638278443,26335844576,2105877221952057,47,604⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,27,8,10,1,2,2072038933768595,26872441680,2172364550469479,47,612⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,28,8,10,1,2,2137955925624921,27409038784,2239447575353075,47,619⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,34,8,10,1,2,2545967722888527,30628621408,2654455570780301,47,663⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,44,6,10,1,2,3273641732821831,35994592448,3393789910986305,47,736⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,52,6,10,1,2,3898672016733793,40287369280,4028148459116427,47,795⟩,
 ⟨[s11,s12,s1,s2,s7,s8],4,19,8,10,1,2,2018396896233052,26707771472,2132422790548326,54,553⟩,
 ⟨[s11,s12,s1,s2,s7,s8],4,25,8,10,1,2,2461894764324964,29927354096,2582942425281066,54,597⟩,
 ⟨[s11,s12,s1,s2,s7,s8],4,33,8,10,1,2,3086584070217264,34220130928,3216994086694470,54,656⟩,
 ⟨[s11,s12,s1,s2,s7,s8],4,36,8,10,1,2,3330671631645564,35829922240,3464592531443184,54,678⟩,
 ⟨[s11,s12,s1,s2,s9,s7,s8],4,37,8,10,1,2,3411633328582369,36366519344,3546724522820127,54,685⟩,
 ⟨[s11,s12,s1,s2,s10,s7,s8],4,38,8,10,1,2,3471876306858386,36903116448,3608137795536282,54,692⟩,
 ⟨[s11,s12,s1,s2,s10,s7,s8],4,43,6,10,1,2,3893334404884790,39586101968,4035447365763376,54,729⟩,
 ⟨[s11,s12,s1,s2,s3,s7,s8],4,50,6,10,1,2,4361434715337959,43342281696,4511739737297511,54,780⟩,
 ⟨[s11,s12,s1,s2,s7,s8],5,12,8,10,1,2,1908005155368058,27079698368,2036837700544840,62,502⟩,
 ⟨[s11,s12,s1,s2,s7,s8],5,24,8,10,1,2,2895116387125444,33518863616,3038043602538298,62,590⟩,
 ⟨[s11,s12,s1,s2,s7,s8],5,34,8,10,1,2,3788734385872956,38884834656,3943407159815870,62,663⟩,
 ⟨[s11,s12,s1,s2,s5,s7,s8],5,42,6,10,1,2,4467255126050411,43177611488,4631324346817373,62,722⟩,
 ⟨[s11,s12,s1,s2,s7,s8],6,24,8,10,1,2,3403743796585779,37646970240,3569720860895523,69,590⟩,
 ⟨[s6,s12,s1,s2],2,15,8,10,1,2,497606472847978,7103522750,551477835159768,60,1131⟩,
 ⟨[s6,s12,s1,s2],2,24,8,10,1,2,695775728115671,8528032400,758623050519289,60,1231⟩,
 ⟨[s6,s12,s1,s2],3,15,8,10,1,2,749144937240309,9468192750,822535935157644,71,1131⟩,
 ⟨[s6,s12,s1,s2],3,19,8,10,1,2,857127716056011,10101308150,934525075221186,71,1175⟩,
 ⟨[s6,s12,s1,s2],4,14,8,10,1,2,968942327823836,11674583900,1060847109621888,82,1120⟩,
 ⟨[s6,s12,s1,s2],4,15,8,10,1,2,1000683502805213,11832862750,1093594136328093,82,1131⟩,
 ⟨[s6,s12,s1,s2],5,9,8,10,1,2,1037112509478215,13247859650,1143482099780464,93,1064⟩,
 ⟨[s6,s12,s1,s2],6,8,8,10,1,2,1217085516660631,15454250800,1341934799540653,104,1053⟩,
 ⟨[s6,s12,s1,s2],2,30,8,10,1,2,835627170372977,9477705500,904458466171147,60,1298⟩,
 ⟨[s6,s12,s1,s2],2,48,6,10,1,2,1292366897380129,12326724800,1379150113361955,60,1497⟩,
 ⟨[s6,s12,s1,s2],2,54,6,10,1,2,1456983803399964,13276397900,1549750992776342,60,1564⟩,
 ⟨[s6,s12,s1,s2],3,23,8,10,1,2,967861989755655,10734423550,1049265710168670,71,1220⟩
]
theorem nBatch_45_ok : nBatch_45.all NormalEntry.ok = true := by decide +kernel
def nBatch_46 : List NormalEntry := [
 ⟨[s6,s12,s1,s2],3,25,8,10,1,2,1024260959802772,11050981250,1107667860839707,71,1242⟩,
 ⟨[s6,s12,s1,s2],3,26,8,10,1,2,1052718374897106,11209260100,1137126866246001,71,1253⟩,
 ⟨[s6,s12,s1,s2],3,27,8,10,1,2,1081347758339240,11367538950,1166757840000095,71,1264⟩,
 ⟨[s6,s12,s1,s2],3,28,8,10,1,2,1110149110129175,11525817800,1196560782101990,71,1275⟩,
 ⟨[s6,s12,s1,s2],3,44,6,10,1,2,1594358301304543,14058279400,1696795418268718,71,1453⟩,
 ⟨[s6,s12,s1,s2],3,52,6,10,1,2,1852968181956570,15324510200,1963418021416425,71,1542⟩,
 ⟨[s6,s12,s1,s2],4,19,8,10,1,2,1130293515875036,12465978150,1227227556297228,82,1175⟩,
 ⟨[s6,s12,s1,s2],4,25,8,10,1,2,1329867614183535,13415651250,1432836764954695,82,1242⟩,
 ⟨[s6,s12,s1,s2],4,36,6,10,1,2,1711802808076313,15156718600,1825836327820581,82,1364⟩,
 ⟨[s6,s12,s1,s2],4,37,6,10,1,2,1747557544779431,15314997450,1862596916248527,82,1375⟩,
 ⟨[s6,s12,s1,s2],4,43,6,10,1,2,1965697016709547,16264670550,2086771498527611,82,1442⟩,
 ⟨[s6,s12,s1,s2,s3],4,50,6,10,1,2,2569387813583055,21228221500,2697507113073915,82,1387⟩,
 ⟨[s6,s12,s1,s2],5,12,8,10,1,2,1143473697198581,13722696200,1252873626913918,93,1098⟩,
 ⟨[s6,s12,s1,s2],5,24,8,10,1,2,1596375251254867,15622042400,1717896538622556,93,1231⟩,
 ⟨[s6,s12,s1,s2],5,34,6,10,1,2,1995047018886095,17204830900,2126669437630744,93,1342⟩,
 ⟨[s6,s12,s1,s2,s5],5,42,6,10,1,2,2662238261382363,21709764860,2801944823931740,93,1393⟩,
 ⟨[s6,s12,s1,s2],6,24,8,10,1,2,1896575294646413,17986712400,2037654570335459,104,1231⟩,
 ⟨[s6,s12,s1,s2,s8],2,15,8,10,1,2,856854753027481,13856196680,910732868013201,40,524⟩,
 ⟨[s6,s12,s1,s2,s8],2,24,8,10,1,2,1286078169755598,17969734880,1348934933861696,40,590⟩,
 ⟨[s6,s12,s1,s2,s8],3,15,8,10,1,2,1237562760908144,17356346520,1310961646979249,47,524⟩,
 ⟨[s6,s12,s1,s2,s8],3,19,8,10,1,2,1466178860001098,19184585720,1543585302443843,47,553⟩,
 ⟨[s6,s12,s1,s2,s8],4,14,8,10,1,2,1551885735868231,20399436560,1643799242518943,54,517⟩,
 ⟨[s6,s12,s1,s2,s8],4,15,8,10,1,2,1618270869961380,20856496360,1711190527117870,54,524⟩,
 ⟨[s6,s12,s1,s2,s8],5,9,8,10,1,2,1549091743416066,21614287400,1655469700146065,62,480⟩,
 ⟨[s6,s12,s1,s2,s8],6,8,8,10,1,2,1782058256638961,24657377440,1906916742645623,69,473⟩,
 ⟨[s6,s12,s1,s2,s8],2,30,8,10,1,2,1598116379128877,20712093680,1666958909315227,40,634⟩,
 ⟨[s6,s12,s1,s2,s8],2,48,6,10,1,2,2658539297413920,28939170080,2745339125841026,40,766⟩,
 ⟨[s6,s12,s1,s2,s8],2,54,6,10,1,2,3053424975628928,31681528880,3146210570136286,40,810⟩,
 ⟨[s6,s12,s1,s2,s8],3,23,8,10,1,2,1704000009407709,21012824920,1785414008222094,47,582⟩,
 ⟨[s6,s12,s1,s2,s8],3,25,8,10,1,2,1826362529918579,21926944520,1909780306918784,47,597⟩,
 ⟨[s6,s12,s1,s2,s8],3,26,8,10,1,2,1888406711871611,22384004320,1972826377964726,47,604⟩,
 ⟨[s6,s12,s1,s2,s8],3,27,8,10,1,2,1951026209127977,22841064120,2036447764314002,47,612⟩
]
theorem nBatch_46_ok : nBatch_46.all NormalEntry.ok = true := by decide +kernel
def nBatch_47 : List NormalEntry := [
 ⟨[s6,s12,s1,s2,s8],3,28,8,10,1,2,2014221021687677,23298123920,2100644465966612,47,619⟩,
 ⟨[s6,s12,s1,s2,s8],3,44,6,10,1,2,3103581045066066,30611080720,3206034714831561,47,736⟩,
 ⟨[s6,s12,s1,s2,s8],3,52,6,10,1,2,3703487674397899,34267559120,3813956456906674,47,795⟩,
 ⟨[s6,s12,s1,s2,s8],4,19,8,10,1,2,1890490251626900,22684735560,1987434510806502,54,553⟩,
 ⟨[s6,s12,s1,s2,s8],4,25,8,10,1,2,2316078852109230,25427094360,2419060014323500,54,597⟩,
 ⟨[s6,s12,s1,s2,s8],4,36,6,10,1,2,3150086820274338,30454752160,3264135638052166,54,678⟩,
 ⟨[s6,s12,s1,s2,s9,s8],4,37,6,10,1,2,3227766976804400,30911811960,3342821945088006,54,685⟩,
 ⟨[s6,s12,s1,s2,s10,s8],4,38,6,10,1,2,3284708013531861,31368871760,3400769132321245,54,692⟩,
 ⟨[s6,s12,s1,s2,s10,s8],4,43,6,10,1,2,3689352197231443,33654170760,3810444068549717,54,729⟩,
 ⟨[s6,s12,s1,s2,s3,s8],4,50,6,10,1,2,4133053846995182,36853589360,4261188771853902,54,780⟩,
 ⟨[s6,s12,s1,s2,s8],5,12,8,10,1,2,1771026674403070,22985466800,1880435866889007,62,502⟩,
 ⟨[s6,s12,s1,s2,s8],5,24,8,10,1,2,2722524644221124,28470184400,2844058779730813,62,590⟩,
 ⟨[s6,s12,s1,s2,s13,s8],5,34,6,10,1,2,3581061657270880,33040782400,3712699911967029,62,663⟩,
 ⟨[s6,s12,s1,s2,s5,s8],5,42,6,10,1,2,4229075717435275,36697260800,4368797267480592,62,722⟩,
 ⟨[s6,s12,s1,s2,s8],6,24,8,10,1,2,3201340338054780,31970334240,3342433597365666,69,590⟩,
 ⟨[s6,s12,s1,s2,s7],2,15,8,10,1,2,856854753027481,13856196680,910732868013201,40,524⟩,
 ⟨[s6,s12,s1,s2,s7],2,24,8,10,1,2,1286078169755598,17969734880,1348934933861696,40,590⟩,
 ⟨[s6,s12,s1,s2,s7],3,15,8,10,1,2,1237562760908144,17356346520,1310961646979249,47,524⟩,
 ⟨[s6,s12,s1,s2,s7],3,19,8,10,1,2,1466178860001098,19184585720,1543585302443843,47,553⟩,
 ⟨[s6,s12,s1,s2,s7],4,14,8,10,1,2,1551885735868231,20399436560,1643799242518943,54,517⟩,
 ⟨[s6,s12,s1,s2,s7],4,15,8,10,1,2,1618270869961380,20856496360,1711190527117870,54,524⟩,
 ⟨[s6,s12,s1,s2,s7],5,9,8,10,1,2,1549091743416066,21614287400,1655469700146065,62,480⟩,
 ⟨[s6,s12,s1,s2,s7],6,8,8,10,1,2,1782058256638961,24657377440,1906916742645623,69,473⟩,
 ⟨[s6,s12,s1,s2,s7],2,30,8,10,1,2,1598116379128877,20712093680,1666958909315227,40,634⟩,
 ⟨[s6,s12,s1,s2,s7],2,48,6,10,1,2,2658539297413920,28939170080,2745339125841026,40,766⟩,
 ⟨[s6,s12,s1,s2,s7],2,54,6,10,1,2,3053424975628928,31681528880,3146210570136286,40,810⟩,
 ⟨[s6,s12,s1,s2,s7],3,23,8,10,1,2,1704000009407709,21012824920,1785414008222094,47,582⟩,
 ⟨[s6,s12,s1,s2,s7],3,25,8,10,1,2,1826362529918579,21926944520,1909780306918784,47,597⟩,
 ⟨[s6,s12,s1,s2,s7],3,26,8,10,1,2,1888406711871611,22384004320,1972826377964726,47,604⟩,
 ⟨[s6,s12,s1,s2,s7],3,27,8,10,1,2,1951026209127977,22841064120,2036447764314002,47,612⟩,
 ⟨[s6,s12,s1,s2,s7],3,28,8,10,1,2,2014221021687677,23298123920,2100644465966612,47,619⟩,
 ⟨[s6,s12,s1,s2,s7],3,44,6,10,1,2,3103581045066066,30611080720,3206034714831561,47,736⟩
]
theorem nBatch_47_ok : nBatch_47.all NormalEntry.ok = true := by decide +kernel
def nBatch_48 : List NormalEntry := [
 ⟨[s6,s12,s1,s2,s7],3,52,6,10,1,2,3703487674397899,34267559120,3813956456906674,47,795⟩,
 ⟨[s6,s12,s1,s2,s7],4,19,8,10,1,2,1890490251626900,22684735560,1987434510806502,54,553⟩,
 ⟨[s6,s12,s1,s2,s7],4,25,8,10,1,2,2316078852109230,25427094360,2419060014323500,54,597⟩,
 ⟨[s6,s12,s1,s2,s7],4,36,6,10,1,2,3150086820274338,30454752160,3264135638052166,54,678⟩,
 ⟨[s6,s12,s1,s2,s9,s7],4,37,6,10,1,2,3227766976804400,30911811960,3342821945088006,54,685⟩,
 ⟨[s6,s12,s1,s2,s10,s7],4,38,6,10,1,2,3284708013531861,31368871760,3400769132321245,54,692⟩,
 ⟨[s6,s12,s1,s2,s10,s7],4,43,6,10,1,2,3689352197231443,33654170760,3810444068549717,54,729⟩,
 ⟨[s6,s12,s1,s2,s3,s7],4,50,6,10,1,2,4133053846995182,36853589360,4261188771853902,54,780⟩,
 ⟨[s6,s12,s1,s2,s7],5,12,8,10,1,2,1771026674403070,22985466800,1880435866889007,62,502⟩,
 ⟨[s6,s12,s1,s2,s7],5,24,8,10,1,2,2722524644221124,28470184400,2844058779730813,62,590⟩,
 ⟨[s6,s12,s1,s2,s7],5,34,6,10,1,2,3581061657270880,33040782400,3712699911967029,62,663⟩,
 ⟨[s6,s12,s1,s2,s5,s7],5,42,6,10,1,2,4229075717435275,36697260800,4368797267480592,62,722⟩,
 ⟨[s6,s12,s1,s2,s7],6,24,8,10,1,2,3201340338054780,31970334240,3342433597365666,69,590⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,15,8,10,1,2,856854753027481,13856196680,910732868013201,40,524⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,24,8,10,1,2,1286078169755598,17969734880,1348934933861696,40,590⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,15,8,10,1,2,1237562760908144,17356346520,1310961646979249,47,524⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,19,8,10,1,2,1466178860001098,19184585720,1543585302443843,47,553⟩,
 ⟨[s6,s12,s1,s2,s7,s8],4,14,8,10,1,2,1551885735868231,20399436560,1643799242518943,54,517⟩,
 ⟨[s6,s12,s1,s2,s7,s8],4,15,8,10,1,2,1618270869961380,20856496360,1711190527117870,54,524⟩,
 ⟨[s6,s12,s1,s2,s7,s8],5,9,8,10,1,2,1549091743416066,21614287400,1655469700146065,62,480⟩,
 ⟨[s6,s12,s1,s2,s7,s8],6,8,8,10,1,2,1782058256638961,24657377440,1906916742645623,69,473⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,30,8,10,1,2,1598116379128877,20712093680,1666958909315227,40,634⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,48,6,10,1,2,2658539297413920,28939170080,2745339125841026,40,766⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,54,6,10,1,2,3053424975628928,31681528880,3146210570136286,40,810⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,23,8,10,1,2,1704000009407709,21012824920,1785414008222094,47,582⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,25,8,10,1,2,1826362529918579,21926944520,1909780306918784,47,597⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,26,8,10,1,2,1888406711871611,22384004320,1972826377964726,47,604⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,27,8,10,1,2,1951026209127977,22841064120,2036447764314002,47,612⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,28,8,10,1,2,2014221021687677,23298123920,2100644465966612,47,619⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,44,6,10,1,2,3103581045066066,30611080720,3206034714831561,47,736⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,52,6,10,1,2,3703487674397899,34267559120,3813956456906674,47,795⟩,
 ⟨[s6,s12,s1,s2,s7,s8],4,19,8,10,1,2,1890490251626900,22684735560,1987434510806502,54,553⟩
]
theorem nBatch_48_ok : nBatch_48.all NormalEntry.ok = true := by decide +kernel
def nBatch_49 : List NormalEntry := [
 ⟨[s6,s12,s1,s2,s7,s8],4,25,8,10,1,2,2316078852109230,25427094360,2419060014323500,54,597⟩,
 ⟨[s6,s12,s1,s2,s7,s8],4,36,6,10,1,2,3150086820274338,30454752160,3264135638052166,54,678⟩,
 ⟨[s6,s12,s1,s2,s9,s7,s8],4,37,6,10,1,2,3227766976804400,30911811960,3342821945088006,54,685⟩,
 ⟨[s6,s12,s1,s2,s10,s7,s8],4,38,6,10,1,2,3284708013531861,31368871760,3400769132321245,54,692⟩,
 ⟨[s6,s12,s1,s2,s10,s7,s8],4,43,6,10,1,2,3689352197231443,33654170760,3810444068549717,54,729⟩,
 ⟨[s6,s12,s1,s2,s3,s7,s8],4,50,6,10,1,2,4133053846995182,36853589360,4261188771853902,54,780⟩,
 ⟨[s6,s12,s1,s2,s7,s8],5,12,8,10,1,2,1771026674403070,22985466800,1880435866889007,62,502⟩,
 ⟨[s6,s12,s1,s2,s7,s8],5,24,8,10,1,2,2722524644221124,28470184400,2844058779730813,62,590⟩,
 ⟨[s6,s12,s1,s2,s7,s8],5,34,6,10,1,2,3581061657270880,33040782400,3712699911967029,62,663⟩,
 ⟨[s6,s12,s1,s2,s5,s7,s8],5,42,6,10,1,2,4229075717435275,36697260800,4368797267480592,62,722⟩,
 ⟨[s6,s12,s1,s2,s7,s8],6,24,8,10,1,2,3201340338054780,31970334240,3342433597365666,69,590⟩,
 ⟨[s14,s15,s1,s2],2,15,8,10,1,1,748379757414194,11146270700,832815884936216,60,1131⟩,
 ⟨[s14,s15,s1,s2],2,24,8,10,1,1,1019451798038214,13357269920,1117716290739318,60,1231⟩,
 ⟨[s14,s15,s1,s2],3,15,8,10,1,1,1104826851124653,14876906700,1220021325951193,71,1131⟩,
 ⟨[s14,s15,s1,s2],3,19,8,10,1,1,1249963376489391,15859573020,1371320837046995,71,1175⟩,
 ⟨[s14,s15,s1,s2],4,14,8,10,1,1,1418825189771167,18361876120,1563233004056591,82,1120⟩,
 ⟨[s14,s15,s1,s2],4,15,8,10,1,1,1461274323015561,18607542700,1607227145146619,82,1131⟩,
 ⟨[s14,s15,s1,s2],5,9,8,10,1,1,1526037237883543,20864179220,1693452791768107,93,1064⟩,
 ⟨[s14,s15,s1,s2],6,8,8,10,1,1,1787498532302295,24349148640,1984093334342799,104,1053⟩,
 ⟨[s14,s15,s1,s2],2,30,8,10,1,1,1211860086962535,14831269400,1319343489783027,60,1298⟩,
 ⟨[s14,s15,s1,s2],2,35,8,10,1,1,1378833324785297,16059602300,1493999152705279,60,1353⟩,
 ⟨[s14,s15,s1,s2],2,41,8,10,1,1,1587022760319850,17533601780,1711407498359220,60,1420⟩,
 ⟨[s14,s15,s1,s2],2,48,8,10,1,1,1840694740429740,19253267840,1975834873608396,60,1497⟩,
 ⟨[s14,s15,s1,s2],2,54,8,10,1,1,2067371539556185,20727267320,2211730582854229,60,1564⟩,
 ⟨[s14,s15,s1,s2],3,23,8,10,1,1,1398777189342641,16842239340,1526297635631309,71,1220⟩,
 ⟨[s14,s15,s1,s2],3,25,8,10,1,1,1474683503622253,17333572500,1605285442776453,71,1242⟩,
 ⟨[s14,s15,s1,s2],3,26,8,10,1,1,1513229904424174,17579239080,1645372590011140,71,1253⟩,
 ⟨[s14,s15,s1,s2],3,27,8,10,1,1,1552013322101570,17824905660,1685696754121302,71,1264⟩,
 ⟨[s14,s15,s1,s2],3,28,8,10,1,1,1591033756654438,18070572240,1726257935106936,71,1275⟩,
 ⟨[s14,s15,s1,s2],3,34,8,10,1,1,1830133813848306,19544571720,1974602470897400,71,1342⟩,
 ⟨[s14,s15,s1,s2],3,39,8,10,1,1,2035901795607726,20772904620,2188074184820650,71,1397⟩,
 ⟨[s14,s15,s1,s2],3,42,8,10,1,1,2162206807255623,21509904360,2319001435766845,71,1431⟩
]
theorem nBatch_49_ok : nBatch_49.all NormalEntry.ok = true := by decide +kernel
def nBatch_50 : List NormalEntry := [
 ⟨[s14,s15,s1,s2],3,44,8,10,1,1,2247595200489258,22001237520,2407471321866012,71,1453⟩,
 ⟨[s14,s15,s1,s2],3,52,8,10,1,1,2598629548381448,23966570160,2770831641220330,71,1542⟩,
 ⟨[s14,s15,s1,s2],4,19,8,10,1,1,1633369211590244,19590209020,1785502065103838,82,1175⟩,
 ⟨[s14,s15,s1,s2],4,25,8,10,1,1,1898555090654418,21064208500,2059957991241816,82,1242⟩,
 ⟨[s14,s15,s1,s2],4,33,8,10,1,1,2268049861665597,23029541140,2441812825018067,82,1331⟩,
 ⟨[s14,s15,s1,s2],4,36,8,10,1,1,2410521213958228,23766540880,2588919200847600,82,1364⟩,
 ⟨[s14,s15,s1,s2],4,37,8,10,1,1,2458485680352339,24012207460,2638428675087345,82,1375⟩,
 ⟨[s14,s15,s1,s2],4,43,8,10,1,1,2751249944298777,25486206940,2940462986107587,82,1442⟩,
 ⟨[s14,s15,s1,s2,s3],4,50,8,10,1,1,3444963555910094,33288682200,3644997735447542,82,1387⟩,
 ⟨[s14,s15,s1,s2],5,12,8,10,1,1,1670845439862667,21601178960,1842908801522737,93,1098⟩,
 ⟨[s14,s15,s1,s2],5,24,8,10,1,1,2270763160497675,24549177920,2461417753259769,93,1231⟩,
 ⟨[s14,s15,s1,s2],5,34,8,10,1,1,2800473205416343,27005843720,3006620490763457,93,1342⟩,
 ⟨[s14,s15,s1,s2,s5],5,42,8,10,1,1,3577362650302535,34080736088,3795909199277393,93,1393⟩,
 ⟨[s14,s15,s1,s2],6,24,8,10,1,1,2687867704345061,28279813920,2909318997127485,104,1231⟩,
 ⟨[s14,s15,s1,s2,s8],2,30,8,10,1,1,1974349295718435,32497028384,2081850364297911,40,634⟩,
 ⟨[s14,s15,s1,s2,s8],2,35,8,10,1,1,2295903519055992,36072522224,2411089359895898,40,670⟩,
 ⟨[s14,s15,s1,s2,s8],2,41,8,10,1,1,2702900581597915,40363114832,2827308149150337,40,714⟩,
 ⟨[s14,s15,s1,s2,s8],2,48,8,10,1,1,3206867140463531,45368806208,3342033389180555,40,766⟩,
 ⟨[s14,s15,s1,s2,s8],2,54,8,10,1,1,3663812711785149,49659398816,3808200687214689,40,810⟩,
 ⟨[s14,s15,s1,s2,s8],3,23,8,10,1,1,2134915208994695,33013369680,2262451826413703,47,582⟩,
 ⟨[s14,s15,s1,s2,s8],3,25,8,10,1,1,2276785073738060,34443567216,2407404122886976,47,597⟩,
 ⟨[s14,s15,s1,s2,s8],3,26,8,10,1,1,2348918241398679,35158665984,2481078506412549,47,604⟩,
 ⟨[s14,s15,s1,s2,s8],3,27,8,10,1,1,2421691772890306,35873764752,2555393253769130,47,612⟩,
 ⟨[s14,s15,s1,s2,s8],3,28,8,10,1,1,2495105668212940,36588863520,2630348364956718,47,619⟩,
 ⟨[s14,s15,s1,s2,s8],3,34,8,10,1,1,2949036902705759,40879456128,3093526894639261,47,663⟩,
 ⟨[s14,s15,s1,s2,s8],3,39,8,10,1,1,3344922872384806,44454949968,3497118943643078,47,700⟩,
 ⟨[s14,s15,s1,s2,s8],3,42,8,10,1,1,3590138869714888,46600246272,3746958588568022,47,722⟩,
 ⟨[s14,s15,s1,s2,s8],3,44,8,10,1,1,3756817944250781,48030443808,3916720094833823,47,736⟩,
 ⟨[s14,s15,s1,s2,s8],3,52,8,10,1,1,4449149040822777,53751233952,4621380918325451,47,795⟩,
 ⟨[s14,s15,s1,s2,s8],4,19,8,10,1,1,2393565947342107,35675007280,2545714885653961,54,553⟩,
 ⟨[s14,s15,s1,s2,s8],4,25,8,10,1,1,2884766328580113,39965599888,3046188130558899,54,597⟩,
 ⟨[s14,s15,s1,s2,s8],4,33,8,10,1,1,3578201101591251,45686390032,3751986721792613,54,656⟩
]
theorem nBatch_50_ok : nBatch_50.all NormalEntry.ok = true := by decide +kernel
def nBatch_51 : List NormalEntry := [
 ⟨[s14,s15,s1,s2,s8],4,36,8,10,1,1,3848805226156252,47831686336,4027227278191080,54,678⟩,
 ⟨[s14,s15,s1,s2,s9,s8],4,37,8,10,1,1,3938695112377308,48546785104,4118662641689958,54,685⟩,
 ⟨[s14,s15,s1,s2,s10,s8],4,38,8,10,1,1,4007910947268528,49261883872,4189423953859000,54,692⟩,
 ⟨[s14,s15,s1,s2,s10,s8],4,43,8,10,1,1,4474905124820673,52837377712,4664145517800255,54,729⟩,
 ⟨[s14,s15,s1,s2,s3,s8],4,50,8,10,1,1,5008629589322221,57843069088,5208688323246557,54,780⟩,
 ⟨[s14,s15,s1,s2,s8],5,12,8,10,1,1,2298398417067156,36191348576,2470476368896842,62,502⟩,
 ⟨[s14,s15,s1,s2,s8],5,24,8,10,1,1,3396912553463932,44772533792,3587587369581898,62,590⟩,
 ⟨[s14,s15,s1,s2,s13,s8],5,34,8,10,1,1,4386487843801128,51923521472,4592660046825994,62,663⟩,
 ⟨[s14,s15,s1,s2,s5,s8],5,42,8,10,1,1,5144200106355446,57644311616,5362770218905832,62,722⟩,
 ⟨[s14,s15,s1,s2,s8],6,24,8,10,1,1,3992632747753428,50294566464,4214106055288396,69,590⟩,
 ⟨[s14,s15,s1,s2,s7],2,30,8,10,1,1,1974349295718435,32497028384,2081850364297911,40,634⟩,
 ⟨[s14,s15,s1,s2,s7],2,35,8,10,1,1,2295903519055992,36072522224,2411089359895898,40,670⟩,
 ⟨[s14,s15,s1,s2,s7],2,41,8,10,1,1,2702900581597915,40363114832,2827308149150337,40,714⟩,
 ⟨[s14,s15,s1,s2,s7],2,48,8,10,1,1,3206867140463531,45368806208,3342033389180555,40,766⟩,
 ⟨[s14,s15,s1,s2,s7],2,54,8,10,1,1,3663812711785149,49659398816,3808200687214689,40,810⟩,
 ⟨[s14,s15,s1,s2,s7],3,23,8,10,1,1,2134915208994695,33013369680,2262451826413703,47,582⟩,
 ⟨[s14,s15,s1,s2,s7],3,25,8,10,1,1,2276785073738060,34443567216,2407404122886976,47,597⟩,
 ⟨[s14,s15,s1,s2,s7],3,26,8,10,1,1,2348918241398679,35158665984,2481078506412549,47,604⟩,
 ⟨[s14,s15,s1,s2,s7],3,27,8,10,1,1,2421691772890306,35873764752,2555393253769130,47,612⟩,
 ⟨[s14,s15,s1,s2,s7],3,28,8,10,1,1,2495105668212940,36588863520,2630348364956718,47,619⟩,
 ⟨[s14,s15,s1,s2,s7],3,34,8,10,1,1,2949036902705759,40879456128,3093526894639261,47,663⟩,
 ⟨[s14,s15,s1,s2,s7],3,39,8,10,1,1,3344922872384806,44454949968,3497118943643078,47,700⟩,
 ⟨[s14,s15,s1,s2,s7],3,42,8,10,1,1,3590138869714888,46600246272,3746958588568022,47,722⟩,
 ⟨[s14,s15,s1,s2,s7],3,44,8,10,1,1,3756817944250781,48030443808,3916720094833823,47,736⟩,
 ⟨[s14,s15,s1,s2,s7],3,52,8,10,1,1,4449149040822777,53751233952,4621380918325451,47,795⟩,
 ⟨[s14,s15,s1,s2,s7],4,19,8,10,1,1,2393565947342107,35675007280,2545714885653961,54,553⟩,
 ⟨[s14,s15,s1,s2,s7],4,25,8,10,1,1,2884766328580113,39965599888,3046188130558899,54,597⟩,
 ⟨[s14,s15,s1,s2,s7],4,33,8,10,1,1,3578201101591251,45686390032,3751986721792613,54,656⟩,
 ⟨[s14,s15,s1,s2,s7],4,36,8,10,1,1,3848805226156252,47831686336,4027227278191080,54,678⟩,
 ⟨[s14,s15,s1,s2,s9,s7],4,37,8,10,1,1,3938695112377308,48546785104,4118662641689958,54,685⟩,
 ⟨[s14,s15,s1,s2,s10,s7],4,38,8,10,1,1,4007910947268528,49261883872,4189423953859000,54,692⟩,
 ⟨[s14,s15,s1,s2,s10,s7],4,43,8,10,1,1,4474905124820673,52837377712,4664145517800255,54,729⟩
]
theorem nBatch_51_ok : nBatch_51.all NormalEntry.ok = true := by decide +kernel
def nBatch_52 : List NormalEntry := [
 ⟨[s14,s15,s1,s2,s3,s7],4,50,8,10,1,1,5008629589322221,57843069088,5208688323246557,54,780⟩,
 ⟨[s14,s15,s1,s2,s7],5,12,8,10,1,1,2298398417067156,36191348576,2470476368896842,62,502⟩,
 ⟨[s14,s15,s1,s2,s7],5,24,8,10,1,1,3396912553463932,44772533792,3587587369581898,62,590⟩,
 ⟨[s14,s15,s1,s2,s7],5,34,8,10,1,1,4386487843801128,51923521472,4592660046825994,62,663⟩,
 ⟨[s14,s15,s1,s2,s5,s7],5,42,8,10,1,1,5144200106355446,57644311616,5362770218905832,62,722⟩,
 ⟨[s14,s15,s1,s2,s7],6,24,8,10,1,1,3992632747753428,50294566464,4214106055288396,69,590⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,30,8,10,1,1,1974349295718435,32497028384,2081850364297911,40,634⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,35,8,10,1,1,2295903519055992,36072522224,2411089359895898,40,670⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,41,8,10,1,1,2702900581597915,40363114832,2827308149150337,40,714⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,48,8,10,1,1,3206867140463531,45368806208,3342033389180555,40,766⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,54,8,10,1,1,3663812711785149,49659398816,3808200687214689,40,810⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,23,8,10,1,1,2134915208994695,33013369680,2262451826413703,47,582⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,25,8,10,1,1,2276785073738060,34443567216,2407404122886976,47,597⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,26,8,10,1,1,2348918241398679,35158665984,2481078506412549,47,604⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,27,8,10,1,1,2421691772890306,35873764752,2555393253769130,47,612⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,28,8,10,1,1,2495105668212940,36588863520,2630348364956718,47,619⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,34,8,10,1,1,2949036902705759,40879456128,3093526894639261,47,663⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,39,8,10,1,1,3344922872384806,44454949968,3497118943643078,47,700⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,42,8,10,1,1,3590138869714888,46600246272,3746958588568022,47,722⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,44,8,10,1,1,3756817944250781,48030443808,3916720094833823,47,736⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,52,8,10,1,1,4449149040822777,53751233952,4621380918325451,47,795⟩,
 ⟨[s14,s15,s1,s2,s7,s8],4,19,8,10,1,1,2393565947342107,35675007280,2545714885653961,54,553⟩,
 ⟨[s14,s15,s1,s2,s7,s8],4,25,8,10,1,1,2884766328580113,39965599888,3046188130558899,54,597⟩,
 ⟨[s14,s15,s1,s2,s7,s8],4,33,8,10,1,1,3578201101591251,45686390032,3751986721792613,54,656⟩,
 ⟨[s14,s15,s1,s2,s7,s8],4,36,8,10,1,1,3848805226156252,47831686336,4027227278191080,54,678⟩,
 ⟨[s14,s15,s1,s2,s9,s7,s8],4,37,8,10,1,1,3938695112377308,48546785104,4118662641689958,54,685⟩,
 ⟨[s14,s15,s1,s2,s10,s7,s8],4,38,8,10,1,1,4007910947268528,49261883872,4189423953859000,54,692⟩,
 ⟨[s14,s15,s1,s2,s10,s7,s8],4,43,8,10,1,1,4474905124820673,52837377712,4664145517800255,54,729⟩,
 ⟨[s14,s15,s1,s2,s3,s7,s8],4,50,8,10,1,1,5008629589322221,57843069088,5208688323246557,54,780⟩,
 ⟨[s14,s15,s1,s2,s7,s8],5,12,8,10,1,1,2298398417067156,36191348576,2470476368896842,62,502⟩,
 ⟨[s14,s15,s1,s2,s7,s8],5,24,8,10,1,1,3396912553463932,44772533792,3587587369581898,62,590⟩,
 ⟨[s14,s15,s1,s2,s7,s8],5,34,8,10,1,1,4386487843801128,51923521472,4592660046825994,62,663⟩
]
theorem nBatch_52_ok : nBatch_52.all NormalEntry.ok = true := by decide +kernel
def nBatch_53 : List NormalEntry := [
 ⟨[s14,s15,s1,s2,s5,s7,s8],5,42,8,10,1,1,5144200106355446,57644311616,5362770218905832,62,722⟩,
 ⟨[s14,s15,s1,s2,s7,s8],6,24,8,10,1,1,3992632747753428,50294566464,4214106055288396,69,590⟩,
 ⟨[s6,s15,s1,s2],2,15,8,10,1,2,489045966111265,7103522750,542917328423055,60,1131⟩,
 ⟨[s6,s15,s1,s2],2,24,8,10,1,2,679605568762254,8528032400,742452891165872,60,1231⟩,
 ⟨[s6,s15,s1,s2],3,15,8,10,1,2,732103193033002,9468192750,805494190950337,71,1131⟩,
 ⟨[s6,s15,s1,s2],3,19,8,10,1,2,836011213466567,10101308150,913408572631742,71,1175⟩,
 ⟨[s6,s15,s1,s2],4,14,8,10,1,2,944457917266891,11674583900,1036362699064943,82,1120⟩,
 ⟨[s6,s15,s1,s2],4,15,8,10,1,2,975160549094676,11832862750,1068071182617556,82,1131⟩,
 ⟨[s6,s15,s1,s2],5,9,8,10,1,2,1006935208746118,13247859650,1113304799048367,93,1064⟩,
 ⟨[s6,s15,s1,s2],6,8,8,10,1,2,1179556278462936,15454250800,1304405561342958,104,1053⟩,
 ⟨[s6,s15,s1,s2],2,30,8,10,1,2,813441142741470,9477705500,882272438539640,60,1298⟩,
 ⟨[s6,s15,s1,s2],2,35,8,10,1,2,934846768404794,10269099750,1008664708698424,60,1353⟩,
 ⟨[s6,s15,s1,s2],3,23,8,10,1,2,942335523733700,10734423550,1023739244146715,71,1220⟩,
 ⟨[s6,s15,s1,s2],3,25,8,10,1,2,996403808228775,11050981250,1079810709265710,71,1242⟩,
 ⟨[s6,s15,s1,s2],3,26,8,10,1,2,1023664457005171,11209260100,1108072948354066,71,1253⟩,
 ⟨[s6,s15,s1,s2],3,27,8,10,1,2,1051076123834402,11367538950,1136486205495257,71,1264⟩,
 ⟨[s6,s15,s1,s2],3,28,8,10,1,2,1078638808716466,11525817800,1165050480689281,71,1275⟩,
 ⟨[s6,s15,s1,s2],3,34,8,10,1,2,1252772352131341,12475490900,1345193565975916,71,1342⟩,
 ⟨[s6,s15,s1,s2],3,39,8,10,1,2,1405947085892848,13266885150,1503376251297223,71,1397⟩,
 ⟨[s6,s15,s1,s2],3,42,8,10,1,2,1500070818388117,13741721700,1600504754728372,71,1431⟩,
 ⟨[s6,s15,s1,s2],3,44,8,10,1,2,1563744470691860,14058279400,1666181587656035,71,1453⟩,
 ⟨[s6,s15,s1,s2],4,19,8,10,1,2,1099793610451288,12465978150,1196727650873480,82,1175⟩,
 ⟨[s6,s15,s1,s2],4,25,8,10,1,2,1291273769557955,13415651250,1394242920329115,82,1242⟩,
 ⟨[s6,s15,s1,s2],4,33,8,10,1,2,1559859000976162,14681882050,1670874965545946,82,1331⟩,
 ⟨[s6,s15,s1,s2],4,36,8,10,1,2,1667190110026318,15156718600,1781223629770586,82,1364⟩,
 ⟨[s6,s15,s1,s2],4,37,8,10,1,2,1703336940054835,15314997450,1818376311523931,82,1375⟩,
 ⟨[s6,s15,s1,s2],4,43,8,10,1,2,1924101058763893,16264670550,2045175540581957,82,1442⟩,
 ⟨[s6,s15,s1,s2,s3],4,50,6,10,0,1,2531422097456884,21228221500,2659541396947744,82,1387⟩,
 ⟨[s6,s15,s1,s2],5,12,8,10,1,2,1111755123342832,13722696200,1221155053058169,93,1098⟩,
 ⟨[s6,s15,s1,s2],5,24,8,10,1,2,1548671658738006,15622042400,1670192946105695,93,1231⟩,
 ⟨[s6,s15,s1,s2],5,34,8,10,1,2,1938129983618846,17204830900,2069752402363495,93,1342⟩,
 ⟨[s6,s15,s1,s2,s5],5,42,8,10,1,2,2609461115807242,21709764860,2749167678356619,93,1393⟩
]
theorem nBatch_53_ok : nBatch_53.all NormalEntry.ok = true := by decide +kernel
def nBatch_54 : List NormalEntry := [
 ⟨[s6,s15,s1,s2],6,25,8,10,1,2,1881014079636127,18144991250,2023107729875737,104,1242⟩,
 ⟨[s6,s15,s1,s2,s8],2,15,8,10,1,2,848294246290768,13856196680,902172361276488,40,524⟩,
 ⟨[s6,s15,s1,s2,s8],2,24,8,10,1,2,1269908010402180,17969734880,1332764774508278,40,590⟩,
 ⟨[s6,s15,s1,s2,s8],3,15,8,10,1,2,1220521016700837,17356346520,1293919902771942,47,524⟩,
 ⟨[s6,s15,s1,s2,s8],3,19,8,10,1,2,1445062357411654,19184585720,1522468799854399,47,553⟩,
 ⟨[s6,s15,s1,s2,s8],4,14,8,10,1,2,1527401325311286,20399436560,1619314831961998,54,517⟩,
 ⟨[s6,s15,s1,s2,s8],4,15,8,10,1,2,1592747916250844,20856496360,1685667573407334,54,524⟩,
 ⟨[s6,s15,s1,s2,s8],5,9,8,10,1,2,1518914442683970,21614287400,1625292399413969,62,480⟩,
 ⟨[s6,s15,s1,s2,s8],6,8,8,10,1,2,1744529018441266,24657377440,1869387504447928,69,473⟩,
 ⟨[s6,s15,s1,s2,s8],2,30,8,10,1,2,1575930351497370,20712093680,1644772881683720,40,634⟩,
 ⟨[s6,s15,s1,s2,s8],2,35,8,10,1,2,1851916962675489,22997392680,1925747631262049,40,670⟩,
 ⟨[s6,s15,s1,s2,s8],3,23,8,10,1,2,1678473543385754,21012824920,1759887542200139,47,582⟩,
 ⟨[s6,s15,s1,s2,s8],3,25,8,10,1,2,1798505378344582,21926944520,1881923155344787,47,597⟩,
 ⟨[s6,s15,s1,s2,s8],3,26,8,10,1,2,1859352793979676,22384004320,1943772460072791,47,604⟩,
 ⟨[s6,s15,s1,s2,s8],3,27,8,10,1,2,1920754574623138,22841064120,2006176129809163,47,612⟩,
 ⟨[s6,s15,s1,s2,s8],3,28,8,10,1,2,1982710720274969,23298123920,2069134164553904,47,619⟩,
 ⟨[s6,s15,s1,s2,s8],3,34,8,10,1,2,2371675440988795,26040482720,2464110219825190,47,663⟩,
 ⟨[s6,s15,s1,s2,s8],3,39,8,10,1,2,2714968162669929,28325781720,2812412386970874,47,700⟩,
 ⟨[s6,s15,s1,s2,s8],3,42,8,10,1,2,2928002880847382,29696961120,3028452772427057,47,722⟩,
 ⟨[s6,s15,s1,s2,s8],3,44,8,10,1,2,3072967214453383,30611080720,3175420884218878,47,736⟩,
 ⟨[s6,s15,s1,s2,s8],4,19,8,10,1,2,1859990346203151,22684735560,1956934605382753,54,553⟩,
 ⟨[s6,s15,s1,s2,s8],4,25,8,10,1,2,2277485007483650,25427094360,2380466169697920,54,597⟩,
 ⟨[s6,s15,s1,s2,s8],4,33,8,10,1,2,2870010240901816,29083572760,2981040607162310,54,656⟩,
 ⟨[s6,s15,s1,s2,s8],4,36,8,10,1,2,3105474122224342,30454752160,3219522940002170,54,678⟩,
 ⟨[s6,s15,s1,s2,s9,s8],4,37,8,10,1,2,3183546372079805,30911811960,3298601340363411,54,685⟩,
 ⟨[s6,s15,s1,s2,s10,s8],4,38,8,10,1,2,3240892460405217,31368871760,3356953579194601,54,692⟩,
 ⟨[s6,s15,s1,s2,s10,s8],4,43,8,10,1,2,3647756239285788,33654170760,3768848110604062,54,729⟩,
 ⟨[s6,s15,s1,s2,s3,s8],4,50,6,10,0,1,4095088130869011,36853589360,4223223055727731,54,780⟩,
 ⟨[s6,s15,s1,s2,s8],5,12,8,10,1,2,1739308100547321,22985466800,1848717293033258,62,502⟩,
 ⟨[s6,s15,s1,s2,s8],5,24,8,10,1,2,2674821051704263,28470184400,2796355187213952,62,590⟩,
 ⟨[s6,s15,s1,s2,s13,s8],5,34,8,10,1,2,3524144622003631,33040782400,3655782876699780,62,663⟩,
 ⟨[s6,s15,s1,s2,s5,s8],5,42,8,10,1,2,4176298571860154,36697260800,4316020121905471,62,722⟩
]
theorem nBatch_54_ok : nBatch_54.all NormalEntry.ok = true := by decide +kernel
def nBatch_55 : List NormalEntry := [
 ⟨[s6,s15,s1,s2,s8],6,25,8,10,1,2,3235444653181598,32427394040,3377552585823998,69,597⟩,
 ⟨[s6,s15,s1,s2,s7],2,15,8,10,1,2,848294246290768,13856196680,902172361276488,40,524⟩,
 ⟨[s6,s15,s1,s2,s7],2,24,8,10,1,2,1269908010402180,17969734880,1332764774508278,40,590⟩,
 ⟨[s6,s15,s1,s2,s7],3,15,8,10,1,2,1220521016700837,17356346520,1293919902771942,47,524⟩,
 ⟨[s6,s15,s1,s2,s7],3,19,8,10,1,2,1445062357411654,19184585720,1522468799854399,47,553⟩,
 ⟨[s6,s15,s1,s2,s7],4,14,8,10,1,2,1527401325311286,20399436560,1619314831961998,54,517⟩,
 ⟨[s6,s15,s1,s2,s7],4,15,8,10,1,2,1592747916250844,20856496360,1685667573407334,54,524⟩,
 ⟨[s6,s15,s1,s2,s7],5,9,8,10,1,2,1518914442683970,21614287400,1625292399413969,62,480⟩,
 ⟨[s6,s15,s1,s2,s7],6,8,8,10,1,2,1744529018441266,24657377440,1869387504447928,69,473⟩,
 ⟨[s6,s15,s1,s2,s7],2,30,8,10,1,2,1575930351497370,20712093680,1644772881683720,40,634⟩,
 ⟨[s6,s15,s1,s2,s7],2,35,8,10,1,2,1851916962675489,22997392680,1925747631262049,40,670⟩,
 ⟨[s6,s15,s1,s2,s7],3,23,8,10,1,2,1678473543385754,21012824920,1759887542200139,47,582⟩,
 ⟨[s6,s15,s1,s2,s7],3,25,8,10,1,2,1798505378344582,21926944520,1881923155344787,47,597⟩,
 ⟨[s6,s15,s1,s2,s7],3,26,8,10,1,2,1859352793979676,22384004320,1943772460072791,47,604⟩,
 ⟨[s6,s15,s1,s2,s7],3,27,8,10,1,2,1920754574623138,22841064120,2006176129809163,47,612⟩,
 ⟨[s6,s15,s1,s2,s7],3,28,8,10,1,2,1982710720274969,23298123920,2069134164553904,47,619⟩,
 ⟨[s6,s15,s1,s2,s7],3,34,8,10,1,2,2371675440988795,26040482720,2464110219825190,47,663⟩,
 ⟨[s6,s15,s1,s2,s7],3,39,8,10,1,2,2714968162669929,28325781720,2812412386970874,47,700⟩,
 ⟨[s6,s15,s1,s2,s7],3,42,8,10,1,2,2928002880847382,29696961120,3028452772427057,47,722⟩,
 ⟨[s6,s15,s1,s2,s7],3,44,8,10,1,2,3072967214453383,30611080720,3175420884218878,47,736⟩,
 ⟨[s6,s15,s1,s2,s7],4,19,8,10,1,2,1859990346203151,22684735560,1956934605382753,54,553⟩,
 ⟨[s6,s15,s1,s2,s7],4,25,8,10,1,2,2277485007483650,25427094360,2380466169697920,54,597⟩,
 ⟨[s6,s15,s1,s2,s7],4,33,8,10,1,2,2870010240901816,29083572760,2981040607162310,54,656⟩,
 ⟨[s6,s15,s1,s2,s7],4,36,8,10,1,2,3105474122224342,30454752160,3219522940002170,54,678⟩,
 ⟨[s6,s15,s1,s2,s9,s7],4,37,8,10,1,2,3183546372079805,30911811960,3298601340363411,54,685⟩,
 ⟨[s6,s15,s1,s2,s10,s7],4,38,8,10,1,2,3240892460405217,31368871760,3356953579194601,54,692⟩,
 ⟨[s6,s15,s1,s2,s10,s7],4,43,8,10,1,2,3647756239285788,33654170760,3768848110604062,54,729⟩,
 ⟨[s6,s15,s1,s2,s3,s7],4,50,6,10,0,1,4095088130869011,36853589360,4223223055727731,54,780⟩,
 ⟨[s6,s15,s1,s2,s7],5,12,8,10,1,2,1739308100547321,22985466800,1848717293033258,62,502⟩,
 ⟨[s6,s15,s1,s2,s7],5,24,8,10,1,2,2674821051704263,28470184400,2796355187213952,62,590⟩,
 ⟨[s6,s15,s1,s2,s7],5,34,8,10,1,2,3524144622003631,33040782400,3655782876699780,62,663⟩,
 ⟨[s6,s15,s1,s2,s5,s7],5,42,8,10,1,2,4176298571860154,36697260800,4316020121905471,62,722⟩
]
theorem nBatch_55_ok : nBatch_55.all NormalEntry.ok = true := by decide +kernel
def nBatch_56 : List NormalEntry := [
 ⟨[s6,s15,s1,s2,s7],6,25,8,10,1,2,3235444653181598,32427394040,3377552585823998,69,597⟩,
 ⟨[s6,s15,s1,s2,s7,s8],2,15,8,10,1,2,848294246290768,13856196680,902172361276488,40,524⟩,
 ⟨[s6,s15,s1,s2,s7,s8],2,24,8,10,1,2,1269908010402180,17969734880,1332764774508278,40,590⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,15,8,10,1,2,1220521016700837,17356346520,1293919902771942,47,524⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,19,8,10,1,2,1445062357411654,19184585720,1522468799854399,47,553⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,14,8,10,1,2,1527401325311286,20399436560,1619314831961998,54,517⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,15,8,10,1,2,1592747916250844,20856496360,1685667573407334,54,524⟩,
 ⟨[s6,s15,s1,s2,s7,s8],5,9,8,10,1,2,1518914442683970,21614287400,1625292399413969,62,480⟩,
 ⟨[s6,s15,s1,s2,s7,s8],6,8,8,10,1,2,1744529018441266,24657377440,1869387504447928,69,473⟩,
 ⟨[s6,s15,s1,s2,s7,s8],2,30,8,10,1,2,1575930351497370,20712093680,1644772881683720,40,634⟩,
 ⟨[s6,s15,s1,s2,s7,s8],2,35,8,10,1,2,1851916962675489,22997392680,1925747631262049,40,670⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,23,8,10,1,2,1678473543385754,21012824920,1759887542200139,47,582⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,25,8,10,1,2,1798505378344582,21926944520,1881923155344787,47,597⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,26,8,10,1,2,1859352793979676,22384004320,1943772460072791,47,604⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,27,8,10,1,2,1920754574623138,22841064120,2006176129809163,47,612⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,28,8,10,1,2,1982710720274969,23298123920,2069134164553904,47,619⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,34,8,10,1,2,2371675440988795,26040482720,2464110219825190,47,663⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,39,8,10,1,2,2714968162669929,28325781720,2812412386970874,47,700⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,42,8,10,1,2,2928002880847382,29696961120,3028452772427057,47,722⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,44,8,10,1,2,3072967214453383,30611080720,3175420884218878,47,736⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,19,8,10,1,2,1859990346203151,22684735560,1956934605382753,54,553⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,25,8,10,1,2,2277485007483650,25427094360,2380466169697920,54,597⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,33,8,10,1,2,2870010240901816,29083572760,2981040607162310,54,656⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,36,8,10,1,2,3105474122224342,30454752160,3219522940002170,54,678⟩,
 ⟨[s6,s15,s1,s2,s9,s7,s8],4,37,8,10,1,2,3183546372079805,30911811960,3298601340363411,54,685⟩,
 ⟨[s6,s15,s1,s2,s10,s7,s8],4,38,8,10,1,2,3240892460405217,31368871760,3356953579194601,54,692⟩,
 ⟨[s6,s15,s1,s2,s10,s7,s8],4,43,8,10,1,2,3647756239285788,33654170760,3768848110604062,54,729⟩,
 ⟨[s6,s15,s1,s2,s3,s7,s8],4,50,6,10,0,1,4095088130869011,36853589360,4223223055727731,54,780⟩,
 ⟨[s6,s15,s1,s2,s7,s8],5,12,8,10,1,2,1739308100547321,22985466800,1848717293033258,62,502⟩,
 ⟨[s6,s15,s1,s2,s7,s8],5,24,8,10,1,2,2674821051704263,28470184400,2796355187213952,62,590⟩,
 ⟨[s6,s15,s1,s2,s7,s8],5,34,8,10,1,2,3524144622003631,33040782400,3655782876699780,62,663⟩,
 ⟨[s6,s15,s1,s2,s5,s7,s8],5,42,8,10,1,2,4176298571860154,36697260800,4316020121905471,62,722⟩
]
theorem nBatch_56_ok : nBatch_56.all NormalEntry.ok = true := by decide +kernel
def nBatch_57 : List NormalEntry := [
 ⟨[s6,s15,s1,s2,s7,s8],6,25,8,10,1,2,3235444653181598,32427394040,3377552585823998,69,597⟩,
 ⟨[s11,s12,s15,s1,s2],2,15,8,10,1,1,545862309238939,8352994400,609176081256097,60,1131⟩,
 ⟨[s11,s12,s15,s1,s2],2,24,8,10,1,1,750761581814301,10018096640,824528134089381,60,1231⟩,
 ⟨[s11,s12,s15,s1,s2],3,15,8,10,1,1,814817728805664,11141906400,901141657809276,71,1131⟩,
 ⟨[s11,s12,s15,s1,s2],3,19,8,10,1,1,925480269934938,11881951840,1016466924704654,71,1175⟩,
 ⟨[s11,s12,s15,s1,s2],4,14,8,10,1,1,1051660964013757,13745807040,1159825107149429,82,1120⟩,
 ⟨[s11,s12,s15,s1,s2],4,15,8,10,1,1,1084104382658255,13930818400,1193438468648321,82,1131⟩,
 ⟨[s11,s12,s15,s1,s2],5,9,8,10,1,1,1129257787725294,15609662240,1254556805098242,93,1064⟩,
 ⟨[s11,s12,s15,s1,s2],6,8,8,10,1,1,1324495775400966,18213562880,1471600915603030,104,1053⟩,
 ⟨[s11,s12,s15,s1,s2],2,30,8,10,1,1,895657402436850,11128164800,976392474883878,60,1298⟩,
 ⟨[s11,s12,s15,s1,s2],2,35,8,10,1,1,1021149397648262,12053221600,1107691570238580,60,1353⟩,
 ⟨[s11,s12,s15,s1,s2],2,41,8,10,1,1,1178248394481792,13163289760,1271759087244058,60,1420⟩,
 ⟨[s11,s12,s15,s1,s2],2,48,8,10,1,1,1370606481532112,14458369280,1472247114494984,60,1497⟩,
 ⟨[s11,s12,s15,s1,s2],3,23,8,10,1,1,1039538050652206,12621997280,1135187431188026,71,1220⟩,
 ⟨[s11,s12,s15,s1,s2],3,25,8,10,1,1,1097602343727544,12992020000,1195583087146416,71,1242⟩,
 ⟨[s11,s12,s15,s1,s2],3,26,8,10,1,1,1126893315324383,13177031360,1226039740184781,71,1253⟩,
 ⟨[s11,s12,s15,s1,s2],3,27,8,10,1,1,1156356850558791,13362042720,1256668956860715,71,1264⟩,
 ⟨[s11,s12,s15,s1,s2],3,28,8,10,1,1,1185992949430767,13547054080,1287470737174217,71,1275⟩,
 ⟨[s11,s12,s15,s1,s2],3,34,8,10,1,1,1367433463357899,14657122240,1475905339750505,71,1342⟩,
 ⟨[s11,s12,s15,s1,s2],3,39,8,10,1,1,1523698069844108,15582179040,1637998353444344,71,1397⟩,
 ⟨[s11,s12,s15,s1,s2],3,42,8,10,1,1,1620388053160284,16137213120,1738185381085098,71,1431⟩,
 ⟨[s11,s12,s15,s1,s2],3,44,8,10,1,1,1685745272313006,16507235840,1805873963120872,71,1453⟩,
 ⟨[s11,s12,s15,s1,s2],3,52,8,10,1,1,1954352317396301,17987326720,2083806459736375,71,1542⟩,
 ⟨[s11,s12,s15,s1,s2],4,19,8,10,1,1,1216200137573717,14670863840,1330213994981359,82,1175⟩,
 ⟨[s11,s12,s15,s1,s2],4,25,8,10,1,1,1420725375639876,15780932000,1541758890173882,82,1242⟩,
 ⟨[s11,s12,s15,s1,s2],4,33,8,10,1,1,1703089181546018,17261022880,1833482238915176,82,1331⟩,
 ⟨[s11,s12,s15,s1,s2],4,36,8,10,1,1,1811822939458467,17816056960,1945725825390807,82,1364⟩,
 ⟨[s11,s12,s15,s1,s2],4,37,8,10,1,1,1848412636738233,18001068320,1983485465524967,82,1375⟩,
 ⟨[s11,s12,s15,s1,s2,s3],4,50,8,10,1,1,2686437919517199,24953542400,2836724552737455,82,1387⟩,
 ⟨[s11,s12,s15,s1,s2],5,12,8,10,1,1,1240582501352746,16164696320,1369404131527480,93,1098⟩,
 ⟨[s11,s12,s15,s1,s2],5,24,8,10,1,1,1703929083676681,18384832640,1846841165058559,93,1231⟩,
 ⟨[s11,s12,s15,s1,s2],5,34,8,10,1,1,2110889195850094,20234946240,2265543319904592,93,1342⟩
]
theorem nBatch_57_ok : nBatch_57.all NormalEntry.ok = true := by decide +kernel
def nBatch_58 : List NormalEntry := [
 ⟨[s11,s12,s15,s1,s2,s5],5,42,8,10,1,1,2786627387240130,25534791296,2950678965186900,93,1393⟩,
 ⟨[s11,s12,s15,s1,s2],6,24,8,10,1,1,2021651959466901,21173744640,2187612550551045,104,1231⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,15,8,10,1,1,905110589418442,16305169808,968432313611008,40,524⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,24,8,10,1,1,1341064023454227,21134543744,1414841692176411,40,590⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,15,8,10,1,1,1303235552473499,20433276432,1389568772847143,47,524⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,19,8,10,1,1,1534531413880025,22579664848,1625528766362749,47,553⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,14,8,10,1,1,1634604372058151,24024785952,1742778794172735,54,517⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,15,8,10,1,1,1701691749814423,24561383056,1811036466369145,54,524⟩,
 ⟨[s11,s12,s15,s1,s2,s8],5,9,8,10,1,1,1641237021663145,25469907056,1766545899280909,62,480⟩,
 ⟨[s11,s12,s15,s1,s2,s8],6,8,8,10,1,1,1889468515379296,29061416576,2036584503435056,69,473⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,30,8,10,1,1,1658146611192750,24354126368,1738894909601346,40,634⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,35,8,10,1,1,1938219591918958,27037111888,2024776748399564,40,670⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,41,8,10,1,1,2294126215759856,30256694512,2387654001926874,40,714⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,48,8,10,1,1,2736778881565903,34012874240,2838439069033735,40,766⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,23,8,10,1,1,1775676070304260,24726053264,1871337554896064,47,582⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,25,8,10,1,1,1899703913843351,25799247472,1997697464489695,47,597⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,26,8,10,1,1,1962581652298888,26335844576,2061741235972502,47,604⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,27,8,10,1,1,2026035301347527,26872441680,2126360918048411,47,612⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,28,8,10,1,1,2090064860989269,27409038784,2191556510717423,47,619⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,34,8,10,1,1,2486336552215352,30628621408,2594824400107126,47,663⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,39,8,10,1,1,2832719146621188,33311606928,2947037159649312,47,700⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,42,8,10,1,1,3048320115619549,34921398240,3166136227729483,47,722⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,44,8,10,1,1,3194968016074529,35994592448,3315116194239003,47,736⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,52,8,10,1,1,3804871809837630,40287369280,3934348252220264,47,795⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,19,8,10,1,1,1976396873325581,26707771472,2090422767640855,54,553⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,25,8,10,1,1,2406936613565571,29927354096,2527984274521673,54,597⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,33,8,10,1,1,3013240421471672,34220130928,3143650437948878,54,656⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,36,8,10,1,1,3250106951656491,35829922240,3384027851454111,54,678⟩,
 ⟨[s11,s12,s15,s1,s2,s9,s8],4,37,8,10,1,1,3328622068763202,36366519344,3463713263000960,54,685⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s8],4,38,8,10,1,1,3386398674837596,36903116448,3522660163515492,54,692⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s8],4,43,8,10,1,1,3797298604278073,39586101968,3939411565156659,54,729⟩,
 ⟨[s11,s12,s15,s1,s2,s3,s8],4,50,8,10,1,1,4250103952929327,43342281696,4400408974888879,54,780⟩
]
theorem nBatch_58_ok : nBatch_58.all NormalEntry.ok = true := by decide +kernel
def nBatch_59 : List NormalEntry := [
 ⟨[s11,s12,s15,s1,s2,s8],5,12,8,10,1,1,1868135478557235,27079698368,1996968023734017,62,502⟩,
 ⟨[s11,s12,s15,s1,s2,s8],5,24,8,10,1,1,2830078476642938,33518863616,2973005692055792,62,590⟩,
 ⟨[s11,s12,s15,s1,s2,s13,s8],5,34,8,10,1,1,3696903834234878,38884834656,3851576608177792,62,663⟩,
 ⟨[s11,s12,s15,s1,s2,s5,s8],5,42,8,10,1,1,4353464843293041,43177611488,4517534064060003,62,722⟩,
 ⟨[s11,s12,s15,s1,s2,s8],6,24,8,10,1,1,3326417002875268,37646970240,3492394067185012,69,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,15,8,10,1,1,905110589418442,16305169808,968432313611008,40,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,24,8,10,1,1,1341064023454227,21134543744,1414841692176411,40,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,15,8,10,1,1,1303235552473499,20433276432,1389568772847143,47,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,19,8,10,1,1,1534531413880025,22579664848,1625528766362749,47,553⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,14,8,10,1,1,1634604372058151,24024785952,1742778794172735,54,517⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,15,8,10,1,1,1701691749814423,24561383056,1811036466369145,54,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,9,8,10,1,1,1641237021663145,25469907056,1766545899280909,62,480⟩,
 ⟨[s11,s12,s15,s1,s2,s7],6,8,8,10,1,1,1889468515379296,29061416576,2036584503435056,69,473⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,30,8,10,1,1,1658146611192750,24354126368,1738894909601346,40,634⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,35,8,10,1,1,1938219591918958,27037111888,2024776748399564,40,670⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,41,8,10,1,1,2294126215759856,30256694512,2387654001926874,40,714⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,48,8,10,1,1,2736778881565903,34012874240,2838439069033735,40,766⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,23,8,10,1,1,1775676070304260,24726053264,1871337554896064,47,582⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,25,8,10,1,1,1899703913843351,25799247472,1997697464489695,47,597⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,26,8,10,1,1,1962581652298888,26335844576,2061741235972502,47,604⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,27,8,10,1,1,2026035301347527,26872441680,2126360918048411,47,612⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,28,8,10,1,1,2090064860989269,27409038784,2191556510717423,47,619⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,34,8,10,1,1,2486336552215352,30628621408,2594824400107126,47,663⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,39,8,10,1,1,2832719146621188,33311606928,2947037159649312,47,700⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,42,8,10,1,1,3048320115619549,34921398240,3166136227729483,47,722⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,44,8,10,1,1,3194968016074529,35994592448,3315116194239003,47,736⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,52,8,10,1,1,3804871809837630,40287369280,3934348252220264,47,795⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,19,8,10,1,1,1976396873325581,26707771472,2090422767640855,54,553⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,25,8,10,1,1,2406936613565571,29927354096,2527984274521673,54,597⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,33,8,10,1,1,3013240421471672,34220130928,3143650437948878,54,656⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,36,8,10,1,1,3250106951656491,35829922240,3384027851454111,54,678⟩,
 ⟨[s11,s12,s15,s1,s2,s9,s7],4,37,8,10,1,1,3328622068763202,36366519344,3463713263000960,54,685⟩
]
theorem nBatch_59_ok : nBatch_59.all NormalEntry.ok = true := by decide +kernel
def nBatch_60 : List NormalEntry := [
 ⟨[s11,s12,s15,s1,s2,s10,s7],4,38,8,10,1,1,3386398674837596,36903116448,3522660163515492,54,692⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s7],4,43,8,10,1,1,3797298604278073,39586101968,3939411565156659,54,729⟩,
 ⟨[s11,s12,s15,s1,s2,s3,s7],4,50,8,10,1,1,4250103952929327,43342281696,4400408974888879,54,780⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,12,8,10,1,1,1868135478557235,27079698368,1996968023734017,62,502⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,24,8,10,1,1,2830078476642938,33518863616,2973005692055792,62,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,34,8,10,1,1,3696903834234878,38884834656,3851576608177792,62,663⟩,
 ⟨[s11,s12,s15,s1,s2,s5,s7],5,42,8,10,1,1,4353464843293041,43177611488,4517534064060003,62,722⟩,
 ⟨[s11,s12,s15,s1,s2,s7],6,24,8,10,1,1,3326417002875268,37646970240,3492394067185012,69,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,15,8,10,1,1,905110589418442,16305169808,968432313611008,40,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,24,8,10,1,1,1341064023454227,21134543744,1414841692176411,40,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,15,8,10,1,1,1303235552473499,20433276432,1389568772847143,47,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,19,8,10,1,1,1534531413880025,22579664848,1625528766362749,47,553⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,14,8,10,1,1,1634604372058151,24024785952,1742778794172735,54,517⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,15,8,10,1,1,1701691749814423,24561383056,1811036466369145,54,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],5,9,8,10,1,1,1641237021663145,25469907056,1766545899280909,62,480⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],6,8,8,10,1,1,1889468515379296,29061416576,2036584503435056,69,473⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,30,8,10,1,1,1658146611192750,24354126368,1738894909601346,40,634⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,35,8,10,1,1,1938219591918958,27037111888,2024776748399564,40,670⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,41,8,10,1,1,2294126215759856,30256694512,2387654001926874,40,714⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,48,8,10,1,1,2736778881565903,34012874240,2838439069033735,40,766⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,23,8,10,1,1,1775676070304260,24726053264,1871337554896064,47,582⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,25,8,10,1,1,1899703913843351,25799247472,1997697464489695,47,597⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,26,8,10,1,1,1962581652298888,26335844576,2061741235972502,47,604⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,27,8,10,1,1,2026035301347527,26872441680,2126360918048411,47,612⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,28,8,10,1,1,2090064860989269,27409038784,2191556510717423,47,619⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,34,8,10,1,1,2486336552215352,30628621408,2594824400107126,47,663⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,39,8,10,1,1,2832719146621188,33311606928,2947037159649312,47,700⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,42,8,10,1,1,3048320115619549,34921398240,3166136227729483,47,722⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,44,8,10,1,1,3194968016074529,35994592448,3315116194239003,47,736⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,52,8,10,1,1,3804871809837630,40287369280,3934348252220264,47,795⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,19,8,10,1,1,1976396873325581,26707771472,2090422767640855,54,553⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,25,8,10,1,1,2406936613565571,29927354096,2527984274521673,54,597⟩
]
theorem nBatch_60_ok : nBatch_60.all NormalEntry.ok = true := by decide +kernel
def nBatch_61 : List NormalEntry := [
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,33,8,10,1,1,3013240421471672,34220130928,3143650437948878,54,656⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,36,8,10,1,1,3250106951656491,35829922240,3384027851454111,54,678⟩,
 ⟨[s11,s12,s15,s1,s2,s9,s7,s8],4,37,8,10,1,1,3328622068763202,36366519344,3463713263000960,54,685⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s7,s8],4,38,8,10,1,1,3386398674837596,36903116448,3522660163515492,54,692⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s7,s8],4,43,8,10,1,1,3797298604278073,39586101968,3939411565156659,54,729⟩,
 ⟨[s11,s12,s15,s1,s2,s3,s7,s8],4,50,8,10,1,1,4250103952929327,43342281696,4400408974888879,54,780⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],5,12,8,10,1,1,1868135478557235,27079698368,1996968023734017,62,502⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],5,24,8,10,1,1,2830078476642938,33518863616,2973005692055792,62,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],5,34,8,10,1,1,3696903834234878,38884834656,3851576608177792,62,663⟩,
 ⟨[s11,s12,s15,s1,s2,s5,s7,s8],5,42,8,10,1,1,4353464843293041,43177611488,4517534064060003,62,722⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],6,24,8,10,1,1,3326417002875268,37646970240,3492394067185012,69,590⟩,
 ⟨[s6,s16],6,6,8,10,0,1,4261294666190591,15187104660,4384115249381045,209,3073⟩,
 ⟨[s11,s12],2,14,6,10,1,2,1065483300710985,8167983040,1127635652699485,221,4158⟩,
 ⟨[s11,s12],3,10,8,10,1,2,1431035486691353,10216849600,1511531008487335,262,3996⟩,
 ⟨[s11,s12],4,9,8,10,1,2,1906464210869788,12820750240,2008778639733490,302,3955⟩,
 ⟨[s11,s12],5,7,8,10,1,2,2278621593243723,15239639520,2401572202082147,343,3874⟩,
 ⟨[s11,s12,s16],6,6,8,10,1,2,2511313020404137,17901816576,2656061287522357,209,3073⟩,
 ⟨[s6,s12],2,14,8,10,1,2,1004068065247737,6945243900,1056942098660435,221,4158⟩,
 ⟨[s6,s12],3,10,8,10,1,2,1353181512259713,8676798500,1421564558617248,262,3996⟩,
 ⟨[s6,s12],4,9,6,10,1,2,1806769888144219,10883189650,1893645411318131,302,3955⟩,
 ⟨[s6,s12],5,7,8,10,1,2,2160892164640751,12931301950,2265241528667608,343,3874⟩,
 ⟨[s6,s12,s16],6,6,8,10,1,2,2373561934373564,15187104660,2496382517564018,209,3073⟩,
 ⟨[s14,s15],2,14,8,10,1,1,922999855877109,10900604120,1005899498379233,125,2381⟩,
 ⟨[s14,s15],3,10,8,10,1,1,1214402337344860,13648573800,1321893080007570,148,2289⟩,
 ⟨[s14,s15],4,9,8,10,1,1,1598360559252242,17133543220,1735043334309496,172,2266⟩,
 ⟨[s14,s15],5,7,8,10,1,1,1900879014582067,20372846060,2065196029949627,195,2219⟩,
 ⟨[s14,s15,s16],6,6,8,10,1,1,2249506250856129,23935769928,2442994069508341,209,2196⟩,
 ⟨[s6,s15],2,14,8,10,1,2,674263092431853,6945243900,727137125844551,125,2381⟩,
 ⟨[s6,s15],3,10,8,10,1,2,895089084762621,8676798500,963472131120156,148,2289⟩,
 ⟨[s6,s15],4,9,8,10,1,2,1186029390540184,10883189650,1272904913714096,172,2266⟩,
 ⟨[s6,s15],5,7,8,10,1,2,1411699968388470,12931301950,1516049332415327,195,2219⟩,
 ⟨[s6,s15,s16],6,6,8,10,1,2,1675198944642649,15187104660,1798019527833103,209,2196⟩
]
theorem nBatch_61_ok : nBatch_61.all NormalEntry.ok = true := by decide +kernel
def nBatch_62 : List NormalEntry := [
 ⟨[s11,s12,s15],2,14,8,10,1,1,729083327258938,8167983040,791235679247438,125,2381⟩,
 ⟨[s11,s12,s15],3,10,8,10,1,1,968418249348538,10216849600,1048913771144520,148,2289⟩,
 ⟨[s11,s12,s15],4,9,8,10,1,1,1282417765699163,12820750240,1384732194562865,172,2266⟩,
 ⟨[s11,s12,s15],5,7,8,10,1,1,1528649589575727,15239639520,1651600198414151,195,2219⟩,
 ⟨[s11,s12,s15,s16],6,6,8,10,1,1,1814176196738571,17901816576,1958924463856791,209,2196⟩,
 ⟨[s6,s12,s15],2,14,8,10,1,2,666139450275834,6945243900,719013483688532,125,2381⟩,
 ⟨[s6,s12,s15],3,10,8,10,1,2,887511698232480,8676798500,955894744590015,148,2289⟩,
 ⟨[s6,s12,s15],4,9,8,10,1,2,1177612436720179,10883189650,1264487959894091,172,2266⟩,
 ⟨[s6,s12,s15],5,7,8,10,1,2,1403911098783161,12931301950,1508260462810018,195,2219⟩,
 ⟨[s6,s12,s15,s16],6,6,8,10,1,2,1667457898262918,15187104660,1790278481453372,209,2196⟩,
 ⟨[s0,s1],2,14,8,10,1,1,1897229208432398,20251610120,2051146124734352,77,1475⟩,
 ⟨[s0,s1],3,10,8,10,1,1,2435843970737869,25374663800,2635584721143322,91,1418⟩,
 ⟨[s0,s1],4,9,8,10,1,1,3156481754400239,31862104220,3410540699222267,105,1404⟩,
 ⟨[s0,s1],5,7,8,10,1,1,3733573546375040,37894749060,4039095084169699,120,1376⟩,
 ⟨[s0,s1],6,6,8,10,1,1,4379540930450224,44382189480,4739359355597118,134,1361⟩,
 ⟨[s6,s1],2,14,8,10,0,1,574080775747024,6945243900,626954809159722,77,1475⟩,
 ⟨[s6,s1],3,10,1,1,0,1,751458541100582,8676798500,819841587458117,91,1418⟩,
 ⟨[s6,s1],4,9,1,1,0,1,995025673099215,10883189650,1081901196273127,105,1404⟩,
 ⟨[s6,s1],5,7,1,1,0,1,1175999609078802,12931301950,1280348973105659,120,1376⟩,
 ⟨[s6,s1],6,6,1,1,0,1,1383504636210951,15137693100,1506325169989845,134,1361⟩,
 ⟨[s11,s12,s1],2,14,8,10,1,2,581903729161790,8167983040,644056081150290,77,1475⟩,
 ⟨[s11,s12,s1],3,10,8,10,1,2,764271103314060,10216849600,844766625110042,91,1418⟩,
 ⟨[s11,s12,s1],4,9,8,10,1,2,1006082695888388,12820750240,1108397124752090,105,1404⟩,
 ⟨[s11,s12,s1],5,7,8,10,1,2,1195162496797878,15239639520,1318113105636302,120,1376⟩,
 ⟨[s11,s12,s1],6,6,1,1,1,2,1404446315231569,17843540160,1549194524073373,134,1361⟩,
 ⟨[s6,s12,s1],2,14,8,10,1,2,518655024477033,6945243900,571529057889731,77,1475⟩,
 ⟨[s6,s12,s1],3,10,8,10,1,2,684131016030746,8676798500,752514062388281,91,1418⟩,
 ⟨[s6,s12,s1],4,9,8,10,1,2,903516923647671,10883189650,990392446821583,105,1404⟩,
 ⟨[s6,s12,s1],5,7,8,10,1,2,1074041262630726,12931301950,1178390626657583,120,1376⟩,
 ⟨[s6,s12,s1],6,6,1,1,1,2,1263775159225938,15137693100,1386595693004832,134,1361⟩,
 ⟨[s14,s15,s1],2,14,8,10,1,1,761484264209448,10900604120,844383906711572,77,1475⟩,
 ⟨[s14,s15,s1],3,10,8,10,1,1,991250880419333,13648573800,1098741623082043,91,1418⟩
]
theorem nBatch_62_ok : nBatch_62.all NormalEntry.ok = true := by decide +kernel
def nBatch_63 : List NormalEntry := [
 ⟨[s14,s15,s1],4,9,8,10,1,1,1296736328089159,17133543220,1433419103146413,105,1404⟩,
 ⟨[s14,s15,s1],5,7,8,10,1,1,1537741577315250,20372846060,1702058592682810,120,1376⟩,
 ⟨[s14,s15,s1],6,6,8,10,1,1,1810359231101610,23857815480,2003846971799374,134,1361⟩,
 ⟨[s6,s15,s1],2,14,8,10,1,2,510747090484339,6945243900,563621123897037,77,1475⟩,
 ⟨[s6,s15,s1],3,10,8,10,1,2,669444192823728,8676798500,737827239181263,91,1418⟩,
 ⟨[s6,s15,s1],4,9,8,10,1,2,881266890627392,10883189650,968142413801304,105,1404⟩,
 ⟨[s6,s15,s1],5,7,8,10,1,2,1044864921010282,12931301950,1149214285037139,120,1376⟩,
 ⟨[s6,s15,s1],6,6,8,10,1,2,1229390348388985,15137693100,1352210882167879,134,1361⟩,
 ⟨[s11,s12,s15,s1],2,14,8,10,1,1,566185370386330,8167983040,628337722374830,77,1475⟩,
 ⟨[s11,s12,s15,s1],3,10,8,10,1,1,743544769217506,10216849600,824040291013488,91,1418⟩,
 ⟨[s11,s12,s15,s1],4,9,8,10,1,1,978626518518287,12820750240,1080940947381989,105,1404⟩,
 ⟨[s11,s12,s15,s1],5,7,8,10,1,1,1162959738968741,15239639520,1285910347807165,120,1376⟩,
 ⟨[s11,s12,s15,s1],6,6,8,10,1,1,1369702918896300,17843540160,1514451127738104,134,1361⟩,
 ⟨[s6,s12,s15,s1],2,14,8,10,1,2,502623448328321,6945243900,555497481741019,77,1475⟩,
 ⟨[s6,s12,s15,s1],3,10,8,10,1,2,661866806293587,8676798500,730249852651122,91,1418⟩,
 ⟨[s6,s12,s15,s1],4,9,8,10,1,2,872849936807387,10883189650,959725459981299,105,1404⟩,
 ⟨[s6,s12,s15,s1],5,7,8,10,1,2,1037076051404972,12931301950,1141425415431829,120,1376⟩,
 ⟨[s6,s12,s15,s1],6,6,8,10,1,2,1221649302009254,15137693100,1344469835788148,134,1361⟩,
 ⟨[s6,s12,s15,s1,s8],2,14,8,10,1,2,942856598755654,13399136880,995737086061332,40,517⟩,
 ⟨[s6,s12,s15,s1,s8],3,10,8,10,1,2,1117733533992756,15071047520,1186122974599311,47,487⟩,
 ⟨[s6,s12,s15,s1,s8],4,9,8,10,1,2,1420031713346440,18114137560,1506914467468262,54,480⟩,
 ⟨[s6,s12,s15,s1,s8],5,7,8,10,1,2,1612684979010728,20700167800,1717042111903435,62,465⟩,
 ⟨[s6,s12,s15,s1,s8],6,6,8,10,1,2,1854005353271300,23743257840,1976834492614934,69,458⟩,
 ⟨[s6,s12,s15,s1,s7],2,14,8,10,1,2,942856598755654,13399136880,995737086061332,40,517⟩,
 ⟨[s6,s12,s15,s1,s7],3,10,8,10,1,2,1117733533992756,15071047520,1186122974599311,47,487⟩,
 ⟨[s6,s12,s15,s1,s7],4,9,8,10,1,2,1420031713346440,18114137560,1506914467468262,54,480⟩,
 ⟨[s6,s12,s15,s1,s7],5,7,8,10,1,2,1612684979010728,20700167800,1717042111903435,62,465⟩,
 ⟨[s6,s12,s15,s1,s7],6,6,8,10,1,2,1854005353271300,23743257840,1976834492614934,69,458⟩,
 ⟨[s17,s2],2,14,8,10,1,1,14398038301418778,59520235040,14850523504122890,60,1120⟩,
 ⟨[s17,s2],3,10,8,10,1,1,18163664124751340,74328829600,18748668507455831,71,1076⟩,
 ⟨[s17,s2],4,9,8,10,1,1,23335921802492158,93215112240,24079009397501876,82,1064⟩,
 ⟨[s17,s2],5,7,8,10,1,1,27442430765347927,110742165520,28335056080555004,93,1042⟩
]
theorem nBatch_63_ok : nBatch_63.all NormalEntry.ok = true := by decide +kernel
def nBatch_64 : List NormalEntry := [
 ⟨[s17,s2],6,6,8,10,1,1,32075214205802047,129628448160,33125901426250011,104,1031⟩,
 ⟨[s6,s2],2,14,6,10,0,1,1050677130733350,6945243900,1103551164146048,60,1120⟩,
 ⟨[s6,s2],3,10,6,10,0,1,1327339286125418,8676798500,1395722332482953,71,1076⟩,
 ⟨[s6,s2],4,9,6,10,0,1,1736439708821678,10883189650,1823315231995590,82,1064⟩,
 ⟨[s6,s2],5,7,8,10,0,1,2023727324804004,12931301950,2128076688830861,93,1042⟩,
 ⟨[s6,s2],6,6,8,10,0,1,2362793272590744,15137693100,2485613806369638,104,1031⟩,
 ⟨[s11,s12,s2],2,14,6,10,1,2,690251935771602,8167983040,752404287760102,60,1120⟩,
 ⟨[s11,s12,s2],3,10,8,10,1,2,883688696812935,10216849600,964184218608917,71,1076⟩,
 ⟨[s11,s12,s2],4,9,8,10,1,2,1154489975027008,12820750240,1256804403890710,82,1064⟩,
 ⟨[s11,s12,s2],5,7,8,10,1,2,1356455313094139,15239639520,1479405921932563,93,1042⟩,
 ⟨[s11,s12,s2],6,6,8,10,1,2,1588523177244158,17843540160,1733271386085962,104,1031⟩,
 ⟨[s6,s12,s2],2,14,8,10,1,2,628836700308353,6945243900,681710733721051,60,1120⟩,
 ⟨[s6,s12,s2],3,10,8,10,1,2,805834722381295,8676798500,874217768738830,71,1076⟩,
 ⟨[s6,s12,s2],4,9,6,10,1,2,1054795652301440,10883189650,1141671175475352,82,1064⟩,
 ⟨[s6,s12,s2],5,7,8,10,1,2,1238725884491166,12931301950,1343075248518023,93,1042⟩,
 ⟨[s6,s12,s2],6,6,8,10,1,2,1450772091213585,15137693100,1573592624992479,104,1031⟩,
 ⟨[s14,s15,s2],2,14,8,10,1,1,768727350495495,10900604120,851626992997619,60,1120⟩,
 ⟨[s14,s15,s2],3,10,8,10,1,1,988281198764912,13648573800,1095771941427622,71,1076⟩,
 ⟨[s14,s15,s2],4,9,8,10,1,1,1287199580339595,17133543220,1423882355396849,82,1064⟩,
 ⟨[s14,s15,s2],5,7,8,10,1,1,1518687727071767,20372846060,1683004742439327,93,1042⟩,
 ⟨[s14,s15,s2],6,6,8,10,1,1,1784562021644103,23857815480,1978049762341867,104,1031⟩,
 ⟨[s6,s15,s2],2,14,8,10,1,2,519990587050240,6945243900,572864620462938,60,1120⟩,
 ⟨[s6,s15,s2],3,10,8,10,1,2,668967946182673,8676798500,737350992540208,71,1076⟩,
 ⟨[s6,s15,s2],4,9,8,10,1,2,874868411627537,10883189650,961743934801449,82,1064⟩,
 ⟨[s6,s15,s2],5,7,8,10,1,2,1029508680878171,12931301950,1133858044905028,93,1042⟩,
 ⟨[s6,s15,s2],6,6,8,10,1,2,1206446094544706,15137693100,1329266628323600,104,1031⟩,
 ⟨[s11,s12,s15,s2],2,14,8,10,1,1,574810821877324,8167983040,636963173865824,60,1120⟩,
 ⟨[s11,s12,s15,s2],3,10,8,10,1,1,742297110768590,10216849600,822792632564572,71,1076⟩,
 ⟨[s11,s12,s15,s2],4,9,8,10,1,1,971256786786516,12820750240,1073571215650218,82,1064⟩,
 ⟨[s11,s12,s15,s2],5,7,8,10,1,1,1146458302065427,15239639520,1269408910903851,93,1042⟩,
 ⟨[s11,s12,s15,s2],6,6,8,10,1,1,1345423346640629,17843540160,1490171555482433,104,1031⟩,
 ⟨[s6,s12,s15,s2],2,14,8,10,1,2,511866944894221,6945243900,564740978306919,60,1120⟩
]
theorem nBatch_64_ok : nBatch_64.all NormalEntry.ok = true := by decide +kernel
def nBatch_65 : List NormalEntry := [
 ⟨[s6,s12,s15,s2],3,10,8,10,1,2,661390559652532,8676798500,729773606010067,71,1076⟩,
 ⟨[s6,s12,s15,s2],4,9,8,10,1,2,866451457807531,10883189650,953326980981443,82,1064⟩,
 ⟨[s6,s12,s15,s2],5,7,8,10,1,2,1021719811272861,12931301950,1126069175299718,93,1042⟩,
 ⟨[s6,s12,s15,s2],6,6,8,10,1,2,1198705048164975,15137693100,1321525581943869,104,1031⟩,
 ⟨[s6,s12,s15,s2,s7],2,14,8,10,1,2,847459286595728,13399136880,900339773901406,40,517⟩,
 ⟨[s6,s12,s15,s2,s7],3,10,8,10,1,2,1008092058017730,15071047520,1076481498624285,47,487⟩,
 ⟨[s6,s12,s15,s2,s7],4,9,8,10,1,2,1282225217209272,18114137560,1369107971331094,54,480⟩,
 ⟨[s6,s12,s15,s2,s7],5,7,8,10,1,2,1458666554378229,20700167800,1563023687270936,62,465⟩,
 ⟨[s6,s12,s15,s2,s7],6,6,8,10,1,2,1678464035055800,23743257840,1801293174399434,69,458⟩,
 ⟨[s0,s1,s2],2,14,8,10,1,1,1855154746744128,20251610120,2009071663046082,60,1120⟩,
 ⟨[s0,s1,s2],3,10,8,10,1,1,2373174659614946,25374663800,2572915410020399,71,1076⟩,
 ⟨[s0,s1,s2],4,9,8,10,1,1,3069777159350979,31862104220,3323836104173007,82,1064⟩,
 ⟨[s0,s1,s2],5,7,8,10,1,1,3626484010806530,37894749060,3932005548601189,93,1042⟩,
 ⟨[s0,s1,s2],6,6,8,10,1,1,4250627347490355,44382189480,4610445772637249,104,1031⟩,
 ⟨[s6,s1,s2],2,14,8,10,0,1,532006314058754,6945243900,584880347471452,60,1120⟩,
 ⟨[s6,s1,s2],3,10,1,1,0,1,688785051621345,8676798500,757168097978880,71,1076⟩,
 ⟨[s6,s1,s2],4,9,1,1,0,1,908316274383564,10883189650,995191797557476,82,1064⟩,
 ⟨[s6,s1,s2],5,7,1,1,0,1,1068905563746751,12931301950,1173254927773608,93,1042⟩,
 ⟨[s6,s1,s2],6,6,1,1,0,1,1254586492307689,15137693100,1377407026086583,104,1031⟩,
 ⟨[s11,s12,s1,s2],2,14,8,10,1,2,539829267473520,8167983040,601981619462020,60,1120⟩,
 ⟨[s11,s12,s1,s2],3,10,8,10,1,2,701597613834822,10216849600,782093135630804,71,1076⟩,
 ⟨[s11,s12,s1,s2],4,9,8,10,1,2,919373297172736,12820750240,1021687726036438,82,1064⟩,
 ⟨[s11,s12,s1,s2],5,7,8,10,1,2,1088068451465827,15239639520,1211019060304251,93,1042⟩,
 ⟨[s11,s12,s1,s2],6,6,1,1,1,2,1275528171328307,17843540160,1420276380170111,104,1031⟩,
 ⟨[s6,s12,s1,s2],2,14,8,10,1,2,476580562788763,6945243900,529454596201461,60,1120⟩,
 ⟨[s6,s12,s1,s2],3,10,8,10,1,2,621457526551509,8676798500,689840572909044,71,1076⟩,
 ⟨[s6,s12,s1,s2],4,9,8,10,1,2,816807524932020,10883189650,903683048105932,82,1064⟩,
 ⟨[s6,s12,s1,s2],5,7,8,10,1,2,966947217298675,12931301950,1071296581325532,93,1042⟩,
 ⟨[s6,s12,s1,s2],6,6,1,1,1,2,1134857015322676,15137693100,1257677549101570,104,1031⟩,
 ⟨[s6,s12,s1,s2,s7],2,14,8,10,1,2,812172904490270,13399136880,865053391795948,40,517⟩,
 ⟨[s6,s12,s1,s2,s7],3,10,8,10,1,2,968159024916707,15071047520,1036548465523262,47,487⟩,
 ⟨[s6,s12,s1,s2,s7],4,9,8,10,1,2,1232581284333761,18114137560,1319464038455583,54,480⟩
]
theorem nBatch_65_ok : nBatch_65.all NormalEntry.ok = true := by decide +kernel
def nBatch_66 : List NormalEntry := [
 ⟨[s6,s12,s1,s2,s7],5,7,8,10,1,2,1403893960404042,20700167800,1508251093296749,62,465⟩,
 ⟨[s6,s12,s1,s2,s7],6,6,1,1,1,2,1614616002213502,23743257840,1737445141557136,69,458⟩,
 ⟨[s14,s15,s1,s2],2,14,8,10,1,1,719409802521178,10900604120,802309445023302,60,1120⟩,
 ⟨[s14,s15,s1,s2],3,10,8,10,1,1,928577390940096,13648573800,1036068133602806,71,1076⟩,
 ⟨[s14,s15,s1,s2],4,9,8,10,1,1,1210026929373507,17133543220,1346709704430761,82,1064⟩,
 ⟨[s14,s15,s1,s2],5,7,8,10,1,1,1430647531983199,20372846060,1594964547350759,93,1042⟩,
 ⟨[s14,s15,s1,s2],6,6,8,10,1,1,1681445648141741,23857815480,1874933388839505,104,1031⟩,
 ⟨[s6,s15,s1,s2],2,14,8,10,1,2,468672628796069,6945243900,521546662208767,60,1120⟩,
 ⟨[s6,s15,s1,s2],3,10,8,10,1,2,606770703344491,8676798500,675153749702026,71,1076⟩,
 ⟨[s6,s15,s1,s2],4,9,8,10,1,2,794557491911741,10883189650,881433015085653,82,1064⟩,
 ⟨[s6,s15,s1,s2],5,7,8,10,1,2,937770875678230,12931301950,1042120239705087,93,1042⟩,
 ⟨[s6,s15,s1,s2],6,6,8,10,1,2,1100472204485723,15137693100,1223292738264617,104,1031⟩,
 ⟨[s6,s15,s1,s2,s7],2,14,8,10,1,2,804264970497577,13399136880,857145457803255,40,517⟩,
 ⟨[s6,s15,s1,s2,s7],3,10,8,10,1,2,953472201709689,15071047520,1021861642316244,47,487⟩,
 ⟨[s6,s15,s1,s2,s7],4,9,8,10,1,2,1210331251313482,18114137560,1297214005435304,54,480⟩,
 ⟨[s6,s15,s1,s2,s7],5,7,8,10,1,2,1374717618783597,20700167800,1479074751676304,62,465⟩,
 ⟨[s6,s15,s1,s2,s7],6,6,8,10,1,2,1580231191376548,23743257840,1703060330720182,69,458⟩,
 ⟨[s11,s12,s15,s1,s2],2,14,8,10,1,1,524110908698060,8167983040,586263260686560,60,1120⟩,
 ⟨[s11,s12,s15,s1,s2],3,10,8,10,1,1,680871279738268,10216849600,761366801534250,71,1076⟩,
 ⟨[s11,s12,s15,s1,s2],4,9,8,10,1,1,891917119802636,12820750240,994231548666338,82,1064⟩,
 ⟨[s11,s12,s15,s1,s2],5,7,8,10,1,1,1055865693636690,15239639520,1178816302475114,93,1042⟩,
 ⟨[s11,s12,s15,s1,s2],6,6,8,10,1,1,1240784774993038,17843540160,1385532983834842,104,1031⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,14,8,10,1,1,859703250399568,15768572704,921863202977732,40,517⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,10,8,10,1,1,1027572778103467,17750290912,1108075833340761,47,487⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,9,8,10,1,1,1307690879204377,21341800432,1410013829118271,54,480⟩,
 ⟨[s11,s12,s15,s1,s2,s8],5,7,8,10,1,1,1492812436742057,24396712848,1615772202653809,62,465⟩,
 ⟨[s11,s12,s15,s1,s2,s8],6,6,8,10,1,1,1720543761883864,27988222368,1865302115407876,69,458⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,14,8,10,1,1,859703250399568,15768572704,921863202977732,40,517⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,10,8,10,1,1,1027572778103467,17750290912,1108075833340761,47,487⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,9,8,10,1,1,1307690879204377,21341800432,1410013829118271,54,480⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,7,8,10,1,1,1492812436742057,24396712848,1615772202653809,62,465⟩,
 ⟨[s11,s12,s15,s1,s2,s7],6,6,8,10,1,1,1720543761883864,27988222368,1865302115407876,69,458⟩
]
theorem nBatch_66_ok : nBatch_66.all NormalEntry.ok = true := by decide +kernel
def nBatch_67 : List NormalEntry := [
 ⟨[s6,s18,s19,s20,s21,s22],4,14,6,10,0,1,8121138978048672,25113510420,8213057198773244,267,6434⟩,
 ⟨[s6,s23,s24,s25,s26,s27,s28],4,15,6,10,0,1,8871901631891971,34955338955,8964835387891056,237,5016⟩,
 ⟨[s6,s29,s30,s31,s32,s33,s34,s35],5,9,1,1,0,1,4173051039093989,31675290435,4279439056827023,196,2297⟩,
 ⟨[s36,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3917196618746588,51439362260,4081802516102974,207,1439⟩,
 ⟨[s6,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,0,1,3617896947441357,39066696760,3742769842767339,207,1439⟩,
 ⟨[s45,s46,s47,s48,s49,s50],2,41,6,10,1,4,10185521837374343,52288695303,10471755700106328,308,4268⟩,
 ⟨[s6,s46,s47,s48,s49,s50],2,41,6,10,0,1,6327142091041697,18258422830,6406951044379859,308,4268⟩,
 ⟨[s6,s16],2,44,6,10,0,1,4464051320783911,12055960840,4546845583520809,121,3912⟩,
 ⟨[s51,s52,s53,s54,s55,s56],2,51,6,10,1,4,2432348503295235,16715886472,2542650584527577,140,1975⟩,
 ⟨[s51,s52,s53,s54,s55,s56,s57],2,51,6,10,1,4,2893930099347535,18949109152,3004234413802557,131,1866⟩,
 ⟨[s6,s52,s53,s54,s55,s56,s57],2,51,6,10,0,1,2781886845760896,18967433810,2871668214312458,131,1866⟩,
 ⟨[s51,s52,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,1,4,4906659516912748,30246436641,5016975128695259,120,1717⟩,
 ⟨[s6,s52,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,0,1,4794616263326110,34271111445,4884412935555307,120,1717⟩,
 ⟨[s60,s61,s62,s63,s64,s65],2,54,6,10,1,4,2547489561634110,16329764896,2658059725715642,140,2009⟩,
 ⟨[s60,s61,s62,s63,s64,s65,s66],2,54,6,10,1,4,3042318903984194,18285357886,3152891023658716,131,1897⟩,
 ⟨[s6,s61,s62,s63,s64,s65,s66],2,54,6,10,0,1,2964701451347447,19804968740,3057475169294665,131,1897⟩,
 ⟨[s60,s61,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,1,4,5142973546218834,27336598344,5253554717133814,120,1739⟩,
 ⟨[s6,s61,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,0,1,5065356093582087,35088069690,5158145094630255,120,1739⟩,
 ⟨[s6,s69,s70,s71,s72],3,26,6,10,0,1,14148600269755456,28482428820,14233026034273071,632,11860⟩,
 ⟨[s6,s73,s74,s75,s76],3,27,6,10,0,1,10429584985583698,18766161210,10515002465866813,675,10805⟩,
 ⟨[s6,s77,s78,s79,s80],3,28,6,10,0,1,8697797818050660,16318523390,8784214282729065,545,8731⟩,
 ⟨[s6,s81,s82,s83,s84,s85],3,30,6,10,0,1,11423591708704804,24361652640,11512019080578679,458,6481⟩,
 ⟨[s86,s87,s88,s89,s90,s91],3,31,6,10,1,4,11970490985517610,58772118573,12297907233575208,363,4565⟩,
 ⟨[s6,s87,s88,s89,s90,s91],3,31,6,10,0,1,6886408086922944,17323316530,6975829852493819,363,4565⟩,
 ⟨[s92,s93,s94,s95,s96,s97],3,32,6,10,1,4,9514679361210365,50339121112,9816618842138865,308,3991⟩,
 ⟨[s6,s93,s94,s95,s96,s97,s98],3,32,6,10,0,1,7648329912788696,25586046880,7738761373123031,308,3797⟩,
 ⟨[s99,s100,s101,s102,s103,s104],3,34,6,10,1,4,7890401375494521,44330836956,8147973540150689,308,3590⟩,
 ⟨[s99,s100,s101,s102,s103,s104,s105],3,34,6,10,1,4,9479094610230594,59925861024,9736682369910830,261,3440⟩,
 ⟨[s6,s100,s101,s102,s103,s104,s105],3,34,6,10,0,1,6715959727121082,23499157020,6808391964631777,261,3440⟩,
 ⟨[s106,s107,s108,s109,s110,s111],3,39,6,10,1,4,6184502173149297,37562007540,6426807449383495,231,2943⟩,
 ⟨[s6,s107,s108,s109,s110,s111],3,39,6,10,0,1,4039898019139123,16991377350,4137330909035698,231,2943⟩,
 ⟨[s112,s113,s114,s115,s116,s117,s118],3,42,6,10,0,1,3549799621538110,24644256042,3700007109166713,155,1902⟩
]
theorem nBatch_67_ok : nBatch_67.all NormalEntry.ok = true := by decide +kernel
def nBatch_68 : List NormalEntry := [
 ⟨[s6,s113,s114,s115,s116,s117,s118],3,42,6,10,0,1,3067277997266515,18819499020,3167717011384090,155,1902⟩,
 ⟨[s112,s113,s114,s115,s116,s117,s118,s119],3,42,6,10,0,1,4377215120340212,29025828426,4527426989541199,149,1853⟩,
 ⟨[s6,s113,s114,s115,s116,s117,s118,s119],3,42,6,10,0,1,3894693496068617,23353530060,3995137044217232,149,1853⟩,
 ⟨[s120,s121,s122,s123,s124,s125,s126],3,44,6,10,1,2,3209193460957955,22922322396,3353215916525786,155,1786⟩,
 ⟨[s6,s121,s122,s123,s124,s125,s126],3,44,6,10,0,1,2841196934439151,19377855640,2943639370979566,155,1786⟩,
 ⟨[s120,s121,s122,s123,s124,s125,s126,s127,s128],3,44,6,10,1,2,5333365907169718,37510857743,5477402951272896,141,1655⟩,
 ⟨[s6,s121,s122,s123,s124,s125,s126,s127,s128],3,44,6,10,0,1,4965369380650915,35064918130,5067827504253820,141,1655⟩,
 ⟨[s129,s130,s131,s132,s133,s134,s135],3,48,6,10,1,2,3450124147494860,23670663792,3599787331338793,155,1830⟩,
 ⟨[s6,s130,s131,s132,s133,s134,s135],3,48,6,10,0,1,3086469803865594,20494568880,3192919085251689,155,1830⟩,
 ⟨[s129,s130,s131,s132,s133,s134,s135,s136,s137],3,48,6,10,1,2,5681688903496321,36682667094,5831365099343556,141,1686⟩,
 ⟨[s6,s130,s131,s132,s133,s134,s135,s136,s137],3,48,6,10,0,1,5318034559867055,36070655070,5424499417339340,141,1686⟩,
 ⟨[s138,s139,s140,s141,s142,s143,s144],3,52,6,10,0,1,3357845840134846,19239875184,3477159072114357,155,1861⟩,
 ⟨[s6,s139,s140,s141,s142,s143,s144],3,52,6,10,0,1,3319932367382194,21611282120,3430388493613969,155,1861⟩,
 ⟨[s138,s139,s140,s141,s142,s143,s144,s145,s146],3,52,6,10,0,1,5656768206356807,28519036032,5776090717497166,141,1708⟩,
 ⟨[s6,s139,s140,s141,s142,s143,s144,s145,s146],3,52,6,10,0,1,5618854733604155,36746337500,5729325994891310,141,1708⟩,
 ⟨[s6,s147,s148,s149,s150,s151,s152],4,19,6,10,0,1,9288532273443323,35236347570,9385489084234935,237,4879⟩,
 ⟨[s153,s154,s155,s156,s157,s158],4,25,8,10,1,2,9908580559388436,61231960081,10258005203314426,267,4206⟩,
 ⟨[s6,s154,s155,s156,s157,s158,s159],4,25,6,10,0,1,8057126032948026,30585560190,8160112353628126,237,4059⟩,
 ⟨[s160,s161,s162,s163,s164,s165],4,30,8,10,1,2,6317382128730045,39589374600,6573183196204304,211,3123⟩,
 ⟨[s6,s161,s162,s163,s164,s165],4,30,6,10,0,1,4159904288442387,17072039500,4267905562831687,211,3123⟩,
 ⟨[s6,s161,s162,s163,s164,s165,s166],4,30,6,10,0,1,5447600614503669,22436628430,5555607253481899,211,2934⟩,
 ⟨[s167,s168,s169,s170,s171,s172],4,33,6,10,1,4,4035612331274281,28202218344,4228567478728467,190,2278⟩,
 ⟨[s6,s168,s169,s170,s171,s172],4,33,6,10,0,1,3075423340624745,16576092280,3186441199404759,190,2278⟩,
 ⟨[s6,s168,s169,s170,s171,s172,s173],4,33,6,10,0,1,3560814667156528,18671564230,3671834621408492,179,2196⟩,
 ⟨[s167,s168,s169,s170,s171,s172],4,36,6,10,1,4,4355111039496863,29449959648,4554779160001375,190,2354⟩,
 ⟨[s6,s168,s169,s170,s171,s172],4,36,6,10,0,1,3326263802792826,17223129760,3440299388948254,190,2354⟩,
 ⟨[s167,s168,s169,s170,s171,s172],4,37,6,10,1,4,4463086553522941,29865873416,4664992331710895,190,2380⟩,
 ⟨[s174,s175,s176,s177,s178,s179,s180],4,43,6,10,1,2,3715180958936467,26493555357,3871822898651143,179,1832⟩,
 ⟨[s6,s175,s176,s177,s178,s179,s180],4,43,6,10,0,1,3357918141829564,21463347330,3478997822324408,179,1832⟩,
 ⟨[s174,s175,s176,s177,s178,s179,s180,s181,s182],4,43,6,10,1,2,6348409453233503,47469560385,6505072368953207,163,1702⟩,
 ⟨[s6,s175,s176,s177,s178,s179,s180,s181,s182],4,43,6,10,0,1,5991146636126599,39393889715,6112244247163828,163,1702⟩,
 ⟨[s183,s184,s185,s186,s187,s188,s189],4,50,6,10,0,1,3736552548222028,20908240900,3868029520904964,179,1852⟩
]
theorem nBatch_68_ok : nBatch_68.all NormalEntry.ok = true := by decide +kernel
def nBatch_69 : List NormalEntry := [
 ⟨[s6,s184,s185,s186,s187,s188,s189],4,50,6,10,0,1,3707119832767496,23417595500,3835241321632356,179,1852⟩,
 ⟨[s183,s184,s185,s186,s187,s188,s189,s190,s191],4,50,6,10,0,1,6333641545434198,31757411822,6465129367288056,163,1702⟩,
 ⟨[s6,s16,s3],4,50,6,10,0,1,9279242749915223,21228221500,9407362049406083,107,1387⟩,
 ⟨[s192,s29,s30,s31,s32,s33],5,12,8,10,1,2,4090614810037401,34499341712,4351400901632022,216,2546⟩,
 ⟨[s6,s29,s30,s31,s32,s33,s34,s35],5,12,1,1,0,1,4741773585310693,33294857130,4851193087186960,196,2366⟩,
 ⟨[s193,s194,s195,s196,s197,s198,s199],5,16,8,10,1,2,4239988802729448,37062658248,4470576824680297,203,2206⟩,
 ⟨[s6,s194,s195,s196,s197,s198,s199,s200],5,16,8,10,0,1,4474967697189997,30783739730,4588424507384248,196,2145⟩,
 ⟨[s193,s194,s195,s196,s197,s198],5,24,8,10,1,2,4639207826439269,34370672352,4882986490796862,216,2516⟩,
 ⟨[s6,s194,s195,s196,s197,s198],5,24,8,10,0,1,3322885455112925,16999649840,3444408120088054,216,2516⟩,
 ⟨[s201,s202,s203,s204,s205,s206,s207],5,29,6,10,1,4,3626559696657248,26573720448,3797737395732325,203,1838⟩,
 ⟨[s6,s202,s203,s204,s205,s206,s207],5,29,8,10,1,4,3166690053183918,19919520990,3293265412324427,203,1838⟩,
 ⟨[s6,s202,s203,s204,s205,s206,s207,s208],5,29,8,10,1,4,4249362405574025,26256224630,4375944101418174,196,1782⟩,
 ⟨[s209,s210,s211,s212,s213,s214,s215],5,34,6,10,1,4,3537551712422252,23764824424,3689827236502973,203,1745⟩,
 ⟨[s6,s210,s211,s212,s213,s214,s215],5,34,6,10,0,1,3306839329024671,21315412540,3438465858350960,203,1745⟩,
 ⟨[s209,s210,s211,s212,s213,s214,s215,s216,s217],5,34,6,10,1,4,6207555995635663,44735602438,6359852490494398,185,1623⟩,
 ⟨[s6,s210,s211,s212,s213,s214,s215,s216,s217],5,34,6,10,0,1,5976843612238082,40784110300,6108489610262131,185,1623⟩,
 ⟨[s218,s219,s220,s221,s222,s223,s224],5,42,6,10,0,1,3849126088102702,22705023908,3994075183654147,203,1782⟩,
 ⟨[s6,s225,s226,s5],5,42,6,10,0,1,6084982804164944,21709764860,6224689366714321,119,1393⟩,
 ⟨[s227,s228,s229,s230,s231,s232,s233],6,24,8,10,1,2,3843769684704224,27084019176,4028286116291182,227,1866⟩,
 ⟨[s6,s228,s229,s230,s231,s232,s233],6,24,8,10,0,1,3418823332345308,20888299440,3559905509621394,227,1866⟩,
 ⟨[s234,s235,s236,s237,s238,s239],2,64,6,10,0,1,3193118339434523,18343294848,3318217673537505,140,2233⟩,
 ⟨[s234,s235,s236,s237,s238,s239,s240],2,64,6,10,0,1,3845507334667092,20469187968,3970608794663194,131,2107⟩,
 ⟨[s6,s235,s236,s237,s238,s239,s240],2,64,6,10,0,1,3742393019714774,22596751840,3845141235647512,131,2107⟩,
 ⟨[s234,s235,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,0,1,6557143155144464,29610681216,6682253756633814,120,1928⟩,
 ⟨[s6,s235,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,0,1,6454028840192146,40072010080,6556794531383124,120,1928⟩,
 ⟨[s243,s244,s245,s246,s247,s248],3,62,6,10,0,1,3572887599915507,19067276976,3705078649002842,165,2184⟩,
 ⟨[s243,s244,s245,s246,s247,s248,s249],3,62,6,10,0,1,4173276959927873,21121561416,4305470063299648,155,2061⟩,
 ⟨[s6,s244,s245,s246,s247,s248,s249],3,62,6,10,0,1,4132889780719916,24403065220,4253363019065891,155,2061⟩,
 ⟨[s243,s244,s245,s246,s247,s248,s249,s250,s251],3,62,6,10,0,1,7052583247137220,29955132192,7184785184079771,141,1886⟩,
 ⟨[s6,s244,s245,s246,s247,s248,s249,s250,s251],3,62,6,10,0,1,7012196067929263,41332221640,7132686235431658,141,1886⟩,
 ⟨[s252,s253,s254,s255,s256,s257,s258],4,58,6,10,0,1,4273203829778602,21174326256,4408993618355298,179,1966⟩,
 ⟨[s252,s253,s254,s255,s256,s257,s258,s259,s260],4,58,6,10,0,1,7151721979677440,29389420272,7287519983348152,163,1800⟩
]
theorem nBatch_69_ok : nBatch_69.all NormalEntry.ok = true := by decide +kernel
def nBatch_70 : List NormalEntry := [
 ⟨[s6,s16,s3],4,58,6,10,0,1,10708612367248349,23111348140,10844779097433673,107,1502⟩,
 ⟨[s261,s262,s263,s264,s265,s266,s267],5,47,6,10,0,1,3906278135541048,20582985504,4040656805093957,203,1759⟩,
 ⟨[s6,s225,s226,s5],5,47,6,10,0,1,6744330883711626,22886719010,6889088397509383,119,1463⟩,
 ⟨[s6,s268,s269,s270,s271,s272,s273],6,27,6,10,0,1,3075222347948773,21725834370,3219348011574931,227,1527⟩,
 ⟨[s6,s268,s269,s270,s271,s272,s273,s274,s275],6,27,6,10,0,1,5178085045583207,38369632425,5322227353007420,207,1412⟩,
 ⟨[s6,s16,s8],2,44,6,10,0,1,7563981581874484,27110930880,7646790899581422,40,736⟩,
 ⟨[s6,s16,s8],2,48,6,10,0,1,8323350000796462,28939170080,8410149829223568,40,766⟩,
 ⟨[s6,s16,s8],2,51,6,10,0,1,8908686723539645,30310349480,8998479435006877,40,788⟩,
 ⟨[s6,s8],3,25,6,10,0,1,12532317208514788,21926944520,12615734985514993,47,597⟩,
 ⟨[s6,s8],3,30,6,10,0,1,14823240104081466,24212243520,14911667326546221,47,634⟩,
 ⟨[s6,s8],3,31,6,10,0,1,15294621669149714,24669303320,15384050780707379,47,641⟩,
 ⟨[s6,s8],3,32,6,10,0,1,15770402283032122,25126363120,15860833283682697,47,648⟩,
 ⟨[s6,s8],3,34,6,10,0,1,16735161510488017,26040482720,16827596289324412,47,663⟩,
 ⟨[s6,s8],3,39,6,10,0,1,19224041709959055,28325781720,19321485934260000,47,700⟩,
 ⟨[s6,s16,s8],3,42,6,10,0,1,9558624179969571,29696961120,9659074071549246,47,722⟩,
 ⟨[s6,s16,s8],3,44,6,10,0,1,10003765361240458,30611080720,10106219031005953,47,736⟩,
 ⟨[s6,s16,s8],3,48,6,10,0,1,10912117049853931,32439319920,11018578275991066,47,766⟩,
 ⟨[s6,s16,s8],3,52,6,10,0,1,11844560652357317,34267559120,11955029434866092,47,795⟩,
 ⟨[s6,s16,s8],5,29,6,10,0,1,10574208518917798,30755483400,10700794714020717,62,626⟩,
 ⟨[s6,s16,s8],2,64,6,10,0,1,11601742815383513,36252126880,11704504686691291,40,883⟩,
 ⟨[s6,s16,s8],3,62,6,10,0,1,14281071996535660,38838157120,14401559669973535,47,868⟩,
 ⟨[s6,s3,s8],4,58,6,10,0,1,16027383647534180,40510067760,16163567776439124,54,839⟩,
 ⟨[s6,s16,s8],5,47,6,10,0,1,15785813098021898,38982559800,15930586707660445,62,758⟩,
 ⟨[s6,s16,s8],6,27,6,10,0,1,11831860874766172,33341513640,11975998154071600,69,612⟩,
 ⟨[s6,s16,s7],2,44,6,10,0,1,7563981581874484,27110930880,7646790899581422,40,736⟩,
 ⟨[s6,s16,s7],2,48,6,10,0,1,8323350000796462,28939170080,8410149829223568,40,766⟩,
 ⟨[s6,s16,s7],2,51,6,10,0,1,8908686723539645,30310349480,8998479435006877,40,788⟩,
 ⟨[s6,s7],3,30,6,10,0,1,14823240104081466,24212243520,14911667326546221,47,634⟩,
 ⟨[s6,s7],3,31,6,10,0,1,15294621669149714,24669303320,15384050780707379,47,641⟩,
 ⟨[s6,s7],3,32,6,10,0,1,15770402283032122,25126363120,15860833283682697,47,648⟩,
 ⟨[s6,s16,s7],3,42,6,10,0,1,9558624179969571,29696961120,9659074071549246,47,722⟩,
 ⟨[s6,s16,s7],3,44,6,10,0,1,10003765361240458,30611080720,10106219031005953,47,736⟩
]
theorem nBatch_70_ok : nBatch_70.all NormalEntry.ok = true := by decide +kernel
def nBatch_71 : List NormalEntry := [
 ⟨[s6,s16,s7],3,48,6,10,0,1,10912117049853931,32439319920,11018578275991066,47,766⟩,
 ⟨[s6,s16,s7],3,52,6,10,0,1,11844560652357317,34267559120,11955029434866092,47,795⟩,
 ⟨[s6,s16,s7],5,29,6,10,0,1,10574208518917798,30755483400,10700794714020717,62,626⟩,
 ⟨[s6,s16,s7],2,64,6,10,0,1,11601742815383513,36252126880,11704504686691291,40,883⟩,
 ⟨[s6,s16,s7],3,62,6,10,0,1,14281071996535660,38838157120,14401559669973535,47,868⟩,
 ⟨[s6,s3,s7],4,58,6,10,0,1,16027383647534180,40510067760,16163567776439124,54,839⟩,
 ⟨[s6,s16,s7],5,47,6,10,0,1,15785813098021898,38982559800,15930586707660445,62,758⟩,
 ⟨[s6,s16,s7],6,27,6,10,0,1,11831860874766172,33341513640,11975998154071600,69,612⟩,
 ⟨[s11,s12,s29,s30,s31,s32,s33,s34,s35],5,9,8,10,1,2,4067153518345355,37324139634,4192474250195697,196,2297⟩,
 ⟨[s11,s12,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3720757294520409,46044305888,3867890265465481,207,1439⟩,
 ⟨[s11,s12,s46,s47,s48,s49,s50],2,41,6,10,1,2,4591508150907156,21465913088,4685027146292750,221,4268⟩,
 ⟨[s11,s12,s16],2,44,6,10,1,2,2388164843167253,14145684224,2485160223375877,121,3912⟩,
 ⟨[s11,s12,s52,s53,s54,s55,s56,s57],2,51,6,10,1,2,2845353340804460,22285486016,2950485505935962,131,1866⟩,
 ⟨[s11,s12,s52,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,1,2,4858082758369673,40324016310,4963232962031469,120,1717⟩,
 ⟨[s11,s12,s61,s62,s63,s64,s65,s66],2,54,6,10,1,2,3030944271436336,23268289664,3139561124423380,131,1897⟩,
 ⟨[s11,s12,s61,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,1,2,5131598913670976,41289002820,5240233787371176,120,1739⟩,
 ⟨[s11,s12],3,30,6,10,1,2,2608562010407173,13917076800,2712371161033675,262,4809⟩,
 ⟨[s11,s12,s87,s88,s89,s90,s91],3,31,6,10,1,2,4688914278124740,20379681408,4793895387786016,262,4565⟩,
 ⟨[s11,s12,s93,s94,s95,s96,s97,s98],3,32,6,10,1,2,6349721524856150,30101370112,6455877852636296,262,3797⟩,
 ⟨[s11,s12,s100,s101,s102,s103,s104,s105],3,34,6,10,1,2,5663206805438492,27642131016,5771691666839874,261,3440⟩,
 ⟨[s11,s12,s107,s108,s109,s110,s111],3,39,6,10,1,2,3545059031926445,19974876960,3659363708224601,231,2943⟩,
 ⟨[s11,s12,s113,s114,s115,s116,s117,s118],3,42,6,10,1,2,2958496615340262,22125987072,3076299932039028,155,1902⟩,
 ⟨[s11,s12,s113,s114,s115,s116,s117,s118,s119],3,42,6,10,1,2,3785912114142365,27473462016,3903720778316075,149,1853⟩,
 ⟨[s11,s12,s121,s122,s123,s124,s125,s126],3,44,6,10,1,2,2923318892278781,22781189504,3043453857040311,155,1786⟩,
 ⟨[s11,s12,s121,s122,s123,s124,s125,s126,s127,s128],3,44,6,10,1,2,5047491338490544,41260945912,5167644783008482,141,1655⟩,
 ⟨[s11,s12,s130,s131,s132,s133,s134,s135],3,48,6,10,1,2,3175791259360505,24091594368,3300589520247563,155,1830⟩,
 ⟨[s11,s12,s16,s276],3,48,6,10,1,2,8311619909148350,37172085216,8436431250526256,116,1510⟩,
 ⟨[s11,s12,s16,s276],3,52,6,10,1,2,9063803272614286,39445000176,9193278872627816,116,1581⟩,
 ⟨[s11,s12],4,19,6,10,1,2,2598512654379766,14670863840,2712526511787408,302,4362⟩,
 ⟨[s11,s12,s154,s155,s156,s157,s158,s159],4,25,6,10,1,2,6867376634029647,35988306784,6988430355938437,237,4059⟩,
 ⟨[s11,s12,s161,s162,s163,s164,s165],4,30,6,10,1,2,3694202911678222,20084987200,3821089519482598,211,3123⟩,
 ⟨[s11,s12,s161,s162,s163,s164,s165,s166],4,30,6,10,1,2,4981899237739504,26400271708,5108792160828388,211,2934⟩
]
theorem nBatch_71_ok : nBatch_71.all NormalEntry.ok = true := by decide +kernel
def nBatch_72 : List NormalEntry := [
 ⟨[s11,s12,s168,s169,s170,s171,s172],4,33,6,10,1,2,2913665791018002,19495070608,3044061082434888,190,2278⟩,
 ⟨[s11,s12,s168,s169,s170,s171,s172,s173],4,33,6,10,1,2,3399057117549786,21966488128,3529454880384192,179,2196⟩,
 ⟨[s11,s12,s168,s169,s170,s171,s172],4,36,6,10,1,2,3133988412804632,20253199936,3267893735879948,190,2354⟩,
 ⟨[s11,s12,s16,s277],4,36,6,10,1,2,8348956889468743,40244661208,8482882204005331,163,1869⟩,
 ⟨[s11,s12,s175,s176,s177,s178,s179,s180],4,43,6,10,1,2,3448379136493210,25242500288,3590477753770116,179,1832⟩,
 ⟨[s11,s12,s175,s176,s177,s178,s179,s180,s181,s182],4,43,6,10,1,2,6081607630790246,46359678482,6223727365245346,163,1702⟩,
 ⟨[s11,s12,s16,s3],4,50,6,10,1,2,5264571709571416,24953542400,5414858342791672,107,1387⟩,
 ⟨[s11,s12,s29,s30,s31,s32,s33,s34,s35],5,12,8,10,1,2,4605043164783073,39222947592,4733887853209079,196,2366⟩,
 ⟨[s11,s12,s194,s195,s196,s197,s198,s199,s200],5,16,8,10,1,2,4401943886066121,36255260848,4535481683828991,196,2145⟩,
 ⟨[s11,s12,s194,s195,s196,s197,s198],5,24,6,10,1,2,3183699202500901,20009594624,3326612908644763,216,2516⟩,
 ⟨[s11,s12,s202,s203,s204,s205,s206,s207],5,29,8,10,1,2,3225985998864196,23444995264,3374773236688208,203,1838⟩,
 ⟨[s11,s12,s202,s203,s204,s205,s206,s207,s208],5,29,8,10,1,2,4308658351254302,30908455920,4457453052538970,196,1782⟩,
 ⟨[s11,s12,s210,s211,s212,s213,s214,s215],5,34,6,10,1,2,3402556305616376,25083001344,3557215277725978,203,1745⟩,
 ⟨[s11,s12,s210,s211,s212,s213,s214,s215,s216,s217],5,34,6,10,1,2,6072560588829787,48008349084,6227242486287129,185,1623⟩,
 ⟨[s11,s12,s225,s226,s5],5,42,6,10,1,2,4926736248060016,25534791296,5090787826006786,119,1393⟩,
 ⟨[s11,s12,s16],7,1,1,1,1,2,2506102637875974,19717108096,2667909025236166,231,2963⟩,
 ⟨[s11,s12,s235,s236,s237,s238,s239,s240],2,64,6,10,1,2,3795464038643027,26544301824,3915696517815211,131,2107⟩,
 ⟨[s11,s12,s235,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,1,2,6507099859120399,47154770688,6627352948761447,120,1928⟩,
 ⟨[s11,s12,s16,s3],4,58,6,10,1,2,6082817545017235,27161205504,6242464448644867,107,1502⟩,
 ⟨[s261,s262,s263,s264,s265,s266,s267],5,46,6,10,0,1,3812336828146048,20292073472,3945066040001673,203,1735⟩,
 ⟨[s261,s262,s263,s264,s265,s266,s267,s278,s279],5,46,6,10,0,1,6218578195182198,29207703174,6351316322667525,185,1592⟩,
 ⟨[s11,s12,s225,s226,s5],5,46,6,10,1,2,5334909741104288,26638622848,5503658499906218,119,1449⟩,
 ⟨[s280,s268,s269,s270,s271,s272,s273],6,26,6,10,0,1,3033022608214062,20427672130,3173384146067636,227,1503⟩,
 ⟨[s280,s268,s269,s270,s271,s272,s273,s274,s275],6,26,6,10,0,1,5051366520088352,35378734840,5191743009004636,207,1390⟩,
 ⟨[s11,s12,s16,s8],2,44,6,10,1,2,5488095104257826,31866485824,5585108205268050,40,736⟩,
 ⟨[s11,s12,s16,s8],2,48,6,10,1,2,6042255438718254,34012874240,6143915626186086,40,766⟩,
 ⟨[s11,s12,s16,s8],2,51,6,10,1,2,6469673464357214,35622665552,6574818966668252,40,788⟩,
 ⟨[s11,s12,s8],3,30,6,10,1,2,6213425071170015,28482232992,6317248786952709,47,634⟩,
 ⟨[s11,s12,s8],3,31,6,10,1,2,6406846963597879,29018830096,6511836712407843,47,641⟩,
 ⟨[s11,s12,s8],3,32,6,10,1,2,6602039497681886,29555427200,6708195279519120,47,648⟩,
 ⟨[s11,s12,s16,s8],3,44,6,10,1,2,7179632765353362,35994592448,7299780943517836,47,736⟩,
 ⟨[s11,s12,s16,s8],3,48,6,10,1,2,7838713914114134,38140980864,7963526224387688,47,766⟩
]
theorem nBatch_72_ok : nBatch_72.all NormalEntry.ok = true := by decide +kernel
def nBatch_73 : List NormalEntry := [
 ⟨[s11,s12,s8],4,30,6,10,1,2,7783676460047554,32610339616,7910575593204346,54,634⟩,
 ⟨[s11,s12,s10,s8],4,43,6,10,1,2,6928484329569957,39586101968,7070597290448543,54,729⟩,
 ⟨[s11,s12,s3,s8],4,50,6,10,1,2,7238343353164230,43342281696,7388648375123782,54,780⟩,
 ⟨[s11,s12,s8],5,16,6,10,1,2,5922952747882010,29226086784,6056483516470816,62,531⟩,
 ⟨[s11,s12,s13,s8],5,29,6,10,1,2,6290333772679993,36201849136,6439133767357877,62,626⟩,
 ⟨[s11,s12,s13,s8],5,34,6,10,1,2,7165905387044849,38884834656,7320578160987763,62,663⟩,
 ⟨[s11,s12,s5,s8],5,42,6,10,1,2,7557137706713492,43177611488,7721206927480454,62,722⟩,
 ⟨[s11,s12,s16,s8],7,1,1,1,1,2,3486865927402553,29433343472,3648682030998121,76,421⟩,
 ⟨[s11,s12,s16,s8],2,64,6,10,1,2,8438671442684195,42598427904,8558919975982459,40,883⟩,
 ⟨[s11,s12,s16,s8],3,62,6,10,1,2,10287070632882002,45653340320,10428207405537336,47,868⟩,
 ⟨[s11,s12,s3,s8],4,58,6,10,1,2,8503863206474538,47635058528,8663530583955194,54,839⟩,
 ⟨[s11,s12,s5,s8],5,46,6,10,1,2,8240903963197232,45323999904,8409671407376218,62,751⟩,
 ⟨[s11,s12,s16,s8],6,26,6,10,1,2,8094421836322189,38720164448,8262756535163681,69,604⟩,
 ⟨[s11,s12,s16,s7],2,44,6,10,1,2,5488095104257826,31866485824,5585108205268050,40,736⟩,
 ⟨[s11,s12,s16,s7],2,48,6,10,1,2,6042255438718254,34012874240,6143915626186086,40,766⟩,
 ⟨[s11,s12,s16,s7],2,51,6,10,1,2,6469673464357214,35622665552,6574818966668252,40,788⟩,
 ⟨[s11,s12,s7],3,30,6,10,1,2,6213425071170015,28482232992,6317248786952709,47,634⟩,
 ⟨[s11,s12,s7],3,31,6,10,1,2,6406846963597879,29018830096,6511836712407843,47,641⟩,
 ⟨[s11,s12,s7],3,32,6,10,1,2,6602039497681886,29555427200,6708195279519120,47,648⟩,
 ⟨[s11,s12,s16,s7],3,44,6,10,1,2,7179632765353362,35994592448,7299780943517836,47,736⟩,
 ⟨[s11,s12,s16,s7],3,48,6,10,1,2,7838713914114134,38140980864,7963526224387688,47,766⟩,
 ⟨[s11,s12,s7],4,30,6,10,1,2,7783676460047554,32610339616,7910575593204346,54,634⟩,
 ⟨[s11,s12,s10,s7],4,43,6,10,1,2,6928484329569957,39586101968,7070597290448543,54,729⟩,
 ⟨[s11,s12,s3,s7],4,50,6,10,1,2,7238343353164230,43342281696,7388648375123782,54,780⟩,
 ⟨[s11,s12,s7],5,16,6,10,1,2,5922952747882010,29226086784,6056483516470816,62,531⟩,
 ⟨[s11,s12,s13,s7],5,29,6,10,1,2,6290333772679993,36201849136,6439133767357877,62,626⟩,
 ⟨[s11,s12,s13,s7],5,34,6,10,1,2,7165905387044849,38884834656,7320578160987763,62,663⟩,
 ⟨[s11,s12,s5,s7],5,42,6,10,1,2,7557137706713492,43177611488,7721206927480454,62,722⟩,
 ⟨[s11,s12,s16,s7],7,1,1,1,1,2,3486865927402553,29433343472,3648682030998121,76,421⟩,
 ⟨[s11,s12,s16,s7],2,64,6,10,1,2,8438671442684195,42598427904,8558919975982459,40,883⟩,
 ⟨[s11,s12,s16,s7],3,62,6,10,1,2,10287070632882002,45653340320,10428207405537336,47,868⟩,
 ⟨[s11,s12,s3,s7],4,58,6,10,1,2,8503863206474538,47635058528,8663530583955194,54,839⟩
]
theorem nBatch_73_ok : nBatch_73.all NormalEntry.ok = true := by decide +kernel
def nBatch_74 : List NormalEntry := [
 ⟨[s11,s12,s5,s7],5,46,6,10,1,2,8240903963197232,45323999904,8409671407376218,62,751⟩,
 ⟨[s11,s12,s16,s7],6,26,6,10,1,2,8094421836322189,38720164448,8262756535163681,69,604⟩,
 ⟨[s6,s12],2,15,8,10,1,2,1047159412255118,7103522750,1101030774566908,221,4199⟩,
 ⟨[s6,s12],2,24,8,10,1,2,1447267020485072,8528032400,1510114342888690,221,4565⟩,
 ⟨[s6,s12],3,15,8,10,1,2,1624479000428344,9468192750,1697869998345679,262,4199⟩,
 ⟨[s6,s12],3,19,8,10,1,2,1846431137991623,10101308150,1923828497156798,262,4362⟩,
 ⟨[s6,s12,s29,s30,s31,s32,s33,s34,s35],5,9,8,10,1,2,3943275414940589,31675290435,4049663432673623,196,2297⟩,
 ⟨[s6,s12,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3574030841901679,39066696760,3698903737227661,207,1439⟩,
 ⟨[s6,s12],2,30,8,10,1,2,1726290803194773,9477705500,1795122098992943,221,4809⟩,
 ⟨[s6,s12],2,35,8,10,1,2,1966318258917738,10269099750,2040136199211368,221,5012⟩,
 ⟨[s6,s12,s46,s47,s48,s49,s50],2,41,8,10,1,2,4466713924983112,18258422830,4546522878321274,221,4268⟩,
 ⟨[s6,s12,s16],2,44,8,10,1,2,2255411359026770,12055960840,2338205621763668,121,3912⟩,
 ⟨[s6,s12,s52,s53,s54,s55,s56,s57],2,51,6,10,1,2,2693356304056090,18967433810,2783137672607652,131,1866⟩,
 ⟨[s6,s12,s52,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,1,2,4706085721621304,34271111445,4795882393850501,120,1717⟩,
 ⟨[s6,s12,s61,s62,s63,s64,s65,s66],2,54,6,10,1,2,2870377464347468,19804968740,2963151182294686,131,1897⟩,
 ⟨[s6,s12,s61,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,1,2,4971032106582108,35088069690,5063821107630276,120,1739⟩,
 ⟨[s6,s12],3,23,8,10,1,2,2072751389075339,10734423550,2154155109488354,262,4524⟩,
 ⟨[s6,s12],3,25,8,10,1,2,2187549607691289,11050981250,2270956508728224,262,4606⟩,
 ⟨[s6,s12],3,26,8,10,1,2,2245358177211518,11209260100,2329766668560413,262,4646⟩,
 ⟨[s6,s12],3,27,8,10,1,2,2303439753679494,11367538950,2388849835340349,262,4687⟩,
 ⟨[s6,s12],3,28,8,10,1,2,2361794337095215,11525817800,2448206009068030,262,4728⟩,
 ⟨[s6,s12],3,30,8,10,1,2,2479322627250565,11842375500,2567737479847300,262,4809⟩,
 ⟨[s6,s12,s87,s88,s89,s90,s91],3,31,8,10,1,2,4556891587962980,17323316530,4646313353533855,262,4565⟩,
 ⟨[s6,s12,s93,s94,s95,s96,s97,s98],3,32,8,10,1,2,6214895146626396,25586046880,6305326606960731,262,3797⟩,
 ⟨[s6,s12,s100,s101,s102,s103,s104,s105],3,34,8,10,1,2,5522711906688981,23499157020,5615144144199676,261,3440⟩,
 ⟨[s6,s12,s107,s108,s109,s110,s111],3,39,8,10,1,2,3390036165070697,16991377350,3487469054967272,231,2943⟩,
 ⟨[s6,s12,s113,s114,s115,s116,s117,s118],3,42,8,10,1,2,2794512394388582,18819499020,2894951408506157,155,1902⟩,
 ⟨[s6,s12,s113,s114,s115,s116,s117,s118,s119],3,42,8,10,1,2,3621927893190685,23353530060,3722371441339300,149,1853⟩,
 ⟨[s6,s12,s121,s122,s123,s124,s125,s126],3,44,6,10,1,2,2752753152812536,19377855640,2855195589352951,155,1786⟩,
 ⟨[s6,s12,s121,s122,s123,s124,s125,s126,s127,s128],3,44,6,10,1,2,4876925599024299,35064918130,4979383722627204,141,1655⟩,
 ⟨[s6,s12,s130,s131,s132,s133,s134,s135],3,48,6,10,1,2,2993328438411869,20494568880,3099777719797964,155,1830⟩,
 ⟨[s6,s12,s16,s276],3,48,6,10,1,2,8129160592210589,31597677300,8235620976705104,116,1510⟩
]
theorem nBatch_74_ok : nBatch_74.all NormalEntry.ok = true := by decide +kernel
def nBatch_75 : List NormalEntry := [
 ⟨[s6,s12,s139,s140,s141,s142,s143,s144],3,52,6,10,1,2,3223094028848971,21611282120,3333550155080746,155,1861⟩,
 ⟨[s6,s12,s16,s276],3,52,6,10,1,2,8868618930278392,33531518420,8979086976746467,116,1581⟩,
 ⟨[s6,s12],4,19,6,10,1,2,2470594284455020,12465978150,2567528324877212,302,4362⟩,
 ⟨[s6,s12,s154,s155,s156,s157,s158,s159],4,25,6,10,1,2,6721543891213061,30585560190,6824530211893161,237,4059⟩,
 ⟨[s6,s12,s161,s162,s163,s164,s165],4,30,6,10,1,2,3532880532207486,17072039500,3640881806596786,211,3123⟩,
 ⟨[s6,s12,s161,s162,s163,s164,s165,s166],4,30,6,10,1,2,4820576858268768,22436628430,4928583497246998,211,2934⟩,
 ⟨[s6,s12,s168,s169,s170,s171,s172],4,33,6,10,1,2,2742804833219656,16576092280,2853822691999670,190,2278⟩,
 ⟨[s6,s12,s168,s169,s170,s171,s172,s173],4,33,6,10,1,2,3228196159751440,18671564230,3339216114003404,179,2196⟩,
 ⟨[s6,s12,s168,s169,s170,s171,s172],4,36,6,10,1,2,2953405277428795,17223129760,3067440863584223,190,2354⟩,
 ⟨[s6,s12,s175,s176,s177,s178,s179,s180],4,43,6,10,1,2,3243441045156385,21463347330,3364520725651229,179,1832⟩,
 ⟨[s6,s12,s175,s176,s177,s178,s179,s180,s181,s182],4,43,6,10,1,2,5876669539453421,39393889715,5997767150490650,163,1702⟩,
 ⟨[s6,s12,s16,s3],4,50,6,10,1,2,5036190841228640,21228221500,5164310140719500,107,1387⟩,
 ⟨[s6,s12,s29,s30,s31,s32,s33,s34,s35],5,12,6,10,1,2,4471770249770057,33294857130,4581189751646324,196,2366⟩,
 ⟨[s6,s12,s194,s195,s196,s197,s198,s199,s200],5,16,8,10,1,2,4255903421278987,30783739730,4369360231473238,196,2145⟩,
 ⟨[s6,s12,s194,s195,s196,s197,s198],5,24,6,10,1,2,3011070606814270,16999649840,3132593271789399,216,2516⟩,
 ⟨[s6,s12,s202,s203,s204,s205,s206,s207],5,29,8,10,1,2,3035790672726678,19919520990,3162366031867187,203,1838⟩,
 ⟨[s6,s12,s202,s203,s204,s205,s206,s207,s208],5,29,8,10,1,2,4118463025116785,26256224630,4245044720960934,196,1782⟩,
 ⟨[s6,s12,s210,s211,s212,s213,s214,s215],5,34,6,10,1,2,3192541215257835,21315412540,3324167744584124,203,1745⟩,
 ⟨[s6,s12,s210,s211,s212,s213,s214,s215,s216,s217],5,34,6,10,1,2,5862545498471246,40784110300,5994191496495295,185,1623⟩,
 ⟨[s6,s12,s225,s226,s5],5,42,6,10,1,2,4689563398685167,21709764860,4829269961234544,119,1393⟩,
 ⟨[s6,s12,s235,s236,s237,s238,s239,s240],2,64,6,10,1,2,3605005347140698,22596751840,3707753563073436,131,2107⟩,
 ⟨[s6,s12,s235,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,1,2,6316641167618070,40072010080,6419406858809048,120,1928⟩,
 ⟨[s6,s12,s244,s245,s246,s247,s248,s249],3,62,6,10,1,2,3993348987482936,24403065220,4113822225828911,155,2061⟩,
 ⟨[s6,s12,s244,s245,s246,s247,s248,s249,s250,s251],3,62,6,10,1,2,6872655274692283,41332221640,6993145442194678,141,1886⟩,
 ⟨[s6,s12,s16,s3],4,58,6,10,1,2,5825328507612684,23111348140,5961495237798008,107,1502⟩,
 ⟨[s6,s12,s225,s226,s5],5,47,6,10,1,2,5181975271211744,22886719010,5326732785009501,119,1463⟩,
 ⟨[s6,s12,s268,s269,s270,s271,s272,s273],6,27,6,10,1,2,2994996640837623,21725834370,3139122304463781,227,1527⟩,
 ⟨[s6,s12,s268,s269,s270,s271,s272,s273,s274,s275],6,27,6,10,1,2,5097859338472056,38369632425,5242001645896269,207,1412⟩,
 ⟨[s6,s12,s8],2,15,8,10,1,2,2377779814171702,13856196680,2431657929157422,40,524⟩,
 ⟨[s6,s12,s8],2,24,8,10,1,2,3631451276607973,17969734880,3694308040714071,40,590⟩,
 ⟨[s6,s12,s8],3,15,8,10,1,2,3434636993898176,17356346520,3508035879969281,47,524⟩,
 ⟨[s6,s12,s8],3,19,8,10,1,2,4102677533258173,19184585720,4180083975700918,47,553⟩
]
theorem nBatch_75_ok : nBatch_75.all NormalEntry.ok = true := by decide +kernel
def nBatch_76 : List NormalEntry := [
 ⟨[s6,s12,s8],2,30,8,10,1,2,4545994214236067,20712093680,4614836744422417,40,634⟩,
 ⟨[s6,s12,s8],2,35,8,10,1,2,5356245335935246,22997392680,5430076004521806,40,670⟩,
 ⟨[s6,s12,s8],2,41,8,10,1,2,6386305247999050,25739751480,6466121682665862,40,714⟩,
 ⟨[s6,s12,s16,s8],2,44,8,10,1,2,5355341620117343,27110930880,5438150937824281,40,736⟩,
 ⟨[s6,s12,s16,s8],2,48,6,10,1,2,5898644574438806,28939170080,5985444402865912,40,766⟩,
 ⟨[s6,s12,s16,s8],2,51,6,10,1,2,6317676427608845,30310349480,6407469139076077,40,788⟩,
 ⟨[s6,s12,s8],3,23,8,10,1,2,4798722259634495,21012824920,4880136258448880,47,582⟩,
 ⟨[s6,s12,s8],3,25,8,10,1,2,5157246351902309,21926944520,5240664128902514,47,597⟩,
 ⟨[s6,s12,s8],3,26,8,10,1,2,5339133632168076,22384004320,5423553298261191,47,604⟩,
 ⟨[s6,s12,s8],3,27,8,10,1,2,5522771173027144,22841064120,5608192728213169,47,612⟩,
 ⟨[s6,s12,s8],3,28,8,10,1,2,5708158974479514,23298123920,5794582418758449,47,619⟩,
 ⟨[s6,s12,s8],3,30,8,10,1,2,6084185688013406,24212243520,6172612910478161,47,634⟩,
 ⟨[s6,s12,s8],3,31,8,10,1,2,6274824273436118,24669303320,6364253384993783,47,641⟩,
 ⟨[s6,s12,s8],3,32,8,10,1,2,6467213119452132,25126363120,6557644120102707,47,648⟩,
 ⟨[s6,s12,s8],3,34,8,10,1,2,6857241930875062,26040482720,6949676709711457,47,663⟩,
 ⟨[s6,s12,s8],3,39,8,10,1,2,7862943035303045,28325781720,7960387259603990,47,700⟩,
 ⟨[s6,s12,s16,s8],3,42,8,10,1,2,6692849654933022,29696961120,6793299546512697,47,722⟩,
 ⟨[s6,s12,s16,s8],3,44,6,10,1,2,7009572077597597,30611080720,7112025747363092,47,736⟩,
 ⟨[s6,s12,s16,s8],3,48,6,10,1,2,7656254597176373,32439319920,7762715823313508,47,766⟩,
 ⟨[s6,s12,s8],4,30,6,10,1,2,7622354080576818,27712393360,7730365995319978,54,634⟩,
 ⟨[s6,s12,s10,s8],4,43,6,10,1,2,6724502121916610,33654170760,6845593993234884,54,729⟩,
 ⟨[s6,s12,s3,s8],4,50,6,10,1,2,7009962484821453,36853589360,7138097409680173,54,780⟩,
 ⟨[s6,s12,s8],5,16,6,10,1,2,5776888911416063,24813706000,5890339751576584,62,531⟩,
 ⟨[s6,s12,s13,s8],5,29,6,10,1,2,6100439208995387,30755483400,6227025404098306,62,626⟩,
 ⟨[s6,s12,s13,s8],5,34,6,10,1,2,6958234862835915,33040782400,7089873117532064,62,663⟩,
 ⟨[s6,s12,s5,s8],5,42,6,10,1,2,7319964857338643,36697260800,7459686407383960,62,722⟩,
 ⟨[s6,s12,s16,s8],2,64,6,10,1,2,8248212751181866,36252126880,8350974622489644,40,883⟩,
 ⟨[s6,s12,s16,s8],3,62,6,10,1,2,10058645743007554,38838157120,10179133416445429,47,868⟩,
 ⟨[s6,s12,s3,s8],4,58,6,10,1,2,8246374169069987,40510067760,8382558297974931,54,839⟩,
 ⟨[s6,s12,s5,s8],5,47,6,10,1,2,8158365580415810,38982559800,8303139190054357,62,758⟩,
 ⟨[s6,s12,s16,s8],6,27,6,10,1,2,8102086000971226,33341513640,8246223280276654,69,612⟩,
 ⟨[s6,s12,s7],2,15,8,10,1,2,2377779814171702,13856196680,2431657929157422,40,524⟩
]
theorem nBatch_76_ok : nBatch_76.all NormalEntry.ok = true := by decide +kernel
def nBatch_77 : List NormalEntry := [
 ⟨[s6,s12,s7],2,24,8,10,1,2,3631451276607973,17969734880,3694308040714071,40,590⟩,
 ⟨[s6,s12,s7],3,15,8,10,1,2,3434636993898176,17356346520,3508035879969281,47,524⟩,
 ⟨[s6,s12,s7],3,19,8,10,1,2,4102677533258173,19184585720,4180083975700918,47,553⟩,
 ⟨[s6,s12,s7],2,30,8,10,1,2,4545994214236067,20712093680,4614836744422417,40,634⟩,
 ⟨[s6,s12,s7],2,35,8,10,1,2,5356245335935246,22997392680,5430076004521806,40,670⟩,
 ⟨[s6,s12,s7],2,41,8,10,1,2,6386305247999050,25739751480,6466121682665862,40,714⟩,
 ⟨[s6,s12,s16,s7],2,44,8,10,1,2,5355341620117343,27110930880,5438150937824281,40,736⟩,
 ⟨[s6,s12,s16,s7],2,48,6,10,1,2,5898644574438806,28939170080,5985444402865912,40,766⟩,
 ⟨[s6,s12,s16,s7],2,51,6,10,1,2,6317676427608845,30310349480,6407469139076077,40,788⟩,
 ⟨[s6,s12,s7],3,23,8,10,1,2,4798722259634495,21012824920,4880136258448880,47,582⟩,
 ⟨[s6,s12,s7],3,25,8,10,1,2,5157246351902309,21926944520,5240664128902514,47,597⟩,
 ⟨[s6,s12,s7],3,26,8,10,1,2,5339133632168076,22384004320,5423553298261191,47,604⟩,
 ⟨[s6,s12,s7],3,27,8,10,1,2,5522771173027144,22841064120,5608192728213169,47,612⟩,
 ⟨[s6,s12,s7],3,28,8,10,1,2,5708158974479514,23298123920,5794582418758449,47,619⟩,
 ⟨[s6,s12,s7],3,30,8,10,1,2,6084185688013406,24212243520,6172612910478161,47,634⟩,
 ⟨[s6,s12,s7],3,31,8,10,1,2,6274824273436118,24669303320,6364253384993783,47,641⟩,
 ⟨[s6,s12,s7],3,32,8,10,1,2,6467213119452132,25126363120,6557644120102707,47,648⟩,
 ⟨[s6,s12,s7],3,34,8,10,1,2,6857241930875062,26040482720,6949676709711457,47,663⟩,
 ⟨[s6,s12,s7],3,39,8,10,1,2,7862943035303045,28325781720,7960387259603990,47,700⟩,
 ⟨[s6,s12,s16,s7],3,42,8,10,1,2,6692849654933022,29696961120,6793299546512697,47,722⟩,
 ⟨[s6,s12,s16,s7],3,44,6,10,1,2,7009572077597597,30611080720,7112025747363092,47,736⟩,
 ⟨[s6,s12,s16,s7],3,48,6,10,1,2,7656254597176373,32439319920,7762715823313508,47,766⟩,
 ⟨[s6,s12,s7],4,30,6,10,1,2,7622354080576818,27712393360,7730365995319978,54,634⟩,
 ⟨[s6,s12,s10,s7],4,43,6,10,1,2,6724502121916610,33654170760,6845593993234884,54,729⟩,
 ⟨[s6,s12,s3,s7],4,50,6,10,1,2,7009962484821453,36853589360,7138097409680173,54,780⟩,
 ⟨[s6,s12,s7],5,16,6,10,1,2,5776888911416063,24813706000,5890339751576584,62,531⟩,
 ⟨[s6,s12,s13,s7],5,29,6,10,1,2,6100439208995387,30755483400,6227025404098306,62,626⟩,
 ⟨[s6,s12,s13,s7],5,34,6,10,1,2,6958234862835915,33040782400,7089873117532064,62,663⟩,
 ⟨[s6,s12,s5,s7],5,42,6,10,1,2,7319964857338643,36697260800,7459686407383960,62,722⟩,
 ⟨[s6,s12,s16,s7],2,64,6,10,1,2,8248212751181866,36252126880,8350974622489644,40,883⟩,
 ⟨[s6,s12,s16,s7],3,62,6,10,1,2,10058645743007554,38838157120,10179133416445429,47,868⟩,
 ⟨[s6,s12,s3,s7],4,58,6,10,1,2,8246374169069987,40510067760,8382558297974931,54,839⟩
]
theorem nBatch_77_ok : nBatch_77.all NormalEntry.ok = true := by decide +kernel
def nBatch_78 : List NormalEntry := [
 ⟨[s6,s12,s5,s7],5,47,6,10,1,2,8158365580415810,38982559800,8303139190054357,62,758⟩,
 ⟨[s6,s12,s16,s7],6,27,6,10,1,2,8102086000971226,33341513640,8246223280276654,69,612⟩,
 ⟨[s14,s15,s16],2,44,8,10,1,1,2197365628887359,18842267472,2326360393652375,121,3076⟩,
 ⟨[s14,s15],3,30,8,10,1,1,2177993894036190,18561905400,2316299565354220,148,2752⟩,
 ⟨[s14,s15],3,31,8,10,1,1,2229021180594028,18807571980,2368867598344824,148,2775⟩,
 ⟨[s14,s15],3,32,8,10,1,1,2280319679061846,19053238560,2421706843245408,148,2798⟩,
 ⟨[s14,s15,s114,s115,s116,s117,s118],3,42,8,10,1,1,3300965197429022,29520890616,3457767836926500,148,1902⟩,
 ⟨[s14,s15,s16,s117,s118,s119],3,42,8,10,1,1,4301322157268751,36674032248,4458131949907861,143,1853⟩,
 ⟨[s14,s15,s16,s276],3,48,8,10,1,1,6979832296104454,49620706632,7145898040015064,116,1510⟩,
 ⟨[s14,s15,s16,s276],3,52,8,10,1,1,7628127175960682,52652512744,7800357954742148,116,1581⟩,
 ⟨[s14,s15],4,30,8,10,1,1,2801123649508958,22292541400,2970251589324526,172,2752⟩,
 ⟨[s14,s15,s169,s170,s171,s172],4,33,8,10,1,1,3178490382075762,26017953424,3352256333840516,172,2278⟩,
 ⟨[s14,s15,s169,s170,s171,s172,s173],4,33,8,10,1,1,3668480018546569,29323887484,3842249276245383,172,2196⟩,
 ⟨[s14,s15,s169,s170,s171,s172],4,36,8,10,1,1,3399292240117084,27026627008,3577693487092584,172,2354⟩,
 ⟨[s14,s15,s16,s277],4,36,8,10,1,1,6927568323088680,53729979832,7105996273417004,163,1869⟩,
 ⟨[s14,s15,s9],4,37,8,10,1,1,3627220119609910,28513486268,3807167615623724,139,1646⟩,
 ⟨[s14,s15,s3],4,50,8,10,1,1,4581963645015844,33288682200,4781997824553292,107,1387⟩,
 ⟨[s14,s15,s195,s196,s197,s198,s199],5,16,8,10,1,1,3143081668865286,28528867736,3321348052581820,195,2206⟩,
 ⟨[s14,s15,s16,s198],5,24,8,10,1,1,3273123490333047,26722568672,3463780256485893,187,2516⟩,
 ⟨[s14,s15,s203,s204,s205,s206,s207],5,29,8,10,1,1,3640565546107185,31308906092,3838972016557061,195,1838⟩,
 ⟨[s14,s15,s16,s206,s207,s208],5,29,8,10,1,1,4877405921562565,41281501948,5075822364608297,187,1782⟩,
 ⟨[s14,s15,s225,s226,s5],5,42,8,10,1,1,4761319143848165,34080736088,4979865692823023,119,1393⟩,
 ⟨[s14,s15,s16],7,1,1,1,1,1,2245393597943591,26373110988,2461812385801279,231,2080⟩,
 ⟨[s14,s15,s16,s276],3,62,8,10,1,1,9349093188465682,60232028024,9536736554424288,116,1758⟩,
 ⟨[s14,s15,s3],4,58,8,10,1,1,5278421868389507,36227264312,5490817083941499,107,1502⟩,
 ⟨[s14,s15,s225,s226,s5],5,46,8,10,1,1,5134961687674957,35550027144,5359705800308559,119,1449⟩,
 ⟨[s6,s15,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3477559101212033,39066696760,3602431996538015,207,1439⟩,
 ⟨[s6,s15],2,41,6,10,1,4,1529626440605592,11218772850,1609428354293774,125,3006⟩,
 ⟨[s6,s15,s16],2,44,6,10,1,4,1664768242312410,12055960840,1747562505049308,121,3076⟩,
 ⟨[s6,s15,s16],2,48,6,10,1,4,1808724683269210,12722017280,1895508294543516,121,3168⟩,
 ⟨[s6,s15,s53,s54,s55,s56,s57],2,51,6,10,1,4,2568058286577437,18967433810,2657839655128999,125,1866⟩,
 ⟨[s6,s15,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,1,4,4588074232157202,34271111445,4677870904386399,120,1717⟩
]
theorem nBatch_78_ok : nBatch_78.all NormalEntry.ok = true := by decide +kernel
def nBatch_79 : List NormalEntry := [
 ⟨[s6,s15,s62,s63,s64,s65],2,54,6,10,1,4,2217955650887974,16376014640,2310725939881092,125,2009⟩,
 ⟨[s6,s15,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,1,4,4850465125565638,35088069690,4943254126613806,120,1739⟩,
 ⟨[s6,s15],3,30,8,10,1,2,1642425445002425,11842375500,1730840297599160,148,2752⟩,
 ⟨[s6,s15],3,31,8,10,1,2,1682590337086808,12000654350,1772006779995503,148,2775⟩,
 ⟨[s6,s15],3,32,8,10,1,2,1723630740342541,12158933200,1814048773563196,148,2798⟩,
 ⟨[s6,s15,s114,s115,s116,s117,s118],3,42,8,10,1,2,2638829208561516,18819499020,2739268222679091,148,1902⟩,
 ⟨[s6,s15,s16,s117,s118,s119],3,42,8,10,1,2,3639186168401245,23353530060,3739629716549860,143,1853⟩,
 ⟨[s6,s15,s122,s123,s124,s125,s126],3,44,8,10,1,2,2649119224010631,19377855640,2751561660551046,148,1786⟩,
 ⟨[s6,s15,s16,s281],3,44,8,10,1,2,5588978458061878,28876081630,5691430392828283,134,1629⟩,
 ⟨[s6,s15,s131,s132,s133,s134,s135],3,48,6,10,1,4,2891207580353975,20494568880,2997656861740070,148,1830⟩,
 ⟨[s6,s15,s16,s276],3,48,6,10,1,4,6248513758253257,31597677300,6354974142747772,116,1510⟩,
 ⟨[s6,s15,s140,s141,s142,s143,s144],3,52,6,10,1,4,3123903749078588,21611282120,3234359875310363,148,1861⟩,
 ⟨[s6,s15,s16,s276],3,52,6,10,1,4,6845454328519119,33531518420,6955922374987194,116,1581⟩,
 ⟨[s6,s15],4,30,8,10,1,2,2128405469130630,14207045500,2236403878525930,172,2752⟩,
 ⟨[s6,s15,s169,s170,s171,s172],4,33,8,10,1,2,2470299521386327,16576092280,2581317380166341,172,2278⟩,
 ⟨[s6,s15,s169,s170,s171,s172,s173],4,33,8,10,1,2,2960289157857134,18671564230,3071309112109098,172,2196⟩,
 ⟨[s6,s15,s169,s170,s171,s172],4,36,8,10,1,2,2655961136185175,17223129760,2769996722340603,172,2354⟩,
 ⟨[s6,s15,s9],4,37,8,10,1,2,2872071379312406,18168140710,2987113603924762,139,1646⟩,
 ⟨[s6,s15,s176,s177,s178,s179,s180],4,43,8,10,1,2,3117753945759755,21463347330,3238833626254599,172,1832⟩,
 ⟨[s6,s15,s3],4,50,6,10,0,1,3668422186562634,21228221500,3796541486053494,107,1387⟩,
 ⟨[s6,s15,s195,s196,s197,s198,s199],5,16,8,10,1,2,2533833514883886,18129559100,2647277670897507,195,2206⟩,
 ⟨[s6,s15,s16,s198],5,24,8,10,1,2,2551299319061167,16999649840,2672821984036296,187,2516⟩,
 ⟨[s6,s15,s203,s204,s205,s206,s207],5,29,8,10,1,2,2845586397096736,19919520990,2972161756237245,195,1838⟩,
 ⟨[s6,s15,s16,s206,s207,s208],5,29,8,10,1,2,4082426772552116,26256224630,4209008468396265,187,1782⟩,
 ⟨[s6,s15,s211,s212,s213,s214,s215],5,34,8,10,1,2,3049328330747731,21315412540,3180954860074020,195,1745⟩,
 ⟨[s6,s15,s211,s212,s213,s214,s215,s216],5,34,8,10,1,2,3906845291863922,24985818620,4038475491596291,195,1688⟩,
 ⟨[s6,s15,s225,s226,s5],5,42,8,10,1,2,3793417609352872,21709764860,3933124171902249,119,1393⟩,
 ⟨[s6,s15,s236,s237,s238,s239],2,64,6,10,1,4,2737215591296982,18532806240,2839959743284120,125,2233⟩,
 ⟨[s6,s15,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,1,4,6147477807820307,40072010080,6250243499011285,120,1928⟩,
 ⟨[s6,s15,s245,s246,s247,s248],3,62,6,10,1,4,3219652630875755,20466117920,3340121932274430,148,2184⟩,
 ⟨[s6,s15,s16,s276],3,62,6,10,1,4,8424622275850653,38366121220,8545109477252628,116,1758⟩,
 ⟨[s6,s15,s3],4,58,6,10,0,1,4247065767654522,23111348140,4383232497839846,107,1502⟩
]
theorem nBatch_79_ok : nBatch_79.all NormalEntry.ok = true := by decide +kernel

end Koala6978.Band78B.RescuePlansN1
