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
 ⟨[s0,s1,s2],3,42,8,10,1,1,5364202132459660,39928122360,5654776668224217,71,1431⟩,
 ⟨[s0,s1,s2],3,44,8,10,1,1,5571980022767694,40837713520,5868231670117195,71,1453⟩,
 ⟨[s0,s1,s2],3,52,8,10,1,1,6427338097949894,44476078160,6746298191639171,71,1542⟩,
 ⟨[s0,s1,s2],4,19,8,10,1,1,4078820854288818,36410060020,4361307971164246,82,1175⟩,
 ⟨[s0,s1,s2],4,25,8,10,1,1,4717156887042791,39138833500,5016700907150259,82,1242⟩,
 ⟨[s0,s1,s2],4,33,8,10,1,1,5602216952726405,42777198140,5924503510476593,82,1331⟩,
 ⟨[s0,s1,s2],4,36,8,10,1,1,5944116152046878,44141584880,6274931161413086,82,1364⟩,
 ⟨[s0,s1,s2],4,37,8,10,1,1,6059294943210180,44596380460,6392952769781728,82,1375⟩,
 ⟨[s0,s1,s2],4,43,8,10,1,1,6763096782890642,47325153940,7113811512694230,82,1442⟩,
 ⟨[s0,s1,s2,s3],4,50,8,10,1,1,7953354018054486,61828052200,8323979787624654,82,1387⟩,
 ⟨[s0,s1,s2],5,12,8,10,1,1,4188646519561964,40168726960,4508403450447663,93,1098⟩,
 ⟨[s4,s1,s2],5,24,8,10,1,1,4989043504087367,40867598160,5307852969684906,93,1231⟩,
 ⟨[s0,s1,s2],5,34,8,10,1,1,6873817836080976,50174229720,7256210496567251,93,1342⟩,
 ⟨[s0,s1,s2,s5],5,42,8,10,1,1,8260403172306416,63320830888,8665581969974883,93,1393⟩,
 ⟨[s6,s1,s2],2,15,8,10,0,1,558208881781149,7103522750,612080244092939,60,1131⟩,
 ⟨[s6,s1,s2],2,24,8,10,0,1,806343852278537,8528032400,869191174682155,60,1231⟩,
 ⟨[s6,s1,s2],3,15,8,10,0,1,853031739249144,9468192750,926422737166479,71,1131⟩,
 ⟨[s6,s1,s2],3,19,8,10,0,1,989071735532053,10101308150,1066469094697228,71,1175⟩,
 ⟨[s6,s1,s2],4,15,8,10,0,1,1147855217248583,11832862750,1240765850771463,82,1131⟩,
 ⟨[s6,s1,s2],5,9,10,10,0,1,1161349331267227,13247859650,1267718921569476,93,1064⟩,
 ⟨[s6,s1,s2],6,8,10,10,0,1,1360758935026761,15454250800,1485608217906783,104,1053⟩,
 ⟨[s6,s1,s2],2,30,8,10,0,1,982855443840869,9477705500,1051686739639039,60,1298⟩,
 ⟨[s6,s1,s2],2,35,6,10,0,1,1136723173721397,10269099750,1210541114015027,60,1353⟩,
 ⟨[s6,s1,s2],2,41,6,10,0,1,1329497244592934,11218772850,1409299158281116,60,1420⟩,
 ⟨[s6,s1,s2],2,48,6,10,0,1,1565611828250576,12326724800,1652395044232402,60,1497⟩,
 ⟨[s6,s1,s2],2,54,6,10,0,1,1777605609021341,13276397900,1870372798397719,60,1564⟩,
 ⟨[s6,s1,s2],3,23,8,10,0,1,1129054158545401,10734423550,1210457878958416,71,1220⟩,
 ⟨[s6,s1,s2],3,25,8,10,0,1,1200523836902491,11050981250,1283930737939426,71,1242⟩,
 ⟨[s6,s1,s2],3,26,8,10,0,1,1236628318050835,11209260100,1321036809399730,71,1253⟩,
 ⟨[s6,s1,s2],3,27,8,10,0,1,1272979138358930,11367538950,1358389220019785,71,1264⟩,
 ⟨[s6,s1,s2],3,28,8,10,0,1,1309576431372991,11525817800,1395988103345806,71,1275⟩,
 ⟨[s6,s1,s2],3,34,6,10,0,1,1534331665206554,12475490900,1626752879051129,71,1342⟩
]
theorem nBatch_40_ok : nBatch_40.all NormalEntry.ok = true := by decide +kernel
def nBatch_41 : List NormalEntry := [
 ⟨[s6,s1,s2],3,39,6,10,0,1,1728405987061665,13266885150,1825835152466040,71,1397⟩,
 ⟨[s6,s1,s2],3,42,6,10,0,1,1847807506051695,13741721700,1948241442391950,71,1431⟩,
 ⟨[s6,s1,s2],3,44,6,10,0,1,1928640524011353,14058279400,2031077640975528,71,1453⟩,
 ⟨[s6,s1,s2],3,52,6,10,0,1,2261828752011268,15324510200,2372278591471123,71,1542⟩,
 ⟨[s6,s1,s2],4,19,8,10,0,1,1312117081998601,12465978150,1409051122420793,82,1175⟩,
 ⟨[s6,s1,s2],4,25,8,10,0,1,1565901977020282,13415651250,1668871127791442,82,1242⟩,
 ⟨[s6,s1,s2],4,36,6,10,0,1,2054209040989355,15156718600,2168242560733623,82,1364⟩,
 ⟨[s6,s1,s2],4,37,6,10,0,1,2100079419120010,15314997450,2215118790589106,82,1375⟩,
 ⟨[s6,s1,s2],4,43,6,10,0,1,2380475891663467,16264670550,2501550373481531,82,1442⟩,
 ⟨[s6,s1,s2,s3],4,50,6,10,0,1,3060391147944887,21228221500,3188510447435747,82,1387⟩,
 ⟨[s6,s1,s2],5,12,10,10,0,1,1300907350854954,13722696200,1410307280570291,93,1098⟩,
 ⟨[s6,s1,s2],5,24,8,10,0,1,1881310480903242,15622042400,2002831768270931,93,1231⟩,
 ⟨[s6,s1,s2],5,34,6,10,0,1,2392082704710078,17204830900,2523705123454727,93,1342⟩,
 ⟨[s6,s1,s2,s5],5,42,6,10,0,1,3154488467226988,21709764860,3294195029776365,93,1393⟩,
 ⟨[s6,s1,s2],6,24,8,10,0,1,2239632456452732,17986712400,2380711732141778,104,1231⟩,
 ⟨[s6,s1,s2,s7,s8],2,30,8,10,0,1,1745799028223203,20712093680,1814641558409553,40,634⟩,
 ⟨[s6,s1,s2,s7,s8],2,35,6,10,0,1,2054339866687614,22997392680,2128170535274174,40,670⟩,
 ⟨[s6,s1,s2,s7,s8],2,41,6,10,0,1,2446040033307827,25739751480,2525856467974639,40,714⟩,
 ⟨[s6,s1,s2,s7,s8],2,48,6,10,0,1,2932598335070251,28939170080,3019398163497357,40,766⟩,
 ⟨[s6,s1,s2,s7,s8],2,54,6,10,0,1,3374998104376538,31681528880,3467783698883896,40,810⟩,
 ⟨[s6,s1,s2,s7,s8],3,23,8,10,0,1,1865630767645351,21012824920,1947044766459736,47,582⟩,
 ⟨[s6,s1,s2,s7,s8],3,25,8,10,0,1,2003103280943935,21926944520,2086521057944140,47,597⟩,
 ⟨[s6,s1,s2,s7,s8],3,26,8,10,0,1,2072814590637628,22384004320,2157234256730743,47,604⟩,
 ⟨[s6,s1,s2,s7,s8],3,27,8,10,0,1,2143175767986275,22841064120,2228597323172300,47,612⟩,
 ⟨[s6,s1,s2,s7,s8],3,28,8,10,0,1,2214187065385537,23298123920,2300610509664472,47,619⟩,
 ⟨[s6,s1,s2,s7,s8],3,34,6,10,0,1,2653901424055733,26040482720,2746336202892128,47,663⟩,
 ⟨[s6,s1,s2,s7,s8],3,39,6,10,0,1,3038207027841687,28325781720,3135651252142632,47,700⟩,
 ⟨[s6,s1,s2,s7,s8],3,42,6,10,0,1,3276590420639688,29696961120,3377040312219363,47,722⟩,
 ⟨[s6,s1,s2,s7,s8],3,44,6,10,0,1,3438762604145070,30611080720,3541216273910565,47,736⟩,
 ⟨[s6,s1,s2,s7,s8],3,52,6,10,0,1,4113450928147255,34267559120,4223919710656030,47,795⟩,
 ⟨[s6,s1,s2,s7,s8],4,19,8,10,0,1,2072767007901039,22684735560,2169711267080641,54,553⟩,
 ⟨[s6,s1,s2,s7,s8],4,25,8,10,0,1,2552701048254713,25427094360,2655682210468983,54,597⟩
]
theorem nBatch_41_ok : nBatch_41.all NormalEntry.ok = true := by decide +kernel
def nBatch_42 : List NormalEntry := [
 ⟨[s6,s1,s2,s7,s8],4,36,6,10,0,1,3493350404036501,30454752160,3607399221814329,54,678⟩,
 ⟨[s6,s1,s2,s9,s7,s8],4,37,6,10,0,1,3581171249233758,30911811960,3696226217517364,54,685⟩,
 ⟨[s6,s1,s2,s10,s7,s8],4,38,6,10,0,1,3648314683559694,31368871760,3764375802349078,54,692⟩,
 ⟨[s6,s1,s2,s10,s7,s8],4,43,6,10,0,1,4105158483670197,33654170760,4226250354988471,54,729⟩,
 ⟨[s6,s1,s2,s3,s7,s8],4,50,6,10,0,1,4624989184526501,36853589360,4753124109385221,54,780⟩,
 ⟨[s6,s1,s2,s7,s8],5,12,10,10,0,1,1928834429184672,22985466800,2038243621670609,62,502⟩,
 ⟨[s6,s1,s2,s7,s8],5,24,8,10,0,1,3008131129893161,28470184400,3129665265402850,62,590⟩,
 ⟨[s6,s1,s2,s7,s8],5,34,6,10,0,1,3979042616246393,33040782400,4110680870942542,62,663⟩,
 ⟨[s6,s1,s2,s5,s7,s8],5,42,6,10,0,1,4722259791741204,36697260800,4861981341786521,62,722⟩,
 ⟨[s6,s1,s2,s7,s8],6,24,8,10,0,1,3545175154414356,31970334240,3686268413725242,69,590⟩,
 ⟨[s11,s12,s1,s2],2,15,8,10,1,2,562819954948122,8352994400,626133726965280,60,1131⟩,
 ⟨[s11,s12,s1,s2],2,24,8,10,1,2,779396790619913,10018096640,853163342894993,60,1231⟩,
 ⟨[s11,s12,s1,s2],3,15,8,10,1,2,841462631886868,11141906400,927786560890480,71,1131⟩,
 ⟨[s11,s12,s1,s2],3,19,8,10,1,2,957666968479792,11881951840,1048653623249508,71,1175⟩,
 ⟨[s11,s12,s1,s2],4,14,8,10,1,2,1086318002553325,13745807040,1194482145688997,82,1120⟩,
 ⟨[s11,s12,s1,s2],4,15,8,10,1,2,1120105947677747,13930818400,1229440033667813,82,1131⟩,
 ⟨[s11,s12,s1,s2],5,9,8,10,1,2,1165207708416288,15609662240,1290506725789236,93,1064⟩,
 ⟨[s11,s12,s1,s2],6,8,8,10,1,2,1366604704555129,18213562880,1513709844757193,104,1053⟩,
 ⟨[s11,s12,s1,s2],2,30,8,10,1,2,933363095842673,11128164800,1014098168289701,60,1298⟩,
 ⟨[s11,s12,s1,s2],2,35,8,10,1,2,1066961093508778,12053221600,1153503266099096,60,1353⟩,
 ⟨[s11,s12,s1,s2],2,48,6,10,1,2,1436833436721361,14458369280,1538474069684233,60,1497⟩,
 ⟨[s11,s12,s1,s2],2,54,6,10,1,2,1618514484392467,15568437440,1727123637527287,60,1564⟩,
 ⟨[s11,s12,s1,s2],3,23,8,10,1,2,1078832176514917,12621997280,1174481557050737,71,1220⟩,
 ⟨[s11,s12,s1,s2],3,25,8,10,1,2,1140569588141342,12992020000,1238550331560214,71,1242⟩,
 ⟨[s11,s12,s1,s2],3,26,8,10,1,2,1171727013472967,13177031360,1270873438333365,71,1253⟩,
 ⟨[s11,s12,s1,s2],3,27,8,10,1,2,1203076856361167,13362042720,1303388962663091,71,1264⟩,
 ⟨[s11,s12,s1,s2],3,28,8,10,1,2,1234619210154384,13547054080,1336096997897834,71,1275⟩,
 ⟨[s11,s12,s1,s2],3,34,8,10,1,2,1427914891848120,14657122240,1536386768240726,71,1342⟩,
 ⟨[s11,s12,s1,s2],3,44,6,10,1,2,1765470330191360,16507235840,1885599020999226,71,1453⟩,
 ⟨[s11,s12,s1,s2],3,52,6,10,1,2,2049372917727916,17987326720,2178827060067990,71,1542⟩,
 ⟨[s11,s12,s1,s2],4,19,8,10,1,2,1258950232382734,14670863840,1372964089790376,82,1175⟩,
 ⟨[s11,s12,s1,s2],4,25,8,10,1,2,1476563169586618,15780932000,1597596684120624,82,1242⟩
]
theorem nBatch_42_ok : nBatch_42.all NormalEntry.ok = true := by decide +kernel
def nBatch_43 : List NormalEntry := [
 ⟨[s11,s12,s1,s2],4,33,8,10,1,2,1777491814141654,17261022880,1907884871510812,82,1331⟩,
 ⟨[s11,s12,s1,s2],4,36,8,10,1,2,1893515686905132,17816056960,2027418572837472,82,1364⟩,
 ⟨[s11,s12,s1,s2],4,37,8,10,1,2,1932575275979571,18001068320,2067648104766305,82,1375⟩,
 ⟨[s11,s12,s1,s2],4,43,6,10,1,2,2170972551829020,19111136480,2313065037742118,82,1442⟩,
 ⟨[s11,s12,s1,s2,s3],4,50,6,10,1,2,2799436360714640,24953542400,2949722993934896,82,1387⟩,
 ⟨[s11,s12,s1,s2],5,12,8,10,1,2,1281215431159376,16164696320,1410037061334110,93,1098⟩,
 ⟨[s11,s12,s1,s2],5,24,8,10,1,2,1770021396052459,18384832640,1912933477434337,93,1231⟩,
 ⟨[s11,s12,s1,s2],5,34,8,10,1,2,2204032616273952,20234946240,2358686740328450,93,1342⟩,
 ⟨[s11,s12,s1,s2],6,24,8,10,1,2,2100229742616791,21173744640,2266190333700935,104,1231⟩,
 ⟨[s11,s12,s1,s2,s8],2,30,8,10,1,2,1696306680225007,24354126368,1777054978633603,40,634⟩,
 ⟨[s11,s12,s1,s2,s8],2,35,8,10,1,2,1984577786474994,27037111888,2071134942955600,40,670⟩,
 ⟨[s11,s12,s1,s2,s8],2,48,6,10,1,2,2803819943541036,34012874240,2905480131008868,40,766⟩,
 ⟨[s11,s12,s1,s2,s8],2,54,6,10,1,2,3215906979747664,37232456864,3324537796901908,40,810⟩,
 ⟨[s11,s12,s1,s2,s8],3,23,8,10,1,2,1815408785614867,24726053264,1911070270206671,47,582⟩,
 ⟨[s11,s12,s1,s2,s8],3,25,8,10,1,2,1943149032182786,25799247472,2041142582829130,47,597⟩,
 ⟨[s11,s12,s1,s2,s8],3,26,8,10,1,2,2007913286059760,26335844576,2107072869733374,47,604⟩,
 ⟨[s11,s12,s1,s2,s8],3,27,8,10,1,2,2073273485988513,26872441680,2173599102689397,47,612⟩,
 ⟨[s11,s12,s1,s2,s8],3,28,8,10,1,2,2139229844166930,27409038784,2240721493895084,47,619⟩,
 ⟨[s11,s12,s1,s2,s8],3,34,8,10,1,2,2547484650697300,30628621408,2655972498589074,47,663⟩,
 ⟨[s11,s12,s1,s2,s8],3,44,6,10,1,2,3275592410325077,35994592448,3395740588489551,47,736⟩,
 ⟨[s11,s12,s1,s2,s8],3,52,6,10,1,2,3900995093863902,40287369280,4030471536246536,47,795⟩,
 ⟨[s11,s12,s1,s2,s8],4,19,8,10,1,2,2019600158285172,26707771472,2133626052600446,54,553⟩,
 ⟨[s11,s12,s1,s2,s8],4,25,8,10,1,2,2463362240821049,29927354096,2584409901777151,54,597⟩,
 ⟨[s11,s12,s1,s2,s8],4,33,8,10,1,2,3088424071631473,34220130928,3218834088108679,54,656⟩,
 ⟨[s11,s12,s1,s2,s8],4,36,8,10,1,2,3332657049952278,35829922240,3466577949749898,54,678⟩,
 ⟨[s11,s12,s1,s2,s9,s8],4,37,8,10,1,2,3413667106093320,36366519344,3548758300331078,54,685⟩,
 ⟨[s11,s12,s1,s2,s10,s8],4,38,8,10,1,2,3473945833927771,36903116448,3610207322605667,54,692⟩,
 ⟨[s11,s12,s1,s2,s10,s8],4,43,6,10,1,2,3895655143835750,39586101968,4037768104714336,54,729⟩,
 ⟨[s11,s12,s1,s2,s3,s8],4,50,6,10,1,2,4364034397296254,43342281696,4514339419255806,54,780⟩,
 ⟨[s11,s12,s1,s2,s8],5,12,8,10,1,2,1909142509489095,27079698368,2037975054665877,62,502⟩,
 ⟨[s11,s12,s1,s2,s8],5,24,8,10,1,2,2896842045042378,33518863616,3039769260455232,62,590⟩,
 ⟨[s11,s12,s1,s2,s13,s8],5,34,8,10,1,2,3790992527810267,38884834656,3945665301753181,62,663⟩
]
theorem nBatch_43_ok : nBatch_43.all NormalEntry.ok = true := by decide +kernel
def nBatch_44 : List NormalEntry := [
 ⟨[s11,s12,s1,s2,s5,s8],5,42,6,10,1,2,4469917732411012,43177611488,4633986953177974,62,722⟩,
 ⟨[s11,s12,s1,s2,s8],6,24,8,10,1,2,3405772440578415,37646970240,3571749504888159,69,590⟩,
 ⟨[s11,s12,s1,s2,s7],2,30,8,10,1,2,1696306680225007,24354126368,1777054978633603,40,634⟩,
 ⟨[s11,s12,s1,s2,s7],2,35,8,10,1,2,1984577786474994,27037111888,2071134942955600,40,670⟩,
 ⟨[s11,s12,s1,s2,s7],2,48,6,10,1,2,2803819943541036,34012874240,2905480131008868,40,766⟩,
 ⟨[s11,s12,s1,s2,s7],2,54,6,10,1,2,3215906979747664,37232456864,3324537796901908,40,810⟩,
 ⟨[s11,s12,s1,s2,s7],3,23,8,10,1,2,1815408785614867,24726053264,1911070270206671,47,582⟩,
 ⟨[s11,s12,s1,s2,s7],3,25,8,10,1,2,1943149032182786,25799247472,2041142582829130,47,597⟩,
 ⟨[s11,s12,s1,s2,s7],3,26,8,10,1,2,2007913286059760,26335844576,2107072869733374,47,604⟩,
 ⟨[s11,s12,s1,s2,s7],3,27,8,10,1,2,2073273485988513,26872441680,2173599102689397,47,612⟩,
 ⟨[s11,s12,s1,s2,s7],3,28,8,10,1,2,2139229844166930,27409038784,2240721493895084,47,619⟩,
 ⟨[s11,s12,s1,s2,s7],3,34,8,10,1,2,2547484650697300,30628621408,2655972498589074,47,663⟩,
 ⟨[s11,s12,s1,s2,s7],3,44,6,10,1,2,3275592410325077,35994592448,3395740588489551,47,736⟩,
 ⟨[s11,s12,s1,s2,s7],3,52,6,10,1,2,3900995093863902,40287369280,4030471536246536,47,795⟩,
 ⟨[s11,s12,s1,s2,s7],4,19,8,10,1,2,2019600158285172,26707771472,2133626052600446,54,553⟩,
 ⟨[s11,s12,s1,s2,s7],4,25,8,10,1,2,2463362240821049,29927354096,2584409901777151,54,597⟩,
 ⟨[s11,s12,s1,s2,s7],4,33,8,10,1,2,3088424071631473,34220130928,3218834088108679,54,656⟩,
 ⟨[s11,s12,s1,s2,s7],4,36,8,10,1,2,3332657049952278,35829922240,3466577949749898,54,678⟩,
 ⟨[s11,s12,s1,s2,s9,s7],4,37,8,10,1,2,3413667106093320,36366519344,3548758300331078,54,685⟩,
 ⟨[s11,s12,s1,s2,s10,s7],4,38,8,10,1,2,3473945833927771,36903116448,3610207322605667,54,692⟩,
 ⟨[s11,s12,s1,s2,s10,s7],4,43,6,10,1,2,3895655143835750,39586101968,4037768104714336,54,729⟩,
 ⟨[s11,s12,s1,s2,s3,s7],4,50,6,10,1,2,4364034397296254,43342281696,4514339419255806,54,780⟩,
 ⟨[s11,s12,s1,s2,s7],5,12,8,10,1,2,1909142509489095,27079698368,2037975054665877,62,502⟩,
 ⟨[s11,s12,s1,s2,s7],5,24,8,10,1,2,2896842045042378,33518863616,3039769260455232,62,590⟩,
 ⟨[s11,s12,s1,s2,s7],5,34,8,10,1,2,3790992527810267,38884834656,3945665301753181,62,663⟩,
 ⟨[s11,s12,s1,s2,s5,s7],5,42,6,10,1,2,4469917732411012,43177611488,4633986953177974,62,722⟩,
 ⟨[s11,s12,s1,s2,s7],6,24,8,10,1,2,3405772440578415,37646970240,3571749504888159,69,590⟩,
 ⟨[s11,s12,s1,s2,s7,s8],2,30,8,10,1,2,1696306680225007,24354126368,1777054978633603,40,634⟩,
 ⟨[s11,s12,s1,s2,s7,s8],2,35,8,10,1,2,1984577786474994,27037111888,2071134942955600,40,670⟩,
 ⟨[s11,s12,s1,s2,s7,s8],2,48,6,10,1,2,2803819943541036,34012874240,2905480131008868,40,766⟩,
 ⟨[s11,s12,s1,s2,s7,s8],2,54,6,10,1,2,3215906979747664,37232456864,3324537796901908,40,810⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,23,8,10,1,2,1815408785614867,24726053264,1911070270206671,47,582⟩
]
theorem nBatch_44_ok : nBatch_44.all NormalEntry.ok = true := by decide +kernel
def nBatch_45 : List NormalEntry := [
 ⟨[s11,s12,s1,s2,s7,s8],3,25,8,10,1,2,1943149032182786,25799247472,2041142582829130,47,597⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,26,8,10,1,2,2007913286059760,26335844576,2107072869733374,47,604⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,27,8,10,1,2,2073273485988513,26872441680,2173599102689397,47,612⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,28,8,10,1,2,2139229844166930,27409038784,2240721493895084,47,619⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,34,8,10,1,2,2547484650697300,30628621408,2655972498589074,47,663⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,44,6,10,1,2,3275592410325077,35994592448,3395740588489551,47,736⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,52,6,10,1,2,3900995093863902,40287369280,4030471536246536,47,795⟩,
 ⟨[s11,s12,s1,s2,s7,s8],4,19,8,10,1,2,2019600158285172,26707771472,2133626052600446,54,553⟩,
 ⟨[s11,s12,s1,s2,s7,s8],4,25,8,10,1,2,2463362240821049,29927354096,2584409901777151,54,597⟩,
 ⟨[s11,s12,s1,s2,s7,s8],4,33,8,10,1,2,3088424071631473,34220130928,3218834088108679,54,656⟩,
 ⟨[s11,s12,s1,s2,s7,s8],4,36,8,10,1,2,3332657049952278,35829922240,3466577949749898,54,678⟩,
 ⟨[s11,s12,s1,s2,s9,s7,s8],4,37,8,10,1,2,3413667106093320,36366519344,3548758300331078,54,685⟩,
 ⟨[s11,s12,s1,s2,s10,s7,s8],4,38,8,10,1,2,3473945833927771,36903116448,3610207322605667,54,692⟩,
 ⟨[s11,s12,s1,s2,s10,s7,s8],4,43,6,10,1,2,3895655143835750,39586101968,4037768104714336,54,729⟩,
 ⟨[s11,s12,s1,s2,s3,s7,s8],4,50,6,10,1,2,4364034397296254,43342281696,4514339419255806,54,780⟩,
 ⟨[s11,s12,s1,s2,s7,s8],5,12,8,10,1,2,1909142509489095,27079698368,2037975054665877,62,502⟩,
 ⟨[s11,s12,s1,s2,s7,s8],5,24,8,10,1,2,2896842045042378,33518863616,3039769260455232,62,590⟩,
 ⟨[s11,s12,s1,s2,s7,s8],5,34,8,10,1,2,3790992527810267,38884834656,3945665301753181,62,663⟩,
 ⟨[s11,s12,s1,s2,s5,s7,s8],5,42,6,10,1,2,4469917732411012,43177611488,4633986953177974,62,722⟩,
 ⟨[s11,s12,s1,s2,s7,s8],6,24,8,10,1,2,3405772440578415,37646970240,3571749504888159,69,590⟩,
 ⟨[s6,s12,s1,s2],2,15,8,10,1,2,497902955426473,7103522750,551774317738263,60,1131⟩,
 ⟨[s6,s12,s1,s2],2,24,8,10,1,2,696190314918417,8528032400,759037637322035,60,1231⟩,
 ⟨[s6,s12,s1,s2],3,15,8,10,1,2,749591249377737,9468192750,822982247295072,71,1131⟩,
 ⟨[s6,s12,s1,s2],3,19,8,10,1,2,857638384158487,10101308150,935035743323662,71,1175⟩,
 ⟨[s6,s12,s1,s2],4,14,8,10,1,2,969519989467549,11674583900,1061424771265601,82,1120⟩,
 ⟨[s6,s12,s1,s2],4,15,8,10,1,2,1001280075944660,11832862750,1094190709467540,82,1131⟩,
 ⟨[s6,s12,s1,s2],5,9,8,10,1,2,1037730657989676,13247859650,1144100248291925,93,1064⟩,
 ⟨[s6,s12,s1,s2],6,8,8,10,1,2,1217810913242041,15454250800,1342660196122063,104,1053⟩,
 ⟨[s6,s12,s1,s2],2,30,8,10,1,2,836125092570183,9477705500,904956388368353,60,1298⟩,
 ⟨[s6,s12,s1,s2],2,48,6,10,1,2,1293136985708271,12326724800,1379920201690097,60,1497⟩,
 ⟨[s6,s12,s1,s2],2,54,6,10,1,2,1457851985606098,13276397900,1550619174982476,60,1564⟩,
 ⟨[s6,s12,s1,s2],3,23,8,10,1,2,968438609059590,10734423550,1049842329472605,71,1220⟩
]
theorem nBatch_45_ok : nBatch_45.all NormalEntry.ok = true := by decide +kernel
def nBatch_46 : List NormalEntry := [
 ⟨[s6,s12,s1,s2],3,25,8,10,1,2,1024871169264605,11050981250,1108278070301540,71,1242⟩,
 ⟨[s6,s12,s1,s2],3,26,8,10,1,2,1053345578473707,11209260100,1137754069822602,71,1253⟩,
 ⟨[s6,s12,s1,s2],3,27,8,10,1,2,1081992013225170,11367538950,1167402094886025,71,1264⟩,
 ⟨[s6,s12,s1,s2],3,28,8,10,1,2,1110810564476940,11525817800,1197222236449755,71,1275⟩,
 ⟨[s6,s12,s1,s2],3,44,6,10,1,2,1595308292920830,14058279400,1697745409885005,71,1453⟩,
 ⟨[s6,s12,s1,s2],3,52,6,10,1,2,1854072254020360,15324510200,1964522093480215,71,1542⟩,
 ⟨[s6,s12,s1,s2],4,19,8,10,1,2,1130967356341362,12465978150,1227901396763554,82,1175⟩,
 ⟨[s6,s12,s1,s2],4,25,8,10,1,2,1330660353510294,13415651250,1433629504281454,82,1242⟩,
 ⟨[s6,s12,s1,s2],4,36,6,10,1,2,1712823248066302,15156718600,1826856767810570,82,1364⟩,
 ⟨[s6,s12,s1,s2],4,37,6,10,1,2,1748599339814182,15314997450,1863638711283278,82,1375⟩,
 ⟨[s6,s12,s1,s2],4,43,6,10,1,2,1966868772289516,16264670550,2087943254107580,82,1442⟩,
 ⟨[s6,s12,s1,s2,s3],4,50,6,10,1,2,2570919379337725,21228221500,2699038678828585,82,1387⟩,
 ⟨[s6,s12,s1,s2],5,12,8,10,1,2,1144155312756477,13722696200,1253555242471814,93,1098⟩,
 ⟨[s6,s12,s1,s2],5,24,8,10,1,2,1597326790901035,15622042400,1718848078268724,93,1231⟩,
 ⟨[s6,s12,s1,s2],5,34,6,10,1,2,1996236118955154,17204830900,2127858537699803,93,1342⟩,
 ⟨[s6,s12,s1,s2,s5],5,42,6,10,1,2,2663825048626102,21709764860,2803531611175479,93,1393⟩,
 ⟨[s6,s12,s1,s2],6,24,8,10,1,2,1897705655726362,17986712400,2038784931415408,104,1231⟩,
 ⟨[s6,s12,s1,s2,s8],2,15,8,10,1,2,857365301272170,13856196680,911243416257890,40,524⟩,
 ⟨[s6,s12,s1,s2,s8],2,24,8,10,1,2,1286844527752162,17969734880,1349701291858260,40,590⟩,
 ⟨[s6,s12,s1,s2,s8],3,15,8,10,1,2,1238300078627583,17356346520,1311698964698688,47,524⟩,
 ⟨[s6,s12,s1,s2,s8],3,19,8,10,1,2,1467052430851050,19184585720,1544458873293795,47,553⟩,
 ⟨[s6,s12,s1,s2,s8],4,14,8,10,1,2,1552810930193529,20399436560,1644724436844241,54,517⟩,
 ⟨[s6,s12,s1,s2,s8],4,15,8,10,1,2,1619235614381715,20856496360,1712155271538205,54,524⟩,
 ⟨[s6,s12,s1,s2,s8],5,9,8,10,1,2,1550015015737199,21614287400,1656392972467198,62,480⟩,
 ⟨[s6,s12,s1,s2,s8],6,8,8,10,1,2,1783120404508978,24657377440,1907978890515640,69,473⟩,
 ⟨[s6,s12,s1,s2,s8],2,30,8,10,1,2,1599068676952517,20712093680,1667911207138867,40,634⟩,
 ⟨[s6,s12,s1,s2,s8],2,48,6,10,1,2,2660123492527946,28939170080,2746923320955052,40,766⟩,
 ⟨[s6,s12,s1,s2,s8],2,54,6,10,1,2,3055244480961295,31681528880,3148030075468653,40,810⟩,
 ⟨[s6,s12,s1,s2,s8],3,23,8,10,1,2,1705015218159540,21012824920,1786429216973925,47,582⟩,
 ⟨[s6,s12,s1,s2,s8],3,25,8,10,1,2,1827450613306049,21926944520,1910868390306254,47,597⟩,
 ⟨[s6,s12,s1,s2,s8],3,26,8,10,1,2,1889531851060500,22384004320,1973951517153615,47,604⟩,
 ⟨[s6,s12,s1,s2,s8],3,27,8,10,1,2,1952188642852515,22841064120,2037610198038540,47,612⟩
]
theorem nBatch_46_ok : nBatch_46.all NormalEntry.ok = true := by decide +kernel
def nBatch_47 : List NormalEntry := [
 ⟨[s6,s12,s1,s2,s8],3,28,8,10,1,2,2015421198489485,23298123920,2101844642768420,47,619⟩,
 ⟨[s6,s12,s1,s2,s8],3,44,6,10,1,2,3105430373054547,30611080720,3207884042820042,47,736⟩,
 ⟨[s6,s12,s1,s2,s8],3,52,6,10,1,2,3705694430156346,34267559120,3816163212665121,47,795⟩,
 ⟨[s6,s12,s1,s2,s8],4,19,8,10,1,2,1891617282243800,22684735560,1988561541423402,54,553⟩,
 ⟨[s6,s12,s1,s2,s8],4,25,8,10,1,2,2317459424744725,25427094360,2420440586958995,54,597⟩,
 ⟨[s6,s12,s1,s2,s8],4,36,6,10,1,2,3151964611113449,30454752160,3266013428891277,54,678⟩,
 ⟨[s6,s12,s1,s2,s9,s8],4,37,6,10,1,2,3229691169927930,30911811960,3344746138211536,54,685⟩,
 ⟨[s6,s12,s1,s2,s10,s8],4,38,6,10,1,2,3286665989892851,31368871760,3402727108682235,54,692⟩,
 ⟨[s6,s12,s1,s2,s10,s8],4,43,6,10,1,2,3691551364296246,33654170760,3812643235614520,54,729⟩,
 ⟨[s6,s12,s1,s2,s3,s8],4,50,6,10,1,2,4135517415919339,36853589360,4263652340778059,54,780⟩,
 ⟨[s6,s12,s1,s2,s8],5,12,8,10,1,2,1772082391086196,22985466800,1881491583572133,62,502⟩,
 ⟨[s6,s12,s1,s2,s8],5,24,8,10,1,2,2724147439890954,28470184400,2845681575400643,62,590⟩,
 ⟨[s6,s12,s1,s2,s13,s8],5,34,6,10,1,2,3583196030491469,33040782400,3714834285187618,62,663⟩,
 ⟨[s6,s12,s1,s2,s5,s8],5,42,6,10,1,2,4231596373140317,36697260800,4371317923185634,62,722⟩,
 ⟨[s6,s12,s1,s2,s8],6,24,8,10,1,2,3203248353687986,31970334240,3344341612998872,69,590⟩,
 ⟨[s6,s12,s1,s2,s7],2,15,8,10,1,2,857365301272170,13856196680,911243416257890,40,524⟩,
 ⟨[s6,s12,s1,s2,s7],2,24,8,10,1,2,1286844527752162,17969734880,1349701291858260,40,590⟩,
 ⟨[s6,s12,s1,s2,s7],3,15,8,10,1,2,1238300078627583,17356346520,1311698964698688,47,524⟩,
 ⟨[s6,s12,s1,s2,s7],3,19,8,10,1,2,1467052430851050,19184585720,1544458873293795,47,553⟩,
 ⟨[s6,s12,s1,s2,s7],4,14,8,10,1,2,1552810930193529,20399436560,1644724436844241,54,517⟩,
 ⟨[s6,s12,s1,s2,s7],4,15,8,10,1,2,1619235614381715,20856496360,1712155271538205,54,524⟩,
 ⟨[s6,s12,s1,s2,s7],5,9,8,10,1,2,1550015015737199,21614287400,1656392972467198,62,480⟩,
 ⟨[s6,s12,s1,s2,s7],6,8,8,10,1,2,1783120404508978,24657377440,1907978890515640,69,473⟩,
 ⟨[s6,s12,s1,s2,s7],2,30,8,10,1,2,1599068676952517,20712093680,1667911207138867,40,634⟩,
 ⟨[s6,s12,s1,s2,s7],2,48,6,10,1,2,2660123492527946,28939170080,2746923320955052,40,766⟩,
 ⟨[s6,s12,s1,s2,s7],2,54,6,10,1,2,3055244480961295,31681528880,3148030075468653,40,810⟩,
 ⟨[s6,s12,s1,s2,s7],3,23,8,10,1,2,1705015218159540,21012824920,1786429216973925,47,582⟩,
 ⟨[s6,s12,s1,s2,s7],3,25,8,10,1,2,1827450613306049,21926944520,1910868390306254,47,597⟩,
 ⟨[s6,s12,s1,s2,s7],3,26,8,10,1,2,1889531851060500,22384004320,1973951517153615,47,604⟩,
 ⟨[s6,s12,s1,s2,s7],3,27,8,10,1,2,1952188642852515,22841064120,2037610198038540,47,612⟩,
 ⟨[s6,s12,s1,s2,s7],3,28,8,10,1,2,2015421198489485,23298123920,2101844642768420,47,619⟩,
 ⟨[s6,s12,s1,s2,s7],3,44,6,10,1,2,3105430373054547,30611080720,3207884042820042,47,736⟩
]
theorem nBatch_47_ok : nBatch_47.all NormalEntry.ok = true := by decide +kernel
def nBatch_48 : List NormalEntry := [
 ⟨[s6,s12,s1,s2,s7],3,52,6,10,1,2,3705694430156346,34267559120,3816163212665121,47,795⟩,
 ⟨[s6,s12,s1,s2,s7],4,19,8,10,1,2,1891617282243800,22684735560,1988561541423402,54,553⟩,
 ⟨[s6,s12,s1,s2,s7],4,25,8,10,1,2,2317459424744725,25427094360,2420440586958995,54,597⟩,
 ⟨[s6,s12,s1,s2,s7],4,36,6,10,1,2,3151964611113449,30454752160,3266013428891277,54,678⟩,
 ⟨[s6,s12,s1,s2,s9,s7],4,37,6,10,1,2,3229691169927930,30911811960,3344746138211536,54,685⟩,
 ⟨[s6,s12,s1,s2,s10,s7],4,38,6,10,1,2,3286665989892851,31368871760,3402727108682235,54,692⟩,
 ⟨[s6,s12,s1,s2,s10,s7],4,43,6,10,1,2,3691551364296246,33654170760,3812643235614520,54,729⟩,
 ⟨[s6,s12,s1,s2,s3,s7],4,50,6,10,1,2,4135517415919339,36853589360,4263652340778059,54,780⟩,
 ⟨[s6,s12,s1,s2,s7],5,12,8,10,1,2,1772082391086196,22985466800,1881491583572133,62,502⟩,
 ⟨[s6,s12,s1,s2,s7],5,24,8,10,1,2,2724147439890954,28470184400,2845681575400643,62,590⟩,
 ⟨[s6,s12,s1,s2,s7],5,34,6,10,1,2,3583196030491469,33040782400,3714834285187618,62,663⟩,
 ⟨[s6,s12,s1,s2,s5,s7],5,42,6,10,1,2,4231596373140317,36697260800,4371317923185634,62,722⟩,
 ⟨[s6,s12,s1,s2,s7],6,24,8,10,1,2,3203248353687986,31970334240,3344341612998872,69,590⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,15,8,10,1,2,857365301272170,13856196680,911243416257890,40,524⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,24,8,10,1,2,1286844527752162,17969734880,1349701291858260,40,590⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,15,8,10,1,2,1238300078627583,17356346520,1311698964698688,47,524⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,19,8,10,1,2,1467052430851050,19184585720,1544458873293795,47,553⟩,
 ⟨[s6,s12,s1,s2,s7,s8],4,14,8,10,1,2,1552810930193529,20399436560,1644724436844241,54,517⟩,
 ⟨[s6,s12,s1,s2,s7,s8],4,15,8,10,1,2,1619235614381715,20856496360,1712155271538205,54,524⟩,
 ⟨[s6,s12,s1,s2,s7,s8],5,9,8,10,1,2,1550015015737199,21614287400,1656392972467198,62,480⟩,
 ⟨[s6,s12,s1,s2,s7,s8],6,8,8,10,1,2,1783120404508978,24657377440,1907978890515640,69,473⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,30,8,10,1,2,1599068676952517,20712093680,1667911207138867,40,634⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,48,6,10,1,2,2660123492527946,28939170080,2746923320955052,40,766⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,54,6,10,1,2,3055244480961295,31681528880,3148030075468653,40,810⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,23,8,10,1,2,1705015218159540,21012824920,1786429216973925,47,582⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,25,8,10,1,2,1827450613306049,21926944520,1910868390306254,47,597⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,26,8,10,1,2,1889531851060500,22384004320,1973951517153615,47,604⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,27,8,10,1,2,1952188642852515,22841064120,2037610198038540,47,612⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,28,8,10,1,2,2015421198489485,23298123920,2101844642768420,47,619⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,44,6,10,1,2,3105430373054547,30611080720,3207884042820042,47,736⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,52,6,10,1,2,3705694430156346,34267559120,3816163212665121,47,795⟩,
 ⟨[s6,s12,s1,s2,s7,s8],4,19,8,10,1,2,1891617282243800,22684735560,1988561541423402,54,553⟩
]
theorem nBatch_48_ok : nBatch_48.all NormalEntry.ok = true := by decide +kernel
def nBatch_49 : List NormalEntry := [
 ⟨[s6,s12,s1,s2,s7,s8],4,25,8,10,1,2,2317459424744725,25427094360,2420440586958995,54,597⟩,
 ⟨[s6,s12,s1,s2,s7,s8],4,36,6,10,1,2,3151964611113449,30454752160,3266013428891277,54,678⟩,
 ⟨[s6,s12,s1,s2,s9,s7,s8],4,37,6,10,1,2,3229691169927930,30911811960,3344746138211536,54,685⟩,
 ⟨[s6,s12,s1,s2,s10,s7,s8],4,38,6,10,1,2,3286665989892851,31368871760,3402727108682235,54,692⟩,
 ⟨[s6,s12,s1,s2,s10,s7,s8],4,43,6,10,1,2,3691551364296246,33654170760,3812643235614520,54,729⟩,
 ⟨[s6,s12,s1,s2,s3,s7,s8],4,50,6,10,1,2,4135517415919339,36853589360,4263652340778059,54,780⟩,
 ⟨[s6,s12,s1,s2,s7,s8],5,12,8,10,1,2,1772082391086196,22985466800,1881491583572133,62,502⟩,
 ⟨[s6,s12,s1,s2,s7,s8],5,24,8,10,1,2,2724147439890954,28470184400,2845681575400643,62,590⟩,
 ⟨[s6,s12,s1,s2,s7,s8],5,34,6,10,1,2,3583196030491469,33040782400,3714834285187618,62,663⟩,
 ⟨[s6,s12,s1,s2,s5,s7,s8],5,42,6,10,1,2,4231596373140317,36697260800,4371317923185634,62,722⟩,
 ⟨[s6,s12,s1,s2,s7,s8],6,24,8,10,1,2,3203248353687986,31970334240,3344341612998872,69,590⟩,
 ⟨[s14,s15,s1,s2],2,15,8,10,1,1,748825702120001,11146270700,833261829642023,60,1131⟩,
 ⟨[s14,s15,s1,s2],2,24,8,10,1,1,1020059294649842,13357269920,1118323787350946,60,1231⟩,
 ⟨[s14,s15,s1,s2],3,15,8,10,1,1,1105485155007152,14876906700,1220679629833692,71,1131⟩,
 ⟨[s14,s15,s1,s2],3,19,8,10,1,1,1250708178613302,15859573020,1372065639170906,71,1175⟩,
 ⟨[s14,s15,s1,s2],4,14,8,10,1,1,1419670957330377,18361876120,1564078771615801,82,1120⟩,
 ⟨[s14,s15,s1,s2],4,15,8,10,1,1,1462145382411442,18607542700,1608098204542500,82,1131⟩,
 ⟨[s14,s15,s1,s2],5,9,8,10,1,1,1526946761040058,20864179220,1694362314924622,93,1064⟩,
 ⟨[s14,s15,s1,s2],6,8,8,10,1,1,1788563882016709,24349148640,1985158684057213,104,1053⟩,
 ⟨[s14,s15,s1,s2],2,30,8,10,1,1,1212582241298509,14831269400,1320065644119001,60,1298⟩,
 ⟨[s14,s15,s1,s2],2,35,8,10,1,1,1379654986739140,16059602300,1494820814659122,60,1353⟩,
 ⟨[s14,s15,s1,s2],2,41,8,10,1,1,1587968484578410,17533601780,1712353222617780,60,1420⟩,
 ⟨[s14,s15,s1,s2],2,48,8,10,1,1,1841791623817713,19253267840,1976931756996369,60,1497⟩,
 ⟨[s14,s15,s1,s2],2,54,8,10,1,1,2068603502661890,20727267320,2212962545959934,60,1564⟩,
 ⟨[s14,s15,s1,s2],3,23,8,10,1,1,1399610636079279,16842239340,1527131082367947,71,1220⟩,
 ⟨[s14,s15,s1,s2],3,25,8,10,1,1,1475562165329431,17333572500,1606164104483631,71,1242⟩,
 ⟨[s14,s15,s1,s2],3,26,8,10,1,1,1514131574022880,17579239080,1646274259609846,71,1253⟩,
 ⟨[s14,s15,s1,s2],3,27,8,10,1,1,1552938094166988,17824905660,1686621526186720,71,1264⟩,
 ⟨[s14,s15,s1,s2],3,28,8,10,1,1,1591981819400553,18070572240,1727205997853051,71,1275⟩,
 ⟨[s14,s15,s1,s2],3,34,8,10,1,1,1831224304786764,19544571720,1975692961835858,71,1342⟩,
 ⟨[s14,s15,s1,s2],3,39,8,10,1,1,2037114908325511,20772904620,2189287297538435,71,1397⟩,
 ⟨[s14,s15,s1,s2],3,42,8,10,1,1,2163495207639082,21509904360,2320289836150304,71,1431⟩
]
theorem nBatch_49_ok : nBatch_49.all NormalEntry.ok = true := by decide +kernel
def nBatch_50 : List NormalEntry := [
 ⟨[s14,s15,s1,s2],3,44,8,10,1,1,2248934515435099,22001237520,2408810636811853,71,1453⟩,
 ⟨[s14,s15,s1,s2],3,52,8,10,1,1,2600178024981561,23966570160,2772380117820443,71,1542⟩,
 ⟨[s14,s15,s1,s2],4,19,8,10,1,1,1634342859116277,19590209020,1786475712629871,82,1175⟩,
 ⟨[s14,s15,s1,s2],4,25,8,10,1,1,1899686739521138,21064208500,2061089640108536,82,1242⟩,
 ⟨[s14,s15,s1,s2],4,33,8,10,1,1,2269401822864617,23029541140,2443164786217087,82,1331⟩,
 ⟨[s14,s15,s1,s2],4,36,8,10,1,1,2411958062188409,23766540880,2590356049077781,82,1364⟩,
 ⟨[s14,s15,s1,s2],4,37,8,10,1,1,2459951161535407,24012207460,2639894156270413,82,1375⟩,
 ⟨[s14,s15,s1,s2],4,43,8,10,1,1,2752889860191990,25486206940,2942102902000800,82,1442⟩,
 ⟨[s14,s15,s1,s2,s3],4,50,8,10,1,1,3447016934389855,33288682200,3647051113927303,82,1387⟩,
 ⟨[s14,s15,s1,s2],5,12,8,10,1,1,1671841351403859,21601178960,1843904713063929,93,1098⟩,
 ⟨[s14,s15,s1,s2],5,24,8,10,1,1,2272116611510150,24549177920,2462771204272244,93,1231⟩,
 ⟨[s14,s15,s1,s2],5,34,8,10,1,1,2802142312426096,27005843720,3008289597773210,93,1342⟩,
 ⟨[s14,s15,s1,s2,s5],5,42,8,10,1,1,3579494823539058,34080736088,3798041372513916,93,1393⟩,
 ⟨[s14,s15,s1,s2],6,24,8,10,1,1,2689469654489834,28279813920,2910920947272258,104,1231⟩,
 ⟨[s14,s15,s1,s2,s8],2,30,8,10,1,1,1975525825680843,32497028384,2083026894260319,40,634⟩,
 ⟨[s14,s15,s1,s2,s8],2,35,8,10,1,1,2297271679705356,36072522224,2412457520545262,40,670⟩,
 ⟨[s14,s15,s1,s2,s8],2,41,8,10,1,1,2704511273293303,40363114832,2828918840845725,40,714⟩,
 ⟨[s14,s15,s1,s2,s8],2,48,8,10,1,1,3208778130637388,45368806208,3343944379354412,40,766⟩,
 ⟨[s14,s15,s1,s2,s8],2,54,8,10,1,1,3665995998017087,49659398816,3810383973446627,40,810⟩,
 ⟨[s14,s15,s1,s2,s8],3,23,8,10,1,1,2136187245179229,33013369680,2263723862598237,47,582⟩,
 ⟨[s14,s15,s1,s2,s8],3,25,8,10,1,1,2278141609370875,34443567216,2408760658519791,47,597⟩,
 ⟨[s14,s15,s1,s2,s8],3,26,8,10,1,1,2350317846609674,35158665984,2482478111623544,47,604⟩,
 ⟨[s14,s15,s1,s2,s8],3,27,8,10,1,1,2423134723794334,35873764752,2556836204673158,47,612⟩,
 ⟨[s14,s15,s1,s2,s8],3,28,8,10,1,1,2496592453413099,36588863520,2631835150156877,47,619⟩,
 ⟨[s14,s15,s1,s2,s8],3,34,8,10,1,1,2950794063635943,40879456128,3095284055569445,47,663⟩,
 ⟨[s14,s15,s1,s2,s8],3,39,8,10,1,1,3346915949105533,44454949968,3499112020363805,47,700⟩,
 ⟨[s14,s15,s1,s2,s8],3,42,8,10,1,1,3592278122227075,46600246272,3749097841080209,47,722⟩,
 ⟨[s14,s15,s1,s2,s8],3,44,8,10,1,1,3759056595568816,48030443808,3918958746151858,47,736⟩,
 ⟨[s14,s15,s1,s2,s8],3,52,8,10,1,1,4451800201117548,53751233952,4624032078620222,47,795⟩,
 ⟨[s14,s15,s1,s2,s8],4,19,8,10,1,1,2394992785018715,35675007280,2547141723330569,54,553⟩,
 ⟨[s14,s15,s1,s2,s8],4,25,8,10,1,1,2886485810755569,39965599888,3047907612734355,54,597⟩,
 ⟨[s14,s15,s1,s2,s8],4,33,8,10,1,1,3580334080354436,45686390032,3754119700555798,54,656⟩
]
theorem nBatch_50_ok : nBatch_50.all NormalEntry.ok = true := by decide +kernel
def nBatch_51 : List NormalEntry := [
 ⟨[s14,s15,s1,s2,s8],4,36,8,10,1,1,3851099425235555,47831686336,4029521477270383,54,678⟩,
 ⟨[s14,s15,s1,s2,s9,s8],4,37,8,10,1,1,3941042991649156,48546785104,4121010520961806,54,685⟩,
 ⟨[s14,s15,s1,s2,s10,s8],4,38,8,10,1,1,4010299923908624,49261883872,4191812930499096,54,692⟩,
 ⟨[s14,s15,s1,s2,s10,s8],4,43,8,10,1,1,4477572452198720,52837377712,4666812845178302,54,729⟩,
 ⟨[s14,s15,s1,s2,s3,s8],4,50,8,10,1,1,5011614970971470,57843069088,5211673704895806,54,780⟩,
 ⟨[s14,s15,s1,s2,s8],5,12,8,10,1,1,2299768429733578,36191348576,2471846381563264,62,502⟩,
 ⟨[s14,s15,s1,s2,s8],5,24,8,10,1,1,3398937260500068,44772533792,3589612076618034,62,590⟩,
 ⟨[s14,s15,s1,s2,s13,s8],5,34,8,10,1,1,4389102223962411,51923521472,4595274426987277,62,663⟩,
 ⟨[s14,s15,s1,s2,s5,s8],5,42,8,10,1,1,5147266148053274,57644311616,5365836260603660,62,722⟩,
 ⟨[s14,s15,s1,s2,s8],6,24,8,10,1,1,3995012352451458,50294566464,4216485659986426,69,590⟩,
 ⟨[s14,s15,s1,s2,s7],2,30,8,10,1,1,1975525825680843,32497028384,2083026894260319,40,634⟩,
 ⟨[s14,s15,s1,s2,s7],2,35,8,10,1,1,2297271679705356,36072522224,2412457520545262,40,670⟩,
 ⟨[s14,s15,s1,s2,s7],2,41,8,10,1,1,2704511273293303,40363114832,2828918840845725,40,714⟩,
 ⟨[s14,s15,s1,s2,s7],2,48,8,10,1,1,3208778130637388,45368806208,3343944379354412,40,766⟩,
 ⟨[s14,s15,s1,s2,s7],2,54,8,10,1,1,3665995998017087,49659398816,3810383973446627,40,810⟩,
 ⟨[s14,s15,s1,s2,s7],3,23,8,10,1,1,2136187245179229,33013369680,2263723862598237,47,582⟩,
 ⟨[s14,s15,s1,s2,s7],3,25,8,10,1,1,2278141609370875,34443567216,2408760658519791,47,597⟩,
 ⟨[s14,s15,s1,s2,s7],3,26,8,10,1,1,2350317846609674,35158665984,2482478111623544,47,604⟩,
 ⟨[s14,s15,s1,s2,s7],3,27,8,10,1,1,2423134723794334,35873764752,2556836204673158,47,612⟩,
 ⟨[s14,s15,s1,s2,s7],3,28,8,10,1,1,2496592453413099,36588863520,2631835150156877,47,619⟩,
 ⟨[s14,s15,s1,s2,s7],3,34,8,10,1,1,2950794063635943,40879456128,3095284055569445,47,663⟩,
 ⟨[s14,s15,s1,s2,s7],3,39,8,10,1,1,3346915949105533,44454949968,3499112020363805,47,700⟩,
 ⟨[s14,s15,s1,s2,s7],3,42,8,10,1,1,3592278122227075,46600246272,3749097841080209,47,722⟩,
 ⟨[s14,s15,s1,s2,s7],3,44,8,10,1,1,3759056595568816,48030443808,3918958746151858,47,736⟩,
 ⟨[s14,s15,s1,s2,s7],3,52,8,10,1,1,4451800201117548,53751233952,4624032078620222,47,795⟩,
 ⟨[s14,s15,s1,s2,s7],4,19,8,10,1,1,2394992785018715,35675007280,2547141723330569,54,553⟩,
 ⟨[s14,s15,s1,s2,s7],4,25,8,10,1,1,2886485810755569,39965599888,3047907612734355,54,597⟩,
 ⟨[s14,s15,s1,s2,s7],4,33,8,10,1,1,3580334080354436,45686390032,3754119700555798,54,656⟩,
 ⟨[s14,s15,s1,s2,s7],4,36,8,10,1,1,3851099425235555,47831686336,4029521477270383,54,678⟩,
 ⟨[s14,s15,s1,s2,s9,s7],4,37,8,10,1,1,3941042991649156,48546785104,4121010520961806,54,685⟩,
 ⟨[s14,s15,s1,s2,s10,s7],4,38,8,10,1,1,4010299923908624,49261883872,4191812930499096,54,692⟩,
 ⟨[s14,s15,s1,s2,s10,s7],4,43,8,10,1,1,4477572452198720,52837377712,4666812845178302,54,729⟩
]
theorem nBatch_51_ok : nBatch_51.all NormalEntry.ok = true := by decide +kernel
def nBatch_52 : List NormalEntry := [
 ⟨[s14,s15,s1,s2,s3,s7],4,50,8,10,1,1,5011614970971470,57843069088,5211673704895806,54,780⟩,
 ⟨[s14,s15,s1,s2,s7],5,12,8,10,1,1,2299768429733578,36191348576,2471846381563264,62,502⟩,
 ⟨[s14,s15,s1,s2,s7],5,24,8,10,1,1,3398937260500068,44772533792,3589612076618034,62,590⟩,
 ⟨[s14,s15,s1,s2,s7],5,34,8,10,1,1,4389102223962411,51923521472,4595274426987277,62,663⟩,
 ⟨[s14,s15,s1,s2,s5,s7],5,42,8,10,1,1,5147266148053274,57644311616,5365836260603660,62,722⟩,
 ⟨[s14,s15,s1,s2,s7],6,24,8,10,1,1,3995012352451458,50294566464,4216485659986426,69,590⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,30,8,10,1,1,1975525825680843,32497028384,2083026894260319,40,634⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,35,8,10,1,1,2297271679705356,36072522224,2412457520545262,40,670⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,41,8,10,1,1,2704511273293303,40363114832,2828918840845725,40,714⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,48,8,10,1,1,3208778130637388,45368806208,3343944379354412,40,766⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,54,8,10,1,1,3665995998017087,49659398816,3810383973446627,40,810⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,23,8,10,1,1,2136187245179229,33013369680,2263723862598237,47,582⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,25,8,10,1,1,2278141609370875,34443567216,2408760658519791,47,597⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,26,8,10,1,1,2350317846609674,35158665984,2482478111623544,47,604⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,27,8,10,1,1,2423134723794334,35873764752,2556836204673158,47,612⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,28,8,10,1,1,2496592453413099,36588863520,2631835150156877,47,619⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,34,8,10,1,1,2950794063635943,40879456128,3095284055569445,47,663⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,39,8,10,1,1,3346915949105533,44454949968,3499112020363805,47,700⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,42,8,10,1,1,3592278122227075,46600246272,3749097841080209,47,722⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,44,8,10,1,1,3759056595568816,48030443808,3918958746151858,47,736⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,52,8,10,1,1,4451800201117548,53751233952,4624032078620222,47,795⟩,
 ⟨[s14,s15,s1,s2,s7,s8],4,19,8,10,1,1,2394992785018715,35675007280,2547141723330569,54,553⟩,
 ⟨[s14,s15,s1,s2,s7,s8],4,25,8,10,1,1,2886485810755569,39965599888,3047907612734355,54,597⟩,
 ⟨[s14,s15,s1,s2,s7,s8],4,33,8,10,1,1,3580334080354436,45686390032,3754119700555798,54,656⟩,
 ⟨[s14,s15,s1,s2,s7,s8],4,36,8,10,1,1,3851099425235555,47831686336,4029521477270383,54,678⟩,
 ⟨[s14,s15,s1,s2,s9,s7,s8],4,37,8,10,1,1,3941042991649156,48546785104,4121010520961806,54,685⟩,
 ⟨[s14,s15,s1,s2,s10,s7,s8],4,38,8,10,1,1,4010299923908624,49261883872,4191812930499096,54,692⟩,
 ⟨[s14,s15,s1,s2,s10,s7,s8],4,43,8,10,1,1,4477572452198720,52837377712,4666812845178302,54,729⟩,
 ⟨[s14,s15,s1,s2,s3,s7,s8],4,50,8,10,1,1,5011614970971470,57843069088,5211673704895806,54,780⟩,
 ⟨[s14,s15,s1,s2,s7,s8],5,12,8,10,1,1,2299768429733578,36191348576,2471846381563264,62,502⟩,
 ⟨[s14,s15,s1,s2,s7,s8],5,24,8,10,1,1,3398937260500068,44772533792,3589612076618034,62,590⟩,
 ⟨[s14,s15,s1,s2,s7,s8],5,34,8,10,1,1,4389102223962411,51923521472,4595274426987277,62,663⟩
]
theorem nBatch_52_ok : nBatch_52.all NormalEntry.ok = true := by decide +kernel
def nBatch_53 : List NormalEntry := [
 ⟨[s14,s15,s1,s2,s5,s7,s8],5,42,8,10,1,1,5147266148053274,57644311616,5365836260603660,62,722⟩,
 ⟨[s14,s15,s1,s2,s7,s8],6,24,8,10,1,1,3995012352451458,50294566464,4216485659986426,69,590⟩,
 ⟨[s6,s15,s1,s2],2,15,8,10,1,2,489337355806016,7103522750,543208718117806,60,1131⟩,
 ⟨[s6,s15,s1,s2],2,24,8,10,1,2,680010527302019,8528032400,742857849705637,60,1231⟩,
 ⟨[s6,s15,s1,s2],3,15,8,10,1,2,732539366730343,9468192750,805930364647678,71,1131⟩,
 ⟨[s6,s15,s1,s2],3,19,8,10,1,2,836509314491802,10101308150,913906673656977,71,1175⟩,
 ⟨[s6,s15,s1,s2],4,14,8,10,1,2,945020966253689,11674583900,1036925748051741,82,1120⟩,
 ⟨[s6,s15,s1,s2],4,15,8,10,1,2,975741890315476,11832862750,1068652523838356,82,1131⟩,
 ⟨[s6,s15,s1,s2],5,9,8,10,1,2,1007535363084362,13247859650,1113904953386611,93,1064⟩,
 ⟨[s6,s15,s1,s2],6,8,8,10,1,2,1180259306052531,15454250800,1305108588932553,104,1053⟩,
 ⟨[s6,s15,s1,s2],2,30,8,10,1,2,813925852323313,9477705500,882757148121483,60,1298⟩,
 ⟨[s6,s15,s1,s2],2,35,8,10,1,2,935403830775480,10269099750,1009221771069110,60,1353⟩,
 ⟨[s6,s15,s1,s2],3,23,8,10,1,2,942896951271481,10734423550,1024300671684496,71,1220⟩,
 ⟨[s6,s15,s1,s2],3,25,8,10,1,2,996997438759283,11050981250,1080404339796218,71,1242⟩,
 ⟨[s6,s15,s1,s2],3,26,8,10,1,2,1024274365437525,11209260100,1108682856786420,71,1253⟩,
 ⟨[s6,s15,s1,s2],3,27,8,10,1,2,1051702358776837,11367538950,1137112440437692,71,1264⟩,
 ⟨[s6,s15,s1,s2],3,28,8,10,1,2,1079281501843482,11525817800,1165693173816297,71,1275⟩,
 ⟨[s6,s15,s1,s2],3,34,8,10,1,2,1253518760977052,12475490900,1345939974821627,71,1342⟩,
 ⟨[s6,s15,s1,s2],3,39,8,10,1,2,1406784773792053,13266885150,1504213939196428,71,1397⟩,
 ⟨[s6,s15,s1,s2],3,42,8,10,1,2,1500964615897579,13741721700,1601398552237834,71,1431⟩,
 ⟨[s6,s15,s1,s2],3,44,8,10,1,2,1564676242438694,14058279400,1667113359402869,71,1453⟩,
 ⟨[s6,s15,s1,s2],4,19,8,10,1,2,1100449251086995,12465978150,1197383291509187,82,1175⟩,
 ⟨[s6,s15,s1,s2],4,25,8,10,1,2,1292043488949787,13415651250,1395012639720947,82,1242⟩,
 ⟨[s6,s15,s1,s2],4,33,8,10,1,2,1560788886707932,14681882050,1671804851277716,82,1331⟩,
 ⟨[s6,s15,s1,s2],4,36,8,10,1,2,1668183938804511,15156718600,1782217458548779,82,1364⟩,
 ⟨[s6,s15,s1,s2],4,37,8,10,1,2,1704352358947533,15314997450,1819391730416629,82,1375⟩,
 ⟨[s6,s15,s1,s2],4,43,8,10,1,2,1925247999141247,16264670550,2046322480959311,82,1442⟩,
 ⟨[s6,s15,s1,s2,s3],4,50,6,10,0,1,2532931012457376,21228221500,2661050311948236,82,1387⟩,
 ⟨[s6,s15,s1,s2],5,12,8,10,1,2,1112417823524003,13722696200,1221817753239340,93,1098⟩,
 ⟨[s6,s15,s1,s2],5,24,8,10,1,2,1549594753998373,15622042400,1671116041366062,93,1231⟩,
 ⟨[s6,s15,s1,s2],5,34,8,10,1,2,1939285149394020,17204830900,2070907568138669,93,1342⟩,
 ⟨[s6,s15,s1,s2,s5],5,42,8,10,1,2,2611016436574035,21709764860,2750722999123412,93,1393⟩
]
theorem nBatch_53_ok : nBatch_53.all NormalEntry.ok = true := by decide +kernel
def nBatch_54 : List NormalEntry := [
 ⟨[s6,s15,s1,s2],6,25,8,10,1,2,1882135091980487,18144991250,2024228742220097,104,1242⟩,
 ⟨[s6,s15,s1,s2,s8],2,15,8,10,1,2,848799701651713,13856196680,902677816637433,40,524⟩,
 ⟨[s6,s15,s1,s2,s8],2,24,8,10,1,2,1270664740135763,17969734880,1333521504241861,40,590⟩,
 ⟨[s6,s15,s1,s2,s8],3,15,8,10,1,2,1221248195980189,17356346520,1294647082051294,47,524⟩,
 ⟨[s6,s15,s1,s2,s8],3,19,8,10,1,2,1445923361184365,19184585720,1523329803627110,47,553⟩,
 ⟨[s6,s15,s1,s2,s8],4,14,8,10,1,2,1528311906979669,20399436560,1620225413630381,54,517⟩,
 ⟨[s6,s15,s1,s2,s8],4,15,8,10,1,2,1593697428752531,20856496360,1686617085909021,54,524⟩,
 ⟨[s6,s15,s1,s2,s8],5,9,8,10,1,2,1519819720831885,21614287400,1626197677561884,62,480⟩,
 ⟨[s6,s15,s1,s2,s8],6,8,8,10,1,2,1745568797319469,24657377440,1870427283326131,69,473⟩,
 ⟨[s6,s15,s1,s2,s8],2,30,8,10,1,2,1576869436705647,20712093680,1645711966891997,40,634⟩,
 ⟨[s6,s15,s1,s2,s8],2,35,8,10,1,2,1853020523741696,22997392680,1926851192328256,40,670⟩,
 ⟨[s6,s15,s1,s2,s8],3,23,8,10,1,2,1679473560371431,21012824920,1760887559185816,47,582⟩,
 ⟨[s6,s15,s1,s2,s8],3,25,8,10,1,2,1799576882800727,21926944520,1882994659800932,47,597⟩,
 ⟨[s6,s15,s1,s2,s8],3,26,8,10,1,2,1860460638024319,22384004320,1944880304117434,47,604⟩,
 ⟨[s6,s15,s1,s2,s8],3,27,8,10,1,2,1921898988404182,22841064120,2007320543590207,47,612⟩,
 ⟨[s6,s15,s1,s2,s8],3,28,8,10,1,2,1983892135856027,23298123920,2070315580134962,47,619⟩,
 ⟨[s6,s15,s1,s2,s8],3,34,8,10,1,2,2373088519826231,26040482720,2465523298662626,47,663⟩,
 ⟨[s6,s15,s1,s2,s8],3,39,8,10,1,2,2716585814572074,28325781720,2814030038873019,47,700⟩,
 ⟨[s6,s15,s1,s2,s8],3,42,8,10,1,2,2929747530485572,29696961120,3030197422065247,47,722⟩,
 ⟨[s6,s15,s1,s2,s8],3,44,8,10,1,2,3074798322572411,30611080720,3177251992337906,47,736⟩,
 ⟨[s6,s15,s1,s2,s8],4,19,8,10,1,2,1861099176989433,22684735560,1958043436169035,54,553⟩,
 ⟨[s6,s15,s1,s2,s8],4,25,8,10,1,2,2278842560184218,25427094360,2381823722398488,54,597⟩,
 ⟨[s6,s15,s1,s2,s8],4,33,8,10,1,2,2871721144197750,29083572760,2982751510458244,54,656⟩,
 ⟨[s6,s15,s1,s2,s8],4,36,8,10,1,2,3107325301851657,30454752160,3221374119629485,54,678⟩,
 ⟨[s6,s15,s1,s2,s9,s8],4,37,8,10,1,2,3185444189061282,30911811960,3300499157344888,54,685⟩,
 ⟨[s6,s15,s1,s2,s10,s8],4,38,8,10,1,2,3242824299541637,31368871760,3358885418331021,54,692⟩,
 ⟨[s6,s15,s1,s2,s10,s8],4,43,8,10,1,2,3649930591147978,33654170760,3771022462466252,54,729⟩,
 ⟨[s6,s15,s1,s2,s3,s8],4,50,6,10,0,1,4097529049038990,36853589360,4225663973897710,54,780⟩,
 ⟨[s6,s15,s1,s2,s8],5,12,8,10,1,2,1740344901853722,22985466800,1849754094339659,62,502⟩,
 ⟨[s6,s15,s1,s2,s8],5,24,8,10,1,2,2676415402988292,28470184400,2797949538497981,62,590⟩,
 ⟨[s6,s15,s1,s2,s13,s8],5,34,8,10,1,2,3526245060930335,33040782400,3657883315626484,62,663⟩,
 ⟨[s6,s15,s1,s2,s5,s8],5,42,8,10,1,2,4178787761088251,36697260800,4318509311133568,62,722⟩
]
theorem nBatch_54_ok : nBatch_54.all NormalEntry.ok = true := by decide +kernel
def nBatch_55 : List NormalEntry := [
 ⟨[s6,s15,s1,s2,s8],6,25,8,10,1,2,3237372825016994,32427394040,3379480757659394,69,597⟩,
 ⟨[s6,s15,s1,s2,s7],2,15,8,10,1,2,848799701651713,13856196680,902677816637433,40,524⟩,
 ⟨[s6,s15,s1,s2,s7],2,24,8,10,1,2,1270664740135763,17969734880,1333521504241861,40,590⟩,
 ⟨[s6,s15,s1,s2,s7],3,15,8,10,1,2,1221248195980189,17356346520,1294647082051294,47,524⟩,
 ⟨[s6,s15,s1,s2,s7],3,19,8,10,1,2,1445923361184365,19184585720,1523329803627110,47,553⟩,
 ⟨[s6,s15,s1,s2,s7],4,14,8,10,1,2,1528311906979669,20399436560,1620225413630381,54,517⟩,
 ⟨[s6,s15,s1,s2,s7],4,15,8,10,1,2,1593697428752531,20856496360,1686617085909021,54,524⟩,
 ⟨[s6,s15,s1,s2,s7],5,9,8,10,1,2,1519819720831885,21614287400,1626197677561884,62,480⟩,
 ⟨[s6,s15,s1,s2,s7],6,8,8,10,1,2,1745568797319469,24657377440,1870427283326131,69,473⟩,
 ⟨[s6,s15,s1,s2,s7],2,30,8,10,1,2,1576869436705647,20712093680,1645711966891997,40,634⟩,
 ⟨[s6,s15,s1,s2,s7],2,35,8,10,1,2,1853020523741696,22997392680,1926851192328256,40,670⟩,
 ⟨[s6,s15,s1,s2,s7],3,23,8,10,1,2,1679473560371431,21012824920,1760887559185816,47,582⟩,
 ⟨[s6,s15,s1,s2,s7],3,25,8,10,1,2,1799576882800727,21926944520,1882994659800932,47,597⟩,
 ⟨[s6,s15,s1,s2,s7],3,26,8,10,1,2,1860460638024319,22384004320,1944880304117434,47,604⟩,
 ⟨[s6,s15,s1,s2,s7],3,27,8,10,1,2,1921898988404182,22841064120,2007320543590207,47,612⟩,
 ⟨[s6,s15,s1,s2,s7],3,28,8,10,1,2,1983892135856027,23298123920,2070315580134962,47,619⟩,
 ⟨[s6,s15,s1,s2,s7],3,34,8,10,1,2,2373088519826231,26040482720,2465523298662626,47,663⟩,
 ⟨[s6,s15,s1,s2,s7],3,39,8,10,1,2,2716585814572074,28325781720,2814030038873019,47,700⟩,
 ⟨[s6,s15,s1,s2,s7],3,42,8,10,1,2,2929747530485572,29696961120,3030197422065247,47,722⟩,
 ⟨[s6,s15,s1,s2,s7],3,44,8,10,1,2,3074798322572411,30611080720,3177251992337906,47,736⟩,
 ⟨[s6,s15,s1,s2,s7],4,19,8,10,1,2,1861099176989433,22684735560,1958043436169035,54,553⟩,
 ⟨[s6,s15,s1,s2,s7],4,25,8,10,1,2,2278842560184218,25427094360,2381823722398488,54,597⟩,
 ⟨[s6,s15,s1,s2,s7],4,33,8,10,1,2,2871721144197750,29083572760,2982751510458244,54,656⟩,
 ⟨[s6,s15,s1,s2,s7],4,36,8,10,1,2,3107325301851657,30454752160,3221374119629485,54,678⟩,
 ⟨[s6,s15,s1,s2,s9,s7],4,37,8,10,1,2,3185444189061282,30911811960,3300499157344888,54,685⟩,
 ⟨[s6,s15,s1,s2,s10,s7],4,38,8,10,1,2,3242824299541637,31368871760,3358885418331021,54,692⟩,
 ⟨[s6,s15,s1,s2,s10,s7],4,43,8,10,1,2,3649930591147978,33654170760,3771022462466252,54,729⟩,
 ⟨[s6,s15,s1,s2,s3,s7],4,50,6,10,0,1,4097529049038990,36853589360,4225663973897710,54,780⟩,
 ⟨[s6,s15,s1,s2,s7],5,12,8,10,1,2,1740344901853722,22985466800,1849754094339659,62,502⟩,
 ⟨[s6,s15,s1,s2,s7],5,24,8,10,1,2,2676415402988292,28470184400,2797949538497981,62,590⟩,
 ⟨[s6,s15,s1,s2,s7],5,34,8,10,1,2,3526245060930335,33040782400,3657883315626484,62,663⟩,
 ⟨[s6,s15,s1,s2,s5,s7],5,42,8,10,1,2,4178787761088251,36697260800,4318509311133568,62,722⟩
]
theorem nBatch_55_ok : nBatch_55.all NormalEntry.ok = true := by decide +kernel
def nBatch_56 : List NormalEntry := [
 ⟨[s6,s15,s1,s2,s7],6,25,8,10,1,2,3237372825016994,32427394040,3379480757659394,69,597⟩,
 ⟨[s6,s15,s1,s2,s7,s8],2,15,8,10,1,2,848799701651713,13856196680,902677816637433,40,524⟩,
 ⟨[s6,s15,s1,s2,s7,s8],2,24,8,10,1,2,1270664740135763,17969734880,1333521504241861,40,590⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,15,8,10,1,2,1221248195980189,17356346520,1294647082051294,47,524⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,19,8,10,1,2,1445923361184365,19184585720,1523329803627110,47,553⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,14,8,10,1,2,1528311906979669,20399436560,1620225413630381,54,517⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,15,8,10,1,2,1593697428752531,20856496360,1686617085909021,54,524⟩,
 ⟨[s6,s15,s1,s2,s7,s8],5,9,8,10,1,2,1519819720831885,21614287400,1626197677561884,62,480⟩,
 ⟨[s6,s15,s1,s2,s7,s8],6,8,8,10,1,2,1745568797319469,24657377440,1870427283326131,69,473⟩,
 ⟨[s6,s15,s1,s2,s7,s8],2,30,8,10,1,2,1576869436705647,20712093680,1645711966891997,40,634⟩,
 ⟨[s6,s15,s1,s2,s7,s8],2,35,8,10,1,2,1853020523741696,22997392680,1926851192328256,40,670⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,23,8,10,1,2,1679473560371431,21012824920,1760887559185816,47,582⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,25,8,10,1,2,1799576882800727,21926944520,1882994659800932,47,597⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,26,8,10,1,2,1860460638024319,22384004320,1944880304117434,47,604⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,27,8,10,1,2,1921898988404182,22841064120,2007320543590207,47,612⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,28,8,10,1,2,1983892135856027,23298123920,2070315580134962,47,619⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,34,8,10,1,2,2373088519826231,26040482720,2465523298662626,47,663⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,39,8,10,1,2,2716585814572074,28325781720,2814030038873019,47,700⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,42,8,10,1,2,2929747530485572,29696961120,3030197422065247,47,722⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,44,8,10,1,2,3074798322572411,30611080720,3177251992337906,47,736⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,19,8,10,1,2,1861099176989433,22684735560,1958043436169035,54,553⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,25,8,10,1,2,2278842560184218,25427094360,2381823722398488,54,597⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,33,8,10,1,2,2871721144197750,29083572760,2982751510458244,54,656⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,36,8,10,1,2,3107325301851657,30454752160,3221374119629485,54,678⟩,
 ⟨[s6,s15,s1,s2,s9,s7,s8],4,37,8,10,1,2,3185444189061282,30911811960,3300499157344888,54,685⟩,
 ⟨[s6,s15,s1,s2,s10,s7,s8],4,38,8,10,1,2,3242824299541637,31368871760,3358885418331021,54,692⟩,
 ⟨[s6,s15,s1,s2,s10,s7,s8],4,43,8,10,1,2,3649930591147978,33654170760,3771022462466252,54,729⟩,
 ⟨[s6,s15,s1,s2,s3,s7,s8],4,50,6,10,0,1,4097529049038990,36853589360,4225663973897710,54,780⟩,
 ⟨[s6,s15,s1,s2,s7,s8],5,12,8,10,1,2,1740344901853722,22985466800,1849754094339659,62,502⟩,
 ⟨[s6,s15,s1,s2,s7,s8],5,24,8,10,1,2,2676415402988292,28470184400,2797949538497981,62,590⟩,
 ⟨[s6,s15,s1,s2,s7,s8],5,34,8,10,1,2,3526245060930335,33040782400,3657883315626484,62,663⟩,
 ⟨[s6,s15,s1,s2,s5,s7,s8],5,42,8,10,1,2,4178787761088251,36697260800,4318509311133568,62,722⟩
]
theorem nBatch_56_ok : nBatch_56.all NormalEntry.ok = true := by decide +kernel
def nBatch_57 : List NormalEntry := [
 ⟨[s6,s15,s1,s2,s7,s8],6,25,8,10,1,2,3237372825016994,32427394040,3379480757659394,69,597⟩,
 ⟨[s11,s12,s15,s1,s2],2,15,8,10,1,1,546187555139844,8352994400,609501327157002,60,1131⟩,
 ⟨[s11,s12,s15,s1,s2],2,24,8,10,1,1,751208947713448,10018096640,824975499988528,60,1231⟩,
 ⟨[s11,s12,s15,s1,s2],3,15,8,10,1,1,815303198352574,11141906400,901627127356186,71,1131⟩,
 ⟨[s11,s12,s15,s1,s2],3,19,8,10,1,1,926031692476608,11881951840,1017018347246324,71,1175⟩,
 ⟨[s11,s12,s15,s1,s2],4,14,8,10,1,1,1052287903190788,13745807040,1160452046326460,82,1120⟩,
 ⟨[s11,s12,s15,s1,s2],4,15,8,10,1,1,1084750651367003,13930818400,1194084737357069,82,1131⟩,
 ⟨[s11,s12,s15,s1,s2],5,9,8,10,1,1,1129930843539374,15609662240,1255229860912322,93,1064⟩,
 ⟨[s11,s12,s15,s1,s2],6,8,8,10,1,1,1325285183011484,18213562880,1472390323213548,104,1053⟩,
 ⟨[s11,s12,s15,s1,s2],2,30,8,10,1,1,896191111090055,11128164800,976926183537083,60,1298⟩,
 ⟨[s11,s12,s15,s1,s2],2,35,8,10,1,1,1021757892706656,12053221600,1108300065296974,60,1353⟩,
 ⟨[s11,s12,s15,s1,s2],2,41,8,10,1,1,1178950505142099,13163289760,1272461197904365,60,1420⟩,
 ⟨[s11,s12,s15,s1,s2],2,48,8,10,1,1,1371423212130151,14458369280,1473063845093023,60,1497⟩,
 ⟨[s11,s12,s15,s1,s2],3,23,8,10,1,1,1040157408938741,12621997280,1135806789474561,71,1220⟩,
 ⟨[s11,s12,s15,s1,s2],3,25,8,10,1,1,1098256286666839,12992020000,1196237030085711,71,1242⟩,
 ⟨[s11,s12,s15,s1,s2],3,26,8,10,1,1,1127564745950089,13177031360,1226711170810487,71,1253⟩,
 ⟨[s11,s12,s15,s1,s2],3,27,8,10,1,1,1157045830626209,13362042720,1257357936928133,71,1264⟩,
 ⟨[s11,s12,s15,s1,s2],3,28,8,10,1,1,1186699623148621,13547054080,1288177410892071,71,1275⟩,
 ⟨[s11,s12,s15,s1,s2],3,34,8,10,1,1,1368248209978671,14657122240,1476720086371277,71,1342⟩,
 ⟨[s11,s12,s15,s1,s2],3,39,8,10,1,1,1524605936475151,15582179040,1638906220075387,71,1397⟩,
 ⟨[s11,s12,s15,s1,s2],3,42,8,10,1,1,1621353556766717,16137213120,1739150884691531,71,1431⟩,
 ⟨[s11,s12,s15,s1,s2],3,44,8,10,1,1,1686749750406094,16507235840,1806878441213960,71,1453⟩,
 ⟨[s11,s12,s15,s1,s2],3,52,8,10,1,1,1955516837434242,17987326720,2084970979774316,71,1542⟩,
 ⟨[s11,s12,s15,s1,s2],4,19,8,10,1,1,1216925153401858,14670863840,1330939010809500,82,1175⟩,
 ⟨[s11,s12,s15,s1,s2],4,25,8,10,1,1,1421572245129930,15780932000,1542605759663936,82,1242⟩,
 ⟨[s11,s12,s15,s1,s2],4,33,8,10,1,1,1704104422897377,17261022880,1834497480266535,82,1331⟩,
 ⟨[s11,s12,s15,s1,s2],4,36,8,10,1,1,1812902963629588,17816056960,1946805849561928,82,1364⟩,
 ⟨[s11,s12,s15,s1,s2],4,37,8,10,1,1,1849514509168723,18001068320,1984587337955457,82,1375⟩,
 ⟨[s11,s12,s15,s1,s2,s3],4,50,8,10,1,1,2688039219258290,24953542400,2838325852478546,82,1387⟩,
 ⟨[s11,s12,s15,s1,s2],5,12,8,10,1,1,1241321979111557,16164696320,1370143609286291,93,1098⟩,
 ⟨[s11,s12,s15,s1,s2],5,24,8,10,1,1,1704944708251390,18384832640,1847856789633268,93,1231⟩,
 ⟨[s11,s12,s15,s1,s2],5,34,8,10,1,1,2112147324218979,20234946240,2266801448273477,93,1342⟩
]
theorem nBatch_57_ok : nBatch_57.all NormalEntry.ok = true := by decide +kernel
def nBatch_58 : List NormalEntry := [
 ⟨[s11,s12,s15,s1,s2,s5],5,42,8,10,1,1,2788288293405530,25534791296,2952339871352300,93,1393⟩,
 ⟨[s11,s12,s15,s1,s2],6,24,8,10,1,1,2022856858274909,21173744640,2188817449359053,104,1231⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,15,8,10,1,1,905649900985541,16305169808,968971625178107,40,524⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,24,8,10,1,1,1341863160547192,21134543744,1415640829269376,40,590⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,15,8,10,1,1,1304012027602420,20433276432,1390345247976064,47,524⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,19,8,10,1,1,1535445739169170,22579664848,1626443091651894,47,553⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,14,8,10,1,1,1635578843916768,24024785952,1743753266031352,54,517⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,15,8,10,1,1,1702706189804058,24561383056,1812050906358780,54,524⟩,
 ⟨[s11,s12,s15,s1,s2,s8],5,9,8,10,1,1,1642215201286897,25469907056,1767524078904661,62,480⟩,
 ⟨[s11,s12,s15,s1,s2,s8],6,8,8,10,1,1,1890594674278422,29061416576,2037710662334182,69,473⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,30,8,10,1,1,1659134695472389,24354126368,1739882993880985,40,634⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,35,8,10,1,1,1939374585672872,27037111888,2025931742153478,40,670⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,41,8,10,1,1,2295493293856992,30256694512,2389021080024010,40,714⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,48,8,10,1,1,2738409718949825,34012874240,2840069906417657,40,766⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,23,8,10,1,1,1776734018038691,24726053264,1872395502630495,47,582⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,25,8,10,1,1,1900835730708283,25799247472,1998829281354627,47,597⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,26,8,10,1,1,1963751018536882,26335844576,2062910602210496,47,604⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,27,8,10,1,1,2027242460253554,26872441680,2127568076954438,47,612⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,28,8,10,1,1,2091310257161167,27409038784,2192801906889321,47,619⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,34,8,10,1,1,2487817968827850,30628621408,2596305816719624,47,663⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,39,8,10,1,1,2834406977255173,33311606928,2948724990283297,47,700⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,42,8,10,1,1,3050136471354710,34921398240,3167952583464644,47,722⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,44,8,10,1,1,3196871830539811,35994592448,3317020008704285,47,736⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,52,8,10,1,1,3807139013570228,40287369280,3936615455952862,47,795⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,19,8,10,1,1,1977575079304296,26707771472,2091600973619570,54,553⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,25,8,10,1,1,2408371316364361,29927354096,2529418977320463,54,597⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,33,8,10,1,1,3015036680387195,34220130928,3145446696864401,54,656⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,36,8,10,1,1,3252044326676734,35829922240,3385965226474354,54,678⟩,
 ⟨[s11,s12,s15,s1,s2,s9,s8],4,37,8,10,1,1,3330606339282472,36366519344,3465697533520230,54,685⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s8],4,38,8,10,1,1,3388417232548177,36903116448,3524678721226073,54,692⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s8],4,43,8,10,1,1,3799562079727719,39586101968,3941675040606305,54,729⟩,
 ⟨[s11,s12,s15,s1,s2,s3,s8],4,50,8,10,1,1,4252637255839904,43342281696,4402942277799456,54,780⟩
]
theorem nBatch_58_ok : nBatch_58.all NormalEntry.ok = true := by decide +kernel
def nBatch_59 : List NormalEntry := [
 ⟨[s11,s12,s15,s1,s2,s8],5,12,8,10,1,1,1869249057441276,27079698368,1998081602618058,62,502⟩,
 ⟨[s11,s12,s15,s1,s2,s8],5,24,8,10,1,1,2831765357241309,33518863616,2974692572654163,62,590⟩,
 ⟨[s11,s12,s15,s1,s2,s13,s8],5,34,8,10,1,1,3699107235755294,38884834656,3853780009698208,62,663⟩,
 ⟨[s11,s12,s15,s1,s2,s5,s8],5,42,8,10,1,1,4356059617919746,43177611488,4520128838686708,62,722⟩,
 ⟨[s11,s12,s15,s1,s2,s8],6,24,8,10,1,1,3328399556236532,37646970240,3494376620546276,69,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,15,8,10,1,1,905649900985541,16305169808,968971625178107,40,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,24,8,10,1,1,1341863160547192,21134543744,1415640829269376,40,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,15,8,10,1,1,1304012027602420,20433276432,1390345247976064,47,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,19,8,10,1,1,1535445739169170,22579664848,1626443091651894,47,553⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,14,8,10,1,1,1635578843916768,24024785952,1743753266031352,54,517⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,15,8,10,1,1,1702706189804058,24561383056,1812050906358780,54,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,9,8,10,1,1,1642215201286897,25469907056,1767524078904661,62,480⟩,
 ⟨[s11,s12,s15,s1,s2,s7],6,8,8,10,1,1,1890594674278422,29061416576,2037710662334182,69,473⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,30,8,10,1,1,1659134695472389,24354126368,1739882993880985,40,634⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,35,8,10,1,1,1939374585672872,27037111888,2025931742153478,40,670⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,41,8,10,1,1,2295493293856992,30256694512,2389021080024010,40,714⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,48,8,10,1,1,2738409718949825,34012874240,2840069906417657,40,766⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,23,8,10,1,1,1776734018038691,24726053264,1872395502630495,47,582⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,25,8,10,1,1,1900835730708283,25799247472,1998829281354627,47,597⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,26,8,10,1,1,1963751018536882,26335844576,2062910602210496,47,604⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,27,8,10,1,1,2027242460253554,26872441680,2127568076954438,47,612⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,28,8,10,1,1,2091310257161167,27409038784,2192801906889321,47,619⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,34,8,10,1,1,2487817968827850,30628621408,2596305816719624,47,663⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,39,8,10,1,1,2834406977255173,33311606928,2948724990283297,47,700⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,42,8,10,1,1,3050136471354710,34921398240,3167952583464644,47,722⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,44,8,10,1,1,3196871830539811,35994592448,3317020008704285,47,736⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,52,8,10,1,1,3807139013570228,40287369280,3936615455952862,47,795⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,19,8,10,1,1,1977575079304296,26707771472,2091600973619570,54,553⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,25,8,10,1,1,2408371316364361,29927354096,2529418977320463,54,597⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,33,8,10,1,1,3015036680387195,34220130928,3145446696864401,54,656⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,36,8,10,1,1,3252044326676734,35829922240,3385965226474354,54,678⟩,
 ⟨[s11,s12,s15,s1,s2,s9,s7],4,37,8,10,1,1,3330606339282472,36366519344,3465697533520230,54,685⟩
]
theorem nBatch_59_ok : nBatch_59.all NormalEntry.ok = true := by decide +kernel
def nBatch_60 : List NormalEntry := [
 ⟨[s11,s12,s15,s1,s2,s10,s7],4,38,8,10,1,1,3388417232548177,36903116448,3524678721226073,54,692⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s7],4,43,8,10,1,1,3799562079727719,39586101968,3941675040606305,54,729⟩,
 ⟨[s11,s12,s15,s1,s2,s3,s7],4,50,8,10,1,1,4252637255839904,43342281696,4402942277799456,54,780⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,12,8,10,1,1,1869249057441276,27079698368,1998081602618058,62,502⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,24,8,10,1,1,2831765357241309,33518863616,2974692572654163,62,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,34,8,10,1,1,3699107235755294,38884834656,3853780009698208,62,663⟩,
 ⟨[s11,s12,s15,s1,s2,s5,s7],5,42,8,10,1,1,4356059617919746,43177611488,4520128838686708,62,722⟩,
 ⟨[s11,s12,s15,s1,s2,s7],6,24,8,10,1,1,3328399556236532,37646970240,3494376620546276,69,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,15,8,10,1,1,905649900985541,16305169808,968971625178107,40,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,24,8,10,1,1,1341863160547192,21134543744,1415640829269376,40,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,15,8,10,1,1,1304012027602420,20433276432,1390345247976064,47,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,19,8,10,1,1,1535445739169170,22579664848,1626443091651894,47,553⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,14,8,10,1,1,1635578843916768,24024785952,1743753266031352,54,517⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,15,8,10,1,1,1702706189804058,24561383056,1812050906358780,54,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],5,9,8,10,1,1,1642215201286897,25469907056,1767524078904661,62,480⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],6,8,8,10,1,1,1890594674278422,29061416576,2037710662334182,69,473⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,30,8,10,1,1,1659134695472389,24354126368,1739882993880985,40,634⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,35,8,10,1,1,1939374585672872,27037111888,2025931742153478,40,670⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,41,8,10,1,1,2295493293856992,30256694512,2389021080024010,40,714⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,48,8,10,1,1,2738409718949825,34012874240,2840069906417657,40,766⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,23,8,10,1,1,1776734018038691,24726053264,1872395502630495,47,582⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,25,8,10,1,1,1900835730708283,25799247472,1998829281354627,47,597⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,26,8,10,1,1,1963751018536882,26335844576,2062910602210496,47,604⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,27,8,10,1,1,2027242460253554,26872441680,2127568076954438,47,612⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,28,8,10,1,1,2091310257161167,27409038784,2192801906889321,47,619⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,34,8,10,1,1,2487817968827850,30628621408,2596305816719624,47,663⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,39,8,10,1,1,2834406977255173,33311606928,2948724990283297,47,700⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,42,8,10,1,1,3050136471354710,34921398240,3167952583464644,47,722⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,44,8,10,1,1,3196871830539811,35994592448,3317020008704285,47,736⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,52,8,10,1,1,3807139013570228,40287369280,3936615455952862,47,795⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,19,8,10,1,1,1977575079304296,26707771472,2091600973619570,54,553⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,25,8,10,1,1,2408371316364361,29927354096,2529418977320463,54,597⟩
]
theorem nBatch_60_ok : nBatch_60.all NormalEntry.ok = true := by decide +kernel
def nBatch_61 : List NormalEntry := [
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,33,8,10,1,1,3015036680387195,34220130928,3145446696864401,54,656⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,36,8,10,1,1,3252044326676734,35829922240,3385965226474354,54,678⟩,
 ⟨[s11,s12,s15,s1,s2,s9,s7,s8],4,37,8,10,1,1,3330606339282472,36366519344,3465697533520230,54,685⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s7,s8],4,38,8,10,1,1,3388417232548177,36903116448,3524678721226073,54,692⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s7,s8],4,43,8,10,1,1,3799562079727719,39586101968,3941675040606305,54,729⟩,
 ⟨[s11,s12,s15,s1,s2,s3,s7,s8],4,50,8,10,1,1,4252637255839904,43342281696,4402942277799456,54,780⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],5,12,8,10,1,1,1869249057441276,27079698368,1998081602618058,62,502⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],5,24,8,10,1,1,2831765357241309,33518863616,2974692572654163,62,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],5,34,8,10,1,1,3699107235755294,38884834656,3853780009698208,62,663⟩,
 ⟨[s11,s12,s15,s1,s2,s5,s7,s8],5,42,8,10,1,1,4356059617919746,43177611488,4520128838686708,62,722⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],6,24,8,10,1,1,3328399556236532,37646970240,3494376620546276,69,590⟩,
 ⟨[s6,s16],6,6,8,10,0,1,4263834335390863,15187104660,4386654918581317,209,3073⟩,
 ⟨[s11,s12],2,14,6,10,1,2,1066118109601223,8167983040,1128270461589723,221,4158⟩,
 ⟨[s11,s12],3,10,8,10,1,2,1431887943532858,10216849600,1512383465328840,262,3996⟩,
 ⟨[s11,s12],4,9,8,10,1,2,1907600787097850,12820750240,2009915215961552,302,3955⟩,
 ⟨[s11,s12],5,7,8,10,1,2,2279979921355386,15239639520,2402930530193810,343,3874⟩,
 ⟨[s11,s12,s16],6,6,8,10,1,2,2512809723882997,17901816576,2657557991001217,209,3073⟩,
 ⟨[s6,s12],2,14,8,10,1,2,1004666272264649,6945243900,1057540305677347,221,4158⟩,
 ⟨[s6,s12],3,10,8,10,1,2,1353987570601234,8676798500,1422370616958769,262,3996⟩,
 ⟨[s6,s12],4,9,6,10,1,2,1807847049159511,10883189650,1894722572333423,302,3955⟩,
 ⟨[s6,s12],5,7,8,10,1,2,2162180327533965,12931301950,2266529691560822,343,3874⟩,
 ⟨[s6,s12,s16],6,6,8,10,1,2,2374976541877008,15187104660,2497797125067462,209,3073⟩,
 ⟨[s14,s15],2,14,8,10,1,1,923549829601878,10900604120,1006449472104002,125,2381⟩,
 ⟨[s14,s15],3,10,8,10,1,1,1215125854754172,13648573800,1322616597416882,148,2289⟩,
 ⟨[s14,s15],4,9,8,10,1,1,1599313353384653,17133543220,1735996128441907,172,2266⟩,
 ⟨[s14,s15],5,7,8,10,1,1,1902012088903221,20372846060,2066329104270781,195,2219⟩,
 ⟨[s14,s15,s16],6,6,8,10,1,1,2250846912882426,23935769928,2444334731534638,209,2196⟩,
 ⟨[s6,s15],2,14,8,10,1,2,674664825588738,6945243900,727538859001436,125,2381⟩,
 ⟨[s6,s15],3,10,8,10,1,2,895622301733012,8676798500,964005348090547,148,2289⟩,
 ⟨[s6,s15],4,9,8,10,1,2,1186736446290932,10883189650,1273611969464844,172,2266⟩,
 ⟨[s6,s15],5,7,8,10,1,2,1412541498032187,12931301950,1516890862059044,195,2219⟩,
 ⟨[s6,s15,s16],6,6,8,10,1,2,1676197334938794,15187104660,1799017918129248,209,2196⟩
]
theorem nBatch_61_ok : nBatch_61.all NormalEntry.ok = true := by decide +kernel
def nBatch_62 : List NormalEntry := [
 ⟨[s11,s12,s15],2,14,8,10,1,1,729517727285151,8167983040,791670079273651,125,2381⟩,
 ⟨[s11,s12,s15],3,10,8,10,1,1,968995168853255,10216849600,1049490690649237,148,2289⟩,
 ⟨[s11,s12,s15],4,9,8,10,1,1,1283182266789518,12820750240,1385496695653220,172,2266⟩,
 ⟨[s11,s12,s15],5,7,8,10,1,1,1529560818007963,15239639520,1652511426846387,195,2219⟩,
 ⟨[s11,s12,s15,s16],6,6,8,10,1,1,1815257414016597,17901816576,1960005681134817,209,2196⟩,
 ⟨[s6,s12,s15],2,14,8,10,1,2,666536342127554,6945243900,719410375540252,125,2381⟩,
 ⟨[s6,s12,s15],3,10,8,10,1,2,888040399982041,8676798500,956423446339576,148,2289⟩,
 ⟨[s6,s12,s15],4,9,8,10,1,2,1178314476571871,10883189650,1265189999745783,172,2266⟩,
 ⟨[s6,s12,s15],5,7,8,10,1,2,1404747984781664,12931301950,1509097348808521,195,2219⟩,
 ⟨[s6,s12,s15,s16],6,6,8,10,1,2,1668451675349215,15187104660,1791272258539669,209,2196⟩,
 ⟨[s0,s1],2,14,8,10,1,1,1898359837425309,20251610120,2052276753727263,77,1475⟩,
 ⟨[s0,s1],3,10,8,10,1,1,2437295507820875,25374663800,2637036258226328,91,1418⟩,
 ⟨[s0,s1],4,9,8,10,1,1,3158363065479927,31862104220,3412422010301955,105,1404⟩,
 ⟨[s0,s1],5,7,8,10,1,1,3735798828164156,37894749060,4041320365958815,120,1376⟩,
 ⟨[s0,s1],6,6,8,10,1,1,4382151027693351,44382189480,4741969452840245,134,1361⟩,
 ⟨[s6,s1],2,14,8,10,0,1,574422798574614,6945243900,627296831987312,77,1475⟩,
 ⟨[s6,s1],3,10,1,1,0,1,751906243017853,8676798500,820289289375388,91,1418⟩,
 ⟨[s6,s1],4,9,1,1,0,1,995618896951115,10883189650,1082494420125027,105,1404⟩,
 ⟨[s6,s1],5,7,1,1,0,1,1176700673966091,12931301950,1281050037992948,120,1376⟩,
 ⟨[s6,s1],6,6,1,1,0,1,1384329183831366,15137693100,1507149717610260,134,1361⟩,
 ⟨[s11,s12,s1],2,14,8,10,1,2,582250446819036,8167983040,644402798807536,77,1475⟩,
 ⟨[s11,s12,s1],3,10,8,10,1,2,764726415860940,10216849600,845221937656922,91,1418⟩,
 ⟨[s11,s12,s1],4,9,8,10,1,2,1006682453353984,12820750240,1108996882217686,105,1404⟩,
 ⟨[s11,s12,s1],5,7,8,10,1,2,1195874925911156,15239639520,1318825534749580,120,1376⟩,
 ⟨[s11,s12,s1],6,6,1,1,1,2,1405283340735720,17843540160,1550031549577524,134,1361⟩,
 ⟨[s6,s12,s1],2,14,8,10,1,2,518964047567002,6945243900,571838080979700,77,1475⟩,
 ⟨[s6,s12,s1],3,10,8,10,1,2,684538567628542,8676798500,752921613986077,91,1418⟩,
 ⟨[s6,s12,s1],4,9,8,10,1,2,904055554619723,10883189650,990931077793635,105,1404⟩,
 ⟨[s6,s12,s1],5,7,8,10,1,2,1074681505143128,12931301950,1179030869169985,120,1376⟩,
 ⟨[s6,s12,s1],6,6,1,1,1,2,1264528348016314,15137693100,1387348881795208,134,1361⟩,
 ⟨[s14,s15,s1],2,14,8,10,1,1,761938015879173,10900604120,844837658381297,77,1475⟩,
 ⟨[s14,s15,s1],3,10,8,10,1,1,991841483015212,13648573800,1099332225677922,91,1418⟩
]
theorem nBatch_62_ok : nBatch_62.all NormalEntry.ok = true := by decide +kernel
def nBatch_63 : List NormalEntry := [
 ⟨[s14,s15,s1],4,9,8,10,1,1,1297509289400030,17133543220,1434192064457284,105,1404⟩,
 ⟨[s14,s15,s1],5,7,8,10,1,1,1538658168523827,20372846060,1702975183891387,120,1376⟩,
 ⟨[s14,s15,s1],6,6,8,10,1,1,1811438168025452,23857815480,2004925908723216,134,1361⟩,
 ⟨[s6,s15,s1],2,14,8,10,1,2,511051409400245,6945243900,563925442812943,77,1475⟩,
 ⟨[s6,s15,s1],3,10,8,10,1,2,669843008974267,8676798500,738226055331802,91,1418⟩,
 ⟨[s6,s15,s1],4,9,8,10,1,2,881792243260969,10883189650,968667766434881,105,1404⟩,
 ⟨[s6,s15,s1],5,7,8,10,1,2,1045487763911428,12931301950,1149837127938285,120,1376⟩,
 ⟨[s6,s15,s1],6,6,8,10,1,2,1230123042831810,15137693100,1352943576610704,134,1361⟩,
 ⟨[s11,s12,s15,s1],2,14,8,10,1,1,566522724508325,8167983040,628675076496825,77,1475⟩,
 ⟨[s11,s12,s15,s1],3,10,8,10,1,1,743987747638785,10216849600,824483269434767,91,1418⟩,
 ⟨[s11,s12,s15,s1],4,9,8,10,1,1,979209895323245,12820750240,1081524324186947,105,1404⟩,
 ⟨[s11,s12,s15,s1],5,7,8,10,1,1,1163652963150546,15239639520,1286603571988970,120,1376⟩,
 ⟨[s11,s12,s15,s1],6,6,8,10,1,1,1370519236113319,17843540160,1515267444955123,134,1361⟩,
 ⟨[s6,s12,s15,s1],2,14,8,10,1,2,502922925939061,6945243900,555796959351759,77,1475⟩,
 ⟨[s6,s12,s15,s1],3,10,8,10,1,2,662261107223296,8676798500,730644153580831,91,1418⟩,
 ⟨[s6,s12,s15,s1],4,9,8,10,1,2,873370273541907,10883189650,960245796715819,105,1404⟩,
 ⟨[s6,s12,s15,s1],5,7,8,10,1,2,1037694250660906,12931301950,1142043614687763,120,1376⟩,
 ⟨[s6,s12,s15,s1],6,6,8,10,1,2,1222377383242231,15137693100,1345197917021125,134,1361⟩,
 ⟨[s6,s12,s15,s1,s8],2,14,8,10,1,2,943418408152455,13399136880,996298895458133,40,517⟩,
 ⟨[s6,s12,s15,s1,s8],3,10,8,10,1,2,1118399429615635,15071047520,1186788870222190,47,487⟩,
 ⟨[s6,s12,s15,s1,s8],4,9,8,10,1,2,1420878205779702,18114137560,1507760959901524,54,480⟩,
 ⟨[s6,s12,s15,s1,s8],5,7,8,10,1,2,1613646334741307,20700167800,1718003467634014,62,465⟩,
 ⟨[s6,s12,s15,s1,s8],6,6,8,10,1,2,1855110299234932,23743257840,1977939438578566,69,458⟩,
 ⟨[s6,s12,s15,s1,s7],2,14,8,10,1,2,943418408152455,13399136880,996298895458133,40,517⟩,
 ⟨[s6,s12,s15,s1,s7],3,10,8,10,1,2,1118399429615635,15071047520,1186788870222190,47,487⟩,
 ⟨[s6,s12,s15,s1,s7],4,9,8,10,1,2,1420878205779702,18114137560,1507760959901524,54,480⟩,
 ⟨[s6,s12,s15,s1,s7],5,7,8,10,1,2,1613646334741307,20700167800,1718003467634014,62,465⟩,
 ⟨[s6,s12,s15,s1,s7],6,6,8,10,1,2,1855110299234932,23743257840,1977939438578566,69,458⟩,
 ⟨[s17,s2],2,14,8,10,1,1,14406619083260833,59520235040,14859104285964945,60,1120⟩,
 ⟨[s17,s2],3,10,8,10,1,1,18174488907248591,74328829600,18759493289953082,71,1076⟩,
 ⟨[s17,s2],4,9,8,10,1,1,23349829447626101,93215112240,24092917042635819,82,1064⟩,
 ⟨[s17,s2],5,7,8,10,1,1,27458786363227171,110742165520,28351411678434248,93,1042⟩
]
theorem nBatch_63_ok : nBatch_63.all NormalEntry.ok = true := by decide +kernel
def nBatch_64 : List NormalEntry := [
 ⟨[s17,s2],6,6,8,10,1,1,32094330151552472,129628448160,33145017372000436,104,1031⟩,
 ⟨[s6,s2],2,14,6,10,0,1,1051303121680708,6945243900,1104177155093406,60,1120⟩,
 ⟨[s6,s2],3,10,6,10,0,1,1328129946297622,8676798500,1396512992655157,71,1076⟩,
 ⟨[s6,s2],4,9,6,10,0,1,1737474928506037,10883189650,1824350451679949,82,1064⟩,
 ⟨[s6,s2],5,7,8,10,0,1,2024933761663747,12931301950,2129283125690604,93,1042⟩,
 ⟨[s6,s2],6,6,8,10,0,1,2364201457315030,15137693100,2487021991093924,104,1031⟩,
 ⟨[s11,s12,s2],2,14,6,10,1,2,690663213345823,8167983040,752815565334323,60,1120⟩,
 ⟨[s11,s12,s2],3,10,8,10,1,2,884215148608091,10216849600,964710670404073,71,1076⟩,
 ⟨[s11,s12,s2],4,9,8,10,1,2,1155178200030227,12820750240,1257492628893929,82,1064⟩,
 ⟨[s11,s12,s2],5,7,8,10,1,2,1357263902549854,15239639520,1480214511388278,93,1042⟩,
 ⟨[s11,s12,s2],6,6,8,10,1,2,1589469907232734,17843540160,1734218116074538,104,1031⟩,
 ⟨[s6,s12,s2],2,14,8,10,1,2,629211376009250,6945243900,682085409421948,60,1120⟩,
 ⟨[s6,s12,s2],3,10,8,10,1,2,806314775676467,8676798500,874697822034002,71,1076⟩,
 ⟨[s6,s12,s2],4,9,6,10,1,2,1055424462091888,10883189650,1142299985265800,82,1064⟩,
 ⟨[s6,s12,s2],5,7,8,10,1,2,1239464308728433,12931301950,1343813672755290,93,1042⟩,
 ⟨[s6,s12,s2],6,6,8,10,1,2,1451636725226745,15137693100,1574457259005639,104,1031⟩,
 ⟨[s14,s15,s2],2,14,8,10,1,1,769185422105803,10900604120,852085064607927,60,1120⟩,
 ⟨[s14,s15,s2],3,10,8,10,1,1,988870036732661,13648573800,1096360779395371,71,1076⟩,
 ⟨[s14,s15,s2],4,9,8,10,1,1,1287966849683128,17133543220,1424649624740382,82,1064⟩,
 ⟨[s14,s15,s2],5,7,8,10,1,1,1519592962614996,20372846060,1683909977982556,93,1042⟩,
 ⟨[s14,s15,s2],6,6,8,10,1,1,1785625583351632,23857815480,1979113324049396,104,1031⟩,
 ⟨[s6,s15,s2],2,14,8,10,1,2,520300418092663,6945243900,573174451505361,60,1120⟩,
 ⟨[s6,s15,s2],3,10,8,10,1,2,669366483711501,8676798500,737749530069036,71,1076⟩,
 ⟨[s6,s15,s2],4,9,8,10,1,2,875389942589408,10883189650,962265465763320,82,1064⟩,
 ⟨[s6,s15,s2],5,7,8,10,1,2,1030122371743962,12931301950,1134471735770819,93,1042⟩,
 ⟨[s6,s15,s2],6,6,8,10,1,2,1207165113558828,15137693100,1329985647337722,104,1031⟩,
 ⟨[s11,s12,s15,s2],2,14,8,10,1,1,575153319789076,8167983040,637305671777576,60,1120⟩,
 ⟨[s11,s12,s15,s2],3,10,8,10,1,1,742739350831744,10216849600,823234872627726,71,1076⟩,
 ⟨[s11,s12,s15,s2],4,9,8,10,1,1,971835763087994,12820750240,1074150191951696,82,1064⟩,
 ⟨[s11,s12,s15,s2],5,7,8,10,1,1,1147141691719739,15239639520,1270092300558163,93,1042⟩,
 ⟨[s11,s12,s15,s2],6,6,8,10,1,1,1346225192636631,17843540160,1490973401478435,104,1031⟩,
 ⟨[s6,s12,s15,s2],2,14,8,10,1,2,512171934631479,6945243900,565045968044177,60,1120⟩
]
theorem nBatch_64_ok : nBatch_64.all NormalEntry.ok = true := by decide +kernel
def nBatch_65 : List NormalEntry := [
 ⟨[s6,s12,s15,s2],3,10,8,10,1,2,661784581960530,8676798500,730167628318065,71,1076⟩,
 ⟨[s6,s12,s15,s2],4,9,8,10,1,2,866967972870347,10883189650,953843496044259,82,1064⟩,
 ⟨[s6,s12,s15,s2],5,7,8,10,1,2,1022328858493440,12931301950,1126678222520297,93,1042⟩,
 ⟨[s6,s12,s15,s2],6,6,8,10,1,2,1199419453969249,15137693100,1322239987748143,104,1031⟩,
 ⟨[s6,s12,s15,s2,s7],2,14,8,10,1,2,847964253675656,13399136880,900844740981334,40,517⟩,
 ⟨[s6,s12,s15,s2,s7],3,10,8,10,1,2,1008692637223555,15071047520,1077082077830110,47,487⟩,
 ⟨[s6,s12,s15,s2,s7],4,9,8,10,1,2,1282989559942387,18114137560,1369872314064209,54,480⟩,
 ⟨[s6,s12,s15,s2,s7],5,7,8,10,1,2,1459536092930948,20700167800,1563893225823655,62,465⟩,
 ⟨[s6,s12,s15,s2,s7],6,6,8,10,1,2,1679464362388778,23743257840,1802293501732412,69,458⟩,
 ⟨[s0,s1,s2],2,14,8,10,1,1,1856260311886419,20251610120,2010177228188373,60,1120⟩,
 ⟨[s0,s1,s2],3,10,8,10,1,1,2374588870863786,25374663800,2574329621269239,71,1076⟩,
 ⟨[s0,s1,s2],4,9,8,10,1,1,3071606773603367,31862104220,3325665718425395,82,1064⟩,
 ⟨[s0,s1,s2],5,7,8,10,1,1,3628645452538896,37894749060,3934166990333555,93,1042⟩,
 ⟨[s0,s1,s2],6,6,8,10,1,1,4253160613561128,44382189480,4612979038708022,104,1031⟩,
 ⟨[s6,s1,s2],2,14,8,10,0,1,532323273035724,6945243900,585197306448422,60,1120⟩,
 ⟨[s6,s1,s2],3,10,1,1,0,1,689195425214152,8676798500,757578471571687,71,1076⟩,
 ⟨[s6,s1,s2],4,9,1,1,0,1,908857798546278,10883189650,995733321720190,82,1064⟩,
 ⟨[s6,s1,s2],5,7,1,1,0,1,1069542785888482,12931301950,1173892149915339,93,1042⟩,
 ⟨[s6,s1,s2],6,6,1,1,0,1,1255334206037824,15137693100,1378154739816718,104,1031⟩,
 ⟨[s11,s12,s1,s2],2,14,8,10,1,2,540150921280147,8167983040,602303273268647,60,1120⟩,
 ⟨[s11,s12,s1,s2],3,10,8,10,1,2,702015598057239,10216849600,782511119853221,71,1076⟩,
 ⟨[s11,s12,s1,s2],4,9,8,10,1,2,919921354949147,12820750240,1022235783812849,82,1064⟩,
 ⟨[s11,s12,s1,s2],5,7,8,10,1,2,1088717037833548,15239639520,1211667646671972,93,1042⟩,
 ⟨[s11,s12,s1,s2],6,6,1,1,1,2,1276288362942178,17843540160,1421036571783982,104,1031⟩,
 ⟨[s6,s12,s1,s2],2,14,8,10,1,2,476864522028112,6945243900,529738555440810,60,1120⟩,
 ⟨[s6,s12,s1,s2],3,10,8,10,1,2,621827749824841,8676798500,690210796182376,71,1076⟩,
 ⟨[s6,s12,s1,s2],4,9,8,10,1,2,817294456214885,10883189650,904169979388797,82,1064⟩,
 ⟨[s6,s12,s1,s2],5,7,8,10,1,2,967523617065520,12931301950,1071872981092377,93,1042⟩,
 ⟨[s6,s12,s1,s2],6,6,1,1,1,2,1135533370222772,15137693100,1258353904001666,104,1031⟩,
 ⟨[s6,s12,s1,s2,s7],2,14,8,10,1,2,812656841072289,13399136880,865537328377967,40,517⟩,
 ⟨[s6,s12,s1,s2,s7],3,10,8,10,1,2,968735805087865,15071047520,1037125245694420,47,487⟩,
 ⟨[s6,s12,s1,s2,s7],4,9,8,10,1,2,1233316043286926,18114137560,1320198797408748,54,480⟩
]
theorem nBatch_65_ok : nBatch_65.all NormalEntry.ok = true := by decide +kernel
def nBatch_66 : List NormalEntry := [
 ⟨[s6,s12,s1,s2,s7],5,7,8,10,1,2,1404730851503028,20700167800,1509087984395735,62,465⟩,
 ⟨[s6,s12,s1,s2,s7],6,6,1,1,1,2,1615578278642301,23743257840,1738407417985935,69,458⟩,
 ⟨[s14,s15,s1,s2],2,14,8,10,1,1,719838490340283,10900604120,802738132842407,60,1120⟩,
 ⟨[s14,s15,s1,s2],3,10,8,10,1,1,929130665211511,13648573800,1036621407874221,71,1076⟩,
 ⟨[s14,s15,s1,s2],4,9,8,10,1,1,1210748190995193,17133543220,1347430966052447,82,1064⟩,
 ⟨[s14,s15,s1,s2],5,7,8,10,1,1,1431500280446219,20372846060,1595817295813779,93,1042⟩,
 ⟨[s14,s15,s1,s2],6,6,8,10,1,1,1682447753893230,23857815480,1875935494590994,104,1031⟩,
 ⟨[s6,s15,s1,s2],2,14,8,10,1,2,468951883861355,6945243900,521825917274053,60,1120⟩,
 ⟨[s6,s15,s1,s2],3,10,8,10,1,2,607132191170566,8676798500,675515237528101,71,1076⟩,
 ⟨[s6,s15,s1,s2],4,9,8,10,1,2,795031144856131,10883189650,881906668030043,82,1064⟩,
 ⟨[s6,s15,s1,s2],5,7,8,10,1,2,938329875833820,12931301950,1042679239860677,93,1042⟩,
 ⟨[s6,s15,s1,s2],6,6,8,10,1,2,1101128065038268,15137693100,1223948598817162,104,1031⟩,
 ⟨[s6,s15,s1,s2,s7],2,14,8,10,1,2,804744202905532,13399136880,857624690211210,40,517⟩,
 ⟨[s6,s15,s1,s2,s7],3,10,8,10,1,2,954040246433591,15071047520,1022429687040146,47,487⟩,
 ⟨[s6,s15,s1,s2,s7],4,9,8,10,1,2,1211052731928172,18114137560,1297935486049994,54,480⟩,
 ⟨[s6,s15,s1,s2,s7],5,7,8,10,1,2,1375537110271328,20700167800,1479894243164035,62,465⟩,
 ⟨[s6,s15,s1,s2,s7],6,6,8,10,1,2,1581172973457797,23743257840,1704002112801431,69,458⟩,
 ⟨[s11,s12,s15,s1,s2],2,14,8,10,1,1,524423198969435,8167983040,586575550957935,60,1120⟩,
 ⟨[s11,s12,s15,s1,s2],3,10,8,10,1,1,681276929835084,10216849600,761772451631066,71,1076⟩,
 ⟨[s11,s12,s15,s1,s2],4,9,8,10,1,1,892448796918408,12820750240,994763225782110,82,1064⟩,
 ⟨[s11,s12,s15,s1,s2],5,7,8,10,1,1,1056495075072937,15239639520,1179445683911361,93,1042⟩,
 ⟨[s11,s12,s15,s1,s2],6,6,8,10,1,1,1241524258319777,17843540160,1386272467161581,104,1031⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,14,8,10,1,1,860215518013613,15768572704,922375470591777,40,517⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,10,8,10,1,1,1028184985098108,17750290912,1108688040335402,47,487⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,9,8,10,1,1,1308470383990449,21341800432,1410793333904343,54,480⟩,
 ⟨[s11,s12,s15,s1,s2,s8],5,7,8,10,1,1,1493702309510446,24396712848,1616662075422198,62,465⟩,
 ⟨[s11,s12,s15,s1,s2,s8],6,6,8,10,1,1,1721569166739305,27988222368,1866327520263317,69,458⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,14,8,10,1,1,860215518013613,15768572704,922375470591777,40,517⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,10,8,10,1,1,1028184985098108,17750290912,1108688040335402,47,487⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,9,8,10,1,1,1308470383990449,21341800432,1410793333904343,54,480⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,7,8,10,1,1,1493702309510446,24396712848,1616662075422198,62,465⟩,
 ⟨[s11,s12,s15,s1,s2,s7],6,6,8,10,1,1,1721569166739305,27988222368,1866327520263317,69,458⟩
]
theorem nBatch_66_ok : nBatch_66.all NormalEntry.ok = true := by decide +kernel
def nBatch_67 : List NormalEntry := [
 ⟨[s6,s18,s19,s20,s21,s22],4,14,6,10,0,1,8125981198795642,25113510420,8217899419520214,267,6434⟩,
 ⟨[s6,s23,s24,s25,s26,s27,s28],4,15,6,10,0,1,8877191278262209,34955338955,8970125034261294,237,5016⟩,
 ⟨[s6,s29,s30,s31,s32,s33,s34,s35],5,9,1,1,0,1,4175538301129175,31675290435,4281926318862209,196,2297⟩,
 ⟨[s36,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3919531383640620,51439362260,4084137280997006,207,1439⟩,
 ⟨[s6,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,0,1,3620053332078135,39066696760,3744926227404117,207,1439⟩,
 ⟨[s45,s46,s47,s48,s49,s50],2,41,6,10,1,4,10192038965740411,52288695303,10478272828472396,308,4269⟩,
 ⟨[s6,s46,s47,s48,s49,s50],2,41,6,10,0,1,6331359749728382,18258422830,6411168703066544,308,4269⟩,
 ⟨[s6,s16],2,44,6,10,0,1,4466711332102596,12055960840,4549505594839494,121,3912⟩,
 ⟨[s51,s52,s53,s54,s55,s56],2,51,6,10,1,4,2433798067837519,16715886472,2544100149069861,140,1975⟩,
 ⟨[s51,s52,s53,s54,s55,s56,s57],2,51,6,10,1,4,2895654734374808,18949109152,3005959048829830,131,1866⟩,
 ⟨[s6,s52,s53,s54,s55,s56,s57],2,51,6,10,0,1,2783544696876257,18967433810,2873326065427819,131,1866⟩,
 ⟨[s51,s52,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,1,4,4909583606491697,30246436641,5019899218274208,120,1717⟩,
 ⟨[s6,s52,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,0,1,4797473568993147,34271111445,4887270241222344,120,1717⟩,
 ⟨[s60,s61,s62,s63,s64,s65],2,54,6,10,1,4,2549007689096902,16329764896,2659577853178434,140,2009⟩,
 ⟨[s60,s61,s62,s63,s64,s65,s66],2,54,6,10,1,4,3044131905789768,18285357886,3154704025464290,131,1897⟩,
 ⟨[s6,s61,s62,s63,s64,s65,s66],2,54,6,10,0,1,2966468184216459,19804968740,3059241902163677,131,1897⟩,
 ⟨[s60,s61,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,1,4,5146038356670150,27336598344,5256619527585130,120,1739⟩,
 ⟨[s6,s61,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,0,1,5068374635096841,35088069690,5161163636145009,120,1739⟩,
 ⟨[s6,s69,s70,s71,s72],3,26,6,10,0,1,14157029373063078,28482428820,14241455137580693,632,11860⟩,
 ⟨[s6,s73,s74,s75,s76],3,27,6,10,0,1,10435798667042527,18766161210,10521216147325642,675,10805⟩,
 ⟨[s6,s77,s78,s79,s80],3,28,6,10,0,1,8702980216891222,16318523390,8789396681569627,545,8731⟩,
 ⟨[s6,s81,s82,s83,s84,s85],3,30,6,10,0,1,11430398134630435,24361652640,11518825506504310,458,6481⟩,
 ⟨[s86,s87,s88,s89,s90,s91],3,31,6,10,1,4,11977623988813435,58772118573,12305040236871033,363,4565⟩,
 ⟨[s6,s87,s88,s89,s90,s91],3,31,6,10,0,1,6890511236043493,17323316530,6979933001614368,363,4565⟩,
 ⟨[s92,s93,s94,s95,s96,s97],3,32,6,10,1,4,9520348984343749,50339121112,9822288465272249,308,3991⟩,
 ⟨[s6,s93,s94,s95,s96,s97,s98],3,32,6,10,0,1,7652887007940567,25586046880,7743318468274902,308,3797⟩,
 ⟨[s99,s100,s101,s102,s103,s104],3,34,6,10,1,4,7895103042831492,44330836956,8152675207487660,308,3590⟩,
 ⟨[s99,s100,s101,s102,s103,s104,s105],3,34,6,10,1,4,9484742793290077,59925861024,9742330552970313,261,3440⟩,
 ⟨[s6,s100,s101,s102,s103,s104,s105],3,34,6,10,0,1,6719961207110126,23499157020,6812393444620821,261,3440⟩,
 ⟨[s106,s107,s108,s109,s110,s111],3,39,6,10,1,4,6188187440300364,37562007540,6430492716534562,231,2943⟩,
 ⟨[s6,s107,s108,s109,s110,s111],3,39,6,10,0,1,4042305167680026,16991377350,4139738057576601,231,2943⟩,
 ⟨[s112,s113,s114,s115,s116,s117,s118],3,42,6,10,0,1,3551914950184185,24644256042,3702122437812788,155,1902⟩
]
theorem nBatch_67_ok : nBatch_67.all NormalEntry.ok = true := by decide +kernel
def nBatch_68 : List NormalEntry := [
 ⟨[s6,s113,s114,s115,s116,s117,s118],3,42,6,10,0,1,3069105714312165,18819499020,3169544728429740,155,1902⟩,
 ⟨[s112,s113,s114,s115,s116,s117,s118,s119],3,42,6,10,0,1,4379823453624991,29025828426,4530035322825978,149,1853⟩,
 ⟨[s6,s113,s114,s115,s116,s117,s118,s119],3,42,6,10,0,1,3897014217752970,23353530060,3997457765901585,149,1853⟩,
 ⟨[s120,s121,s122,s123,s124,s125,s126],3,44,6,10,1,2,3211105940270449,22922322396,3355128395838280,155,1786⟩,
 ⟨[s6,s121,s122,s123,s124,s125,s126],3,44,6,10,0,1,2842890057478886,19377855640,2945332494019301,155,1786⟩,
 ⟨[s120,s121,s122,s123,s124,s125,s126,s127,s128],3,44,6,10,1,2,5336544173534823,37510857743,5480581217638001,141,1655⟩,
 ⟨[s6,s121,s122,s123,s124,s125,s126,s127,s128],3,44,6,10,0,1,4968328290743259,35064918130,5070786414346164,141,1655⟩,
 ⟨[s129,s130,s131,s132,s133,s134,s135],3,48,6,10,1,2,3452180123039687,23670663792,3601843306883620,155,1830⟩,
 ⟨[s6,s130,s131,s132,s133,s134,s135],3,48,6,10,0,1,3088309002513228,20494568880,3194758283899323,155,1830⟩,
 ⟨[s129,s130,s131,s132,s133,s134,s135,s136,s137],3,48,6,10,1,2,5685074604012670,36682667094,5834750799859905,141,1686⟩,
 ⟨[s6,s130,s131,s132,s133,s134,s135,s136,s137],3,48,6,10,0,1,5321203483486211,36070655070,5427668340958496,141,1686⟩,
 ⟨[s138,s139,s140,s141,s142,s143,s144],3,52,6,10,0,1,3359846865586177,19239875184,3479160097565688,155,1861⟩,
 ⟨[s6,s139,s140,s141,s142,s143,s144],3,52,6,10,0,1,3321910745480912,21611282120,3432366871712687,155,1861⟩,
 ⟨[s138,s139,s140,s141,s142,s143,s144,s145,s146],3,52,6,10,0,1,5660139137008575,28519036032,5779461648148934,141,1708⟩,
 ⟨[s6,s139,s140,s141,s142,s143,s144,s145,s146],3,52,6,10,0,1,5622203016903309,36746337500,5732674278190464,141,1708⟩,
 ⟨[s6,s147,s148,s149,s150,s151,s152],4,19,6,10,0,1,9294070244132667,35236347570,9391027054924279,237,4879⟩,
 ⟨[s153,s154,s155,s156,s157,s158],4,25,8,10,1,2,9914486658723917,61231960081,10263911302649907,267,4206⟩,
 ⟨[s6,s154,s155,s156,s157,s158,s159],4,25,6,10,0,1,8061929047030769,30585560190,8164915367710869,237,4059⟩,
 ⟨[s160,s161,s162,s163,s164,s165],4,30,8,10,1,2,6321147824633759,39589374600,6576948892108018,211,3123⟩,
 ⟨[s6,s161,s162,s163,s164,s165],4,30,6,10,0,1,4162384154581345,17072039500,4270385428970645,211,3123⟩,
 ⟨[s6,s161,s162,s163,s164,s165,s166],4,30,6,10,0,1,5450848156827735,22436628430,5558854795805965,211,2934⟩,
 ⟨[s167,s168,s169,s170,s171,s172],4,33,6,10,1,4,4038018125808714,28202218344,4230973273262900,190,2278⟩,
 ⟨[s6,s168,s169,s170,s171,s172],4,33,6,10,0,1,3077256782836675,16576092280,3188274641616689,190,2278⟩,
 ⟨[s6,s168,s169,s170,s171,s172,s173],4,33,6,10,0,1,3562937417480426,18671564230,3673957371732390,179,2196⟩,
 ⟨[s167,s168,s169,s170,s171,s172],4,36,6,10,1,4,4357707185654862,29449959648,4557375306159374,190,2354⟩,
 ⟨[s6,s168,s169,s170,s171,s172],4,36,6,10,0,1,3328246681169044,17223129760,3442282267324472,190,2354⟩,
 ⟨[s167,s168,s169,s170,s171,s172],4,37,6,10,1,4,4465747186497474,29865873416,4667652964685428,190,2380⟩,
 ⟨[s174,s175,s176,s177,s178,s179,s180],4,43,6,10,1,2,3717395398631725,26493555357,3874037338346401,179,1832⟩,
 ⟨[s6,s175,s176,s177,s178,s179,s180],4,43,6,10,0,1,3359919640674864,21463347330,3480999321169708,179,1832⟩,
 ⟨[s174,s175,s176,s177,s178,s179,s180,s181,s182],4,43,6,10,1,2,6352193489044791,47469560385,6508856404764495,163,1702⟩,
 ⟨[s6,s175,s176,s177,s178,s179,s180,s181,s182],4,43,6,10,0,1,5994717731087931,39393889715,6115815342125160,163,1702⟩,
 ⟨[s183,s184,s185,s186,s187,s188,s189],4,50,6,10,0,1,3738779575302680,20908240900,3870256547985616,179,1852⟩
]
theorem nBatch_68_ok : nBatch_68.all NormalEntry.ok = true := by decide +kernel
def nBatch_69 : List NormalEntry := [
 ⟨[s6,s184,s185,s186,s187,s188,s189],4,50,6,10,0,1,3709329369383870,23417595500,3837450858248730,179,1852⟩,
 ⟨[s183,s184,s185,s186,s187,s188,s189,s190,s191],4,50,6,10,0,1,6337416557756812,31757411822,6468904379610670,163,1702⟩,
 ⟨[s6,s16,s3],4,50,6,10,0,1,9284774076858999,21228221500,9412893376349859,107,1387⟩,
 ⟨[s192,s29,s30,s31,s32,s33],5,12,8,10,1,2,4093053079991137,34499341712,4353839171585758,216,2546⟩,
 ⟨[s6,s29,s30,s31,s32,s33,s34,s35],5,12,1,1,0,1,4744600281809367,33294857130,4854019783685634,196,2366⟩,
 ⟨[s193,s194,s195,s196,s197,s198,s199],5,16,8,10,1,2,4242515979207438,37062658248,4473104001158287,203,2206⟩,
 ⟨[s6,s194,s195,s196,s197,s198,s199,s200],5,16,8,10,0,1,4477635053837935,30783739730,4591091864032186,196,2145⟩,
 ⟨[s193,s194,s195,s196,s197,s198],5,24,8,10,1,2,4641973011694238,34370672352,4885751676051831,216,2516⟩,
 ⟨[s6,s194,s195,s196,s197,s198],5,24,8,10,0,1,3324866159396441,16999649840,3446388824371570,216,2516⟩,
 ⟨[s201,s202,s203,s204,s205,s206,s207],5,29,6,10,1,4,3628721152147891,26573720448,3799898851222968,203,1838⟩,
 ⟨[s6,s202,s203,s204,s205,s206,s207],5,29,8,10,1,4,3168577420539152,19919520990,3295152779679661,203,1838⟩,
 ⟨[s6,s202,s203,s204,s205,s206,s207,s208],5,29,8,10,1,4,4251895068072227,26256224630,4378476763916376,196,1782⟩,
 ⟨[s209,s210,s211,s212,s213,s214,s215],5,34,6,10,1,4,3539660148068456,23764824424,3691935672149177,203,1745⟩,
 ⟨[s6,s210,s211,s212,s213,s214,s215],5,34,6,10,0,1,3308810264584572,21315412540,3440436793910861,203,1745⟩,
 ⟨[s209,s210,s211,s212,s213,s214,s215,s216,s217],5,34,6,10,1,4,6211255733313187,44735602438,6363552228171922,185,1623⟩,
 ⟨[s6,s210,s211,s212,s213,s214,s215,s216,s217],5,34,6,10,0,1,5980405849829303,40784110300,6112051847853352,185,1623⟩,
 ⟨[s218,s219,s220,s221,s222,s223,s224],5,42,6,10,0,1,3851420254658928,22705023908,3996369350210373,203,1782⟩,
 ⟨[s6,s225,s226,s5],5,42,6,10,0,1,6088609698528441,21709764860,6228316261077818,119,1393⟩,
 ⟨[s227,s228,s229,s230,s231,s232,s233],6,24,8,10,1,2,3846060592677452,27084019176,4030577024264410,227,1866⟩,
 ⟨[s6,s228,s229,s230,s231,s232,s233],6,24,8,10,0,1,3420860974306073,20888299440,3561943151582159,227,1866⟩,
 ⟨[s234,s235,s236,s237,s238,s239],2,64,6,10,0,1,3195021267150915,18343294848,3320120601253897,140,2233⟩,
 ⟨[s234,s235,s236,s237,s238,s239,s240],2,64,6,10,0,1,3847799037680530,20469187968,3972900497676632,131,2107⟩,
 ⟨[s6,s235,s236,s237,s238,s239,s240],2,64,6,10,0,1,3744623236837724,22596751840,3847371452770462,131,2107⟩,
 ⟨[s234,s235,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,0,1,6561050794823122,29610681216,6686161396312472,120,1928⟩,
 ⟨[s6,s235,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,0,1,6457874993980316,40072010080,6560640685171294,120,1928⟩,
 ⟨[s243,s244,s245,s246,s247,s248],3,62,6,10,0,1,3575016516790121,19067276976,3707207565877456,165,2184⟩,
 ⟨[s243,s244,s245,s246,s247,s248,s249],3,62,6,10,0,1,4175763783234930,21121561416,4307956886606705,155,2061⟩,
 ⟨[s6,s244,s245,s246,s247,s248,s249],3,62,6,10,0,1,4135352507659386,24403065220,4255825746005361,155,2061⟩,
 ⟨[s243,s244,s245,s246,s247,s248,s249,s250,s251],3,62,6,10,0,1,7056785766792006,29955132192,7188987703734557,141,1886⟩,
 ⟨[s6,s244,s245,s246,s247,s248,s249,s250,s251],3,62,6,10,0,1,7016374491216463,41332221640,7136864658718858,141,1886⟩,
 ⟨[s252,s253,s254,s255,s256,s257,s258],4,58,6,10,0,1,4275750779176176,21174326256,4411540567752872,179,1966⟩,
 ⟨[s252,s253,s254,s255,s256,s257,s258,s259,s260],4,58,6,10,0,1,7155984678022008,29389420272,7291782681692720,163,1800⟩
]
theorem nBatch_69_ok : nBatch_69.all NormalEntry.ok = true := by decide +kernel
def nBatch_70 : List NormalEntry := [
 ⟨[s6,s16,s3],4,58,6,10,0,1,10714995813916902,23111348140,10851162544102226,107,1502⟩,
 ⟨[s261,s262,s263,s264,s265,s266,s267],5,47,6,10,0,1,3908606374845205,20582985504,4042985044398114,203,1759⟩,
 ⟨[s6,s225,s226,s5],5,47,6,10,0,1,6748350768398063,22886719010,6893108282195820,119,1463⟩,
 ⟨[s6,s268,s269,s270,s271,s272,s273],6,27,6,10,0,1,3077055116413560,21725834370,3221180780039718,227,1527⟩,
 ⟨[s6,s268,s269,s270,s271,s272,s273,s274,s275],6,27,6,10,0,1,5181171065057801,38369632425,5325313372482014,207,1412⟩,
 ⟨[s6,s16,s8],2,44,6,10,0,1,7568488932934478,27110930880,7651298250641416,40,736⟩,
 ⟨[s6,s16,s8],2,48,6,10,0,1,8328309614350768,28939170080,8415109442777874,40,766⟩,
 ⟨[s6,s16,s8],2,51,6,10,0,1,8913995309045623,30310349480,9003788020512855,40,788⟩,
 ⟨[s6,s8],3,25,6,10,0,1,12539783217334669,21926944520,12623200994334874,47,597⟩,
 ⟨[s6,s8],3,30,6,10,0,1,14832072099121884,24212243520,14920499321586639,47,634⟩,
 ⟨[s6,s8],3,31,6,10,0,1,15303734399189983,24669303320,15393163510747648,47,641⟩,
 ⟨[s6,s8],3,32,6,10,0,1,15779798367649202,25126363120,15870229368299777,47,648⟩,
 ⟨[s6,s8],3,34,6,10,0,1,16745132162989601,26040482720,16837566941825996,47,663⟩,
 ⟨[s6,s8],3,39,6,10,0,1,19235495506245496,28325781720,19332939730546441,47,700⟩,
 ⟨[s6,s16,s8],3,42,6,10,0,1,9564319319833160,29696961120,9664769211412835,47,722⟩,
 ⟨[s6,s16,s8],3,44,6,10,0,1,10009726001895385,30611080720,10112179671660880,47,736⟩,
 ⟨[s6,s16,s8],3,48,6,10,0,1,10918618670594626,32439319920,11025079896731761,47,766⟩,
 ⟨[s6,s16,s8],3,52,6,10,0,1,11851618009577908,34267559120,11962086792086683,47,795⟩,
 ⟨[s6,s16,s8],5,29,6,10,0,1,10580511051823117,30755483400,10707097246926036,62,626⟩,
 ⟨[s6,s16,s8],2,64,6,10,0,1,11608656099172352,36252126880,11711417970480130,40,883⟩,
 ⟨[s6,s16,s8],3,62,6,10,0,1,14289580884204556,38838157120,14410068557642431,47,868⟩,
 ⟨[s6,s3,s8],4,58,6,10,0,1,16036937248663881,40510067760,16173121377568825,54,839⟩,
 ⟨[s6,s16,s8],5,47,6,10,0,1,15795222086838262,38982559800,15939995696476809,62,758⟩,
 ⟨[s6,s16,s8],6,27,6,10,0,1,11838912447960186,33341513640,11983049727265614,69,612⟩,
 ⟨[s6,s16,s7],2,44,6,10,0,1,7568488932934478,27110930880,7651298250641416,40,736⟩,
 ⟨[s6,s16,s7],2,48,6,10,0,1,8328309614350768,28939170080,8415109442777874,40,766⟩,
 ⟨[s6,s16,s7],2,51,6,10,0,1,8913995309045623,30310349480,9003788020512855,40,788⟩,
 ⟨[s6,s7],3,30,6,10,0,1,14832072099121884,24212243520,14920499321586639,47,634⟩,
 ⟨[s6,s7],3,31,6,10,0,1,15303734399189983,24669303320,15393163510747648,47,641⟩,
 ⟨[s6,s7],3,32,6,10,0,1,15779798367649202,25126363120,15870229368299777,47,648⟩,
 ⟨[s6,s16,s7],3,42,6,10,0,1,9564319319833160,29696961120,9664769211412835,47,722⟩,
 ⟨[s6,s16,s7],3,44,6,10,0,1,10009726001895385,30611080720,10112179671660880,47,736⟩
]
theorem nBatch_70_ok : nBatch_70.all NormalEntry.ok = true := by decide +kernel
def nBatch_71 : List NormalEntry := [
 ⟨[s6,s16,s7],3,48,6,10,0,1,10918618670594626,32439319920,11025079896731761,47,766⟩,
 ⟨[s6,s16,s7],3,52,6,10,0,1,11851618009577908,34267559120,11962086792086683,47,795⟩,
 ⟨[s6,s16,s7],5,29,6,10,0,1,10580511051823117,30755483400,10707097246926036,62,626⟩,
 ⟨[s6,s16,s7],2,64,6,10,0,1,11608656099172352,36252126880,11711417970480130,40,883⟩,
 ⟨[s6,s16,s7],3,62,6,10,0,1,14289580884204556,38838157120,14410068557642431,47,868⟩,
 ⟨[s6,s3,s7],4,58,6,10,0,1,16036937248663881,40510067760,16173121377568825,54,839⟩,
 ⟨[s6,s16,s7],5,47,6,10,0,1,15795222086838262,38982559800,15939995696476809,62,758⟩,
 ⟨[s6,s16,s7],6,27,6,10,0,1,11838912447960186,33341513640,11983049727265614,69,612⟩,
 ⟨[s11,s12,s29,s30,s31,s32,s33,s34,s35],5,9,8,10,1,2,4069577636948936,37324139634,4194898368799278,196,2297⟩,
 ⟨[s11,s12,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3722974979287446,46044305888,3870107950232518,207,1439⟩,
 ⟨[s11,s12,s46,s47,s48,s49,s50],2,41,6,10,1,2,4594541029199125,21465913088,4688060024584719,221,4269⟩,
 ⟨[s11,s12,s16],2,44,6,10,1,2,2389587902335065,14145684224,2486583282543689,121,3912⟩,
 ⟨[s11,s12,s52,s53,s54,s55,s56,s57],2,51,6,10,1,2,2847049033662906,22285486016,2952181198794408,131,1866⟩,
 ⟨[s11,s12,s52,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,1,2,4860977905779795,40324016310,4966128109441591,120,1717⟩,
 ⟨[s11,s12,s61,s62,s63,s64,s65,s66],2,54,6,10,1,2,3032750508347836,23268289664,3141367361334880,131,1897⟩,
 ⟨[s11,s12,s61,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,1,2,5134656959228219,41289002820,5243291832928419,120,1739⟩,
 ⟨[s11,s12],3,30,6,10,1,2,2610116151929870,13917076800,2713925302556372,262,4809⟩,
 ⟨[s11,s12,s87,s88,s89,s90,s91],3,31,6,10,1,2,4691708080730587,20379681408,4796689190391863,262,4565⟩,
 ⟨[s11,s12,s93,s94,s95,s96,s97,s98],3,32,6,10,1,2,6353504879498165,30101370112,6459661207278311,262,3797⟩,
 ⟨[s11,s12,s100,s101,s102,s103,s104,s105],3,34,6,10,1,2,5666581054411874,27642131016,5775065915813256,261,3440⟩,
 ⟨[s11,s12,s107,s108,s109,s110,s111],3,39,6,10,1,2,3547171393214667,19974876960,3661476069512823,231,2943⟩,
 ⟨[s11,s12,s113,s114,s115,s116,s117,s118],3,42,6,10,1,2,2960259564042883,22125987072,3078062880741649,155,1902⟩,
 ⟨[s11,s12,s113,s114,s115,s116,s117,s118,s119],3,42,6,10,1,2,3788168067483688,27473462016,3905976731657398,149,1853⟩,
 ⟨[s11,s12,s121,s122,s123,s124,s125,s126],3,44,6,10,1,2,2925060991727166,22781189504,3045195956488696,155,1786⟩,
 ⟨[s11,s12,s121,s122,s123,s124,s125,s126,s127,s128],3,44,6,10,1,2,5050499224991539,41260945912,5170652669509477,141,1655⟩,
 ⟨[s11,s12,s130,s131,s132,s133,s134,s135],3,48,6,10,1,2,3177683735506057,24091594368,3302481996393115,155,1830⟩,
 ⟨[s11,s12,s16,s276],3,48,6,10,1,2,8316572350869167,37172085216,8441383692247073,116,1510⟩,
 ⟨[s11,s12,s16,s276],3,52,6,10,1,2,9069204016868208,39445000176,9198679616881738,116,1581⟩,
 ⟨[s11,s12],4,19,6,10,1,2,2600061860717943,14670863840,2714075718125585,302,4362⟩,
 ⟨[s11,s12,s154,s155,s156,s157,s158,s159],4,25,6,10,1,2,6871470358690476,35988306784,6992524080599266,237,4059⟩,
 ⟨[s11,s12,s161,s162,s163,s164,s165],4,30,6,10,1,2,3696405087488081,20084987200,3823291695292457,211,3123⟩,
 ⟨[s11,s12,s161,s162,s163,s164,s165,s166],4,30,6,10,1,2,4984869089734470,26400271708,5111762012823354,211,2934⟩
]
theorem nBatch_71_ok : nBatch_71.all NormalEntry.ok = true := by decide +kernel
def nBatch_72 : List NormalEntry := [
 ⟨[s11,s12,s168,s169,s170,s171,s172],4,33,6,10,1,2,2915402728204430,19495070608,3045798019621316,190,2278⟩,
 ⟨[s11,s12,s168,s169,s170,s171,s172,s173],4,33,6,10,1,2,3401083362848182,21966488128,3531481125682588,179,2196⟩,
 ⟨[s11,s12,s168,s169,s170,s171,s172],4,36,6,10,1,2,3135856611064093,20253199936,3269761934139409,190,2354⟩,
 ⟨[s11,s12,s16,s277],4,36,6,10,1,2,8353933841353642,40244661208,8487859155890230,163,1869⟩,
 ⟨[s11,s12,s175,s176,s177,s178,s179,s180],4,43,6,10,1,2,3450434501396401,25242500288,3592533118673307,179,1832⟩,
 ⟨[s11,s12,s175,s176,s177,s178,s179,s180,s181,s182],4,43,6,10,1,2,6085232591809468,46359678482,6227352326264568,163,1702⟩,
 ⟨[s11,s12,s16,s3],4,50,6,10,1,2,5267709793520422,24953542400,5417996426740678,107,1387⟩,
 ⟨[s11,s12,s29,s30,s31,s32,s33,s34,s35],5,12,8,10,1,2,4607788298525142,39222947592,4736632986951148,196,2366⟩,
 ⟨[s11,s12,s194,s195,s196,s197,s198,s199,s200],5,16,8,10,1,2,4404567678300219,36255260848,4538105476063089,196,2145⟩,
 ⟨[s11,s12,s194,s195,s196,s197,s198],5,24,6,10,1,2,3185596893551237,20009594624,3328510599695099,216,2516⟩,
 ⟨[s11,s12,s202,s203,s204,s205,s206,s207],5,29,8,10,1,2,3227908683969771,23444995264,3376695921793783,203,1838⟩,
 ⟨[s11,s12,s202,s203,s204,s205,s206,s207,s208],5,29,8,10,1,2,4311226331502847,30908455920,4460021032787515,196,1782⟩,
 ⟨[s11,s12,s210,s211,s212,s213,s214,s215],5,34,6,10,1,2,3404584263299088,25083001344,3559243235408690,203,1745⟩,
 ⟨[s11,s12,s210,s211,s212,s213,s214,s215,s216,s217],5,34,6,10,1,2,6076179848543819,48008349084,6230861746001161,185,1623⟩,
 ⟨[s11,s12,s225,s226,s5],5,42,6,10,1,2,4929672744310599,25534791296,5093724322257369,119,1393⟩,
 ⟨[s11,s12,s16],7,1,1,1,1,2,2507596059005538,19717108096,2669402446365730,231,2963⟩,
 ⟨[s11,s12,s235,s236,s237,s238,s239,s240],2,64,6,10,1,2,3797725910094767,26544301824,3917958389266951,131,2107⟩,
 ⟨[s11,s12,s235,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,1,2,6510977667237359,47154770688,6631230756878407,120,1928⟩,
 ⟨[s11,s12,s16,s3],4,58,6,10,1,2,6086443416251544,27161205504,6246090319879176,107,1502⟩,
 ⟨[s261,s262,s263,s264,s265,s266,s267],5,46,6,10,0,1,3814608960725178,20292073472,3947338172580803,203,1735⟩,
 ⟨[s261,s262,s263,s264,s265,s266,s267,s278,s279],5,46,6,10,0,1,6222284354540398,29207703174,6355022482025725,185,1592⟩,
 ⟨[s11,s12,s225,s226,s5],5,46,6,10,1,2,5338089397179218,26638622848,5506838155981148,119,1449⟩,
 ⟨[s280,s268,s269,s270,s271,s272,s273],6,26,6,10,0,1,3034830252361435,20427672130,3175191790215009,227,1503⟩,
 ⟨[s280,s268,s269,s270,s271,s272,s273,s274,s275],6,26,6,10,0,1,5054377069120744,35378734840,5194753558037028,207,1390⟩,
 ⟨[s11,s12,s16,s8],2,44,6,10,1,2,5491365503166947,31866485824,5588378604177171,40,736⟩,
 ⟨[s11,s12,s16,s8],2,48,6,10,1,2,6045855894641607,34012874240,6147516082109439,40,766⟩,
 ⟨[s11,s12,s16,s8],2,51,6,10,1,2,6473528738067673,35622665552,6578674240378711,40,788⟩,
 ⟨[s11,s12,s8],3,30,6,10,1,2,6217127212851887,28482232992,6320950928634581,47,634⟩,
 ⟨[s11,s12,s8],3,31,6,10,1,2,6410664301688546,29018830096,6515654050498510,47,641⟩,
 ⟨[s11,s12,s8],3,32,6,10,1,2,6605973086606885,29555427200,6712128868444119,47,648⟩,
 ⟨[s11,s12,s16,s8],3,44,6,10,1,2,7183910791963501,35994592448,7304058970127975,47,736⟩,
 ⟨[s11,s12,s16,s8],3,48,6,10,1,2,7843384478039425,38140980864,7968196788312979,47,766⟩
]
theorem nBatch_72_ok : nBatch_72.all NormalEntry.ok = true := by decide +kernel
def nBatch_73 : List NormalEntry := [
 ⟨[s11,s12,s8],4,30,6,10,1,2,7788316549576464,32610339616,7915215682733256,54,634⟩,
 ⟨[s11,s12,s10,s8],4,43,6,10,1,2,6932614244874795,39586101968,7074727205753381,54,729⟩,
 ⟨[s11,s12,s3,s8],4,50,6,10,1,2,7242657852450417,43342281696,7392962874409969,54,780⟩,
 ⟨[s11,s12,s8],5,16,6,10,1,2,5926483138755821,29226086784,6060013907344627,62,531⟩,
 ⟨[s11,s12,s13,s8],5,29,6,10,1,2,6294082926030153,36201849136,6442882920708037,62,626⟩,
 ⟨[s11,s12,s13,s8],5,34,6,10,1,2,7170176401151459,38884834656,7324849175094373,62,663⟩,
 ⟨[s11,s12,s5,s8],5,42,6,10,1,2,7561641986407982,43177611488,7725711207174944,62,722⟩,
 ⟨[s11,s12,s16,s8],7,1,1,1,1,2,3488943762801248,29433343472,3650759866396816,76,421⟩,
 ⟨[s11,s12,s16,s8],2,64,6,10,1,2,8443699986086647,42598427904,8563948519384911,40,883⟩,
 ⟨[s11,s12,s16,s8],3,62,6,10,1,2,10293199980053527,45653340320,10434336752708861,47,868⟩,
 ⟨[s11,s12,s3,s8],4,58,6,10,1,2,8508932113523843,47635058528,8668599491004499,54,839⟩,
 ⟨[s11,s12,s5,s8],5,46,6,10,1,2,8245815572076350,45323999904,8414583016255336,62,751⟩,
 ⟨[s11,s12,s16,s8],6,26,6,10,1,2,8099246020247957,38720164448,8267580719089449,69,604⟩,
 ⟨[s11,s12,s16,s7],2,44,6,10,1,2,5491365503166947,31866485824,5588378604177171,40,736⟩,
 ⟨[s11,s12,s16,s7],2,48,6,10,1,2,6045855894641607,34012874240,6147516082109439,40,766⟩,
 ⟨[s11,s12,s16,s7],2,51,6,10,1,2,6473528738067673,35622665552,6578674240378711,40,788⟩,
 ⟨[s11,s12,s7],3,30,6,10,1,2,6217127212851887,28482232992,6320950928634581,47,634⟩,
 ⟨[s11,s12,s7],3,31,6,10,1,2,6410664301688546,29018830096,6515654050498510,47,641⟩,
 ⟨[s11,s12,s7],3,32,6,10,1,2,6605973086606885,29555427200,6712128868444119,47,648⟩,
 ⟨[s11,s12,s16,s7],3,44,6,10,1,2,7183910791963501,35994592448,7304058970127975,47,736⟩,
 ⟨[s11,s12,s16,s7],3,48,6,10,1,2,7843384478039425,38140980864,7968196788312979,47,766⟩,
 ⟨[s11,s12,s7],4,30,6,10,1,2,7788316549576464,32610339616,7915215682733256,54,634⟩,
 ⟨[s11,s12,s10,s7],4,43,6,10,1,2,6932614244874795,39586101968,7074727205753381,54,729⟩,
 ⟨[s11,s12,s3,s7],4,50,6,10,1,2,7242657852450417,43342281696,7392962874409969,54,780⟩,
 ⟨[s11,s12,s7],5,16,6,10,1,2,5926483138755821,29226086784,6060013907344627,62,531⟩,
 ⟨[s11,s12,s13,s7],5,29,6,10,1,2,6294082926030153,36201849136,6442882920708037,62,626⟩,
 ⟨[s11,s12,s13,s7],5,34,6,10,1,2,7170176401151459,38884834656,7324849175094373,62,663⟩,
 ⟨[s11,s12,s5,s7],5,42,6,10,1,2,7561641986407982,43177611488,7725711207174944,62,722⟩,
 ⟨[s11,s12,s16,s7],7,1,1,1,1,2,3488943762801248,29433343472,3650759866396816,76,421⟩,
 ⟨[s11,s12,s16,s7],2,64,6,10,1,2,8443699986086647,42598427904,8563948519384911,40,883⟩,
 ⟨[s11,s12,s16,s7],3,62,6,10,1,2,10293199980053527,45653340320,10434336752708861,47,868⟩,
 ⟨[s11,s12,s3,s7],4,58,6,10,1,2,8508932113523843,47635058528,8668599491004499,54,839⟩
]
theorem nBatch_73_ok : nBatch_73.all NormalEntry.ok = true := by decide +kernel
def nBatch_74 : List NormalEntry := [
 ⟨[s11,s12,s5,s7],5,46,6,10,1,2,8245815572076350,45323999904,8414583016255336,62,751⟩,
 ⟨[s11,s12,s16,s7],6,26,6,10,1,2,8099246020247957,38720164448,8267580719089449,69,604⟩,
 ⟨[s6,s12],2,15,8,10,1,2,1047783282037872,7103522750,1101654644349662,221,4199⟩,
 ⟨[s6,s12],2,24,8,10,1,2,1448129344377504,8528032400,1510976666781122,221,4565⟩,
 ⟨[s6,s12],3,15,8,10,1,2,1625446722477657,9468192750,1698837720394992,262,4199⟩,
 ⟨[s6,s12],3,19,8,10,1,2,1847531139656976,10101308150,1924928498822151,262,4362⟩,
 ⟨[s6,s12,s29,s30,s31,s32,s33,s34,s35],5,9,8,10,1,2,3945625705928219,31675290435,4052013723661253,196,2297⟩,
 ⟨[s6,s12,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3576161080589642,39066696760,3701033975915624,207,1439⟩,
 ⟨[s6,s12],2,30,8,10,1,2,1727319389745444,9477705500,1796150685543614,221,4809⟩,
 ⟨[s6,s12],2,35,8,10,1,2,1967489886618028,10269099750,2041307826911658,221,5012⟩,
 ⟨[s6,s12,s46,s47,s48,s49,s50],2,41,8,10,1,2,4469672430204829,18258422830,4549481383542991,221,4269⟩,
 ⟨[s6,s12,s16],2,44,8,10,1,2,2256755301276840,12055960840,2339549564013738,121,3912⟩,
 ⟨[s6,s12,s52,s53,s54,s55,s56,s57],2,51,6,10,1,2,2694961411902819,18967433810,2784742780454381,131,1866⟩,
 ⟨[s6,s12,s52,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,1,2,4708890284019709,34271111445,4798686956248906,120,1717⟩,
 ⟨[s6,s12,s61,s62,s63,s64,s65,s66],2,54,6,10,1,2,2872088009561467,19804968740,2964861727508685,131,1897⟩,
 ⟨[s6,s12,s61,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,1,2,4973994460441849,35088069690,5066783461490017,120,1739⟩,
 ⟨[s6,s12],3,23,8,10,1,2,2073986173788607,10734423550,2155389894201622,262,4524⟩,
 ⟨[s6,s12],3,25,8,10,1,2,2188852759488799,11050981250,2272259660525734,262,4606⟩,
 ⟨[s6,s12],3,26,8,10,1,2,2246695857743638,11209260100,2331104349092533,262,4646⟩,
 ⟨[s6,s12],3,27,8,10,1,2,2304812024531751,11367538950,2390222106192606,262,4687⟩,
 ⟨[s6,s12],3,28,8,10,1,2,2363201462752533,11525817800,2449613134725348,262,4728⟩,
 ⟨[s6,s12],3,30,8,10,1,2,2480799747104188,11842375500,2569214599700923,262,4809⟩,
 ⟨[s6,s12,s87,s88,s89,s90,s91],3,31,8,10,1,2,4559606710419542,17323316530,4649028475990417,262,4565⟩,
 ⟨[s6,s12,s93,s94,s95,s96,s97,s98],3,32,8,10,1,2,6218598150492293,25586046880,6309029610826628,262,3797⟩,
 ⟨[s6,s12,s100,s101,s102,s103,s104,s105],3,34,8,10,1,2,5526002427192713,23499157020,5618434664703408,261,3440⟩,
 ⟨[s6,s12,s107,s108,s109,s110,s111],3,39,8,10,1,2,3392056139894316,16991377350,3489489029790891,231,2943⟩,
 ⟨[s6,s12,s113,s114,s115,s116,s117,s118],3,42,8,10,1,2,2796177615592071,18819499020,2896616629709646,155,1902⟩,
 ⟨[s6,s12,s113,s114,s115,s116,s117,s118,s119],3,42,8,10,1,2,3624086119032876,23353530060,3724529667181491,149,1853⟩,
 ⟨[s6,s12,s121,s122,s123,s124,s125,s126],3,44,6,10,1,2,2754393602079055,19377855640,2856836038619470,155,1786⟩,
 ⟨[s6,s12,s121,s122,s123,s124,s125,s126,s127,s128],3,44,6,10,1,2,4879831835343429,35064918130,4982289958946334,141,1655⟩,
 ⟨[s6,s12,s130,s131,s132,s133,s134,s135],3,48,6,10,1,2,2995112174829628,20494568880,3101561456215723,155,1830⟩,
 ⟨[s6,s12,s16,s276],3,48,6,10,1,2,8134004296347951,31597677300,8240464680842466,116,1510⟩
]
theorem nBatch_74_ok : nBatch_74.all NormalEntry.ok = true := by decide +kernel
def nBatch_75 : List NormalEntry := [
 ⟨[s6,s12,s139,s140,s141,s142,s143,s144],3,52,6,10,1,2,3225014736035366,21611282120,3335470862267141,155,1861⟩,
 ⟨[s6,s12,s16,s276],3,52,6,10,1,2,8873903353160652,33531518420,8984371399628727,116,1581⟩,
 ⟨[s6,s12],4,19,6,10,1,2,2472067252369926,12465978150,2569001292792118,302,4362⟩,
 ⟨[s6,s12,s154,s155,s156,s157,s158,s159],4,25,6,10,1,2,6725550701982605,30585560190,6828537022662705,237,4059⟩,
 ⟨[s6,s12,s161,s162,s163,s164,s165],4,30,6,10,1,2,3534986560807522,17072039500,3642987835196822,211,3123⟩,
 ⟨[s6,s12,s161,s162,s163,s164,s165,s166],4,30,6,10,1,2,4823450563053912,22436628430,4931457202032142,211,2934⟩,
 ⟨[s6,s12,s168,s169,s170,s171,s172],4,33,6,10,1,2,2744439937587599,16576092280,2855457796367613,190,2278⟩,
 ⟨[s6,s12,s168,s169,s170,s171,s172,s173],4,33,6,10,1,2,3230120572231350,18671564230,3341140526483314,179,2196⟩,
 ⟨[s6,s12,s168,s169,s170,s171,s172],4,36,6,10,1,2,2955165849219511,17223129760,3069201435374939,190,2354⟩,
 ⟨[s6,s12,s175,s176,s177,s178,s179,s180],4,43,6,10,1,2,3245374268398765,21463347330,3366453948893609,179,1832⟩,
 ⟨[s6,s12,s175,s176,s177,s178,s179,s180,s181,s182],4,43,6,10,1,2,5880172358811832,39393889715,6001269969849061,163,1702⟩,
 ⟨[s6,s12,s16,s3],4,50,6,10,1,2,5039192812143507,21228221500,5167312111634367,107,1387⟩,
 ⟨[s6,s12,s29,s30,s31,s32,s33,s34,s35],5,12,6,10,1,2,4474435954445395,33294857130,4583855456321662,196,2366⟩,
 ⟨[s6,s12,s194,s195,s196,s197,s198,s199,s200],5,16,8,10,1,2,4258440176299817,30783739730,4371896986494068,196,2145⟩,
 ⟨[s6,s12,s194,s195,s196,s197,s198],5,24,6,10,1,2,3012865413653996,16999649840,3134388078629125,216,2516⟩,
 ⟨[s6,s12,s202,s203,s204,s205,s206,s207],5,29,8,10,1,2,3037600005863074,19919520990,3164175365003583,203,1838⟩,
 ⟨[s6,s12,s202,s203,s204,s205,s206,s207,s208],5,29,8,10,1,2,4120917653396149,26256224630,4247499349240298,196,1782⟩,
 ⟨[s6,s12,s210,s211,s212,s213,s214,s215],5,34,6,10,1,2,3194444008245904,21315412540,3326070537572193,203,1745⟩,
 ⟨[s6,s12,s210,s211,s212,s213,s214,s215,s216,s217],5,34,6,10,1,2,5866039593490635,40784110300,5997685591514684,185,1623⟩,
 ⟨[s6,s12,s225,s226,s5],5,42,6,10,1,2,4692358543746093,21709764860,4832065106295470,119,1393⟩,
 ⟨[s6,s12,s235,s236,s237,s238,s239,s240],2,64,6,10,1,2,3607153712329767,22596751840,3709901928262505,131,2107⟩,
 ⟨[s6,s12,s235,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,1,2,6320405469472358,40072010080,6423171160663336,120,1928⟩,
 ⟨[s6,s12,s244,s245,s246,s247,s248,s249],3,62,6,10,1,2,3995728612933741,24403065220,4116201851279716,155,2061⟩,
 ⟨[s6,s12,s244,s245,s246,s247,s248,s249,s250,s251],3,62,6,10,1,2,6876750596490817,41332221640,6997240763993212,141,1886⟩,
 ⟨[s6,s12,s16,s3],4,58,6,10,1,2,5828800916710612,23111348140,5964967646895936,107,1502⟩,
 ⟨[s6,s12,s225,s226,s5],5,47,6,10,1,2,5185063906957510,22886719010,5329821420755267,119,1463⟩,
 ⟨[s6,s12,s268,s269,s270,s271,s272,s273],6,27,6,10,1,2,2996781594238142,21725834370,3140907257864300,227,1527⟩,
 ⟨[s6,s12,s268,s269,s270,s271,s272,s273,s274,s275],6,27,6,10,1,2,5100897542882382,38369632425,5245039850306595,207,1412⟩,
 ⟨[s6,s12,s8],2,15,8,10,1,2,2379196561710770,13856196680,2433074676696490,40,524⟩,
 ⟨[s6,s12,s8],2,24,8,10,1,2,3633615191988555,17969734880,3696471956094653,40,590⟩,
 ⟨[s6,s12,s8],3,15,8,10,1,2,3436683230474203,17356346520,3510082116545308,47,524⟩,
 ⟨[s6,s12,s8],3,19,8,10,1,2,4105121916956206,19184585720,4182528359398951,47,553⟩
]
theorem nBatch_75_ok : nBatch_75.all NormalEntry.ok = true := by decide +kernel
def nBatch_76 : List NormalEntry := [
 ⟨[s6,s12,s8],2,30,8,10,1,2,4548703091789371,20712093680,4617545621975721,40,634⟩,
 ⟨[s6,s12,s8],2,35,8,10,1,2,5359437081247886,22997392680,5433267749834446,40,670⟩,
 ⟨[s6,s12,s8],2,41,8,10,1,2,6390110796272986,25739751480,6469927230939798,40,714⟩,
 ⟨[s6,s12,s16,s8],2,44,8,10,1,2,5358532902108722,27110930880,5441342219815660,40,736⟩,
 ⟨[s6,s12,s16,s8],2,48,6,10,1,2,5902159443628518,28939170080,5988959272055624,40,766⟩,
 ⟨[s6,s12,s16,s8],2,51,6,10,1,2,6321441116307586,30310349480,6411233827774818,40,788⟩,
 ⟨[s6,s12,s8],3,23,8,10,1,2,4801581170924518,21012824920,4882995169738903,47,582⟩,
 ⟨[s6,s12,s8],3,25,8,10,1,2,5160318780661828,21926944520,5243736557662033,47,597⟩,
 ⟨[s6,s12,s8],3,26,8,10,1,2,5342314703168216,22384004320,5426734369261331,47,604⟩,
 ⟨[s6,s12,s8],3,27,8,10,1,2,5526061610649761,22841064120,5611483165835786,47,612⟩,
 ⟨[s6,s12,s8],3,28,8,10,1,2,5711560145471899,23298123920,5797983589750834,47,619⟩,
 ⟨[s6,s12,s8],3,30,8,10,1,2,6087810808026205,24212243520,6176238030490960,47,634⟩,
 ⟨[s6,s12,s8],3,31,8,10,1,2,6278562931377500,24669303320,6367992042935165,47,641⟩,
 ⟨[s6,s12,s8],3,32,8,10,1,2,6471066357601013,25126363120,6561497358251588,47,648⟩,
 ⟨[s6,s12,s8],3,34,8,10,1,2,6861327456275693,26040482720,6953762235112088,47,663⟩,
 ⟨[s6,s12,s8],3,39,8,10,1,2,7867627867277279,28325781720,7965072091578224,47,700⟩,
 ⟨[s6,s12,s16,s8],3,42,8,10,1,2,6696837430213453,29696961120,6797287321793128,47,722⟩,
 ⟨[s6,s12,s16,s8],3,44,6,10,1,2,7013748754692971,30611080720,7116202424458466,47,736⟩,
 ⟨[s6,s12,s16,s8],3,48,6,10,1,2,7660816423518209,32439319920,7767277649655344,47,766⟩,
 ⟨[s6,s12,s8],4,30,6,10,1,2,7626898022895905,27712393360,7734909937639065,54,634⟩,
 ⟨[s6,s12,s10,s8],4,43,6,10,1,2,6728510465335291,33654170760,6849602336653565,54,729⟩,
 ⟨[s6,s12,s3,s8],4,50,6,10,1,2,7014140871073503,36853589360,7142275795932223,54,780⟩,
 ⟨[s6,s12,s8],5,16,6,10,1,2,5780332251147562,24813706000,5893783091308083,62,531⟩,
 ⟨[s6,s12,s13,s8],5,29,6,10,1,2,6104075189291532,30755483400,6230661384394451,62,626⟩,
 ⟨[s6,s12,s13,s8],5,34,6,10,1,2,6962382109539576,33040782400,7094020364235725,62,663⟩,
 ⟨[s6,s12,s5,s8],5,42,6,10,1,2,7324327785843477,36697260800,7464049335888794,62,722⟩,
 ⟨[s6,s12,s16,s8],2,64,6,10,1,2,8253127788321647,36252126880,8355889659629425,40,883⟩,
 ⟨[s6,s12,s16,s8],3,62,6,10,1,2,10064638960086100,38838157120,10185126633523975,47,868⟩,
 ⟨[s6,s12,s3,s8],4,58,6,10,1,2,8251289613982911,40510067760,8387473742887855,54,839⟩,
 ⟨[s6,s12,s5,s8],5,47,6,10,1,2,8163228215554688,38982559800,8308001825193235,62,758⟩,
 ⟨[s6,s12,s16,s8],6,27,6,10,1,2,8106914687986963,33341513640,8251051967292391,69,612⟩,
 ⟨[s6,s12,s7],2,15,8,10,1,2,2379196561710770,13856196680,2433074676696490,40,524⟩
]
theorem nBatch_76_ok : nBatch_76.all NormalEntry.ok = true := by decide +kernel
def nBatch_77 : List NormalEntry := [
 ⟨[s6,s12,s7],2,24,8,10,1,2,3633615191988555,17969734880,3696471956094653,40,590⟩,
 ⟨[s6,s12,s7],3,15,8,10,1,2,3436683230474203,17356346520,3510082116545308,47,524⟩,
 ⟨[s6,s12,s7],3,19,8,10,1,2,4105121916956206,19184585720,4182528359398951,47,553⟩,
 ⟨[s6,s12,s7],2,30,8,10,1,2,4548703091789371,20712093680,4617545621975721,40,634⟩,
 ⟨[s6,s12,s7],2,35,8,10,1,2,5359437081247886,22997392680,5433267749834446,40,670⟩,
 ⟨[s6,s12,s7],2,41,8,10,1,2,6390110796272986,25739751480,6469927230939798,40,714⟩,
 ⟨[s6,s12,s16,s7],2,44,8,10,1,2,5358532902108722,27110930880,5441342219815660,40,736⟩,
 ⟨[s6,s12,s16,s7],2,48,6,10,1,2,5902159443628518,28939170080,5988959272055624,40,766⟩,
 ⟨[s6,s12,s16,s7],2,51,6,10,1,2,6321441116307586,30310349480,6411233827774818,40,788⟩,
 ⟨[s6,s12,s7],3,23,8,10,1,2,4801581170924518,21012824920,4882995169738903,47,582⟩,
 ⟨[s6,s12,s7],3,25,8,10,1,2,5160318780661828,21926944520,5243736557662033,47,597⟩,
 ⟨[s6,s12,s7],3,26,8,10,1,2,5342314703168216,22384004320,5426734369261331,47,604⟩,
 ⟨[s6,s12,s7],3,27,8,10,1,2,5526061610649761,22841064120,5611483165835786,47,612⟩,
 ⟨[s6,s12,s7],3,28,8,10,1,2,5711560145471899,23298123920,5797983589750834,47,619⟩,
 ⟨[s6,s12,s7],3,30,8,10,1,2,6087810808026205,24212243520,6176238030490960,47,634⟩,
 ⟨[s6,s12,s7],3,31,8,10,1,2,6278562931377500,24669303320,6367992042935165,47,641⟩,
 ⟨[s6,s12,s7],3,32,8,10,1,2,6471066357601013,25126363120,6561497358251588,47,648⟩,
 ⟨[s6,s12,s7],3,34,8,10,1,2,6861327456275693,26040482720,6953762235112088,47,663⟩,
 ⟨[s6,s12,s7],3,39,8,10,1,2,7867627867277279,28325781720,7965072091578224,47,700⟩,
 ⟨[s6,s12,s16,s7],3,42,8,10,1,2,6696837430213453,29696961120,6797287321793128,47,722⟩,
 ⟨[s6,s12,s16,s7],3,44,6,10,1,2,7013748754692971,30611080720,7116202424458466,47,736⟩,
 ⟨[s6,s12,s16,s7],3,48,6,10,1,2,7660816423518209,32439319920,7767277649655344,47,766⟩,
 ⟨[s6,s12,s7],4,30,6,10,1,2,7626898022895905,27712393360,7734909937639065,54,634⟩,
 ⟨[s6,s12,s10,s7],4,43,6,10,1,2,6728510465335291,33654170760,6849602336653565,54,729⟩,
 ⟨[s6,s12,s3,s7],4,50,6,10,1,2,7014140871073503,36853589360,7142275795932223,54,780⟩,
 ⟨[s6,s12,s7],5,16,6,10,1,2,5780332251147562,24813706000,5893783091308083,62,531⟩,
 ⟨[s6,s12,s13,s7],5,29,6,10,1,2,6104075189291532,30755483400,6230661384394451,62,626⟩,
 ⟨[s6,s12,s13,s7],5,34,6,10,1,2,6962382109539576,33040782400,7094020364235725,62,663⟩,
 ⟨[s6,s12,s5,s7],5,42,6,10,1,2,7324327785843477,36697260800,7464049335888794,62,722⟩,
 ⟨[s6,s12,s16,s7],2,64,6,10,1,2,8253127788321647,36252126880,8355889659629425,40,883⟩,
 ⟨[s6,s12,s16,s7],3,62,6,10,1,2,10064638960086100,38838157120,10185126633523975,47,868⟩,
 ⟨[s6,s12,s3,s7],4,58,6,10,1,2,8251289613982911,40510067760,8387473742887855,54,839⟩
]
theorem nBatch_77_ok : nBatch_77.all NormalEntry.ok = true := by decide +kernel
def nBatch_78 : List NormalEntry := [
 ⟨[s6,s12,s5,s7],5,47,6,10,1,2,8163228215554688,38982559800,8308001825193235,62,758⟩,
 ⟨[s6,s12,s16,s7],6,27,6,10,1,2,8106914687986963,33341513640,8251051967292391,69,612⟩,
 ⟨[s14,s15,s16],2,44,8,10,1,1,2198675052423015,18842267472,2327669817188031,121,3076⟩,
 ⟨[s14,s15],3,30,8,10,1,1,2179291626228245,18561905400,2317597297546275,148,2752⟩,
 ⟨[s14,s15],3,31,8,10,1,1,2230349306965960,18807571980,2370195724716756,148,2775⟩,
 ⟨[s14,s15],3,32,8,10,1,1,2281678361185651,19053238560,2423065525369213,148,2798⟩,
 ⟨[s14,s15,s114,s115,s116,s117,s118],3,42,8,10,1,1,3302932257617832,29520890616,3459734897115310,148,1902⟩,
 ⟨[s14,s15,s16,s117,s118,s119],3,42,8,10,1,1,4303885248791563,36674032248,4460695041430673,143,1853⟩,
 ⟨[s14,s15,s16,s276],3,48,8,10,1,1,6983991348976673,49620706632,7150057092887283,116,1510⟩,
 ⟨[s14,s15,s16,s276],3,52,8,10,1,1,7632672614742845,52652512744,7804903393524311,116,1581⟩,
 ⟨[s14,s15],4,30,8,10,1,1,2802793424989726,22292541400,2971921364805294,172,2752⟩,
 ⟨[s14,s15,s169,s170,s171,s172],4,33,8,10,1,1,3180385110958905,26017953424,3354151062723659,172,2278⟩,
 ⟨[s14,s15,s169,s170,s171,s172,s173],4,33,8,10,1,1,3670666796276915,29323887484,3844436053975729,172,2196⟩,
 ⟨[s14,s15,s169,s170,s171,s172],4,36,8,10,1,1,3401318523187238,27026627008,3579719770162738,172,2354⟩,
 ⟨[s14,s15,s16,s277],4,36,8,10,1,1,6931697815699607,53729979832,7110125766027931,163,1869⟩,
 ⟨[s14,s15,s9],4,37,8,10,1,1,3629382337716531,28513486268,3809329833730345,139,1646⟩,
 ⟨[s14,s15,s3],4,50,8,10,1,1,4584694744021098,33288682200,4784728923558546,107,1387⟩,
 ⟨[s14,s15,s195,s196,s197,s198,s199],5,16,8,10,1,1,3144955061012062,28528867736,3323221444728596,195,2206⟩,
 ⟨[s14,s15,s16,s198],5,24,8,10,1,1,3275074431042715,26722568672,3465731197195561,187,2516⟩,
 ⟨[s14,s15,s203,s204,s205,s206,s207],5,29,8,10,1,1,3642735308620253,31308906092,3841141779070129,195,1838⟩,
 ⟨[s14,s15,s16,s206,s207,s208],5,29,8,10,1,1,4880312881237233,41281501948,5078729324282965,187,1782⟩,
 ⟨[s14,s15,s225,s226,s5],5,42,8,10,1,1,4764156995208550,34080736088,4982703544183408,119,1393⟩,
 ⟨[s14,s15,s16],7,1,1,1,1,1,2246731698301697,26373110988,2463150486159385,231,2080⟩,
 ⟨[s14,s15,s16,s276],3,62,8,10,1,1,9354663938306498,60232028024,9542307304265104,116,1758⟩,
 ⟨[s14,s15,s3],4,58,8,10,1,1,5281568135327259,36227264312,5493963350879251,107,1502⟩,
 ⟨[s14,s15,s225,s226,s5],5,46,8,10,1,1,5138022140284552,35550027144,5362766252918154,119,1449⟩,
 ⟨[s6,s15,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3479631834809748,39066696760,3604504730135730,207,1439⟩,
 ⟨[s6,s15],2,41,6,10,1,4,1530537895823872,11218772850,1610339809512054,125,3006⟩,
 ⟨[s6,s15,s16],2,44,6,10,1,4,1665760254794692,12055960840,1748554517531590,121,3076⟩,
 ⟨[s6,s15,s16],2,48,6,10,1,4,1809802438518909,12722017280,1896586049793215,121,3168⟩,
 ⟨[s6,s15,s53,s54,s55,s56,s57],2,51,6,10,1,4,2569588720913499,18967433810,2659370089465061,125,1866⟩,
 ⟨[s6,s15,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,1,4,4590808463741875,34271111445,4680605135971072,120,1717⟩
]
theorem nBatch_78_ok : nBatch_78.all NormalEntry.ok = true := by decide +kernel
def nBatch_79 : List NormalEntry := [
 ⟨[s6,s15,s62,s63,s64,s65],2,54,6,10,1,4,2219277406991527,16376014640,2312047695984645,125,2009⟩,
 ⟨[s6,s15,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,1,4,4853355630439818,35088069690,4946144631487986,120,1739⟩,
 ⟨[s6,s15],3,30,8,10,1,2,1643403999396034,11842375500,1731818851992769,148,2752⟩,
 ⟨[s6,s15],3,31,8,10,1,2,1683592814317434,12000654350,1773009257226129,148,2775⟩,
 ⟨[s6,s15],3,32,8,10,1,2,1724657660086932,12158933200,1815075693307587,148,2798⟩,
 ⟨[s6,s15,s114,s115,s116,s117,s118],3,42,8,10,1,2,2640401665876329,18819499020,2740840679993904,148,1902⟩,
 ⟨[s6,s15,s16,s117,s118,s119],3,42,8,10,1,2,3641354657050060,23353530060,3741798205198675,143,1853⟩,
 ⟨[s6,s15,s122,s123,s124,s125,s126],3,44,8,10,1,2,2650697918085294,19377855640,2753140354625709,148,1786⟩,
 ⟨[s6,s15,s16,s281],3,44,8,10,1,2,5592308848905074,28876081630,5694760783671479,134,1629⟩,
 ⟨[s6,s15,s131,s132,s133,s134,s135],3,48,6,10,1,4,2892930402359603,20494568880,2999379683745698,148,1830⟩,
 ⟨[s6,s15,s16,s276],3,48,6,10,1,4,6252236916343556,31597677300,6358697300838071,116,1510⟩,
 ⟨[s6,s15,s140,s141,s142,s143,s144],3,52,6,10,1,4,3125765283562652,21611282120,3236221409794427,148,1861⟩,
 ⟨[s6,s15,s16,s276],3,52,6,10,1,4,6849533266234775,33531518420,6960001312702850,116,1581⟩,
 ⟨[s6,s15],4,30,8,10,1,2,2129674308136998,14207045500,2237672717532298,172,2752⟩,
 ⟨[s6,s15,s169,s170,s171,s172],4,33,8,10,1,2,2471772174802219,16576092280,2582790033582233,172,2278⟩,
 ⟨[s6,s15,s169,s170,s171,s172,s173],4,33,8,10,1,2,2962053860120229,18671564230,3073073814372193,172,2196⟩,
 ⟨[s6,s15,s169,s170,s171,s172],4,36,8,10,1,2,2657544399803340,17223129760,2771579985958768,172,2354⟩,
 ⟨[s6,s15,s9],4,37,8,10,1,2,2873783535128657,18168140710,2988825759741013,139,1646⟩,
 ⟨[s6,s15,s176,s177,s178,s179,s180],4,43,8,10,1,2,3119612251148780,21463347330,3240691931643624,172,1832⟩,
 ⟨[s6,s15,s3],4,50,6,10,0,1,3670608822088619,21228221500,3798728121579479,107,1387⟩,
 ⟨[s6,s15,s195,s196,s197,s198,s199],5,16,8,10,1,2,2535343807240518,18129559100,2648787963254139,195,2206⟩,
 ⟨[s6,s15,s16,s198],5,24,8,10,1,2,2552820062519187,16999649840,2674342727494316,187,2516⟩,
 ⟨[s6,s15,s203,s204,s205,s206,s207],5,29,8,10,1,2,2847282369375577,19919520990,2973857728516086,195,1838⟩,
 ⟨[s6,s15,s16,s206,s207,s208],5,29,8,10,1,2,4084859941992557,26256224630,4211441637836706,187,1782⟩,
 ⟨[s6,s15,s211,s212,s213,s214,s215],5,34,8,10,1,2,3051145767514806,21315412540,3182772296841095,195,1745⟩,
 ⟨[s6,s15,s211,s212,s213,s214,s215,s216],5,34,8,10,1,2,3909173778749726,24985818620,4040803978482095,195,1688⟩,
 ⟨[s6,s15,s225,s226,s5],5,42,8,10,1,2,3795678608243527,21709764860,3935385170792904,119,1393⟩,
 ⟨[s6,s15,s236,s237,s238,s239],2,64,6,10,1,4,2738846776289582,18532806240,2841590928276720,125,2233⟩,
 ⟨[s6,s15,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,1,4,6151141260781661,40072010080,6253906951972639,120,1928⟩,
 ⟨[s6,s15,s245,s246,s247,s248],3,62,6,10,1,4,3221571004979828,20466117920,3342040306378503,148,2184⟩,
 ⟨[s6,s15,s16,s276],3,62,6,10,1,4,8429642020770681,38366121220,8550129222172656,116,1758⟩,
 ⟨[s6,s15,s3],4,58,6,10,0,1,4249597350643048,23111348140,4385764080828372,107,1502⟩
]
theorem nBatch_79_ok : nBatch_79.all NormalEntry.ok = true := by decide +kernel

end Koala6978.Band78B.RescuePlansN1
