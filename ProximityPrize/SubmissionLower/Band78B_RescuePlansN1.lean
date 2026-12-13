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
 ⟨[s0,s1,s2],3,42,8,10,1,1,5362079316581396,39928122360,5652653852345953,71,1431⟩,
 ⟨[s0,s1,s2],3,44,8,10,1,1,5569774946410394,40837713520,5866026593759895,71,1453⟩,
 ⟨[s0,s1,s2],3,52,8,10,1,1,6424794544996858,44476078160,6743754638686135,71,1542⟩,
 ⟨[s0,s1,s2],4,19,8,10,1,1,4077206305584569,36410060020,4359693422459997,82,1175⟩,
 ⟨[s0,s1,s2],4,25,8,10,1,1,4715289739635785,39138833500,5014833759743253,82,1242⟩,
 ⟨[s0,s1,s2],4,33,8,10,1,1,5599999418939507,42777198140,5922285976689695,82,1331⟩,
 ⟨[s0,s1,s2],4,36,8,10,1,1,5941763275783936,44141584880,6272578285150144,82,1364⟩,
 ⟨[s0,s1,s2],4,37,8,10,1,1,6056896411256275,44596380460,6390554237827823,82,1375⟩,
 ⟨[s0,s1,s2],4,43,8,10,1,1,6760419740692026,47325153940,7111134470495614,82,1442⟩,
 ⟨[s0,s1,s2,s3],4,50,8,10,1,1,7950205846100128,61828052200,8320831615670296,82,1387⟩,
 ⟨[s0,s1,s2],5,12,8,10,1,1,4186988622398979,40168726960,4506745553284678,93,1098⟩,
 ⟨[s4,s1,s2],5,24,8,10,1,1,4987068882152507,40867598160,5305878347750046,93,1231⟩,
 ⟨[s0,s1,s2],5,34,8,10,1,1,6871097213592831,50174229720,7253489874079106,93,1342⟩,
 ⟨[s0,s1,s2,s5],5,42,8,10,1,1,8257133682465254,63320830888,8662312480133721,93,1393⟩,
 ⟨[s6,s1,s2],2,15,8,10,0,1,557987475374872,7103522750,611858837686662,60,1131⟩,
 ⟨[s6,s1,s2],2,24,8,10,0,1,806024212215828,8528032400,868871534619446,60,1231⟩,
 ⟨[s6,s1,s2],3,15,8,10,0,1,852694439867916,9468192750,926085437785251,71,1131⟩,
 ⟨[s6,s1,s2],3,19,8,10,0,1,988680623676179,10101308150,1066077982841354,71,1175⟩,
 ⟨[s6,s1,s2],4,15,8,10,0,1,1147400783829514,11832862750,1240311417352394,82,1131⟩,
 ⟨[s6,s1,s2],5,9,10,10,0,1,1160889823360410,13247859650,1267259413662659,93,1064⟩,
 ⟨[s6,s1,s2],6,8,10,10,0,1,1360220642927941,15454250800,1485069925807963,104,1053⟩,
 ⟨[s6,s1,s2],2,30,8,10,0,1,982465829947205,9477705500,1051297125745375,60,1298⟩,
 ⟨[s6,s1,s2],2,35,6,10,0,1,1136272653892428,10269099750,1210090594186058,60,1353⟩,
 ⟨[s6,s1,s2],2,41,6,10,0,1,1328970433103365,11218772850,1408772346791547,60,1420⟩,
 ⟨[s6,s1,s2],2,48,6,10,0,1,1564991522238113,12326724800,1651774738219939,60,1497⟩,
 ⟨[s6,s1,s2],2,54,6,10,0,1,1776901342518874,13276397900,1869668531895252,60,1564⟩,
 ⟨[s6,s1,s2],3,23,8,10,0,1,1128607739893556,10734423550,1210011460306571,71,1220⟩,
 ⟨[s6,s1,s2],3,25,8,10,0,1,1200049114506139,11050981250,1283456015543074,71,1242⟩,
 ⟨[s6,s1,s2],3,26,8,10,0,1,1236139263988753,11209260100,1320547755337648,71,1253⟩,
 ⟨[s6,s1,s2],3,27,8,10,0,1,1272475721588916,11367538950,1357885803249771,71,1264⟩,
 ⟨[s6,s1,s2],3,28,8,10,0,1,1309058487306626,11525817800,1395470159279441,71,1275⟩,
 ⟨[s6,s1,s2],3,34,6,10,0,1,1533724846737897,12475490900,1626146060582472,71,1342⟩
]
theorem nBatch_40_ok : nBatch_40.all NormalEntry.ok = true := by decide +kernel
def nBatch_41 : List NormalEntry := [
 ⟨[s6,s1,s2],3,39,6,10,0,1,1727722414185655,13266885150,1825151579590030,71,1397⟩,
 ⟨[s6,s1,s2],3,42,6,10,0,1,1847076610578827,13741721700,1947510546919082,71,1431⟩,
 ⟨[s6,s1,s2],3,44,6,10,0,1,1927877615428683,14058279400,2030314732392858,71,1453⟩,
 ⟨[s6,s1,s2],3,52,6,10,0,1,2260934034362232,15324510200,2371383873822087,71,1542⟩,
 ⟨[s6,s1,s2],4,19,8,10,0,1,1311597641971007,12465978150,1408531682393199,82,1175⟩,
 ⟨[s6,s1,s2],4,25,8,10,0,1,1565282139776102,13415651250,1668251290547262,82,1242⟩,
 ⟨[s6,s1,s2],4,36,6,10,0,1,2053395861831179,15156718600,2167429381575447,82,1364⟩,
 ⟨[s6,s1,s2],4,37,6,10,0,1,2099248027496953,15314997450,2214287398966049,82,1375⟩,
 ⟨[s6,s1,s2],4,43,6,10,0,1,2379533572997349,16264670550,2500608054815413,82,1442⟩,
 ⟨[s6,s1,s2,s3],4,50,6,10,0,1,3059179703902141,21228221500,3187299003393001,82,1387⟩,
 ⟨[s6,s1,s2],5,12,10,10,0,1,1300392521788635,13722696200,1409792451503972,93,1098⟩,
 ⟨[s6,s1,s2],5,24,8,10,0,1,1880565991039094,15622042400,2002087278406783,93,1231⟩,
 ⟨[s6,s1,s2],5,34,6,10,0,1,2391136062966651,17204830900,2522758481711300,93,1342⟩,
 ⟨[s6,s1,s2,s5],5,42,6,10,0,1,3153240025514704,21709764860,3292946588064081,93,1393⟩,
 ⟨[s6,s1,s2],6,24,8,10,0,1,2238746349988105,17986712400,2379825625677151,104,1231⟩,
 ⟨[s6,s1,s2,s7,s8],2,30,8,10,0,1,1745107145328133,20712093680,1813949675514483,40,634⟩,
 ⟨[s6,s1,s2,s7,s8],2,35,6,10,0,1,2053525857283096,22997392680,2127356525869656,40,670⟩,
 ⟨[s6,s1,s2,s7,s8],2,41,6,10,0,1,2445071011338916,25739751480,2524887446005728,40,714⟩,
 ⟨[s6,s1,s2,s7,s8],2,48,6,10,0,1,2931436662457281,28939170080,3018236490884387,40,766⟩,
 ⟨[s6,s1,s2,s7,s8],2,54,6,10,0,1,3373661231776925,31681528880,3466446826284283,40,810⟩,
 ⟨[s6,s1,s2,s7,s8],3,23,8,10,0,1,1864893023637327,21012824920,1946307022451712,47,582⟩,
 ⟨[s6,s1,s2,s7,s8],3,25,8,10,0,1,2002311094314880,21926944520,2085728871315085,47,597⟩,
 ⟨[s6,s1,s2,s7,s8],3,26,8,10,0,1,2071994733392532,22384004320,2156414399485647,47,604⟩,
 ⟨[s6,s1,s2,s7,s8],3,27,8,10,0,1,2142328108296103,22841064120,2227749663482128,47,612⟩,
 ⟨[s6,s1,s2,s7,s8],3,28,8,10,0,1,2213311219025591,23298123920,2299734663304526,47,619⟩,
 ⟨[s6,s1,s2,s7,s8],3,34,6,10,0,1,2652851693710368,26040482720,2745286472546763,47,663⟩,
 ⟨[s6,s1,s2,s7,s8],3,39,6,10,0,1,3037005301577190,28325781720,3134449525878135,47,700⟩,
 ⟨[s6,s1,s2,s7,s8],3,42,6,10,0,1,3275294216737996,29696961120,3375744108317671,47,722⟩,
 ⟨[s6,s1,s2,s7,s8],3,44,6,10,0,1,3437402172641456,30611080720,3539855842406951,47,736⟩,
 ⟨[s6,s1,s2,s7,s8],3,52,6,10,0,1,4111823576748918,34267559120,4222292359257693,47,795⟩,
 ⟨[s6,s1,s2,s7,s8],4,19,8,10,0,1,2071946448621216,22684735560,2168890707800818,54,553⟩,
 ⟨[s6,s1,s2,s7,s8],4,25,8,10,0,1,2551690626247375,25427094360,2654671788461645,54,597⟩
]
theorem nBatch_41_ok : nBatch_41.all NormalEntry.ok = true := by decide +kernel
def nBatch_42 : List NormalEntry := [
 ⟨[s6,s1,s2,s7,s8],4,36,6,10,0,1,3491967542012578,30454752160,3606016359790406,54,678⟩,
 ⟨[s6,s1,s2,s9,s7,s8],4,37,6,10,0,1,3579753519181665,30911811960,3694808487465271,54,685⟩,
 ⟨[s6,s1,s2,s10,s7,s8],4,38,6,10,0,1,3646870422317637,31368871760,3762931541107021,54,692⟩,
 ⟨[s6,s1,s2,s10,s7,s8],4,43,6,10,0,1,4103533465181866,33654170760,4224625336500140,54,729⟩,
 ⟨[s6,s1,s2,s3,s7,s8],4,50,6,10,0,1,4623158421119119,36853589360,4751293345977839,54,780⟩,
 ⟨[s6,s1,s2,s7,s8],5,12,10,10,0,1,1928071072962885,22985466800,2037480265448822,62,502⟩,
 ⟨[s6,s1,s2,s7,s8],5,24,8,10,0,1,3006940701775121,28470184400,3128474837284810,62,590⟩,
 ⟨[s6,s1,s2,s7,s8],5,34,6,10,0,1,3977467921965966,33040782400,4109106176662115,62,663⟩,
 ⟨[s6,s1,s2,s5,s7,s8],5,42,6,10,0,1,4720390839680900,36697260800,4860112389726217,62,722⟩,
 ⟨[s6,s1,s2,s7,s8],6,24,8,10,0,1,3543772457131109,31970334240,3684865716441995,69,590⟩,
 ⟨[s11,s12,s1,s2],2,15,8,10,1,2,562596860677607,8352994400,625910632694765,60,1131⟩,
 ⟨[s11,s12,s1,s2],2,24,8,10,1,2,779087956942576,10018096640,852854509217656,60,1231⟩,
 ⟨[s11,s12,s1,s2],3,15,8,10,1,2,841129808292860,11141906400,927453737296472,71,1131⟩,
 ⟨[s11,s12,s1,s2],3,19,8,10,1,2,957288172671048,11881951840,1048274827440764,71,1175⟩,
 ⟨[s11,s12,s1,s2],4,14,8,10,1,2,1085887940878179,13745807040,1194052084013851,82,1120⟩,
 ⟨[s11,s12,s1,s2],4,15,8,10,1,2,1119662525878994,13930818400,1228996611869060,82,1131⟩,
 ⟨[s11,s12,s1,s2],5,9,8,10,1,2,1164746618194609,15609662240,1290045635567557,93,1064⟩,
 ⟨[s11,s12,s1,s2],6,8,8,10,1,2,1366064000031375,18213562880,1513169140233439,104,1053⟩,
 ⟨[s11,s12,s1,s2],2,30,8,10,1,2,932993243876064,11128164800,1013728316323092,60,1298⟩,
 ⟨[s11,s12,s1,s2],2,35,8,10,1,2,1066538358489580,12053221600,1153080531079898,60,1353⟩,
 ⟨[s11,s12,s1,s2],2,48,6,10,1,2,1436264279337757,14458369280,1537904912300629,60,1497⟩,
 ⟨[s11,s12,s1,s2],2,54,6,10,1,2,1617873378887966,15568437440,1726482532022786,60,1564⟩,
 ⟨[s11,s12,s1,s2],3,23,8,10,1,2,1078405492529319,12621997280,1174054873065139,71,1220⟩,
 ⟨[s11,s12,s1,s2],3,25,8,10,1,2,1140118457151467,12992020000,1238099200570339,71,1242⟩,
 ⟨[s11,s12,s1,s2],3,26,8,10,1,2,1171263521315484,13177031360,1270409946175882,71,1253⟩,
 ⟨[s11,s12,s1,s2],3,27,8,10,1,2,1202600973381464,13362042720,1302913079683388,71,1264⟩,
 ⟨[s11,s12,s1,s2],3,28,8,10,1,2,1234130813349407,13547054080,1335608601092857,71,1275⟩,
 ⟨[s11,s12,s1,s2],3,34,8,10,1,2,1427350047009192,14657122240,1535821923401798,71,1342⟩,
 ⟨[s11,s12,s1,s2],3,44,6,10,1,2,1764771865897461,16507235840,1884900556705327,71,1453⟩,
 ⟨[s11,s12,s1,s2],3,52,6,10,1,2,2048562131215387,17987326720,2178016273555461,71,1542⟩,
 ⟨[s11,s12,s1,s2],4,19,8,10,1,2,1258451859749281,14670863840,1372465717156923,82,1175⟩,
 ⟨[s11,s12,s1,s2],4,25,8,10,1,2,1475978700677138,15780932000,1597012215211144,82,1242⟩
]
theorem nBatch_42_ok : nBatch_42.all NormalEntry.ok = true := by decide +kernel
def nBatch_43 : List NormalEntry := [
 ⟨[s11,s12,s1,s2],4,33,8,10,1,2,1776788196072114,17261022880,1907181253441272,82,1331⟩,
 ⟨[s11,s12,s1,s2],4,36,8,10,1,2,1892766137363468,17816056960,2026669023295808,82,1364⟩,
 ⟨[s11,s12,s1,s2],4,37,8,10,1,2,1931810226931177,18001068320,2066883055717911,82,1375⟩,
 ⟨[s11,s12,s1,s2],4,43,6,10,1,2,2170113181505668,19111136480,2312205667418766,82,1442⟩,
 ⟨[s11,s12,s1,s2,s3],4,50,6,10,1,2,2798328229037150,24953542400,2948614862257406,82,1387⟩,
 ⟨[s11,s12,s1,s2],5,12,8,10,1,2,1280708368749249,16164696320,1409529998923983,93,1098⟩,
 ⟨[s11,s12,s1,s2],5,24,8,10,1,2,1769320905906096,18384832640,1912232987287974,93,1231⟩,
 ⟨[s11,s12,s1,s2],5,34,8,10,1,2,2203160351458446,20234946240,2357814475512944,93,1342⟩,
 ⟨[s11,s12,s1,s2],6,24,8,10,1,2,2099398700314087,21173744640,2265359291398231,104,1231⟩,
 ⟨[s11,s12,s1,s2,s8],2,30,8,10,1,2,1695634559256991,24354126368,1776382857665587,40,634⟩,
 ⟨[s11,s12,s1,s2,s8],2,35,8,10,1,2,1983791561880248,27037111888,2070348718360854,40,670⟩,
 ⟨[s11,s12,s1,s2,s8],2,48,6,10,1,2,2802709419556925,34012874240,2904369607024757,40,766⟩,
 ⟨[s11,s12,s1,s2,s8],2,54,6,10,1,2,3214633268146016,37232456864,3323264085300260,40,810⟩,
 ⟨[s11,s12,s1,s2,s8],3,23,8,10,1,2,1814690776273091,24726053264,1910352260864895,47,582⟩,
 ⟨[s11,s12,s1,s2,s8],3,25,8,10,1,2,1942380436960207,25799247472,2040373987606551,47,597⟩,
 ⟨[s11,s12,s1,s2,s8],3,26,8,10,1,2,2007118990719263,26335844576,2106278574392877,47,604⟩,
 ⟨[s11,s12,s1,s2,s8],3,27,8,10,1,2,2072453360088652,26872441680,2172778976789536,47,612⟩,
 ⟨[s11,s12,s1,s2,s8],3,28,8,10,1,2,2138383545068373,27409038784,2239875194796527,47,619⟩,
 ⟨[s11,s12,s1,s2,s8],3,34,8,10,1,2,2546476893981662,30628621408,2654964741873436,47,663⟩,
 ⟨[s11,s12,s1,s2,s8],3,44,6,10,1,2,3274296423110234,35994592448,3394444601274708,47,736⟩,
 ⟨[s11,s12,s1,s2,s8],3,52,6,10,1,2,3899451673602073,40287369280,4028928115984707,47,795⟩,
 ⟨[s11,s12,s1,s2,s8],4,19,8,10,1,2,2018800666399490,26707771472,2132826560714764,54,553⟩,
 ⟨[s11,s12,s1,s2,s8],4,25,8,10,1,2,2462387187148411,29927354096,2583434848104513,54,597⟩,
 ⟨[s11,s12,s1,s2,s8],4,33,8,10,1,2,3087201527022808,34220130928,3217611543500014,54,656⟩,
 ⟨[s11,s12,s1,s2,s8],4,36,8,10,1,2,3331337817544867,35829922240,3465258717342487,54,678⟩,
 ⟨[s11,s12,s1,s2,s9,s8],4,37,8,10,1,2,3412315718615889,36366519344,3547406912853647,54,685⟩,
 ⟨[s11,s12,s1,s2,s10,s8],4,38,8,10,1,2,3472570625438210,36903116448,3608832114116106,54,692⟩,
 ⟨[s11,s12,s1,s2,s10,s8],4,43,6,10,1,2,3894113073690185,39586101968,4036226034568771,54,729⟩,
 ⟨[s11,s12,s1,s2,s3,s8],4,50,6,10,1,2,4362306946254127,43342281696,4512611968213679,54,780⟩,
 ⟨[s11,s12,s1,s2,s8],5,12,8,10,1,2,1908386919923499,27079698368,2037219465100281,62,502⟩,
 ⟨[s11,s12,s1,s2,s8],5,24,8,10,1,2,2895695616642123,33518863616,3038622832054977,62,590⟩,
 ⟨[s11,s12,s1,s2,s13,s8],5,34,8,10,1,2,3789492210457761,38884834656,3944164984400675,62,663⟩
]
theorem nBatch_43_ok : nBatch_43.all NormalEntry.ok = true := by decide +kernel
def nBatch_44 : List NormalEntry := [
 ⟨[s11,s12,s1,s2,s5,s8],5,42,6,10,1,2,4468148618421771,43177611488,4632217839188733,62,722⟩,
 ⟨[s11,s12,s1,s2,s8],6,24,8,10,1,2,3404424807457091,37646970240,3570401871766835,69,590⟩,
 ⟨[s11,s12,s1,s2,s7],2,30,8,10,1,2,1695634559256991,24354126368,1776382857665587,40,634⟩,
 ⟨[s11,s12,s1,s2,s7],2,35,8,10,1,2,1983791561880248,27037111888,2070348718360854,40,670⟩,
 ⟨[s11,s12,s1,s2,s7],2,48,6,10,1,2,2802709419556925,34012874240,2904369607024757,40,766⟩,
 ⟨[s11,s12,s1,s2,s7],2,54,6,10,1,2,3214633268146016,37232456864,3323264085300260,40,810⟩,
 ⟨[s11,s12,s1,s2,s7],3,23,8,10,1,2,1814690776273091,24726053264,1910352260864895,47,582⟩,
 ⟨[s11,s12,s1,s2,s7],3,25,8,10,1,2,1942380436960207,25799247472,2040373987606551,47,597⟩,
 ⟨[s11,s12,s1,s2,s7],3,26,8,10,1,2,2007118990719263,26335844576,2106278574392877,47,604⟩,
 ⟨[s11,s12,s1,s2,s7],3,27,8,10,1,2,2072453360088652,26872441680,2172778976789536,47,612⟩,
 ⟨[s11,s12,s1,s2,s7],3,28,8,10,1,2,2138383545068373,27409038784,2239875194796527,47,619⟩,
 ⟨[s11,s12,s1,s2,s7],3,34,8,10,1,2,2546476893981662,30628621408,2654964741873436,47,663⟩,
 ⟨[s11,s12,s1,s2,s7],3,44,6,10,1,2,3274296423110234,35994592448,3394444601274708,47,736⟩,
 ⟨[s11,s12,s1,s2,s7],3,52,6,10,1,2,3899451673602073,40287369280,4028928115984707,47,795⟩,
 ⟨[s11,s12,s1,s2,s7],4,19,8,10,1,2,2018800666399490,26707771472,2132826560714764,54,553⟩,
 ⟨[s11,s12,s1,s2,s7],4,25,8,10,1,2,2462387187148411,29927354096,2583434848104513,54,597⟩,
 ⟨[s11,s12,s1,s2,s7],4,33,8,10,1,2,3087201527022808,34220130928,3217611543500014,54,656⟩,
 ⟨[s11,s12,s1,s2,s7],4,36,8,10,1,2,3331337817544867,35829922240,3465258717342487,54,678⟩,
 ⟨[s11,s12,s1,s2,s9,s7],4,37,8,10,1,2,3412315718615889,36366519344,3547406912853647,54,685⟩,
 ⟨[s11,s12,s1,s2,s10,s7],4,38,8,10,1,2,3472570625438210,36903116448,3608832114116106,54,692⟩,
 ⟨[s11,s12,s1,s2,s10,s7],4,43,6,10,1,2,3894113073690185,39586101968,4036226034568771,54,729⟩,
 ⟨[s11,s12,s1,s2,s3,s7],4,50,6,10,1,2,4362306946254127,43342281696,4512611968213679,54,780⟩,
 ⟨[s11,s12,s1,s2,s7],5,12,8,10,1,2,1908386919923499,27079698368,2037219465100281,62,502⟩,
 ⟨[s11,s12,s1,s2,s7],5,24,8,10,1,2,2895695616642123,33518863616,3038622832054977,62,590⟩,
 ⟨[s11,s12,s1,s2,s7],5,34,8,10,1,2,3789492210457761,38884834656,3944164984400675,62,663⟩,
 ⟨[s11,s12,s1,s2,s5,s7],5,42,6,10,1,2,4468148618421771,43177611488,4632217839188733,62,722⟩,
 ⟨[s11,s12,s1,s2,s7],6,24,8,10,1,2,3404424807457091,37646970240,3570401871766835,69,590⟩,
 ⟨[s11,s12,s1,s2,s7,s8],2,30,8,10,1,2,1695634559256991,24354126368,1776382857665587,40,634⟩,
 ⟨[s11,s12,s1,s2,s7,s8],2,35,8,10,1,2,1983791561880248,27037111888,2070348718360854,40,670⟩,
 ⟨[s11,s12,s1,s2,s7,s8],2,48,6,10,1,2,2802709419556925,34012874240,2904369607024757,40,766⟩,
 ⟨[s11,s12,s1,s2,s7,s8],2,54,6,10,1,2,3214633268146016,37232456864,3323264085300260,40,810⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,23,8,10,1,2,1814690776273091,24726053264,1910352260864895,47,582⟩
]
theorem nBatch_44_ok : nBatch_44.all NormalEntry.ok = true := by decide +kernel
def nBatch_45 : List NormalEntry := [
 ⟨[s11,s12,s1,s2,s7,s8],3,25,8,10,1,2,1942380436960207,25799247472,2040373987606551,47,597⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,26,8,10,1,2,2007118990719263,26335844576,2106278574392877,47,604⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,27,8,10,1,2,2072453360088652,26872441680,2172778976789536,47,612⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,28,8,10,1,2,2138383545068373,27409038784,2239875194796527,47,619⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,34,8,10,1,2,2546476893981662,30628621408,2654964741873436,47,663⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,44,6,10,1,2,3274296423110234,35994592448,3394444601274708,47,736⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,52,6,10,1,2,3899451673602073,40287369280,4028928115984707,47,795⟩,
 ⟨[s11,s12,s1,s2,s7,s8],4,19,8,10,1,2,2018800666399490,26707771472,2132826560714764,54,553⟩,
 ⟨[s11,s12,s1,s2,s7,s8],4,25,8,10,1,2,2462387187148411,29927354096,2583434848104513,54,597⟩,
 ⟨[s11,s12,s1,s2,s7,s8],4,33,8,10,1,2,3087201527022808,34220130928,3217611543500014,54,656⟩,
 ⟨[s11,s12,s1,s2,s7,s8],4,36,8,10,1,2,3331337817544867,35829922240,3465258717342487,54,678⟩,
 ⟨[s11,s12,s1,s2,s9,s7,s8],4,37,8,10,1,2,3412315718615889,36366519344,3547406912853647,54,685⟩,
 ⟨[s11,s12,s1,s2,s10,s7,s8],4,38,8,10,1,2,3472570625438210,36903116448,3608832114116106,54,692⟩,
 ⟨[s11,s12,s1,s2,s10,s7,s8],4,43,6,10,1,2,3894113073690185,39586101968,4036226034568771,54,729⟩,
 ⟨[s11,s12,s1,s2,s3,s7,s8],4,50,6,10,1,2,4362306946254127,43342281696,4512611968213679,54,780⟩,
 ⟨[s11,s12,s1,s2,s7,s8],5,12,8,10,1,2,1908386919923499,27079698368,2037219465100281,62,502⟩,
 ⟨[s11,s12,s1,s2,s7,s8],5,24,8,10,1,2,2895695616642123,33518863616,3038622832054977,62,590⟩,
 ⟨[s11,s12,s1,s2,s7,s8],5,34,8,10,1,2,3789492210457761,38884834656,3944164984400675,62,663⟩,
 ⟨[s11,s12,s1,s2,s5,s7,s8],5,42,6,10,1,2,4468148618421771,43177611488,4632217839188733,62,722⟩,
 ⟨[s11,s12,s1,s2,s7,s8],6,24,8,10,1,2,3404424807457091,37646970240,3570401871766835,69,590⟩,
 ⟨[s6,s12,s1,s2],2,15,8,10,1,2,497705558317699,7103522750,551576920629489,60,1131⟩,
 ⟨[s6,s12,s1,s2],2,24,8,10,1,2,695914419205461,8528032400,758761741609079,60,1231⟩,
 ⟨[s6,s12,s1,s2],3,15,8,10,1,2,749294787842542,9468192750,822685785759877,71,1131⟩,
 ⟨[s6,s12,s1,s2],3,19,8,10,1,2,857299179758707,10101308150,934696538923882,71,1175⟩,
 ⟨[s6,s12,s1,s2],4,14,8,10,1,2,969136160137091,11674583900,1061040941935143,82,1120⟩,
 ⟨[s6,s12,s1,s2],4,15,8,10,1,2,1000883687096873,11832862750,1093794320619753,82,1131⟩,
 ⟨[s6,s12,s1,s2],5,9,8,10,1,2,1037320024218909,13247859650,1143689614521158,93,1064⟩,
 ⟨[s6,s12,s1,s2],6,8,8,10,1,2,1217329102641970,15454250800,1342178385521992,104,1053⟩,
 ⟨[s6,s12,s1,s2],2,30,8,10,1,2,835793734573266,9477705500,904625030371436,60,1298⟩,
 ⟨[s6,s12,s1,s2],2,48,6,10,1,2,1292624712557212,12326724800,1379407928539038,60,1497⟩,
 ⟨[s6,s12,s1,s2],2,54,6,10,1,2,1457274480870468,13276397900,1550041670246846,60,1564⟩,
 ⟨[s6,s12,s1,s2],3,23,8,10,1,2,968055617226816,10734423550,1049459337639831,71,1220⟩
]
theorem nBatch_45_ok : nBatch_45.all NormalEntry.ok = true := by decide +kernel
def nBatch_46 : List NormalEntry := [
 ⟨[s6,s12,s1,s2],3,25,8,10,1,2,1024465830427033,11050981250,1107872731463968,71,1242⟩,
 ⟨[s6,s12,s1,s2],3,26,8,10,1,2,1052928941173967,11209260100,1137337432522862,71,1253⟩,
 ⟨[s6,s12,s1,s2],3,27,8,10,1,2,1081564054685450,11367538950,1166974136346305,71,1264⟩,
 ⟨[s6,s12,s1,s2],3,28,8,10,1,2,1110371170961484,11525817800,1196782842934299,71,1275⟩,
 ⟨[s6,s12,s1,s2],3,44,6,10,1,2,1594677177798058,14058279400,1697114294762233,71,1453⟩,
 ⟨[s6,s12,s1,s2],3,52,6,10,1,2,1853338765594723,15324510200,1963788605054578,71,1542⟩,
 ⟨[s6,s12,s1,s2],4,19,8,10,1,2,1130519642659986,12465978150,1227453683082178,82,1175⟩,
 ⟨[s6,s12,s1,s2],4,25,8,10,1,2,1330133635618177,13415651250,1433102786389337,82,1242⟩,
 ⟨[s6,s12,s1,s2],4,36,6,10,1,2,1712145221113901,15156718600,1826178740858169,82,1364⟩,
 ⟨[s6,s12,s1,s2],4,37,6,10,1,2,1747907114009770,15314997450,1862946485478866,82,1375⟩,
 ⟨[s6,s12,s1,s2],4,43,6,10,1,2,1966090191208819,16264670550,2087164673026883,82,1442⟩,
 ⟨[s6,s12,s1,s2,s3],4,50,6,10,1,2,2569901700113450,21228221500,2698020999604310,82,1387⟩,
 ⟨[s6,s12,s1,s2],5,12,8,10,1,2,1143702501547117,13722696200,1253102431262454,93,1098⟩,
 ⟨[s6,s12,s1,s2],5,24,8,10,1,2,1596694655356593,15622042400,1718215942724282,93,1231⟩,
 ⟨[s6,s12,s1,s2],5,34,6,10,1,2,1995446102323585,17204830900,2127068521068234,93,1342⟩,
 ⟨[s6,s12,s1,s2,s5],5,42,6,10,1,2,2662770774348743,21709764860,2802477336898120,93,1393⟩,
 ⟨[s6,s12,s1,s2],6,24,8,10,1,2,1896954773571424,17986712400,2038034049260470,104,1231⟩,
 ⟨[s6,s12,s1,s2,s8],2,15,8,10,1,2,857025443404550,13856196680,910903558390270,40,524⟩,
 ⟨[s6,s12,s1,s2,s8],2,24,8,10,1,2,1286334651479495,17969734880,1349191415585593,40,590⟩,
 ⟨[s6,s12,s1,s2,s8],3,15,8,10,1,2,1237810288717652,17356346520,1311209174788757,47,524⟩,
 ⟨[s6,s12,s1,s2,s8],3,19,8,10,1,2,1466472148330605,19184585720,1543878590773350,47,553⟩,
 ⟨[s6,s12,s1,s2,s8],4,14,8,10,1,2,1552196156994167,20399436560,1644109663644879,54,517⟩,
 ⟨[s6,s12,s1,s2,s8],4,15,8,10,1,2,1618594577977183,20856496360,1711514235133673,54,524⟩,
 ⟨[s6,s12,s1,s2,s8],5,9,8,10,1,2,1549401695057227,21614287400,1655779651787226,62,480⟩,
 ⟨[s6,s12,s1,s2,s8],6,8,8,10,1,2,1782414953668027,24657377440,1907273439674689,69,473⟩,
 ⟨[s6,s12,s1,s2,s8],2,30,8,10,1,2,1598435049954193,20712093680,1667277580140543,40,634⟩,
 ⟨[s6,s12,s1,s2,s8],2,48,6,10,1,2,2659069852776380,28939170080,2745869681203486,40,766⟩,
 ⟨[s6,s12,s1,s2,s8],2,54,6,10,1,2,3054034370128518,31681528880,3146819964635876,40,810⟩,
 ⟨[s6,s12,s1,s2,s8],3,23,8,10,1,2,1704340900970588,21012824920,1785754899784973,47,582⟩,
 ⟨[s6,s12,s1,s2,s8],3,25,8,10,1,2,1826727810235773,21926944520,1910145587235978,47,597⟩,
 ⟨[s6,s12,s1,s2,s8],3,26,8,10,1,2,1888784410577745,22384004320,1973204076670860,47,604⟩,
 ⟨[s6,s12,s1,s2,s8],3,27,8,10,1,2,1951416441392638,22841064120,2036837996578663,47,612⟩
]
theorem nBatch_46_ok : nBatch_46.all NormalEntry.ok = true := by decide +kernel
def nBatch_47 : List NormalEntry := [
 ⟨[s6,s12,s1,s2,s8],3,28,8,10,1,2,2014623902680450,23298123920,2101047346959385,47,619⟩,
 ⟨[s6,s12,s1,s2,s8],3,44,6,10,1,2,3104201735010831,30611080720,3206655404776326,47,736⟩,
 ⟨[s6,s12,s1,s2,s8],3,52,6,10,1,2,3704228307981409,34267559120,3814697090490184,47,795⟩,
 ⟨[s6,s12,s1,s2,s8],4,19,8,10,1,2,1890868449310194,22684735560,1987812708489796,54,553⟩,
 ⟨[s6,s12,s1,s2,s8],4,25,8,10,1,2,2316542122089450,25427094360,2419523284303720,54,597⟩,
 ⟨[s6,s12,s1,s2,s8],4,36,6,10,1,2,3150716901295301,30454752160,3264765719073129,54,678⟩,
 ⟨[s6,s12,s1,s2,s9,s8],4,37,6,10,1,2,3228412605694481,30911811960,3343467573978087,54,685⟩,
 ⟨[s6,s12,s1,s2,s10,s8],4,38,6,10,1,2,3285364912003144,31368871760,3401426030792528,54,692⟩,
 ⟨[s6,s12,s1,s2,s10,s8],4,43,6,10,1,2,3690090083393336,33654170760,3811181954711610,54,729⟩,
 ⟨[s6,s12,s1,s2,s3,s8],4,50,6,10,1,2,4133880417330428,36853589360,4262015342189148,54,780⟩,
 ⟨[s6,s12,s1,s2,s8],5,12,8,10,1,2,1771381052721367,22985466800,1880790245207304,62,502⟩,
 ⟨[s6,s12,s1,s2,s8],5,24,8,10,1,2,2723069366092619,28470184400,2844603501602308,62,590⟩,
 ⟨[s6,s12,s1,s2,s13,s8],5,34,6,10,1,2,3581777961322900,33040782400,3713416216019049,62,663⟩,
 ⟨[s6,s12,s1,s2,s5,s8],5,42,6,10,1,2,4229921588514939,36697260800,4369643138560256,62,722⟩,
 ⟨[s6,s12,s1,s2,s8],6,24,8,10,1,2,3201980880714429,31970334240,3343074140025315,69,590⟩,
 ⟨[s6,s12,s1,s2,s7],2,15,8,10,1,2,857025443404550,13856196680,910903558390270,40,524⟩,
 ⟨[s6,s12,s1,s2,s7],2,24,8,10,1,2,1286334651479495,17969734880,1349191415585593,40,590⟩,
 ⟨[s6,s12,s1,s2,s7],3,15,8,10,1,2,1237810288717652,17356346520,1311209174788757,47,524⟩,
 ⟨[s6,s12,s1,s2,s7],3,19,8,10,1,2,1466472148330605,19184585720,1543878590773350,47,553⟩,
 ⟨[s6,s12,s1,s2,s7],4,14,8,10,1,2,1552196156994167,20399436560,1644109663644879,54,517⟩,
 ⟨[s6,s12,s1,s2,s7],4,15,8,10,1,2,1618594577977183,20856496360,1711514235133673,54,524⟩,
 ⟨[s6,s12,s1,s2,s7],5,9,8,10,1,2,1549401695057227,21614287400,1655779651787226,62,480⟩,
 ⟨[s6,s12,s1,s2,s7],6,8,8,10,1,2,1782414953668027,24657377440,1907273439674689,69,473⟩,
 ⟨[s6,s12,s1,s2,s7],2,30,8,10,1,2,1598435049954193,20712093680,1667277580140543,40,634⟩,
 ⟨[s6,s12,s1,s2,s7],2,48,6,10,1,2,2659069852776380,28939170080,2745869681203486,40,766⟩,
 ⟨[s6,s12,s1,s2,s7],2,54,6,10,1,2,3054034370128518,31681528880,3146819964635876,40,810⟩,
 ⟨[s6,s12,s1,s2,s7],3,23,8,10,1,2,1704340900970588,21012824920,1785754899784973,47,582⟩,
 ⟨[s6,s12,s1,s2,s7],3,25,8,10,1,2,1826727810235773,21926944520,1910145587235978,47,597⟩,
 ⟨[s6,s12,s1,s2,s7],3,26,8,10,1,2,1888784410577745,22384004320,1973204076670860,47,604⟩,
 ⟨[s6,s12,s1,s2,s7],3,27,8,10,1,2,1951416441392638,22841064120,2036837996578663,47,612⟩,
 ⟨[s6,s12,s1,s2,s7],3,28,8,10,1,2,2014623902680450,23298123920,2101047346959385,47,619⟩,
 ⟨[s6,s12,s1,s2,s7],3,44,6,10,1,2,3104201735010831,30611080720,3206655404776326,47,736⟩
]
theorem nBatch_47_ok : nBatch_47.all NormalEntry.ok = true := by decide +kernel
def nBatch_48 : List NormalEntry := [
 ⟨[s6,s12,s1,s2,s7],3,52,6,10,1,2,3704228307981409,34267559120,3814697090490184,47,795⟩,
 ⟨[s6,s12,s1,s2,s7],4,19,8,10,1,2,1890868449310194,22684735560,1987812708489796,54,553⟩,
 ⟨[s6,s12,s1,s2,s7],4,25,8,10,1,2,2316542122089450,25427094360,2419523284303720,54,597⟩,
 ⟨[s6,s12,s1,s2,s7],4,36,6,10,1,2,3150716901295301,30454752160,3264765719073129,54,678⟩,
 ⟨[s6,s12,s1,s2,s9,s7],4,37,6,10,1,2,3228412605694481,30911811960,3343467573978087,54,685⟩,
 ⟨[s6,s12,s1,s2,s10,s7],4,38,6,10,1,2,3285364912003144,31368871760,3401426030792528,54,692⟩,
 ⟨[s6,s12,s1,s2,s10,s7],4,43,6,10,1,2,3690090083393336,33654170760,3811181954711610,54,729⟩,
 ⟨[s6,s12,s1,s2,s3,s7],4,50,6,10,1,2,4133880417330428,36853589360,4262015342189148,54,780⟩,
 ⟨[s6,s12,s1,s2,s7],5,12,8,10,1,2,1771381052721367,22985466800,1880790245207304,62,502⟩,
 ⟨[s6,s12,s1,s2,s7],5,24,8,10,1,2,2723069366092619,28470184400,2844603501602308,62,590⟩,
 ⟨[s6,s12,s1,s2,s7],5,34,6,10,1,2,3581777961322900,33040782400,3713416216019049,62,663⟩,
 ⟨[s6,s12,s1,s2,s5,s7],5,42,6,10,1,2,4229921588514939,36697260800,4369643138560256,62,722⟩,
 ⟨[s6,s12,s1,s2,s7],6,24,8,10,1,2,3201980880714429,31970334240,3343074140025315,69,590⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,15,8,10,1,2,857025443404550,13856196680,910903558390270,40,524⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,24,8,10,1,2,1286334651479495,17969734880,1349191415585593,40,590⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,15,8,10,1,2,1237810288717652,17356346520,1311209174788757,47,524⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,19,8,10,1,2,1466472148330605,19184585720,1543878590773350,47,553⟩,
 ⟨[s6,s12,s1,s2,s7,s8],4,14,8,10,1,2,1552196156994167,20399436560,1644109663644879,54,517⟩,
 ⟨[s6,s12,s1,s2,s7,s8],4,15,8,10,1,2,1618594577977183,20856496360,1711514235133673,54,524⟩,
 ⟨[s6,s12,s1,s2,s7,s8],5,9,8,10,1,2,1549401695057227,21614287400,1655779651787226,62,480⟩,
 ⟨[s6,s12,s1,s2,s7,s8],6,8,8,10,1,2,1782414953668027,24657377440,1907273439674689,69,473⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,30,8,10,1,2,1598435049954193,20712093680,1667277580140543,40,634⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,48,6,10,1,2,2659069852776380,28939170080,2745869681203486,40,766⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,54,6,10,1,2,3054034370128518,31681528880,3146819964635876,40,810⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,23,8,10,1,2,1704340900970588,21012824920,1785754899784973,47,582⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,25,8,10,1,2,1826727810235773,21926944520,1910145587235978,47,597⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,26,8,10,1,2,1888784410577745,22384004320,1973204076670860,47,604⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,27,8,10,1,2,1951416441392638,22841064120,2036837996578663,47,612⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,28,8,10,1,2,2014623902680450,23298123920,2101047346959385,47,619⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,44,6,10,1,2,3104201735010831,30611080720,3206655404776326,47,736⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,52,6,10,1,2,3704228307981409,34267559120,3814697090490184,47,795⟩,
 ⟨[s6,s12,s1,s2,s7,s8],4,19,8,10,1,2,1890868449310194,22684735560,1987812708489796,54,553⟩
]
theorem nBatch_48_ok : nBatch_48.all NormalEntry.ok = true := by decide +kernel
def nBatch_49 : List NormalEntry := [
 ⟨[s6,s12,s1,s2,s7,s8],4,25,8,10,1,2,2316542122089450,25427094360,2419523284303720,54,597⟩,
 ⟨[s6,s12,s1,s2,s7,s8],4,36,6,10,1,2,3150716901295301,30454752160,3264765719073129,54,678⟩,
 ⟨[s6,s12,s1,s2,s9,s7,s8],4,37,6,10,1,2,3228412605694481,30911811960,3343467573978087,54,685⟩,
 ⟨[s6,s12,s1,s2,s10,s7,s8],4,38,6,10,1,2,3285364912003144,31368871760,3401426030792528,54,692⟩,
 ⟨[s6,s12,s1,s2,s10,s7,s8],4,43,6,10,1,2,3690090083393336,33654170760,3811181954711610,54,729⟩,
 ⟨[s6,s12,s1,s2,s3,s7,s8],4,50,6,10,1,2,4133880417330428,36853589360,4262015342189148,54,780⟩,
 ⟨[s6,s12,s1,s2,s7,s8],5,12,8,10,1,2,1771381052721367,22985466800,1880790245207304,62,502⟩,
 ⟨[s6,s12,s1,s2,s7,s8],5,24,8,10,1,2,2723069366092619,28470184400,2844603501602308,62,590⟩,
 ⟨[s6,s12,s1,s2,s7,s8],5,34,6,10,1,2,3581777961322900,33040782400,3713416216019049,62,663⟩,
 ⟨[s6,s12,s1,s2,s5,s7,s8],5,42,6,10,1,2,4229921588514939,36697260800,4369643138560256,62,722⟩,
 ⟨[s6,s12,s1,s2,s7,s8],6,24,8,10,1,2,3201980880714429,31970334240,3343074140025315,69,590⟩,
 ⟨[s14,s15,s1,s2],2,15,8,10,1,1,748529008438505,11146270700,832965135960527,60,1131⟩,
 ⟨[s14,s15,s1,s2],2,24,8,10,1,1,1019655226683819,13357269920,1117919719384923,60,1231⟩,
 ⟨[s14,s15,s1,s2],3,15,8,10,1,1,1105047801442595,14876906700,1220242276269135,71,1131⟩,
 ⟨[s14,s15,s1,s2],3,19,8,10,1,1,1250213368414404,15859573020,1371570828972008,71,1175⟩,
 ⟨[s14,s15,s1,s2],4,14,8,10,1,1,1419108948719024,18361876120,1563516763004448,82,1120⟩,
 ⟨[s14,s15,s1,s2],4,15,8,10,1,1,1461566576290446,18607542700,1607519398421504,82,1131⟩,
 ⟨[s14,s15,s1,s2],5,9,8,10,1,1,1526342481466843,20864179220,1693758035351407,93,1064⟩,
 ⟨[s14,s15,s1,s2],6,8,8,10,1,1,1787856139153210,24349148640,1984450941193714,104,1053⟩,
 ⟨[s14,s15,s1,s2],2,30,8,10,1,1,1212101893028420,14831269400,1319585295848912,60,1298⟩,
 ⟨[s14,s15,s1,s2],2,35,8,10,1,1,1379108504708719,16059602300,1494274332628701,60,1353⟩,
 ⟨[s14,s15,s1,s2],2,41,8,10,1,1,1587339553466735,17533601780,1711724291506105,60,1420⟩,
 ⟨[s14,s15,s1,s2],2,48,8,10,1,1,1841062196846709,19253267840,1976202330025365,60,1497⟩,
 ⟨[s14,s15,s1,s2],2,54,8,10,1,1,2067784263112104,20727267320,2212143306410148,60,1564⟩,
 ⟨[s14,s15,s1,s2],3,23,8,10,1,1,1399056958436201,16842239340,1526577404724869,71,1220⟩,
 ⟨[s14,s15,s1,s2],3,25,8,10,1,1,1474978415394316,17333572500,1605580354548516,71,1242⟩,
 ⟨[s14,s15,s1,s2],3,26,8,10,1,1,1513532529083884,17579239080,1645675214670850,71,1253⟩,
 ⟨[s14,s15,s1,s2],3,27,8,10,1,1,1552323707060878,17824905660,1686007139080610,71,1264⟩,
 ⟨[s14,s15,s1,s2],3,28,8,10,1,1,1591351949325298,18070572240,1726576127777796,71,1275⟩,
 ⟨[s14,s15,s1,s2],3,34,8,10,1,1,1830499800693606,19544571720,1974968457742700,71,1342⟩,
 ⟨[s14,s15,s1,s2],3,39,8,10,1,1,2036308953930984,20772904620,2188481343143908,71,1397⟩,
 ⟨[s14,s15,s1,s2],3,42,8,10,1,1,2162639188675001,21509904360,2319433817186223,71,1431⟩
]
theorem nBatch_49_ok : nBatch_49.all NormalEntry.ok = true := by decide +kernel
def nBatch_50 : List NormalEntry := [
 ⟨[s14,s15,s1,s2],3,44,8,10,1,1,2248044666608140,22001237520,2407920787984894,71,1453⟩,
 ⟨[s14,s15,s1,s2],3,52,8,10,1,1,2599149199807071,23966570160,2771351292645953,71,1542⟩,
 ⟨[s14,s15,s1,s2],4,19,8,10,1,1,1633695901899167,19590209020,1785828755412761,82,1175⟩,
 ⟨[s14,s15,s1,s2],4,25,8,10,1,1,1898934793053335,21064208500,2060337693640733,82,1242⟩,
 ⟨[s14,s15,s1,s2],4,33,8,10,1,1,2268503499784097,23029541140,2442266463136567,82,1331⟩,
 ⟨[s14,s15,s1,s2],4,36,8,10,1,1,2411003305535059,23766540880,2589401292424431,82,1364⟩,
 ⟨[s14,s15,s1,s2],4,37,8,10,1,1,2458977369360231,24012207460,2638920364095237,82,1375⟩,
 ⟨[s14,s15,s1,s2],4,43,8,10,1,1,2751800157945610,25486206940,2941013199754420,82,1442⟩,
 ⟨[s14,s15,s1,s2,s3],4,50,8,10,1,1,3445652479723562,33288682200,3645686659261010,82,1387⟩,
 ⟨[s14,s15,s1,s2],5,12,8,10,1,1,1671179661661430,21601178960,1843243023321500,93,1098⟩,
 ⟨[s14,s15,s1,s2],5,24,8,10,1,1,2271217374150092,24549177920,2461871966912186,93,1231⟩,
 ⟨[s14,s15,s1,s2],5,34,8,10,1,1,2801033296472177,27005843720,3007180581819291,93,1342⟩,
 ⟨[s14,s15,s1,s2,s5],5,42,8,10,1,1,3578078103014559,34080736088,3796624651989417,93,1393⟩,
 ⟨[s14,s15,s1,s2],6,24,8,10,1,1,2688405360665098,28279813920,2909856653447522,104,1231⟩,
 ⟨[s14,s15,s1,s2,s8],2,30,8,10,1,1,1974743208409347,32497028384,2082244276988823,40,634⟩,
 ⟨[s14,s15,s1,s2,s8],2,35,8,10,1,1,2296361708099387,36072522224,2411547548939293,40,670⟩,
 ⟨[s14,s15,s1,s2,s8],2,41,8,10,1,1,2703440131702285,40363114832,2827847699254707,40,714⟩,
 ⟨[s14,s15,s1,s2,s8],2,48,8,10,1,1,3207507337065877,45368806208,3342673585782901,40,766⟩,
 ⟨[s14,s15,s1,s2,s8],2,54,8,10,1,1,3664544152370154,49659398816,3808932127799694,40,810⟩,
 ⟨[s14,s15,s1,s2,s8],3,23,8,10,1,1,2135342242179972,33013369680,2262878859598980,47,582⟩,
 ⟨[s14,s15,s1,s2,s8],3,25,8,10,1,1,2277240395203056,34443567216,2407859444351972,47,597⟩,
 ⟨[s14,s15,s1,s2,s8],3,26,8,10,1,1,2349387998487663,35158665984,2481548263501533,47,604⟩,
 ⟨[s14,s15,s1,s2,s8],3,27,8,10,1,1,2422176093768065,35873764752,2555877574646889,47,612⟩,
 ⟨[s14,s15,s1,s2,s8],3,28,8,10,1,1,2495604681044263,36588863520,2630847377788041,47,619⟩,
 ⟨[s14,s15,s1,s2,s8],3,34,8,10,1,1,2949626647666077,40879456128,3094116639599579,47,663⟩,
 ⟨[s14,s15,s1,s2,s8],3,39,8,10,1,1,3345591841322519,44454949968,3497787912580791,47,700⟩,
 ⟨[s14,s15,s1,s2,s8],3,42,8,10,1,1,3590856794834170,46600246272,3747676513687304,47,722⟩,
 ⟨[s14,s15,s1,s2,s8],3,44,8,10,1,1,3757569223820913,48030443808,3917471374403955,47,736⟩,
 ⟨[s14,s15,s1,s2,s8],3,52,8,10,1,1,4450038742193757,53751233952,4622270619696431,47,795⟩,
 ⟨[s14,s15,s1,s2,s8],4,19,8,10,1,1,2394044708549376,35675007280,2546193646861230,54,553⟩,
 ⟨[s14,s15,s1,s2,s8],4,25,8,10,1,1,2885343279524608,39965599888,3046765081503394,54,597⟩,
 ⟨[s14,s15,s1,s2,s8],4,33,8,10,1,1,3578916830734791,45686390032,3752702450936153,54,656⟩
]
theorem nBatch_50_ok : nBatch_50.all NormalEntry.ok = true := by decide +kernel
def nBatch_51 : List NormalEntry := [
 ⟨[s14,s15,s1,s2,s8],4,36,8,10,1,1,3849574985716459,47831686336,4027997037751287,54,678⟩,
 ⟨[s14,s15,s1,s2,s9,s8],4,37,8,10,1,1,3939482861044942,48546785104,4119450390357592,54,685⟩,
 ⟨[s14,s15,s1,s2,s10,s8],4,38,8,10,1,1,4008712418510189,49261883872,4190225425100661,54,692⟩,
 ⟨[s14,s15,s1,s2,s10,s8],4,43,8,10,1,1,4475800050130127,52837377712,4665040443109709,54,729⟩,
 ⟨[s14,s15,s1,s2,s3,s8],4,50,8,10,1,1,5009631196940540,57843069088,5209689930864876,54,780⟩,
 ⟨[s14,s15,s1,s2,s8],5,12,8,10,1,1,2298858212835680,36191348576,2470936164665366,62,502⟩,
 ⟨[s14,s15,s1,s2,s8],5,24,8,10,1,1,3397592084886119,44772533792,3588266901004085,62,590⟩,
 ⟨[s14,s15,s1,s2,s13,s8],5,34,8,10,1,1,4387365155471492,51923521472,4593537358496358,62,663⟩,
 ⟨[s14,s15,s1,s2,s5,s8],5,42,8,10,1,1,5145228917180755,57644311616,5363799029731141,62,722⟩,
 ⟨[s14,s15,s1,s2,s8],6,24,8,10,1,1,3993431467808103,50294566464,4214904775343071,69,590⟩,
 ⟨[s14,s15,s1,s2,s7],2,30,8,10,1,1,1974743208409347,32497028384,2082244276988823,40,634⟩,
 ⟨[s14,s15,s1,s2,s7],2,35,8,10,1,1,2296361708099387,36072522224,2411547548939293,40,670⟩,
 ⟨[s14,s15,s1,s2,s7],2,41,8,10,1,1,2703440131702285,40363114832,2827847699254707,40,714⟩,
 ⟨[s14,s15,s1,s2,s7],2,48,8,10,1,1,3207507337065877,45368806208,3342673585782901,40,766⟩,
 ⟨[s14,s15,s1,s2,s7],2,54,8,10,1,1,3664544152370154,49659398816,3808932127799694,40,810⟩,
 ⟨[s14,s15,s1,s2,s7],3,23,8,10,1,1,2135342242179972,33013369680,2262878859598980,47,582⟩,
 ⟨[s14,s15,s1,s2,s7],3,25,8,10,1,1,2277240395203056,34443567216,2407859444351972,47,597⟩,
 ⟨[s14,s15,s1,s2,s7],3,26,8,10,1,1,2349387998487663,35158665984,2481548263501533,47,604⟩,
 ⟨[s14,s15,s1,s2,s7],3,27,8,10,1,1,2422176093768065,35873764752,2555877574646889,47,612⟩,
 ⟨[s14,s15,s1,s2,s7],3,28,8,10,1,1,2495604681044263,36588863520,2630847377788041,47,619⟩,
 ⟨[s14,s15,s1,s2,s7],3,34,8,10,1,1,2949626647666077,40879456128,3094116639599579,47,663⟩,
 ⟨[s14,s15,s1,s2,s7],3,39,8,10,1,1,3345591841322519,44454949968,3497787912580791,47,700⟩,
 ⟨[s14,s15,s1,s2,s7],3,42,8,10,1,1,3590856794834170,46600246272,3747676513687304,47,722⟩,
 ⟨[s14,s15,s1,s2,s7],3,44,8,10,1,1,3757569223820913,48030443808,3917471374403955,47,736⟩,
 ⟨[s14,s15,s1,s2,s7],3,52,8,10,1,1,4450038742193757,53751233952,4622270619696431,47,795⟩,
 ⟨[s14,s15,s1,s2,s7],4,19,8,10,1,1,2394044708549376,35675007280,2546193646861230,54,553⟩,
 ⟨[s14,s15,s1,s2,s7],4,25,8,10,1,1,2885343279524608,39965599888,3046765081503394,54,597⟩,
 ⟨[s14,s15,s1,s2,s7],4,33,8,10,1,1,3578916830734791,45686390032,3752702450936153,54,656⟩,
 ⟨[s14,s15,s1,s2,s7],4,36,8,10,1,1,3849574985716459,47831686336,4027997037751287,54,678⟩,
 ⟨[s14,s15,s1,s2,s9,s7],4,37,8,10,1,1,3939482861044942,48546785104,4119450390357592,54,685⟩,
 ⟨[s14,s15,s1,s2,s10,s7],4,38,8,10,1,1,4008712418510189,49261883872,4190225425100661,54,692⟩,
 ⟨[s14,s15,s1,s2,s10,s7],4,43,8,10,1,1,4475800050130127,52837377712,4665040443109709,54,729⟩
]
theorem nBatch_51_ok : nBatch_51.all NormalEntry.ok = true := by decide +kernel
def nBatch_52 : List NormalEntry := [
 ⟨[s14,s15,s1,s2,s3,s7],4,50,8,10,1,1,5009631196940540,57843069088,5209689930864876,54,780⟩,
 ⟨[s14,s15,s1,s2,s7],5,12,8,10,1,1,2298858212835680,36191348576,2470936164665366,62,502⟩,
 ⟨[s14,s15,s1,s2,s7],5,24,8,10,1,1,3397592084886119,44772533792,3588266901004085,62,590⟩,
 ⟨[s14,s15,s1,s2,s7],5,34,8,10,1,1,4387365155471492,51923521472,4593537358496358,62,663⟩,
 ⟨[s14,s15,s1,s2,s5,s7],5,42,8,10,1,1,5145228917180755,57644311616,5363799029731141,62,722⟩,
 ⟨[s14,s15,s1,s2,s7],6,24,8,10,1,1,3993431467808103,50294566464,4214904775343071,69,590⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,30,8,10,1,1,1974743208409347,32497028384,2082244276988823,40,634⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,35,8,10,1,1,2296361708099387,36072522224,2411547548939293,40,670⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,41,8,10,1,1,2703440131702285,40363114832,2827847699254707,40,714⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,48,8,10,1,1,3207507337065877,45368806208,3342673585782901,40,766⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,54,8,10,1,1,3664544152370154,49659398816,3808932127799694,40,810⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,23,8,10,1,1,2135342242179972,33013369680,2262878859598980,47,582⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,25,8,10,1,1,2277240395203056,34443567216,2407859444351972,47,597⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,26,8,10,1,1,2349387998487663,35158665984,2481548263501533,47,604⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,27,8,10,1,1,2422176093768065,35873764752,2555877574646889,47,612⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,28,8,10,1,1,2495604681044263,36588863520,2630847377788041,47,619⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,34,8,10,1,1,2949626647666077,40879456128,3094116639599579,47,663⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,39,8,10,1,1,3345591841322519,44454949968,3497787912580791,47,700⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,42,8,10,1,1,3590856794834170,46600246272,3747676513687304,47,722⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,44,8,10,1,1,3757569223820913,48030443808,3917471374403955,47,736⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,52,8,10,1,1,4450038742193757,53751233952,4622270619696431,47,795⟩,
 ⟨[s14,s15,s1,s2,s7,s8],4,19,8,10,1,1,2394044708549376,35675007280,2546193646861230,54,553⟩,
 ⟨[s14,s15,s1,s2,s7,s8],4,25,8,10,1,1,2885343279524608,39965599888,3046765081503394,54,597⟩,
 ⟨[s14,s15,s1,s2,s7,s8],4,33,8,10,1,1,3578916830734791,45686390032,3752702450936153,54,656⟩,
 ⟨[s14,s15,s1,s2,s7,s8],4,36,8,10,1,1,3849574985716459,47831686336,4027997037751287,54,678⟩,
 ⟨[s14,s15,s1,s2,s9,s7,s8],4,37,8,10,1,1,3939482861044942,48546785104,4119450390357592,54,685⟩,
 ⟨[s14,s15,s1,s2,s10,s7,s8],4,38,8,10,1,1,4008712418510189,49261883872,4190225425100661,54,692⟩,
 ⟨[s14,s15,s1,s2,s10,s7,s8],4,43,8,10,1,1,4475800050130127,52837377712,4665040443109709,54,729⟩,
 ⟨[s14,s15,s1,s2,s3,s7,s8],4,50,8,10,1,1,5009631196940540,57843069088,5209689930864876,54,780⟩,
 ⟨[s14,s15,s1,s2,s7,s8],5,12,8,10,1,1,2298858212835680,36191348576,2470936164665366,62,502⟩,
 ⟨[s14,s15,s1,s2,s7,s8],5,24,8,10,1,1,3397592084886119,44772533792,3588266901004085,62,590⟩,
 ⟨[s14,s15,s1,s2,s7,s8],5,34,8,10,1,1,4387365155471492,51923521472,4593537358496358,62,663⟩
]
theorem nBatch_52_ok : nBatch_52.all NormalEntry.ok = true := by decide +kernel
def nBatch_53 : List NormalEntry := [
 ⟨[s14,s15,s1,s2,s5,s7,s8],5,42,8,10,1,1,5145228917180755,57644311616,5363799029731141,62,722⟩,
 ⟨[s14,s15,s1,s2,s7,s8],6,24,8,10,1,1,3993431467808103,50294566464,4214904775343071,69,590⟩,
 ⟨[s6,s15,s1,s2],2,15,8,10,1,2,489143383790582,7103522750,543014746102372,60,1131⟩,
 ⟨[s6,s15,s1,s2],2,24,8,10,1,2,679741071106463,8528032400,742588393510081,60,1231⟩,
 ⟨[s6,s15,s1,s2],3,15,8,10,1,2,732249627131936,9468192750,805640625049271,71,1131⟩,
 ⟨[s6,s15,s1,s2],3,19,8,10,1,2,836178444061384,10101308150,913575803226559,71,1175⟩,
 ⟨[s6,s15,s1,s2],4,14,8,10,1,2,944646839594605,11674583900,1036551621392657,82,1120⟩,
 ⟨[s6,s15,s1,s2],4,15,8,10,1,2,975355616092360,11832862750,1068266249615240,82,1131⟩,
 ⟨[s6,s15,s1,s2],5,9,8,10,1,2,1007136670342771,13247859650,1113506260645020,93,1064⟩,
 ⟨[s6,s15,s1,s2],6,8,8,10,1,2,1179792335318496,15454250800,1304641618198518,104,1053⟩,
 ⟨[s6,s15,s1,s2],2,30,8,10,1,2,813603322631020,9477705500,882434618429190,60,1298⟩,
 ⟨[s6,s15,s1,s2],2,35,8,10,1,2,935033213344161,10269099750,1008851153637791,60,1353⟩,
 ⟨[s6,s15,s1,s2],3,23,8,10,1,2,942524034330229,10734423550,1023927754743244,71,1220⟩,
 ⟨[s6,s15,s1,s2],3,25,8,10,1,2,996603098793005,11050981250,1080009999829940,71,1242⟩,
 ⟨[s6,s15,s1,s2],3,26,8,10,1,2,1023869203432316,11209260100,1108277694781211,71,1253⟩,
 ⟨[s6,s15,s1,s2],3,27,8,10,1,2,1051286356343575,11367538950,1136696438004430,71,1264⟩,
 ⟨[s6,s15,s1,s2],3,28,8,10,1,2,1078854557526783,11525817800,1165266229499598,71,1275⟩,
 ⟨[s6,s15,s1,s2],3,34,8,10,1,2,1253022906778744,12475490900,1345444120623319,71,1342⟩,
 ⟨[s6,s15,s1,s2],3,39,8,10,1,2,1406228296861004,13266885150,1503657462265379,71,1397⟩,
 ⟨[s6,s15,s1,s2],3,42,8,10,1,2,1500370817883856,13741721700,1600804754224111,71,1431⟩,
 ⟨[s6,s15,s1,s2],3,44,8,10,1,2,1564057213444625,14058279400,1666494330408800,71,1453⟩,
 ⟨[s6,s15,s1,s2],4,19,8,10,1,2,1100013622568473,12465978150,1196947662990665,82,1175⟩,
 ⟨[s6,s15,s1,s2],4,25,8,10,1,2,1291532058660203,13415651250,1394501209431363,82,1242⟩,
 ⟨[s6,s15,s1,s2],4,33,8,10,1,2,1560171049094546,14681882050,1671187013664330,82,1331⟩,
 ⟨[s6,s15,s1,s2],4,36,8,10,1,2,1667523585274709,15156718600,1781557105018977,82,1364⟩,
 ⟨[s6,s15,s1,s2],4,37,8,10,1,2,1703677649952977,15314997450,1818717021422073,82,1375⟩,
 ⟨[s6,s15,s1,s2],4,43,8,10,1,2,1924485897112465,16264670550,2045560378930529,82,1442⟩,
 ⟨[s6,s15,s1,s2,s3],4,50,6,10,0,1,2531928374747883,21228221500,2660047674238743,82,1387⟩,
 ⟨[s6,s15,s1,s2],5,12,8,10,1,2,1111977565249595,13722696200,1221377494964932,93,1098⟩,
 ⟨[s6,s15,s1,s2],5,24,8,10,1,2,1548981499486533,15622042400,1670502786854222,93,1231⟩,
 ⟨[s6,s15,s1,s2],5,34,8,10,1,2,1938517662912243,17204830900,2070140081656892,93,1342⟩,
 ⟨[s6,s15,s1,s2,s5],5,42,8,10,1,2,2609983050383820,21709764860,2749689612933197,93,1393⟩
]
theorem nBatch_53_ok : nBatch_53.all NormalEntry.ok = true := by decide +kernel
def nBatch_54 : List NormalEntry := [
 ⟨[s6,s15,s1,s2],6,25,8,10,1,2,1881390365814411,18144991250,2023484016054021,104,1242⟩,
 ⟨[s6,s15,s1,s2,s8],2,15,8,10,1,2,848463268877432,13856196680,902341383863152,40,524⟩,
 ⟨[s6,s15,s1,s2,s8],2,24,8,10,1,2,1270161303380497,17969734880,1333018067486595,40,590⟩,
 ⟨[s6,s15,s1,s2,s8],3,15,8,10,1,2,1220765128007047,17356346520,1294164014078152,47,524⟩,
 ⟨[s6,s15,s1,s2,s8],3,19,8,10,1,2,1445351412633282,19184585720,1522757855076027,47,553⟩,
 ⟨[s6,s15,s1,s2,s8],4,14,8,10,1,2,1527706836451682,20399436560,1619620343102394,54,517⟩,
 ⟨[s6,s15,s1,s2,s8],4,15,8,10,1,2,1593066506972670,20856496360,1685986164129160,54,524⟩,
 ⟨[s6,s15,s1,s2,s8],5,9,8,10,1,2,1519218341181088,21614287400,1625596297911087,62,480⟩,
 ⟨[s6,s15,s1,s2,s8],6,8,8,10,1,2,1744878186344554,24657377440,1869736672351216,69,473⟩,
 ⟨[s6,s15,s1,s2,s8],2,30,8,10,1,2,1576244638011947,20712093680,1645087168198297,40,634⟩,
 ⟨[s6,s15,s1,s2,s8],2,35,8,10,1,2,1852286416734829,22997392680,1926117085321389,40,670⟩,
 ⟨[s6,s15,s1,s2,s8],3,23,8,10,1,2,1678809318074001,21012824920,1760223316888386,47,582⟩,
 ⟨[s6,s15,s1,s2,s8],3,25,8,10,1,2,1798865078601745,21926944520,1882282855601950,47,597⟩,
 ⟨[s6,s15,s1,s2,s8],3,26,8,10,1,2,1859724672836095,22384004320,1944144338929210,47,604⟩,
 ⟨[s6,s15,s1,s2,s8],3,27,8,10,1,2,1921138743050763,22841064120,2006560298236788,47,612⟩,
 ⟨[s6,s15,s1,s2,s8],3,28,8,10,1,2,1983107289245749,23298123920,2069530733524684,47,619⟩,
 ⟨[s6,s15,s1,s2,s8],3,34,8,10,1,2,2372149753751215,26040482720,2464584532587610,47,663⟩,
 ⟨[s6,s15,s1,s2,s8],3,39,8,10,1,2,2715511184252540,28325781720,2812955408553485,47,700⟩,
 ⟨[s6,s15,s1,s2,s8],3,42,8,10,1,2,2928588424043025,29696961120,3029038315622700,47,722⟩,
 ⟨[s6,s15,s1,s2,s8],3,44,8,10,1,2,3073581770657398,30611080720,3176035440422893,47,736⟩,
 ⟨[s6,s15,s1,s2,s8],4,19,8,10,1,2,1860362429218682,22684735560,1957306688398284,54,553⟩,
 ⟨[s6,s15,s1,s2,s8],4,25,8,10,1,2,2277940545131477,25427094360,2380921707345747,54,597⟩,
 ⟨[s6,s15,s1,s2,s8],4,33,8,10,1,2,2870584380045240,29083572760,2981614746305734,54,656⟩,
 ⟨[s6,s15,s1,s2,s8],4,36,8,10,1,2,3106095265456109,30454752160,3220144083233937,54,678⟩,
 ⟨[s6,s15,s1,s2,s9,s8],4,37,8,10,1,2,3184183141637689,30911811960,3299238109921295,54,685⟩,
 ⟨[s6,s15,s1,s2,s10,s8],4,38,8,10,1,2,3241540578644380,31368871760,3357601697433764,54,692⟩,
 ⟨[s6,s15,s1,s2,s10,s8],4,43,8,10,1,2,3648485789296982,33654170760,3769577660615256,54,729⟩,
 ⟨[s6,s15,s1,s2,s3,s8],4,50,6,10,0,1,4095907091964861,36853589360,4224042016823581,54,780⟩,
 ⟨[s6,s15,s1,s2,s8],5,12,8,10,1,2,1739656116423845,22985466800,1849065308909782,62,502⟩,
 ⟨[s6,s15,s1,s2,s8],5,24,8,10,1,2,2675356210222559,28470184400,2796890345732248,62,590⟩,
 ⟨[s6,s15,s1,s2,s13,s8],5,34,8,10,1,2,3524849521911558,33040782400,3656487776607707,62,663⟩,
 ⟨[s6,s15,s1,s2,s5,s8],5,42,8,10,1,2,4177133864550016,36697260800,4316855414595333,62,722⟩
]
theorem nBatch_54_ok : nBatch_54.all NormalEntry.ok = true := by decide +kernel
def nBatch_55 : List NormalEntry := [
 ⟨[s6,s15,s1,s2,s8],6,25,8,10,1,2,3236091865610751,32427394040,3378199798253151,69,597⟩,
 ⟨[s6,s15,s1,s2,s7],2,15,8,10,1,2,848463268877432,13856196680,902341383863152,40,524⟩,
 ⟨[s6,s15,s1,s2,s7],2,24,8,10,1,2,1270161303380497,17969734880,1333018067486595,40,590⟩,
 ⟨[s6,s15,s1,s2,s7],3,15,8,10,1,2,1220765128007047,17356346520,1294164014078152,47,524⟩,
 ⟨[s6,s15,s1,s2,s7],3,19,8,10,1,2,1445351412633282,19184585720,1522757855076027,47,553⟩,
 ⟨[s6,s15,s1,s2,s7],4,14,8,10,1,2,1527706836451682,20399436560,1619620343102394,54,517⟩,
 ⟨[s6,s15,s1,s2,s7],4,15,8,10,1,2,1593066506972670,20856496360,1685986164129160,54,524⟩,
 ⟨[s6,s15,s1,s2,s7],5,9,8,10,1,2,1519218341181088,21614287400,1625596297911087,62,480⟩,
 ⟨[s6,s15,s1,s2,s7],6,8,8,10,1,2,1744878186344554,24657377440,1869736672351216,69,473⟩,
 ⟨[s6,s15,s1,s2,s7],2,30,8,10,1,2,1576244638011947,20712093680,1645087168198297,40,634⟩,
 ⟨[s6,s15,s1,s2,s7],2,35,8,10,1,2,1852286416734829,22997392680,1926117085321389,40,670⟩,
 ⟨[s6,s15,s1,s2,s7],3,23,8,10,1,2,1678809318074001,21012824920,1760223316888386,47,582⟩,
 ⟨[s6,s15,s1,s2,s7],3,25,8,10,1,2,1798865078601745,21926944520,1882282855601950,47,597⟩,
 ⟨[s6,s15,s1,s2,s7],3,26,8,10,1,2,1859724672836095,22384004320,1944144338929210,47,604⟩,
 ⟨[s6,s15,s1,s2,s7],3,27,8,10,1,2,1921138743050763,22841064120,2006560298236788,47,612⟩,
 ⟨[s6,s15,s1,s2,s7],3,28,8,10,1,2,1983107289245749,23298123920,2069530733524684,47,619⟩,
 ⟨[s6,s15,s1,s2,s7],3,34,8,10,1,2,2372149753751215,26040482720,2464584532587610,47,663⟩,
 ⟨[s6,s15,s1,s2,s7],3,39,8,10,1,2,2715511184252540,28325781720,2812955408553485,47,700⟩,
 ⟨[s6,s15,s1,s2,s7],3,42,8,10,1,2,2928588424043025,29696961120,3029038315622700,47,722⟩,
 ⟨[s6,s15,s1,s2,s7],3,44,8,10,1,2,3073581770657398,30611080720,3176035440422893,47,736⟩,
 ⟨[s6,s15,s1,s2,s7],4,19,8,10,1,2,1860362429218682,22684735560,1957306688398284,54,553⟩,
 ⟨[s6,s15,s1,s2,s7],4,25,8,10,1,2,2277940545131477,25427094360,2380921707345747,54,597⟩,
 ⟨[s6,s15,s1,s2,s7],4,33,8,10,1,2,2870584380045240,29083572760,2981614746305734,54,656⟩,
 ⟨[s6,s15,s1,s2,s7],4,36,8,10,1,2,3106095265456109,30454752160,3220144083233937,54,678⟩,
 ⟨[s6,s15,s1,s2,s9,s7],4,37,8,10,1,2,3184183141637689,30911811960,3299238109921295,54,685⟩,
 ⟨[s6,s15,s1,s2,s10,s7],4,38,8,10,1,2,3241540578644380,31368871760,3357601697433764,54,692⟩,
 ⟨[s6,s15,s1,s2,s10,s7],4,43,8,10,1,2,3648485789296982,33654170760,3769577660615256,54,729⟩,
 ⟨[s6,s15,s1,s2,s3,s7],4,50,6,10,0,1,4095907091964861,36853589360,4224042016823581,54,780⟩,
 ⟨[s6,s15,s1,s2,s7],5,12,8,10,1,2,1739656116423845,22985466800,1849065308909782,62,502⟩,
 ⟨[s6,s15,s1,s2,s7],5,24,8,10,1,2,2675356210222559,28470184400,2796890345732248,62,590⟩,
 ⟨[s6,s15,s1,s2,s7],5,34,8,10,1,2,3524849521911558,33040782400,3656487776607707,62,663⟩,
 ⟨[s6,s15,s1,s2,s5,s7],5,42,8,10,1,2,4177133864550016,36697260800,4316855414595333,62,722⟩
]
theorem nBatch_55_ok : nBatch_55.all NormalEntry.ok = true := by decide +kernel
def nBatch_56 : List NormalEntry := [
 ⟨[s6,s15,s1,s2,s7],6,25,8,10,1,2,3236091865610751,32427394040,3378199798253151,69,597⟩,
 ⟨[s6,s15,s1,s2,s7,s8],2,15,8,10,1,2,848463268877432,13856196680,902341383863152,40,524⟩,
 ⟨[s6,s15,s1,s2,s7,s8],2,24,8,10,1,2,1270161303380497,17969734880,1333018067486595,40,590⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,15,8,10,1,2,1220765128007047,17356346520,1294164014078152,47,524⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,19,8,10,1,2,1445351412633282,19184585720,1522757855076027,47,553⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,14,8,10,1,2,1527706836451682,20399436560,1619620343102394,54,517⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,15,8,10,1,2,1593066506972670,20856496360,1685986164129160,54,524⟩,
 ⟨[s6,s15,s1,s2,s7,s8],5,9,8,10,1,2,1519218341181088,21614287400,1625596297911087,62,480⟩,
 ⟨[s6,s15,s1,s2,s7,s8],6,8,8,10,1,2,1744878186344554,24657377440,1869736672351216,69,473⟩,
 ⟨[s6,s15,s1,s2,s7,s8],2,30,8,10,1,2,1576244638011947,20712093680,1645087168198297,40,634⟩,
 ⟨[s6,s15,s1,s2,s7,s8],2,35,8,10,1,2,1852286416734829,22997392680,1926117085321389,40,670⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,23,8,10,1,2,1678809318074001,21012824920,1760223316888386,47,582⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,25,8,10,1,2,1798865078601745,21926944520,1882282855601950,47,597⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,26,8,10,1,2,1859724672836095,22384004320,1944144338929210,47,604⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,27,8,10,1,2,1921138743050763,22841064120,2006560298236788,47,612⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,28,8,10,1,2,1983107289245749,23298123920,2069530733524684,47,619⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,34,8,10,1,2,2372149753751215,26040482720,2464584532587610,47,663⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,39,8,10,1,2,2715511184252540,28325781720,2812955408553485,47,700⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,42,8,10,1,2,2928588424043025,29696961120,3029038315622700,47,722⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,44,8,10,1,2,3073581770657398,30611080720,3176035440422893,47,736⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,19,8,10,1,2,1860362429218682,22684735560,1957306688398284,54,553⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,25,8,10,1,2,2277940545131477,25427094360,2380921707345747,54,597⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,33,8,10,1,2,2870584380045240,29083572760,2981614746305734,54,656⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,36,8,10,1,2,3106095265456109,30454752160,3220144083233937,54,678⟩,
 ⟨[s6,s15,s1,s2,s9,s7,s8],4,37,8,10,1,2,3184183141637689,30911811960,3299238109921295,54,685⟩,
 ⟨[s6,s15,s1,s2,s10,s7,s8],4,38,8,10,1,2,3241540578644380,31368871760,3357601697433764,54,692⟩,
 ⟨[s6,s15,s1,s2,s10,s7,s8],4,43,8,10,1,2,3648485789296982,33654170760,3769577660615256,54,729⟩,
 ⟨[s6,s15,s1,s2,s3,s7,s8],4,50,6,10,0,1,4095907091964861,36853589360,4224042016823581,54,780⟩,
 ⟨[s6,s15,s1,s2,s7,s8],5,12,8,10,1,2,1739656116423845,22985466800,1849065308909782,62,502⟩,
 ⟨[s6,s15,s1,s2,s7,s8],5,24,8,10,1,2,2675356210222559,28470184400,2796890345732248,62,590⟩,
 ⟨[s6,s15,s1,s2,s7,s8],5,34,8,10,1,2,3524849521911558,33040782400,3656487776607707,62,663⟩,
 ⟨[s6,s15,s1,s2,s5,s7,s8],5,42,8,10,1,2,4177133864550016,36697260800,4316855414595333,62,722⟩
]
theorem nBatch_56_ok : nBatch_56.all NormalEntry.ok = true := by decide +kernel
def nBatch_57 : List NormalEntry := [
 ⟨[s6,s15,s1,s2,s7,s8],6,25,8,10,1,2,3236091865610751,32427394040,3378199798253151,69,597⟩,
 ⟨[s11,s12,s15,s1,s2],2,15,8,10,1,1,545971062877700,8352994400,609284834894858,60,1131⟩,
 ⟨[s11,s12,s15,s1,s2],2,24,8,10,1,1,750911309954923,10018096640,824677862230003,60,1231⟩,
 ⟨[s11,s12,s15,s1,s2],3,15,8,10,1,1,814980699467108,11141906400,901304628470720,71,1131⟩,
 ⟨[s11,s12,s15,s1,s2],3,19,8,10,1,1,925665387031074,11881951840,1016652041800790,71,1175⟩,
 ⟨[s11,s12,s15,s1,s2],4,14,8,10,1,1,1051871318374641,13745807040,1160035461510313,82,1120⟩,
 ⟨[s11,s12,s15,s1,s2],4,15,8,10,1,1,1084321229992180,13930818400,1193655315982246,82,1131⟩,
 ⟨[s11,s12,s15,s1,s2],5,9,8,10,1,1,1129483703872430,15609662240,1254782721245378,93,1064⟩,
 ⟨[s11,s12,s15,s1,s2],6,8,8,10,1,1,1324760807911281,18213562880,1471865948113345,104,1053⟩,
 ⟨[s11,s12,s15,s1,s2],2,30,8,10,1,1,895836019740644,11128164800,976571092187672,60,1298⟩,
 ⟨[s11,s12,s15,s1,s2],2,35,8,10,1,1,1021353097148276,12053221600,1107895269738594,60,1353⟩,
 ⟨[s11,s12,s15,s1,s2],2,41,8,10,1,1,1178483495360151,13163289760,1271994188122417,60,1420⟩,
 ⟨[s11,s12,s15,s1,s2],2,48,8,10,1,1,1370879994126583,14458369280,1472520627089455,60,1497⟩,
 ⟨[s11,s12,s15,s1,s2],3,23,8,10,1,1,1039745993666012,12621997280,1135395374201832,71,1220⟩,
 ⟨[s11,s12,s15,s1,s2],3,25,8,10,1,1,1097821865817738,12992020000,1195802609236610,71,1242⟩,
 ⟨[s11,s12,s15,s1,s2],3,26,8,10,1,1,1127118699139696,13177031360,1226265124000094,71,1253⟩,
 ⟨[s11,s12,s15,s1,s2],3,27,8,10,1,1,1156588130625718,13362042720,1256900236927642,71,1264⟩,
 ⟨[s11,s12,s15,s1,s2],3,28,8,10,1,1,1186230160275804,13547054080,1287707948019254,71,1275⟩,
 ⟨[s11,s12,s15,s1,s2],3,34,8,10,1,1,1367706941774830,14657122240,1476178818167436,71,1342⟩,
 ⟨[s11,s12,s15,s1,s2],3,39,8,10,1,1,1524002819450679,15582179040,1638303103050915,71,1397⟩,
 ⟨[s11,s12,s15,s1,s2],3,42,8,10,1,1,1620712107540132,16137213120,1738509435464946,71,1431⟩,
 ⟨[s11,s12,s15,s1,s2],3,44,8,10,1,1,1686082405412979,16507235840,1806211096220845,71,1453⟩,
 ⟨[s11,s12,s15,s1,s2],3,52,8,10,1,1,1954743155855635,17987326720,2084197298195709,71,1542⟩,
 ⟨[s11,s12,s15,s1,s2],4,19,8,10,1,1,1216443421447095,14670863840,1330457278854737,82,1175⟩,
 ⟨[s11,s12,s15,s1,s2],4,25,8,10,1,1,1421009544537512,15780932000,1542043059071518,82,1242⟩,
 ⟨[s11,s12,s15,s1,s2],4,33,8,10,1,1,1703429858851972,17261022880,1833822916221130,82,1331⟩,
 ⟨[s11,s12,s15,s1,s2],4,36,8,10,1,1,1812185328835570,17816056960,1946088214767910,82,1364⟩,
 ⟨[s11,s12,s15,s1,s2],4,37,8,10,1,1,1848782348491564,18001068320,1983855177278298,82,1375⟩,
 ⟨[s11,s12,s15,s1,s2,s3],4,50,8,10,1,1,2686975186675525,24953542400,2837261819895781,82,1387⟩,
 ⟨[s11,s12,s15,s1,s2],5,12,8,10,1,1,1240830698078734,16164696320,1369652328253468,93,1098⟩,
 ⟨[s11,s12,s15,s1,s2],5,24,8,10,1,1,1704269962872493,18384832640,1847182044254371,93,1231⟩,
 ⟨[s11,s12,s15,s1,s2],5,34,8,10,1,1,2111311413841432,20234946240,2265965537895930,93,1342⟩
]
theorem nBatch_57_ok : nBatch_57.all NormalEntry.ok = true := by decide +kernel
def nBatch_58 : List NormalEntry := [
 ⟨[s11,s12,s15,s1,s2,s5],5,42,8,10,1,1,2787184742027685,25534791296,2951236319974455,93,1393⟩,
 ⟨[s11,s12,s15,s1,s2],6,24,8,10,1,1,2022056410355888,21173744640,2188017001440032,104,1231⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,15,8,10,1,1,905290947964551,16305169808,968612672157117,40,524⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,24,8,10,1,1,1341331542228957,21134543744,1415109210951141,40,590⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,15,8,10,1,1,1303496200342218,20433276432,1389829420715862,47,524⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,19,8,10,1,1,1534838355602972,22579664848,1625835708085696,47,553⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,14,8,10,1,1,1634931315231717,24024785952,1743105737346301,54,517⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,15,8,10,1,1,1702032120872491,24561383056,1811376837427213,54,524⟩,
 ⟨[s11,s12,s15,s1,s2,s8],5,9,8,10,1,1,1641565374710748,25469907056,1766874252328512,62,480⟩,
 ⟨[s11,s12,s15,s1,s2,s8],6,8,8,10,1,1,1889846658937339,29061416576,2036962646993099,69,473⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,30,8,10,1,1,1658477335121571,24354126368,1739225633530167,40,634⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,35,8,10,1,1,1938606300538945,27037111888,2025163457019551,40,670⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,41,8,10,1,1,2294584073595701,30256694512,2388111859762719,40,714⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,48,8,10,1,1,2737325134345751,34012874240,2838985321813583,40,766⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,23,8,10,1,1,1776031277409784,24726053264,1871692762001588,47,582⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,25,8,10,1,1,1900083845626478,25799247472,1998077396272822,47,597⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,26,8,10,1,1,1962974168543475,26335844576,2062133752217089,47,604⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,27,8,10,1,1,2026440517332906,26872441680,2126766134033790,47,612⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,28,8,10,1,1,2090482891994770,27409038784,2191974541722924,47,619⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,34,8,10,1,1,2486833788747300,30628621408,2595321636639074,47,663⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,39,8,10,1,1,2833285706842214,33311606928,2947603719870338,47,700⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,42,8,10,1,1,3048929713699300,34921398240,3166745825809234,47,722⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,44,8,10,1,1,3195606962625752,35994592448,3315755140790226,47,736⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,52,8,10,1,1,3805632698242321,40287369280,3935109140624955,47,795⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,19,8,10,1,1,1976792228097304,26707771472,2090818122412578,54,553⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,25,8,10,1,1,2407418031008785,29927354096,2528465691964887,54,597⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,33,8,10,1,1,3013843189802666,34220130928,3144253206279872,54,656⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,36,8,10,1,1,3250757009016970,35829922240,3384677908814590,54,678⟩,
 ⟨[s11,s12,s15,s1,s2,s9,s8],4,37,8,10,1,1,3329287840176275,36366519344,3464379034414033,54,685⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s8],4,38,8,10,1,1,3387075887348983,36903116448,3523337376026879,54,692⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s8],4,43,8,10,1,1,3798058051248221,39586101968,3940171012126807,54,729⟩,
 ⟨[s11,s12,s15,s1,s2,s3,s8],4,50,8,10,1,1,4250953903892503,43342281696,4401258925852055,54,780⟩
]
theorem nBatch_58_ok : nBatch_58.all NormalEntry.ok = true := by decide +kernel
def nBatch_59 : List NormalEntry := [
 ⟨[s11,s12,s15,s1,s2,s8],5,12,8,10,1,1,1868509249252984,27079698368,1997341794429766,62,502⟩,
 ⟨[s11,s12,s15,s1,s2,s8],5,24,8,10,1,1,2830644673608520,33518863616,2973571889021374,62,590⟩,
 ⟨[s11,s12,s15,s1,s2,s13,s8],5,34,8,10,1,1,3697643272840747,38884834656,3852316046783661,62,663⟩,
 ⟨[s11,s12,s15,s1,s2,s5,s8],5,42,8,10,1,1,4354335556193881,43177611488,4518404776960843,62,722⟩,
 ⟨[s11,s12,s15,s1,s2,s8],6,24,8,10,1,1,3327082517498893,37646970240,3493059581808637,69,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,15,8,10,1,1,905290947964551,16305169808,968612672157117,40,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,24,8,10,1,1,1341331542228957,21134543744,1415109210951141,40,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,15,8,10,1,1,1303496200342218,20433276432,1389829420715862,47,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,19,8,10,1,1,1534838355602972,22579664848,1625835708085696,47,553⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,14,8,10,1,1,1634931315231717,24024785952,1743105737346301,54,517⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,15,8,10,1,1,1702032120872491,24561383056,1811376837427213,54,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,9,8,10,1,1,1641565374710748,25469907056,1766874252328512,62,480⟩,
 ⟨[s11,s12,s15,s1,s2,s7],6,8,8,10,1,1,1889846658937339,29061416576,2036962646993099,69,473⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,30,8,10,1,1,1658477335121571,24354126368,1739225633530167,40,634⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,35,8,10,1,1,1938606300538945,27037111888,2025163457019551,40,670⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,41,8,10,1,1,2294584073595701,30256694512,2388111859762719,40,714⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,48,8,10,1,1,2737325134345751,34012874240,2838985321813583,40,766⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,23,8,10,1,1,1776031277409784,24726053264,1871692762001588,47,582⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,25,8,10,1,1,1900083845626478,25799247472,1998077396272822,47,597⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,26,8,10,1,1,1962974168543475,26335844576,2062133752217089,47,604⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,27,8,10,1,1,2026440517332906,26872441680,2126766134033790,47,612⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,28,8,10,1,1,2090482891994770,27409038784,2191974541722924,47,619⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,34,8,10,1,1,2486833788747300,30628621408,2595321636639074,47,663⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,39,8,10,1,1,2833285706842214,33311606928,2947603719870338,47,700⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,42,8,10,1,1,3048929713699300,34921398240,3166745825809234,47,722⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,44,8,10,1,1,3195606962625752,35994592448,3315755140790226,47,736⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,52,8,10,1,1,3805632698242321,40287369280,3935109140624955,47,795⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,19,8,10,1,1,1976792228097304,26707771472,2090818122412578,54,553⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,25,8,10,1,1,2407418031008785,29927354096,2528465691964887,54,597⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,33,8,10,1,1,3013843189802666,34220130928,3144253206279872,54,656⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,36,8,10,1,1,3250757009016970,35829922240,3384677908814590,54,678⟩,
 ⟨[s11,s12,s15,s1,s2,s9,s7],4,37,8,10,1,1,3329287840176275,36366519344,3464379034414033,54,685⟩
]
theorem nBatch_59_ok : nBatch_59.all NormalEntry.ok = true := by decide +kernel
def nBatch_60 : List NormalEntry := [
 ⟨[s11,s12,s15,s1,s2,s10,s7],4,38,8,10,1,1,3387075887348983,36903116448,3523337376026879,54,692⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s7],4,43,8,10,1,1,3798058051248221,39586101968,3940171012126807,54,729⟩,
 ⟨[s11,s12,s15,s1,s2,s3,s7],4,50,8,10,1,1,4250953903892503,43342281696,4401258925852055,54,780⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,12,8,10,1,1,1868509249252984,27079698368,1997341794429766,62,502⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,24,8,10,1,1,2830644673608520,33518863616,2973571889021374,62,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,34,8,10,1,1,3697643272840747,38884834656,3852316046783661,62,663⟩,
 ⟨[s11,s12,s15,s1,s2,s5,s7],5,42,8,10,1,1,4354335556193881,43177611488,4518404776960843,62,722⟩,
 ⟨[s11,s12,s15,s1,s2,s7],6,24,8,10,1,1,3327082517498893,37646970240,3493059581808637,69,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,15,8,10,1,1,905290947964551,16305169808,968612672157117,40,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,24,8,10,1,1,1341331542228957,21134543744,1415109210951141,40,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,15,8,10,1,1,1303496200342218,20433276432,1389829420715862,47,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,19,8,10,1,1,1534838355602972,22579664848,1625835708085696,47,553⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,14,8,10,1,1,1634931315231717,24024785952,1743105737346301,54,517⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,15,8,10,1,1,1702032120872491,24561383056,1811376837427213,54,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],5,9,8,10,1,1,1641565374710748,25469907056,1766874252328512,62,480⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],6,8,8,10,1,1,1889846658937339,29061416576,2036962646993099,69,473⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,30,8,10,1,1,1658477335121571,24354126368,1739225633530167,40,634⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,35,8,10,1,1,1938606300538945,27037111888,2025163457019551,40,670⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,41,8,10,1,1,2294584073595701,30256694512,2388111859762719,40,714⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,48,8,10,1,1,2737325134345751,34012874240,2838985321813583,40,766⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,23,8,10,1,1,1776031277409784,24726053264,1871692762001588,47,582⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,25,8,10,1,1,1900083845626478,25799247472,1998077396272822,47,597⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,26,8,10,1,1,1962974168543475,26335844576,2062133752217089,47,604⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,27,8,10,1,1,2026440517332906,26872441680,2126766134033790,47,612⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,28,8,10,1,1,2090482891994770,27409038784,2191974541722924,47,619⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,34,8,10,1,1,2486833788747300,30628621408,2595321636639074,47,663⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,39,8,10,1,1,2833285706842214,33311606928,2947603719870338,47,700⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,42,8,10,1,1,3048929713699300,34921398240,3166745825809234,47,722⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,44,8,10,1,1,3195606962625752,35994592448,3315755140790226,47,736⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,52,8,10,1,1,3805632698242321,40287369280,3935109140624955,47,795⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,19,8,10,1,1,1976792228097304,26707771472,2090818122412578,54,553⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,25,8,10,1,1,2407418031008785,29927354096,2528465691964887,54,597⟩
]
theorem nBatch_60_ok : nBatch_60.all NormalEntry.ok = true := by decide +kernel
def nBatch_61 : List NormalEntry := [
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,33,8,10,1,1,3013843189802666,34220130928,3144253206279872,54,656⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,36,8,10,1,1,3250757009016970,35829922240,3384677908814590,54,678⟩,
 ⟨[s11,s12,s15,s1,s2,s9,s7,s8],4,37,8,10,1,1,3329287840176275,36366519344,3464379034414033,54,685⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s7,s8],4,38,8,10,1,1,3387075887348983,36903116448,3523337376026879,54,692⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s7,s8],4,43,8,10,1,1,3798058051248221,39586101968,3940171012126807,54,729⟩,
 ⟨[s11,s12,s15,s1,s2,s3,s7,s8],4,50,8,10,1,1,4250953903892503,43342281696,4401258925852055,54,780⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],5,12,8,10,1,1,1868509249252984,27079698368,1997341794429766,62,502⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],5,24,8,10,1,1,2830644673608520,33518863616,2973571889021374,62,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],5,34,8,10,1,1,3697643272840747,38884834656,3852316046783661,62,663⟩,
 ⟨[s11,s12,s15,s1,s2,s5,s7,s8],5,42,8,10,1,1,4354335556193881,43177611488,4518404776960843,62,722⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],6,24,8,10,1,1,3327082517498893,37646970240,3493059581808637,69,590⟩,
 ⟨[s6,s16],6,6,8,10,0,1,4262147530994436,15187104660,4384968114184890,209,3073⟩,
 ⟨[s11,s12],2,14,6,10,1,2,1065695265696588,8167983040,1127847617685088,221,4158⟩,
 ⟨[s11,s12],3,10,8,10,1,2,1431321829428177,10216849600,1511817351224159,262,3996⟩,
 ⟨[s11,s12],4,9,8,10,1,2,1906845705757192,12820750240,2009160134620894,302,3955⟩,
 ⟨[s11,s12],5,7,8,10,1,2,2279077567204106,15239639520,2402028176042530,343,3874⟩,
 ⟨[s11,s12,s16],6,6,8,10,1,2,2511815563262248,17901816576,2656563830380468,209,3073⟩,
 ⟨[s6,s12],2,14,8,10,1,2,1004267755030291,6945243900,1057141788442989,221,4158⟩,
 ⟨[s6,s12],3,10,8,10,1,2,1353452289861016,8676798500,1421835336218551,262,3996⟩,
 ⟨[s6,s12],4,9,6,10,1,2,1807131451574793,10883189650,1894006974748705,302,3955⟩,
 ⟨[s6,s12],5,7,8,10,1,2,2161324601924605,12931301950,2265673965951462,343,3874⟩,
 ⟨[s6,s12,s16],6,6,8,10,1,2,2374036938060061,15187104660,2496857521250515,209,3073⟩,
 ⟨[s14,s15],2,14,8,10,1,1,923183760572029,10900604120,1006083403074153,125,2381⟩,
 ⟨[s14,s15],3,10,8,10,1,1,1214645268276845,13648573800,1322136010939555,148,2289⟩,
 ⟨[s14,s15],4,9,8,10,1,1,1598680310971228,17133543220,1735363086028482,172,2266⟩,
 ⟨[s14,s15],5,7,8,10,1,1,1901259287430301,20372846060,2065576302797861,195,2219⟩,
 ⟨[s14,s15,s16],6,6,8,10,1,1,2249956271007475,23935769928,2443444089659687,209,2196⟩,
 ⟨[s6,s15],2,14,8,10,1,2,674397282273530,6945243900,727271315686228,125,2381⟩,
 ⟨[s6,s15],3,10,8,10,1,2,895268176144694,8676798500,963651222502229,148,2289⟩,
 ⟨[s6,s15],4,9,8,10,1,2,1186266706590719,10883189650,1273142229764631,172,2266⟩,
 ⟨[s6,s15],5,7,8,10,1,2,1411982443728785,12931301950,1516331807755642,195,2219⟩,
 ⟨[s6,s15,s16],6,6,8,10,1,2,1675534149486842,15187104660,1798354732677296,209,2196⟩
]
theorem nBatch_61_ok : nBatch_61.all NormalEntry.ok = true := by decide +kernel
def nBatch_62 : List NormalEntry := [
 ⟨[s11,s12,s15],2,14,8,10,1,1,729228453925752,8167983040,791380805914252,125,2381⟩,
 ⟨[s11,s12,s15],3,10,8,10,1,1,968612000596397,10216849600,1049107522392379,148,2289⟩,
 ⟨[s11,s12,s15],4,9,8,10,1,1,1282674351602571,12820750240,1384988780466273,172,2266⟩,
 ⟨[s11,s12,s15],5,7,8,10,1,1,1528955445424911,15239639520,1651906054263335,195,2219⟩,
 ⟨[s11,s12,s15,s16],6,6,8,10,1,1,1814539185864456,17901816576,1959287452982676,209,2196⟩,
 ⟨[s6,s12,s15],2,14,8,10,1,2,666272019354284,6945243900,719146052766982,125,2381⟩,
 ⟨[s6,s12,s15],3,10,8,10,1,2,887689274077581,8676798500,956072320435116,148,2289⟩,
 ⟨[s6,s12,s15],4,9,8,10,1,2,1177848069380569,10883189650,1264723592554481,172,2266⟩,
 ⟨[s6,s12,s15],5,7,8,10,1,2,1404192016713335,12931301950,1508541380740192,195,2219⟩,
 ⟨[s6,s12,s15,s16],6,6,8,10,1,2,1667791555505440,15187104660,1790612138695894,209,2196⟩,
 ⟨[s0,s1],2,14,8,10,1,1,1897608022602377,20251610120,2051524938904331,77,1475⟩,
 ⟨[s0,s1],3,10,8,10,1,1,2436331054225208,25374663800,2636071804630661,91,1418⟩,
 ⟨[s0,s1],4,9,8,10,1,1,3157112945217685,31862104220,3411171890039713,105,1404⟩,
 ⟨[s0,s1],5,7,8,10,1,1,3734320124563997,37894749060,4039841662358656,120,1376⟩,
 ⟨[s0,s1],6,6,8,10,1,1,4380416674075521,44382189480,4740235099222415,134,1361⟩,
 ⟨[s6,s1],2,14,8,10,0,1,574194922524631,6945243900,627068955937329,77,1475⟩,
 ⟨[s6,s1],3,10,1,1,0,1,751608868691117,8676798500,819991915048652,91,1418⟩,
 ⟨[s6,s1],4,9,1,1,0,1,995224808401693,10883189650,1082100331575605,105,1404⟩,
 ⟨[s6,s1],5,7,1,1,0,1,1176234967655367,12931301950,1280584331682224,120,1376⟩,
 ⟨[s6,s1],6,6,1,1,0,1,1383781529421203,15137693100,1506602063200097,134,1361⟩,
 ⟨[s11,s12,s1],2,14,8,10,1,2,582019608217478,8167983040,644171960205978,77,1475⟩,
 ⟨[s11,s12,s1],3,10,8,10,1,2,764424004465719,10216849600,844919526261701,91,1418⟩,
 ⟨[s11,s12,s1],4,9,8,10,1,2,1006283984332762,12820750240,1108598413196464,105,1404⟩,
 ⟨[s11,s12,s1],5,7,8,10,1,2,1195401617779222,15239639520,1318352226617646,120,1376⟩,
 ⟨[s11,s12,s1],6,6,1,1,1,2,1404727310531315,17843540160,1549475519373119,134,1361⟩,
 ⟨[s6,s12,s1],2,14,8,10,1,2,518758261786635,6945243900,571632295199333,77,1475⟩,
 ⟨[s6,s12,s1],3,10,8,10,1,2,684267895014765,8676798500,752650941372300,91,1418⟩,
 ⟨[s6,s12,s1],4,9,8,10,1,2,903697706587876,10883189650,990573229761788,105,1404⟩,
 ⟨[s6,s12,s1],5,7,8,10,1,2,1074256168864928,12931301950,1178605532891785,120,1376⟩,
 ⟨[s6,s12,s1],6,6,1,1,1,2,1264028031777208,15137693100,1386848565556102,134,1361⟩,
 ⟨[s14,s15,s1],2,14,8,10,1,1,761636078347585,10900604120,844535720849709,77,1475⟩,
 ⟨[s14,s15,s1],3,10,8,10,1,1,991449150942565,13648573800,1098939893605275,91,1418⟩
]
theorem nBatch_62_ok : nBatch_62.all NormalEntry.ok = true := by decide +kernel
def nBatch_63 : List NormalEntry := [
 ⟨[s14,s15,s1],4,9,8,10,1,1,1296995710803872,17133543220,1433678485861126,105,1404⟩,
 ⟨[s14,s15,s1],5,7,8,10,1,1,1538049167987630,20372846060,1702366183355190,120,1376⟩,
 ⟨[s14,s15,s1],6,6,8,10,1,1,1810721357195679,23857815480,2004209097893443,134,1361⟩,
 ⟨[s6,s15,s1],2,14,8,10,1,2,510848789851714,6945243900,563722823264412,77,1475⟩,
 ⟨[s6,s15,s1],3,10,8,10,1,2,669578125317756,8676798500,737961171675291,91,1418⟩,
 ⟨[s6,s15,s1],4,9,8,10,1,2,881443210284949,10883189650,968318733458861,105,1404⟩,
 ⟨[s6,s15,s1],5,7,8,10,1,2,1045073974969375,12931301950,1149423338996232,120,1376⟩,
 ⟨[s6,s15,s1],6,6,8,10,1,2,1229636325163462,15137693100,1352456858942356,134,1361⟩,
 ⟨[s11,s12,s15,s1],2,14,8,10,1,1,566298130137022,8167983040,628450482125522,77,1475⟩,
 ⟨[s11,s12,s15,s1],3,10,8,10,1,1,743693515795416,10216849600,824189037591398,91,1418⟩,
 ⟨[s11,s12,s15,s1],4,9,8,10,1,1,978822302197228,12820750240,1081136731060930,105,1404⟩,
 ⟨[s11,s12,s15,s1],5,7,8,10,1,1,1163192402377976,15239639520,1286143011216400,120,1376⟩,
 ⟨[s11,s12,s15,s1],6,6,8,10,1,1,1369976946900164,17843540160,1514725155741968,134,1361⟩,
 ⟨[s6,s12,s15,s1],2,14,8,10,1,2,502723526932468,6945243900,555597560345166,77,1475⟩,
 ⟨[s6,s12,s15,s1],3,10,8,10,1,2,661999223250643,8676798500,730382269608178,91,1418⟩,
 ⟨[s6,s12,s15,s1],4,9,8,10,1,2,873024573074799,10883189650,959900096248711,105,1404⟩,
 ⟨[s6,s12,s15,s1],5,7,8,10,1,2,1037283547953926,12931301950,1141632911980783,120,1376⟩,
 ⟨[s6,s12,s15,s1],6,6,8,10,1,2,1221893731182059,15137693100,1344714264960953,134,1361⟩,
 ⟨[s6,s12,s15,s1,s8],2,14,8,10,1,2,943044405758764,13399136880,995924893064442,40,517⟩,
 ⟨[s6,s12,s15,s1,s8],3,10,8,10,1,2,1117957151376250,15071047520,1186346591982805,47,487⟩,
 ⟨[s6,s12,s15,s1,s8],4,9,8,10,1,2,1420315823335044,18114137560,1507198577456866,54,480⟩,
 ⟨[s6,s12,s15,s1,s8],5,7,8,10,1,2,1613007632681778,20700167800,1717364765574485,62,465⟩,
 ⟨[s6,s12,s15,s1,s8],6,6,8,10,1,2,1854376292126212,23743257840,1977205431469846,69,458⟩,
 ⟨[s6,s12,s15,s1,s7],2,14,8,10,1,2,943044405758764,13399136880,995924893064442,40,517⟩,
 ⟨[s6,s12,s15,s1,s7],3,10,8,10,1,2,1117957151376250,15071047520,1186346591982805,47,487⟩,
 ⟨[s6,s12,s15,s1,s7],4,9,8,10,1,2,1420315823335044,18114137560,1507198577456866,54,480⟩,
 ⟨[s6,s12,s15,s1,s7],5,7,8,10,1,2,1613007632681778,20700167800,1717364765574485,62,465⟩,
 ⟨[s6,s12,s15,s1,s7],6,6,8,10,1,2,1854376292126212,23743257840,1977205431469846,69,458⟩,
 ⟨[s17,s2],2,14,8,10,1,1,14400915449349414,59520235040,14853400652053526,60,1120⟩,
 ⟨[s17,s2],3,10,8,10,1,1,18167295672920287,74328829600,18752300055624778,71,1076⟩,
 ⟨[s17,s2],4,9,8,10,1,1,23340587415778394,93215112240,24083675010788112,82,1064⟩,
 ⟨[s17,s2],5,7,8,10,1,1,27447917243738031,110742165520,28340542558945108,93,1042⟩
]
theorem nBatch_63_ok : nBatch_63.all NormalEntry.ok = true := by decide +kernel
def nBatch_64 : List NormalEntry := [
 ⟨[s17,s2],6,6,8,10,1,1,32081626811920625,129628448160,33132314032368589,104,1031⟩,
 ⟨[s6,s2],2,14,6,10,0,1,1050886113850540,6945243900,1103760147263238,60,1120⟩,
 ⟨[s6,s2],3,10,6,10,0,1,1327604900453422,8676798500,1395987946810957,71,1076⟩,
 ⟨[s6,s2],4,9,6,10,0,1,1736787210190667,10883189650,1823662733364579,82,1064⟩,
 ⟨[s6,s2],5,7,8,10,0,1,2024132326258630,12931301950,2128481690285487,93,1042⟩,
 ⟨[s6,s2],6,6,8,10,0,1,2363266139705752,15137693100,2486086673484646,104,1031⟩,
 ⟨[s11,s12,s2],2,14,6,10,1,2,690389386333597,8167983040,752541738322097,60,1120⟩,
 ⟨[s11,s12,s2],3,10,8,10,1,2,883865492737162,10216849600,964361014533144,71,1076⟩,
 ⟨[s11,s12,s2],4,9,8,10,1,2,1154720960624167,12820750240,1257035389487869,82,1064⟩,
 ⟨[s11,s12,s2],5,7,8,10,1,2,1356726709468797,15239639520,1479677318307221,93,1042⟩,
 ⟨[s11,s12,s2],6,6,8,10,1,2,1588841009464760,17843540160,1733589218306564,104,1031⟩,
 ⟨[s6,s12,s2],2,14,8,10,1,2,628961875667301,6945243900,681835909079999,60,1120⟩,
 ⟨[s6,s12,s2],3,10,8,10,1,2,805995953170001,8676798500,874378999527536,71,1076⟩,
 ⟨[s6,s12,s2],4,9,6,10,1,2,1055006706441769,10883189650,1141882229615681,82,1064⟩,
 ⟨[s6,s12,s2],5,7,8,10,1,2,1238973744189295,12931301950,1343323108216152,93,1042⟩,
 ⟨[s6,s12,s2],6,6,8,10,1,2,1451062384262573,15137693100,1573882918041467,104,1031⟩,
 ⟨[s14,s15,s2],2,14,8,10,1,1,768880621240459,10900604120,851780263742583,60,1120⟩,
 ⟨[s14,s15,s2],3,10,8,10,1,1,988478873226169,13648573800,1095969615888879,71,1076⟩,
 ⟨[s14,s15,s2],4,9,8,10,1,1,1287457052203929,17133543220,1424139827261183,82,1064⟩,
 ⟨[s14,s15,s2],5,7,8,10,1,1,1518991501477049,20372846060,1683308516844609,93,1042⟩,
 ⟨[s14,s15,s2],6,6,8,10,1,1,1784918982333233,23857815480,1978406723030997,104,1031⟩,
 ⟨[s6,s15,s2],2,14,8,10,1,2,520094142941960,6945243900,572968176354658,60,1120⟩,
 ⟨[s6,s15,s2],3,10,8,10,1,2,669101781094019,8676798500,737484827451554,71,1076⟩,
 ⟨[s6,s15,s2],4,9,8,10,1,2,875043447823420,10883189650,961918970997332,82,1064⟩,
 ⟨[s6,s15,s2],5,7,8,10,1,2,1029714657775533,12931301950,1134064021802390,93,1042⟩,
 ⟨[s6,s15,s2],6,6,8,10,1,2,1206687474865504,15137693100,1329508008644398,104,1031⟩,
 ⟨[s11,s12,s15,s2],2,14,8,10,1,1,574925314594182,8167983040,637077666582682,60,1120⟩,
 ⟨[s11,s12,s15,s2],3,10,8,10,1,1,742445605545721,10216849600,822941127341703,71,1076⟩,
 ⟨[s11,s12,s15,s2],4,9,8,10,1,1,971451092835272,12820750240,1073765521698974,82,1064⟩,
 ⟨[s11,s12,s15,s2],5,7,8,10,1,1,1146687659471659,15239639520,1269638268310083,93,1042⟩,
 ⟨[s11,s12,s15,s2],6,6,8,10,1,1,1345692511243118,17843540160,1490440720084922,104,1031⟩,
 ⟨[s6,s12,s15,s2],2,14,8,10,1,2,511968880022715,6945243900,564842913435413,60,1120⟩
]
theorem nBatch_64_ok : nBatch_64.all NormalEntry.ok = true := by decide +kernel
def nBatch_65 : List NormalEntry := [
 ⟨[s6,s12,s15,s2],3,10,8,10,1,2,661522879026905,8676798500,729905925384440,71,1076⟩,
 ⟨[s6,s12,s15,s2],4,9,8,10,1,2,866624810613271,10883189650,953500333787183,82,1064⟩,
 ⟨[s6,s12,s15,s2],5,7,8,10,1,2,1021924230760083,12931301950,1126273594786940,93,1042⟩,
 ⟨[s6,s12,s15,s2],6,6,8,10,1,2,1198944880884102,15137693100,1321765414662996,104,1031⟩,
 ⟨[s6,s12,s15,s2,s7],2,14,8,10,1,2,847628098648331,13399136880,900508585954009,40,517⟩,
 ⟨[s6,s12,s15,s2,s7],3,10,8,10,1,2,1008293738147320,15071047520,1076683178753875,47,487⟩,
 ⟨[s6,s12,s15,s2,s7],4,9,8,10,1,2,1282481752979722,18114137560,1369364507101544,54,480⟩,
 ⟨[s6,s12,s15,s2,s7],5,7,8,10,1,2,1458958389817232,20700167800,1563315522709939,62,465⟩,
 ⟨[s6,s12,s15,s2,s7],6,6,8,10,1,2,1678799848501376,23743257840,1801628987845010,69,458⟩,
 ⟨[s0,s1,s2],2,14,8,10,1,1,1855525207927543,20251610120,2009442124229497,60,1120⟩,
 ⟨[s0,s1,s2],3,10,8,10,1,1,2373649200069534,25374663800,2573389950474987,71,1076⟩,
 ⟨[s0,s1,s2],4,9,8,10,1,1,3070390995673687,31862104220,3324449940495715,82,1064⟩,
 ⟨[s0,s1,s2],5,7,8,10,1,1,3627209153860291,37894749060,3932730691654950,93,1042⟩,
 ⟨[s0,s1,s2],6,6,8,10,1,1,4251477287223124,44382189480,4611295712370018,104,1031⟩,
 ⟨[s6,s1,s2],2,14,8,10,0,1,532112107849797,6945243900,584986141262495,60,1120⟩,
 ⟨[s6,s1,s2],3,10,1,1,0,1,688922835343668,8676798500,757305881701203,71,1076⟩,
 ⟨[s6,s1,s2],4,9,1,1,0,1,908498054230949,10883189650,995373577404861,82,1064⟩,
 ⟨[s6,s1,s2],5,7,1,1,0,1,1069119486286890,12931301950,1173468850313747,93,1042⟩,
 ⟨[s6,s1,s2],6,6,1,1,0,1,1254837580714234,15137693100,1377658114493128,104,1031⟩,
 ⟨[s11,s12,s1,s2],2,14,8,10,1,2,539936793542645,8167983040,602089145531145,60,1120⟩,
 ⟨[s11,s12,s1,s2],3,10,8,10,1,2,701737971118270,10216849600,782233492914252,71,1076⟩,
 ⟨[s11,s12,s1,s2],4,9,8,10,1,2,919557230162018,12820750240,1021871659025720,82,1064⟩,
 ⟨[s11,s12,s1,s2],5,7,8,10,1,2,1088286136410744,15239639520,1211236745249168,93,1042⟩,
 ⟨[s11,s12,s1,s2],6,6,1,1,1,2,1275783361824346,17843540160,1420531570666150,104,1031⟩,
 ⟨[s6,s12,s1,s2],2,14,8,10,1,2,476675447111801,6945243900,529549480524499,60,1120⟩,
 ⟨[s6,s12,s1,s2],3,10,8,10,1,2,621581861667315,8676798500,689964908024850,71,1076⟩,
 ⟨[s6,s12,s1,s2],4,9,8,10,1,2,816970952417132,10883189650,903846475591044,82,1064⟩,
 ⟨[s6,s12,s1,s2],5,7,8,10,1,2,967140687496451,12931301950,1071490051523308,93,1042⟩,
 ⟨[s6,s12,s1,s2],6,6,1,1,1,2,1135084083070240,15137693100,1257904616849134,104,1031⟩,
 ⟨[s6,s12,s1,s2,s7],2,14,8,10,1,2,812334665737417,13399136880,865215153043095,40,517⟩,
 ⟨[s6,s12,s1,s2,s7],3,10,8,10,1,2,968352720787730,15071047520,1036742161394285,47,487⟩,
 ⟨[s6,s12,s1,s2,s7],4,9,8,10,1,2,1232827894783583,18114137560,1319710648905405,54,480⟩
]
theorem nBatch_65_ok : nBatch_65.all NormalEntry.ok = true := by decide +kernel
def nBatch_66 : List NormalEntry := [
 ⟨[s6,s12,s1,s2,s7],5,7,8,10,1,2,1404174846553600,20700167800,1508531979446307,62,465⟩,
 ⟨[s6,s12,s1,s2,s7],6,6,1,1,1,2,1614939050687515,23743257840,1737768190031149,69,458⟩,
 ⟨[s14,s15,s1,s2],2,14,8,10,1,1,719553263672751,10900604120,802452906174875,60,1120⟩,
 ⟨[s14,s15,s1,s2],3,10,8,10,1,1,928763117595116,13648573800,1036253860257826,71,1076⟩,
 ⟨[s14,s15,s1,s2],4,9,8,10,1,1,1210268956633128,17133543220,1346951731690382,82,1064⟩,
 ⟨[s14,s15,s1,s2],5,7,8,10,1,1,1430933686619153,20372846060,1595250701986713,93,1042⟩,
 ⟨[s14,s15,s1,s2],6,6,8,10,1,1,1681781970343282,23857815480,1875269711041046,104,1031⟩,
 ⟨[s6,s15,s1,s2],2,14,8,10,1,2,468765975176880,6945243900,521640008589578,60,1120⟩,
 ⟨[s6,s15,s1,s2],3,10,8,10,1,2,606892091970307,8676798500,675275138327842,71,1076⟩,
 ⟨[s6,s15,s1,s2],4,9,8,10,1,2,794716456114205,10883189650,881591979288117,82,1064⟩,
 ⟨[s6,s15,s1,s2],5,7,8,10,1,2,937958493600898,12931301950,1042307857627755,93,1042⟩,
 ⟨[s6,s15,s1,s2],6,6,8,10,1,2,1100692376456493,15137693100,1223512910235387,104,1031⟩,
 ⟨[s6,s15,s1,s2,s7],2,14,8,10,1,2,804425193802496,13399136880,857305681108174,40,517⟩,
 ⟨[s6,s15,s1,s2,s7],3,10,8,10,1,2,953662951090721,15071047520,1022052391697276,47,487⟩,
 ⟨[s6,s15,s1,s2,s7],4,9,8,10,1,2,1210573398480656,18114137560,1297456152602478,54,480⟩,
 ⟨[s6,s15,s1,s2,s7],5,7,8,10,1,2,1374992652658047,20700167800,1479349785550754,62,465⟩,
 ⟨[s6,s15,s1,s2,s7],6,6,8,10,1,2,1580547344073768,23743257840,1703376483417402,69,458⟩,
 ⟨[s11,s12,s15,s1,s2],2,14,8,10,1,1,524215315462188,8167983040,586367667450688,60,1120⟩,
 ⟨[s11,s12,s15,s1,s2],3,10,8,10,1,1,681007482447966,10216849600,761503004243948,71,1076⟩,
 ⟨[s11,s12,s15,s1,s2],4,9,8,10,1,1,892095548026484,12820750240,994409976890186,82,1064⟩,
 ⟨[s11,s12,s15,s1,s2],5,7,8,10,1,1,1056076921009498,15239639520,1179027529847922,93,1042⟩,
 ⟨[s11,s12,s15,s1,s2],6,6,8,10,1,1,1241032998193196,17843540160,1385781207035000,104,1031⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,14,8,10,1,1,859874534087805,15768572704,922034486665969,40,517⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,10,8,10,1,1,1027778341568381,17750290912,1108281396805675,47,487⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,9,8,10,1,1,1307952490392935,21341800432,1410275440306829,54,480⟩,
 ⟨[s11,s12,s15,s1,s2,s8],5,7,8,10,1,1,1493111080066647,24396712848,1616070845978399,62,465⟩,
 ⟨[s11,s12,s15,s1,s2,s8],6,6,8,10,1,1,1720887965810471,27988222368,1865646319334483,69,458⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,14,8,10,1,1,859874534087805,15768572704,922034486665969,40,517⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,10,8,10,1,1,1027778341568381,17750290912,1108281396805675,47,487⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,9,8,10,1,1,1307952490392935,21341800432,1410275440306829,54,480⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,7,8,10,1,1,1493111080066647,24396712848,1616070845978399,62,465⟩,
 ⟨[s11,s12,s15,s1,s2,s7],6,6,8,10,1,1,1720887965810471,27988222368,1865646319334483,69,458⟩
]
theorem nBatch_66_ok : nBatch_66.all NormalEntry.ok = true := by decide +kernel
def nBatch_67 : List NormalEntry := [
 ⟨[s6,s18,s19,s20,s21,s22],4,14,6,10,0,1,8122763994557911,25113510420,8214682215282483,267,6434⟩,
 ⟨[s6,s23,s24,s25,s26,s27,s28],4,15,6,10,0,1,8873676817881355,34955338955,8966610573880440,237,5016⟩,
 ⟨[s6,s29,s30,s31,s32,s33,s34,s35],5,9,1,1,0,1,4173886186486904,31675290435,4280274204219938,196,2297⟩,
 ⟨[s36,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3917980709502089,51439362260,4082586606858475,207,1439⟩,
 ⟨[s6,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,0,1,3618621189666221,39066696760,3743494084992203,207,1439⟩,
 ⟨[s45,s46,s47,s48,s49,s50],2,41,6,10,1,4,10187556319743911,52288695303,10473790182475896,308,4268⟩,
 ⟨[s6,s46,s47,s48,s49,s50],2,41,6,10,0,1,6328405378162853,18258422830,6408214331501015,308,4268⟩,
 ⟨[s6,s16],2,44,6,10,0,1,4464941140116647,12055960840,4547735402853545,121,3912⟩,
 ⟨[s51,s52,s53,s54,s55,s56],2,51,6,10,1,4,2432834342718731,16715886472,2543136423951073,140,1975⟩,
 ⟨[s51,s52,s53,s54,s55,s56,s57],2,51,6,10,1,4,2894508090082201,18949109152,3004812404537223,131,1866⟩,
 ⟨[s6,s52,s53,s54,s55,s56,s57],2,51,6,10,0,1,2782442406172913,18967433810,2872223774724475,131,1866⟩,
 ⟨[s51,s52,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,1,4,4907639369223669,30246436641,5017954981006180,120,1717⟩,
 ⟨[s6,s52,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,0,1,4795573685314382,34271111445,4885370357543579,120,1717⟩,
 ⟨[s60,s61,s62,s63,s64,s65],2,54,6,10,1,4,2547998487009377,16329764896,2658568651090909,140,2009⟩,
 ⟨[s60,s61,s62,s63,s64,s65,s66],2,54,6,10,1,4,3042926638591911,18285357886,3153498758266433,131,1897⟩,
 ⟨[s6,s61,s62,s63,s64,s65,s66],2,54,6,10,0,1,2965293613176291,19804968740,3058067331123509,131,1897⟩,
 ⟨[s60,s61,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,1,4,5144000770434095,27336598344,5254581941349075,120,1739⟩,
 ⟨[s6,s61,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,0,1,5066367745018475,35088069690,5159156746066643,120,1739⟩,
 ⟨[s6,s69,s70,s71,s72],3,26,6,10,0,1,14151430598917759,28482428820,14235856363435374,632,11860⟩,
 ⟨[s6,s73,s74,s75,s76],3,27,6,10,0,1,10431671234274314,18766161210,10517088714557429,675,10805⟩,
 ⟨[s6,s77,s78,s79,s80],3,28,6,10,0,1,8699537671328142,16318523390,8785954136006547,545,8731⟩,
 ⟨[s6,s81,s82,s83,s84,s85],3,30,6,10,0,1,11425876211979207,24361652640,11514303583853082,458,6481⟩,
 ⟨[s86,s87,s88,s89,s90,s91],3,31,6,10,1,4,11972885031747541,58772118573,12300301279805139,363,4565⟩,
 ⟨[s6,s87,s88,s89,s90,s91],3,31,6,10,0,1,6887785589220135,17323316530,6977207354791010,363,4565⟩,
 ⟨[s92,s93,s94,s95,s96,s97],3,32,6,10,1,4,9516582245526608,50339121112,9818521726455108,308,3991⟩,
 ⟨[s6,s93,s94,s95,s96,s97,s98],3,32,6,10,0,1,7649859840502404,25586046880,7740291300836739,308,3797⟩,
 ⟨[s99,s100,s101,s102,s103,s104],3,34,6,10,1,4,7891979137699792,44330836956,8149551302355960,308,3590⟩,
 ⟨[s99,s100,s101,s102,s103,s104,s105],3,34,6,10,1,4,9480990122862248,59925861024,9738577882542484,261,3440⟩,
 ⟨[s6,s100,s101,s102,s103,s104,s105],3,34,6,10,0,1,6717302819396140,23499157020,6809735056906835,261,3440⟩,
 ⟨[s106,s107,s108,s109,s110,s111],3,39,6,10,1,4,6185738917784020,37562007540,6428044194018218,231,2943⟩,
 ⟨[s6,s107,s108,s109,s110,s111],3,39,6,10,0,1,4040706004295434,16991377350,4138138894192009,231,2943⟩,
 ⟨[s112,s113,s114,s115,s116,s117,s118],3,42,6,10,0,1,3550509402319081,24644256042,3700716889947684,155,1902⟩
]
theorem nBatch_67_ok : nBatch_67.all NormalEntry.ok = true := by decide +kernel
def nBatch_68 : List NormalEntry := [
 ⟨[s6,s113,s114,s115,s116,s117,s118],3,42,6,10,0,1,3067891337132754,18819499020,3168330351250329,155,1902⟩,
 ⟨[s112,s113,s114,s115,s116,s117,s118,s119],3,42,6,10,0,1,4378090372852681,29025828426,4528302242053668,149,1853⟩,
 ⟨[s6,s113,s114,s115,s116,s117,s118,s119],3,42,6,10,0,1,3895472307666354,23353530060,3995915855814969,149,1853⟩,
 ⟨[s120,s121,s122,s123,s124,s125,s126],3,44,6,10,1,2,3209835147369735,22922322396,3353857602937566,155,1786⟩,
 ⟨[s6,s121,s122,s123,s124,s125,s126],3,44,6,10,0,1,2841765076175532,19377855640,2944207512715947,155,1786⟩,
 ⟨[s120,s121,s122,s123,s124,s125,s126,s127,s128],3,44,6,10,1,2,5334432381020756,37510857743,5478469425123934,141,1655⟩,
 ⟨[s6,s121,s122,s123,s124,s125,s126,s127,s128],3,44,6,10,0,1,4966362309826553,35064918130,5068820433429458,141,1655⟩,
 ⟨[s129,s130,s131,s132,s133,s134,s135],3,48,6,10,1,2,3450814055199759,23670663792,3600477239043692,155,1830⟩,
 ⟨[s6,s130,s131,s132,s133,s134,s135],3,48,6,10,0,1,3087087040436795,20494568880,3193536321822890,155,1830⟩,
 ⟨[s129,s130,s131,s132,s133,s134,s135,s136,s137],3,48,6,10,1,2,5682825106496322,36682667094,5832501302343557,141,1686⟩,
 ⟨[s6,s130,s131,s132,s133,s134,s135,s136,s137],3,48,6,10,0,1,5319098091733358,36070655070,5425562949205643,141,1686⟩,
 ⟨[s138,s139,s140,s141,s142,s143,s144],3,52,6,10,0,1,3358517219976696,19239875184,3477830451956207,155,1861⟩,
 ⟨[s6,s139,s140,s141,s142,s143,s144],3,52,6,10,0,1,3320596195912153,21611282120,3431052322143928,155,1861⟩,
 ⟨[s138,s139,s140,s141,s142,s143,s144,s145,s146],3,52,6,10,0,1,5657899287057909,28519036032,5777221798198268,141,1708⟩,
 ⟨[s6,s139,s140,s141,s142,s143,s144,s145,s146],3,52,6,10,0,1,5619978262993367,36746337500,5730449524280522,141,1708⟩,
 ⟨[s6,s147,s148,s149,s150,s151,s152],4,19,6,10,0,1,9290390905429756,35236347570,9387347716221368,237,4879⟩,
 ⟨[s153,s154,s155,s156,s157,s158],4,25,8,10,1,2,9910562272107165,61231960081,10259986916033155,267,4206⟩,
 ⟨[s6,s154,s155,s156,s157,s158,s159],4,25,6,10,0,1,8058737889743711,30585560190,8161724210423811,237,4059⟩,
 ⟨[s160,s161,s162,s163,s164,s165],4,30,8,10,1,2,6318645397161394,39589374600,6574446464635653,211,3123⟩,
 ⟨[s6,s161,s162,s163,s164,s165],4,30,6,10,0,1,4160736273032881,17072039500,4268737547422181,211,3123⟩,
 ⟨[s6,s161,s162,s163,s164,s165,s166],4,30,6,10,0,1,5448690174589365,22436628430,5556696813567595,211,2934⟩,
 ⟨[s167,s168,s169,s170,s171,s172],4,33,6,10,1,4,4036419676228242,28202218344,4229374823682428,190,2278⟩,
 ⟨[s6,s168,s169,s170,s171,s172],4,33,6,10,0,1,3076038641083751,16576092280,3187056499863765,190,2278⟩,
 ⟨[s6,s168,s169,s170,s171,s172,s173],4,33,6,10,0,1,3561527032813822,18671564230,3672546987065786,179,2196⟩,
 ⟨[s167,s168,s169,s170,s171,s172],4,36,6,10,1,4,4355982176661896,29449959648,4555650297166408,190,2354⟩,
 ⟨[s6,s168,s169,s170,s171,s172],4,36,6,10,0,1,3326929174930978,17223129760,3440964761086406,190,2354⟩,
 ⟨[s167,s168,s169,s170,s171,s172],4,37,6,10,1,4,4463979301547991,29865873416,4665885079735945,190,2380⟩,
 ⟨[s174,s175,s176,s177,s178,s179,s180],4,43,6,10,1,2,3715923913470807,26493555357,3872565853185483,179,1832⟩,
 ⟨[s6,s175,s176,s177,s178,s179,s180],4,43,6,10,0,1,3358589655568584,21463347330,3479669336063428,179,1832⟩,
 ⟨[s174,s175,s176,s177,s178,s179,s180,s181,s182],4,43,6,10,1,2,6349679039194752,47469560385,6506341954914456,163,1702⟩,
 ⟨[s6,s175,s176,s177,s178,s179,s180,s181,s182],4,43,6,10,0,1,5992344781292528,39393889715,6113442392329757,163,1702⟩,
 ⟨[s183,s184,s185,s186,s187,s188,s189],4,50,6,10,0,1,3737299663454478,20908240900,3868776636137414,179,1852⟩
]
theorem nBatch_68_ok : nBatch_68.all NormalEntry.ok = true := by decide +kernel
def nBatch_69 : List NormalEntry := [
 ⟨[s6,s184,s185,s186,s187,s188,s189],4,50,6,10,0,1,3707861104363865,23417595500,3835982593228725,179,1852⟩,
 ⟨[s183,s184,s185,s186,s187,s188,s189,s190,s191],4,50,6,10,0,1,6334908014915229,31757411822,6466395836769087,163,1702⟩,
 ⟨[s6,s16,s3],4,50,6,10,0,1,9281098740186628,21228221500,9409218039677488,107,1387⟩,
 ⟨[s192,s29,s30,s31,s32,s33],5,12,8,10,1,2,4091433136950929,34499341712,4352219228545550,216,2546⟩,
 ⟨[s6,s29,s30,s31,s32,s33,s34,s35],5,12,1,1,0,1,4742722589858471,33294857130,4852142091734738,196,2366⟩,
 ⟨[s193,s194,s195,s196,s197,s198,s199],5,16,8,10,1,2,4240837105461791,37062658248,4471425127412640,203,2206⟩,
 ⟨[s6,s194,s195,s196,s197,s198,s199,s200],5,16,8,10,0,1,4475863322388091,30783739730,4589320132582342,196,2145⟩,
 ⟨[s193,s194,s195,s196,s197,s198],5,24,8,10,1,2,4640135904799025,34370672352,4883914569156618,216,2516⟩,
 ⟨[s6,s194,s195,s196,s197,s198],5,24,8,10,0,1,3323550403818606,16999649840,3445073068793735,216,2516⟩,
 ⟨[s201,s202,s203,s204,s205,s206,s207],5,29,6,10,1,4,3627284980068002,26573720448,3798462679143079,203,1838⟩,
 ⟨[s6,s202,s203,s204,s205,s206,s207],5,29,8,10,1,4,3167323364120053,19919520990,3293898723260562,203,1838⟩,
 ⟨[s6,s202,s203,s204,s205,s206,s207,s208],5,29,8,10,1,4,4250212269675409,26256224630,4376793965519558,196,1782⟩,
 ⟨[s209,s210,s211,s212,s213,s214,s215],5,34,6,10,1,4,3538259311612652,23764824424,3690534835693373,203,1745⟩,
 ⟨[s6,s210,s211,s212,s213,s214,s215],5,34,6,10,0,1,3307500795307743,21315412540,3439127324634032,203,1745⟩,
 ⟨[s209,s210,s211,s212,s213,s214,s215,s216,s217],5,34,6,10,1,4,6208797569338864,44735602438,6361094064197599,185,1623⟩,
 ⟨[s6,s210,s211,s212,s213,s214,s215,s216,s217],5,34,6,10,0,1,5978039053033955,40784110300,6109685051058004,185,1623⟩,
 ⟨[s218,s219,s220,s221,s222,s223,s224],5,42,6,10,0,1,3849895905017076,22705023908,3994845000568521,203,1782⟩,
 ⟨[s6,s225,s226,s5],5,42,6,10,0,1,6086199997793992,21709764860,6225906560343369,119,1393⟩,
 ⟨[s227,s228,s229,s230,s231,s232,s233],6,24,8,10,1,2,3844538719708838,27084019176,4029055151295796,227,1866⟩,
 ⟨[s6,s228,s229,s230,s231,s232,s233],6,24,8,10,0,1,3419507393016770,20888299440,3560589570292856,227,1866⟩,
 ⟨[s234,s235,s236,s237,s238,s239],2,64,6,10,0,1,3193756392185307,18343294848,3318855726288289,140,2233⟩,
 ⟨[s234,s235,s236,s237,s238,s239,s240],2,64,6,10,0,1,3846275688723364,20469187968,3971377148719466,131,2107⟩,
 ⟨[s6,s235,s236,s237,s238,s239,s240],2,64,6,10,0,1,3743140622217438,22596751840,3845888838150176,131,2107⟩,
 ⟨[s234,s235,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,0,1,6558453118977846,29610681216,6683563720467196,120,1928⟩,
 ⟨[s6,s235,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,0,1,6455318052471920,40072010080,6558083743662898,120,1928⟩,
 ⟨[s243,s244,s245,s246,s247,s248],3,62,6,10,0,1,3573602078504369,19067276976,3705793127591704,165,2184⟩,
 ⟨[s243,s244,s245,s246,s247,s248,s249],3,62,6,10,0,1,4174111398312134,21121561416,4306304501683909,155,2061⟩,
 ⟨[s6,s244,s245,s246,s247,s248,s249],3,62,6,10,0,1,4133716162480987,24403065220,4254189400826962,155,2061⟩,
 ⟨[s243,s244,s245,s246,s247,s248,s249,s250,s251],3,62,6,10,0,1,7053993434462013,29955132192,7186195371404564,141,1886⟩,
 ⟨[s6,s244,s245,s246,s247,s248,s249,s250,s251],3,62,6,10,0,1,7013598198630866,41332221640,7134088366133261,141,1886⟩,
 ⟨[s252,s253,s254,s255,s256,s257,s258],4,58,6,10,0,1,4274058227421740,21174326256,4409848015998436,179,1966⟩,
 ⟨[s252,s253,s254,s255,s256,s257,s258,s259,s260],4,58,6,10,0,1,7153151977463663,29389420272,7288949981134375,163,1800⟩
]
theorem nBatch_69_ok : nBatch_69.all NormalEntry.ok = true := by decide +kernel
def nBatch_70 : List NormalEntry := [
 ⟨[s6,s16,s3],4,58,6,10,0,1,10710754167531172,23111348140,10846920897716496,107,1502⟩,
 ⟨[s261,s262,s263,s264,s265,s266,s267],5,47,6,10,0,1,3907059469543120,20582985504,4041438139096029,203,1759⟩,
 ⟨[s6,s225,s226,s5],5,47,6,10,0,1,6745680060454112,22886719010,6890437574251869,119,1463⟩,
 ⟨[s6,s268,s269,s270,s271,s272,s273],6,27,6,10,0,1,3075837560349828,21725834370,3219963223975986,227,1527⟩,
 ⟨[s6,s268,s269,s270,s271,s272,s273,s274,s275],6,27,6,10,0,1,5179120863250968,38369632425,5323263170675181,207,1412⟩,
 ⟨[s6,s16,s8],2,44,6,10,0,1,7565490042562201,27110930880,7648299360269139,40,736⟩,
 ⟨[s6,s16,s8],2,48,6,10,0,1,8325010262013697,28939170080,8411810090440803,40,766⟩,
 ⟨[s6,s16,s8],2,51,6,10,0,1,8910463640240757,30310349480,9000256351707989,40,788⟩,
 ⟨[s6,s8],3,25,6,10,0,1,12534823845704134,21926944520,12618241622704339,47,597⟩,
 ⟨[s6,s8],3,30,6,10,0,1,14826204483394108,24212243520,14914631705858863,47,634⟩,
 ⟨[s6,s8],3,31,6,10,0,1,15297681235845783,24669303320,15387110347403448,47,641⟩,
 ⟨[s6,s8],3,32,6,10,0,1,15773557087165418,25126363120,15863988087815993,47,648⟩,
 ⟨[s6,s8],3,34,6,10,0,1,16738508578406687,26040482720,16830943357243082,47,663⟩,
 ⟨[s6,s8],3,39,6,10,0,1,19227886954831661,28325781720,19325331179132606,47,700⟩,
 ⟨[s6,s16,s8],3,42,6,10,0,1,9560535921258245,29696961120,9660985812837920,47,722⟩,
 ⟨[s6,s16,s8],3,44,6,10,0,1,10005766203366355,30611080720,10108219873131850,47,736⟩,
 ⟨[s6,s16,s8],3,48,6,10,0,1,10914299711177143,32439319920,11020760937314278,47,766⟩,
 ⟨[s6,s16,s8],3,52,6,10,0,1,11846929546263038,34267559120,11957398328771813,47,795⟩,
 ⟨[s6,s16,s8],5,29,6,10,0,1,10576323696961478,30755483400,10702909892064397,62,626⟩,
 ⟨[s6,s16,s8],2,64,6,10,0,1,11604057741622186,36252126880,11706819612929964,40,883⟩,
 ⟨[s6,s16,s8],3,62,6,10,0,1,14283928150433610,38838157120,14404415823871485,47,868⟩,
 ⟨[s6,s3,s8],4,58,6,10,0,1,16030588914263717,40510067760,16166773043168661,54,839⟩,
 ⟨[s6,s16,s8],5,47,6,10,0,1,15788971038240454,38982559800,15933744647879001,62,758⟩,
 ⟨[s6,s16,s8],6,27,6,10,0,1,11834228172930297,33341513640,11978365452235725,69,612⟩,
 ⟨[s6,s16,s7],2,44,6,10,0,1,7565490042562201,27110930880,7648299360269139,40,736⟩,
 ⟨[s6,s16,s7],2,48,6,10,0,1,8325010262013697,28939170080,8411810090440803,40,766⟩,
 ⟨[s6,s16,s7],2,51,6,10,0,1,8910463640240757,30310349480,9000256351707989,40,788⟩,
 ⟨[s6,s7],3,30,6,10,0,1,14826204483394108,24212243520,14914631705858863,47,634⟩,
 ⟨[s6,s7],3,31,6,10,0,1,15297681235845783,24669303320,15387110347403448,47,641⟩,
 ⟨[s6,s7],3,32,6,10,0,1,15773557087165418,25126363120,15863988087815993,47,648⟩,
 ⟨[s6,s16,s7],3,42,6,10,0,1,9560535921258245,29696961120,9660985812837920,47,722⟩,
 ⟨[s6,s16,s7],3,44,6,10,0,1,10005766203366355,30611080720,10108219873131850,47,736⟩
]
theorem nBatch_70_ok : nBatch_70.all NormalEntry.ok = true := by decide +kernel
def nBatch_71 : List NormalEntry := [
 ⟨[s6,s16,s7],3,48,6,10,0,1,10914299711177143,32439319920,11020760937314278,47,766⟩,
 ⟨[s6,s16,s7],3,52,6,10,0,1,11846929546263038,34267559120,11957398328771813,47,795⟩,
 ⟨[s6,s16,s7],5,29,6,10,0,1,10576323696961478,30755483400,10702909892064397,62,626⟩,
 ⟨[s6,s16,s7],2,64,6,10,0,1,11604057741622186,36252126880,11706819612929964,40,883⟩,
 ⟨[s6,s16,s7],3,62,6,10,0,1,14283928150433610,38838157120,14404415823871485,47,868⟩,
 ⟨[s6,s3,s7],4,58,6,10,0,1,16030588914263717,40510067760,16166773043168661,54,839⟩,
 ⟨[s6,s16,s7],5,47,6,10,0,1,15788971038240454,38982559800,15933744647879001,62,758⟩,
 ⟨[s6,s16,s7],6,27,6,10,0,1,11834228172930297,33341513640,11978365452235725,69,612⟩,
 ⟨[s11,s12,s29,s30,s31,s32,s33,s34,s35],5,9,8,10,1,2,4067967395969048,37324139634,4193288127819390,196,2297⟩,
 ⟨[s11,s12,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3721502094299864,46044305888,3868635065244936,207,1439⟩,
 ⟨[s11,s12,s46,s47,s48,s49,s50],2,41,6,10,1,2,4592424835829861,21465913088,4685943831215455,221,4268⟩,
 ⟨[s11,s12,s16],2,44,6,10,1,2,2388640987714192,14145684224,2485636367922816,121,3912⟩,
 ⟨[s11,s12,s52,s53,s54,s55,s56,s57],2,51,6,10,1,2,2845921688200025,22285486016,2951053853331527,131,1866⟩,
 ⟨[s11,s12,s52,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,1,2,4859052967341494,40324016310,4964203171003290,120,1717⟩,
 ⟨[s11,s12,s61,s62,s63,s64,s65,s66],2,54,6,10,1,2,3031549768163836,23268289664,3140166621150880,131,1897⟩,
 ⟨[s11,s12,s61,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,1,2,5132623900006020,41289002820,5241258773706220,120,1739⟩,
 ⟨[s11,s12],3,30,6,10,1,2,2609083750490520,13917076800,2712892901117022,262,4809⟩,
 ⟨[s11,s12,s87,s88,s89,s90,s91],3,31,6,10,1,2,4689852200725998,20379681408,4794833310387274,262,4565⟩,
 ⟨[s11,s12,s93,s94,s95,s96,s97,s98],3,32,6,10,1,2,6350991668261956,30101370112,6457147996042102,262,3797⟩,
 ⟨[s11,s12,s100,s101,s102,s103,s104,s105],3,34,6,10,1,2,5664339365965342,27642131016,5772824227366724,261,3440⟩,
 ⟨[s11,s12,s107,s108,s109,s110,s111],3,39,6,10,1,2,3545768012414985,19974876960,3660072688713141,231,2943⟩,
 ⟨[s11,s12,s113,s114,s115,s116,s117,s118],3,42,6,10,1,2,2959088179188827,22125987072,3076891495887593,155,1902⟩,
 ⟨[s11,s12,s113,s114,s115,s116,s117,s118,s119],3,42,6,10,1,2,3786669149722427,27473462016,3904477813896137,149,1853⟩,
 ⟨[s11,s12,s121,s122,s123,s124,s125,s126],3,44,6,10,1,2,2923903428307085,22781189504,3044038393068615,155,1786⟩,
 ⟨[s11,s12,s121,s122,s123,s124,s125,s126,s127,s128],3,44,6,10,1,2,5048500661958105,41260945912,5168654106476043,141,1655⟩,
 ⟨[s11,s12,s130,s131,s132,s133,s134,s135],3,48,6,10,1,2,3176426323382382,24091594368,3301224584269440,155,1830⟩,
 ⟨[s11,s12,s16,s276],3,48,6,10,1,2,8313282276444298,37172085216,8438093617822204,116,1510⟩,
 ⟨[s11,s12,s16,s276],3,52,6,10,1,2,9065615876186809,39445000176,9195091476200339,116,1581⟩,
 ⟨[s11,s12],4,19,6,10,1,2,2599032565922696,14670863840,2713046423330338,302,4362⟩,
 ⟨[s11,s12,s154,s155,s156,s157,s158,s159],4,25,6,10,1,2,6868750425527526,35988306784,6989804147436316,237,4059⟩,
 ⟨[s11,s12,s161,s162,s163,s164,s165],4,30,6,10,1,2,3694941718299532,20084987200,3821828326103908,211,3123⟩,
 ⟨[s11,s12,s161,s162,s163,s164,s165,s166],4,30,6,10,1,2,4982895619856016,26400271708,5109788542944900,211,2934⟩
]
theorem nBatch_71_ok : nBatch_71.all NormalEntry.ok = true := by decide +kernel
def nBatch_72 : List NormalEntry := [
 ⟨[s11,s12,s168,s169,s170,s171,s172],4,33,6,10,1,2,2914248669102326,19495070608,3044643960519212,190,2278⟩,
 ⟨[s11,s12,s168,s169,s170,s171,s172,s173],4,33,6,10,1,2,3399737060832397,21966488128,3530134823666803,179,2196⟩,
 ⟨[s11,s12,s168,s169,s170,s171,s172],4,36,6,10,1,2,3134615277766805,20253199936,3268520600842121,190,2354⟩,
 ⟨[s11,s12,s16,s277],4,36,6,10,1,2,8350626907808768,40244661208,8484552222345356,163,1869⟩,
 ⟨[s11,s12,s175,s176,s177,s178,s179,s180],4,43,6,10,1,2,3449068699018419,25242500288,3591167316295325,179,1832⟩,
 ⟨[s11,s12,s175,s176,s177,s178,s179,s180,s181,s182],4,43,6,10,1,2,6082823824742363,46359678482,6224943559197463,163,1702⟩,
 ⟨[s11,s12,s16,s3],4,50,6,10,1,2,5265624617014895,24953542400,5415911250235151,107,1387⟩,
 ⟨[s11,s12,s29,s30,s31,s32,s33,s34,s35],5,12,8,10,1,2,4605964721354772,39222947592,4734809409780778,196,2366⟩,
 ⟨[s11,s12,s194,s195,s196,s197,s198,s199,s200],5,16,8,10,1,2,4402824805950190,36255260848,4536362603713060,196,2145⟩,
 ⟨[s11,s12,s194,s195,s196,s197,s198],5,24,6,10,1,2,3184336211020779,20009594624,3327249917164641,216,2516⟩,
 ⟨[s11,s12,s202,s203,s204,s205,s206,s207],5,29,8,10,1,2,3226631118988972,23444995264,3375418356812984,203,1838⟩,
 ⟨[s11,s12,s202,s203,s204,s205,s206,s207,s208],5,29,8,10,1,2,4309520024544327,30908455920,4458314725828995,196,1782⟩,
 ⟨[s11,s12,s210,s211,s212,s213,s214,s215],5,34,6,10,1,2,3403236857271777,25083001344,3557895829381379,203,1745⟩,
 ⟨[s11,s12,s210,s211,s212,s213,s214,s215,s216,s217],5,34,6,10,1,2,6073775114997989,48008349084,6228457012455331,185,1623⟩,
 ⟨[s11,s12,s225,s226,s5],5,42,6,10,1,2,4927721691255162,25534791296,5091773269201932,119,1393⟩,
 ⟨[s11,s12,s16],7,1,1,1,1,2,2506603385304623,19717108096,2668409772664815,231,2963⟩,
 ⟨[s11,s12,s235,s236,s237,s238,s239,s240],2,64,6,10,1,2,3796222347290158,26544301824,3916454826462342,131,2107⟩,
 ⟨[s11,s12,s235,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,1,2,6508399777544640,47154770688,6628652867185688,120,1928⟩,
 ⟨[s11,s12,s16,s3],4,58,6,10,1,2,6084034063798420,27161205504,6243680967426052,107,1502⟩,
 ⟨[s261,s262,s263,s264,s265,s266,s267],5,46,6,10,0,1,3813099359507572,20292073472,3945828571363197,203,1735⟩,
 ⟨[s261,s262,s263,s264,s265,s266,s267,s278,s279],5,46,6,10,0,1,6219821899277934,29207703174,6352560026763261,185,1592⟩,
 ⟨[s11,s12,s225,s226,s5],5,46,6,10,1,2,5335976881476923,26638622848,5504725640278853,119,1449⟩,
 ⟨[s280,s268,s269,s270,s271,s272,s273],6,26,6,10,0,1,3033629354775893,20427672130,3173990892629467,227,1503⟩,
 ⟨[s280,s268,s269,s270,s271,s272,s273,s274,s275],6,26,6,10,0,1,5052376955160058,35378734840,5192753444076342,207,1390⟩,
 ⟨[s11,s12,s16,s8],2,44,6,10,1,2,5489189890159746,31866485824,5586202991169970,40,736⟩,
 ⟨[s11,s12,s16,s8],2,48,6,10,1,2,6043461004770789,34012874240,6145121192238621,40,766⟩,
 ⟨[s11,s12,s16,s8],2,51,6,10,1,2,6470964227994829,35622665552,6576109730305867,40,788⟩,
 ⟨[s11,s12,s8],3,30,6,10,1,2,6214667621606300,28482232992,6318491337388994,47,634⟩,
 ⟨[s11,s12,s8],3,31,6,10,1,2,6408128559934074,29018830096,6513118308744038,47,641⟩,
 ⟨[s11,s12,s8],3,32,6,10,1,2,6603360164349782,29555427200,6709515946187016,47,648⟩,
 ⟨[s11,s12,s16,s8],3,44,6,10,1,2,7181068686138949,35994592448,7301216864303423,47,736⟩,
 ⟨[s11,s12,s16,s8],3,48,6,10,1,2,7840281751275089,38140980864,7965094061548643,47,766⟩
]
theorem nBatch_72_ok : nBatch_72.all NormalEntry.ok = true := by decide +kernel
def nBatch_73 : List NormalEntry := [
 ⟨[s11,s12,s8],4,30,6,10,1,2,7785233199108874,32610339616,7912132332265666,54,634⟩,
 ⟨[s11,s12,s10,s8],4,43,6,10,1,2,6929870016489507,39586101968,7071982977368093,54,729⟩,
 ⟨[s11,s12,s3,s8],4,50,6,10,1,2,7239790932091099,43342281696,7390095954050651,54,780⟩,
 ⟨[s11,s12,s8],5,16,6,10,1,2,5924138067666512,29226086784,6057668836255318,62,531⟩,
 ⟨[s11,s12,s13,s8],5,29,6,10,1,2,6291591911434168,36201849136,6440391906112052,62,626⟩,
 ⟨[s11,s12,s13,s8],5,34,6,10,1,2,7167338780979487,38884834656,7322011554922401,62,663⟩,
 ⟨[s11,s12,s5,s8],5,42,6,10,1,2,7558649231103430,43177611488,7722718451870392,62,722⟩,
 ⟨[s11,s12,s16,s8],7,1,1,1,1,2,3487562644296525,29433343472,3649378747892093,76,421⟩,
 ⟨[s11,s12,s16,s8],2,64,6,10,1,2,8440355584511279,42598427904,8560604117809543,40,883⟩,
 ⟨[s11,s12,s16,s8],3,62,6,10,1,2,10289127924696159,45653340320,10430264697351493,47,868⟩,
 ⟨[s11,s12,s3,s8],4,58,6,10,1,2,8505563817476238,47635058528,8665231194956894,54,839⟩,
 ⟨[s11,s12,s5,s8],5,46,6,10,1,2,8242552344867838,45323999904,8411319789046824,62,751⟩,
 ⟨[s11,s12,s16,s8],6,26,6,10,1,2,8096041196812015,38720164448,8264375895653507,69,604⟩,
 ⟨[s11,s12,s16,s7],2,44,6,10,1,2,5489189890159746,31866485824,5586202991169970,40,736⟩,
 ⟨[s11,s12,s16,s7],2,48,6,10,1,2,6043461004770789,34012874240,6145121192238621,40,766⟩,
 ⟨[s11,s12,s16,s7],2,51,6,10,1,2,6470964227994829,35622665552,6576109730305867,40,788⟩,
 ⟨[s11,s12,s7],3,30,6,10,1,2,6214667621606300,28482232992,6318491337388994,47,634⟩,
 ⟨[s11,s12,s7],3,31,6,10,1,2,6408128559934074,29018830096,6513118308744038,47,641⟩,
 ⟨[s11,s12,s7],3,32,6,10,1,2,6603360164349782,29555427200,6709515946187016,47,648⟩,
 ⟨[s11,s12,s16,s7],3,44,6,10,1,2,7181068686138949,35994592448,7301216864303423,47,736⟩,
 ⟨[s11,s12,s16,s7],3,48,6,10,1,2,7840281751275089,38140980864,7965094061548643,47,766⟩,
 ⟨[s11,s12,s7],4,30,6,10,1,2,7785233199108874,32610339616,7912132332265666,54,634⟩,
 ⟨[s11,s12,s10,s7],4,43,6,10,1,2,6929870016489507,39586101968,7071982977368093,54,729⟩,
 ⟨[s11,s12,s3,s7],4,50,6,10,1,2,7239790932091099,43342281696,7390095954050651,54,780⟩,
 ⟨[s11,s12,s7],5,16,6,10,1,2,5924138067666512,29226086784,6057668836255318,62,531⟩,
 ⟨[s11,s12,s13,s7],5,29,6,10,1,2,6291591911434168,36201849136,6440391906112052,62,626⟩,
 ⟨[s11,s12,s13,s7],5,34,6,10,1,2,7167338780979487,38884834656,7322011554922401,62,663⟩,
 ⟨[s11,s12,s5,s7],5,42,6,10,1,2,7558649231103430,43177611488,7722718451870392,62,722⟩,
 ⟨[s11,s12,s16,s7],7,1,1,1,1,2,3487562644296525,29433343472,3649378747892093,76,421⟩,
 ⟨[s11,s12,s16,s7],2,64,6,10,1,2,8440355584511279,42598427904,8560604117809543,40,883⟩,
 ⟨[s11,s12,s16,s7],3,62,6,10,1,2,10289127924696159,45653340320,10430264697351493,47,868⟩,
 ⟨[s11,s12,s3,s7],4,58,6,10,1,2,8505563817476238,47635058528,8665231194956894,54,839⟩
]
theorem nBatch_73_ok : nBatch_73.all NormalEntry.ok = true := by decide +kernel
def nBatch_74 : List NormalEntry := [
 ⟨[s11,s12,s5,s7],5,46,6,10,1,2,8242552344867838,45323999904,8411319789046824,62,751⟩,
 ⟨[s11,s12,s16,s7],6,26,6,10,1,2,8096041196812015,38720164448,8264375895653507,69,604⟩,
 ⟨[s6,s12],2,15,8,10,1,2,1047367713226763,7103522750,1101239075538553,221,4199⟩,
 ⟨[s6,s12],2,24,8,10,1,2,1447555281200314,8528032400,1510402603603932,221,4565⟩,
 ⟨[s6,s12],3,15,8,10,1,2,1624803988730691,9468192750,1698194986648026,262,4199⟩,
 ⟨[s6,s12],3,19,8,10,1,2,1846800555743043,10101308150,1924197914908218,262,4362⟩,
 ⟨[s6,s12,s29,s30,s31,s32,s33,s34,s35],5,9,8,10,1,2,3944064526120440,31675290435,4050452543853474,196,2297⟩,
 ⟨[s6,s12,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3574746306360089,39066696760,3699619201686071,207,1439⟩,
 ⟨[s6,s12],2,30,8,10,1,2,1726634653397808,9477705500,1795465949195978,221,4809⟩,
 ⟨[s6,s12],2,35,8,10,1,2,1966710080204165,10269099750,2040528020497795,221,5012⟩,
 ⟨[s6,s12,s46,s47,s48,s49,s50],2,41,8,10,1,2,4467605667757636,18258422830,4547414621095798,221,4268⟩,
 ⟨[s6,s12,s16],2,44,8,10,1,2,2255860971418726,12055960840,2338655234155624,121,3912⟩,
 ⟨[s6,s12,s52,s53,s54,s55,s56,s57],2,51,6,10,1,2,2693894273595284,18967433810,2783675642146846,131,1866⟩,
 ⟨[s6,s12,s52,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,1,2,4707025552736752,34271111445,4796822224965949,120,1717⟩,
 ⟨[s6,s12,s61,s62,s63,s64,s65,s66],2,54,6,10,1,2,2870950870146338,19804968740,2963724588093556,131,1897⟩,
 ⟨[s6,s12,s61,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,1,2,4972025001988522,35088069690,5064814003036690,120,1739⟩,
 ⟨[s6,s12],3,23,8,10,1,2,2073166110601802,10734423550,2154569831014817,262,4524⟩,
 ⟨[s6,s12],3,25,8,10,1,2,2187987207969657,11050981250,2271394109006592,262,4606⟩,
 ⟨[s6,s12],3,26,8,10,1,2,2245807349043262,11209260100,2330215840392157,262,4646⟩,
 ⟨[s6,s12],3,27,8,10,1,2,2303900551709987,11367538950,2389310633370842,262,4687⟩,
 ⟨[s6,s12],3,28,8,10,1,2,2362266815969830,11525817800,2448678487942645,262,4728⟩,
 ⟨[s6,s12],3,30,8,10,1,2,2479818529268872,11842375500,2568233381865607,262,4809⟩,
 ⟨[s6,s12,s87,s88,s89,s90,s91],3,31,8,10,1,2,4557803114688047,17323316530,4647224880258922,262,4565⟩,
 ⟨[s6,s12,s93,s94,s95,s96,s97,s98],3,32,8,10,1,2,6216138333465539,25586046880,6306569793799874,262,3797⟩,
 ⟨[s6,s12,s100,s101,s102,s103,s104,s105],3,34,8,10,1,2,5523816378239755,23499157020,5616248615750450,261,3440⟩,
 ⟨[s6,s12,s107,s108,s109,s110,s111],3,39,8,10,1,2,3390714151266509,16991377350,3488147041163084,231,2943⟩,
 ⟨[s6,s12,s113,s114,s115,s116,s117,s118],3,42,8,10,1,2,2795071173054818,18819499020,2895510187172393,155,1902⟩,
 ⟨[s6,s12,s113,s114,s115,s116,s117,s118,s119],3,42,8,10,1,2,3622652143588418,23353530060,3723095691737033,149,1853⟩,
 ⟨[s6,s12,s121,s122,s123,s124,s125,s126],3,44,6,10,1,2,2753303587498475,19377855640,2855746024038890,155,1786⟩,
 ⟨[s6,s12,s121,s122,s123,s124,s125,s126,s127,s128],3,44,6,10,1,2,4877900821149496,35064918130,4980358944752401,141,1655⟩,
 ⟨[s6,s12,s130,s131,s132,s133,s134,s135],3,48,6,10,1,2,2993927022182298,20494568880,3100376303568393,155,1830⟩,
 ⟨[s6,s12,s16,s276],3,48,6,10,1,2,8130786479721190,31597677300,8237246864215705,116,1510⟩
]
theorem nBatch_74_ok : nBatch_74.all NormalEntry.ok = true := by decide +kernel
def nBatch_75 : List NormalEntry := [
 ⟨[s6,s12,s139,s140,s141,s142,s143,s144],3,52,6,10,1,2,3223738475446994,21611282120,3334194601678769,155,1861⟩,
 ⟨[s6,s12,s16,s276],3,52,6,10,1,2,8870392510566145,33531518420,8980860557034220,116,1581⟩,
 ⟨[s6,s12],4,19,6,10,1,2,2471088621170672,12465978150,2568022661592864,302,4362⟩,
 ⟨[s6,s12,s154,s155,s156,s157,s158,s159],4,25,6,10,1,2,6722888526502927,30585560190,6825874847183027,237,4059⟩,
 ⟨[s6,s12,s161,s162,s163,s164,s165],4,30,6,10,1,2,3533587086213027,17072039500,3641588360602327,211,3123⟩,
 ⟨[s6,s12,s161,s162,s163,s164,s165,s166],4,30,6,10,1,2,4821540987769511,22436628430,4929547626747741,211,2934⟩,
 ⟨[s6,s12,s168,s169,s170,s171,s172],4,33,6,10,1,2,2743353549698549,16576092280,2854371408478563,190,2278⟩,
 ⟨[s6,s12,s168,s169,s170,s171,s172,s173],4,33,6,10,1,2,3228841941428620,18671564230,3339861895680584,179,2196⟩,
 ⟨[s6,s12,s168,s169,s170,s171,s172],4,36,6,10,1,2,2953996037847694,17223129760,3068031624003122,190,2354⟩,
 ⟨[s6,s12,s175,s176,s177,s178,s179,s180],4,43,6,10,1,2,3244089633815538,21463347330,3365169314310382,179,1832⟩,
 ⟨[s6,s12,s175,s176,s177,s178,s179,s180,s181,s182],4,43,6,10,1,2,5877844759539482,39393889715,5998942370576711,163,1702⟩,
 ⟨[s6,s12,s16,s3],4,50,6,10,1,2,5037198088091196,21228221500,5165317387582056,107,1387⟩,
 ⟨[s6,s12,s29,s30,s31,s32,s33,s34,s35],5,12,6,10,1,2,4472665160900405,33294857130,4582084662776672,196,2366⟩,
 ⟨[s6,s12,s194,s195,s196,s197,s198,s199,s200],5,16,8,10,1,2,4256755142184620,30783739730,4370211952378871,196,2145⟩,
 ⟨[s6,s12,s194,s195,s196,s197,s198],5,24,6,10,1,2,3011673100321329,16999649840,3133195765296458,216,2516⟩,
 ⟨[s6,s12,s202,s203,s204,s205,s206,s207],5,29,8,10,1,2,3036397768398704,19919520990,3162973127539213,203,1838⟩,
 ⟨[s6,s12,s202,s203,s204,s205,s206,s207,s208],5,29,8,10,1,2,4119286673954060,26256224630,4245868369798209,196,1782⟩,
 ⟨[s6,s12,s210,s211,s212,s213,s214,s215],5,34,6,10,1,2,3193179778101124,21315412540,3324806307427413,203,1745⟩,
 ⟨[s6,s12,s210,s211,s212,s213,s214,s215,s216,s217],5,34,6,10,1,2,5863718035827336,40784110300,5995364033851385,185,1623⟩,
 ⟨[s6,s12,s225,s226,s5],5,42,6,10,1,2,4690501423149679,21709764860,4830207985699056,119,1393⟩,
 ⟨[s6,s12,s235,s236,s237,s238,s239,s240],2,64,6,10,1,2,3605725590540376,22596751840,3708473806473114,131,2107⟩,
 ⟨[s6,s12,s235,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,1,2,6317903020794858,40072010080,6420668711985836,120,1928⟩,
 ⟨[s6,s12,s244,s245,s246,s247,s248,s249],3,62,6,10,1,2,3994147446596304,24403065220,4114620684942279,155,2061⟩,
 ⟨[s6,s12,s244,s245,s246,s247,s248,s249,s250,s251],3,62,6,10,1,2,6874029482746183,41332221640,6994519650248578,141,1886⟩,
 ⟨[s6,s12,s16,s3],4,58,6,10,1,2,5826493546131817,23111348140,5962660276317141,107,1502⟩,
 ⟨[s6,s12,s225,s226,s5],5,47,6,10,1,2,5183011856598316,22886719010,5327769370396073,119,1463⟩,
 ⟨[s6,s12,s268,s269,s270,s271,s272,s273],6,27,6,10,1,2,2995595756669677,21725834370,3139721420295835,227,1527⟩,
 ⟨[s6,s12,s268,s269,s270,s271,s272,s273,s274,s275],6,27,6,10,1,2,5098879059570817,38369632425,5243021366995030,207,1412⟩,
 ⟨[s6,s12,s8],2,15,8,10,1,2,2378253330659997,13856196680,2432131445645717,40,524⟩,
 ⟨[s6,s12,s8],2,24,8,10,1,2,3632175372250362,17969734880,3695032136356460,40,590⟩,
 ⟨[s6,s12,s8],3,15,8,10,1,2,3435323990724737,17356346520,3508722876795842,47,524⟩,
 ⟨[s6,s12,s8],3,19,8,10,1,2,4103498254111807,19184585720,4180904696554552,47,553⟩
]
theorem nBatch_75_ok : nBatch_75.all NormalEntry.ok = true := by decide +kernel
def nBatch_76 : List NormalEntry := [
 ⟨[s6,s12,s8],2,30,8,10,1,2,4546900554235348,20712093680,4615743084421698,40,634⟩,
 ⟨[s6,s12,s8],2,35,8,10,1,2,5357313640782924,22997392680,5431144309369484,40,670⟩,
 ⟨[s6,s12,s8],2,41,8,10,1,2,6387579473921469,25739751480,6467395908588281,40,714⟩,
 ⟨[s6,s12,s16,s8],2,44,8,10,1,2,5356409873864280,27110930880,5439219191571218,40,736⟩,
 ⟨[s6,s12,s16,s8],2,48,6,10,1,2,5899821437990244,28939170080,5986621266417350,40,766⟩,
 ⟨[s6,s12,s16,s8],2,51,6,10,1,2,6318936813390087,30310349480,6408729524857319,40,788⟩,
 ⟨[s6,s12,s8],3,23,8,10,1,2,4799682310942675,21012824920,4881096309757060,47,582⟩,
 ⟨[s6,s12,s8],3,25,8,10,1,2,5158277852951003,21926944520,5241695629951208,47,597⟩,
 ⟨[s6,s12,s8],3,26,8,10,1,2,5340201540447696,22384004320,5424621206540811,47,604⟩,
 ⟨[s6,s12,s8],3,27,8,10,1,2,5523875838939407,22841064120,5609297394125432,47,612⟩,
 ⟨[s6,s12,s8],3,28,8,10,1,2,5709300748426136,23298123920,5795724192705071,47,619⟩,
 ⟨[s6,s12,s8],3,30,8,10,1,2,6085402400384652,24212243520,6173829622849407,47,634⟩,
 ⟨[s6,s12,s8],3,31,8,10,1,2,6276079473896123,24669303320,6365508585453788,47,641⟩,
 ⟨[s6,s12,s8],3,32,8,10,1,2,6468506829553365,25126363120,6558937830203940,47,648⟩,
 ⟨[s6,s12,s8],3,34,8,10,1,2,6858613373852906,26040482720,6951048152689301,47,663⟩,
 ⟨[s6,s12,s8],3,39,8,10,1,2,7864515775577769,28325781720,7961959999878714,47,700⟩,
 ⟨[s6,s12,s16,s8],3,42,8,10,1,2,6694188181942346,29696961120,6794638073522021,47,722⟩,
 ⟨[s6,s12,s16,s8],3,44,6,10,1,2,7010973998039546,30611080720,7113427667805041,47,736⟩,
 ⟨[s6,s12,s16,s8],3,48,6,10,1,2,7657785954551981,32439319920,7764247180689116,47,766⟩,
 ⟨[s6,s12,s8],4,30,6,10,1,2,7623878567022368,27712393360,7731890481765528,54,634⟩,
 ⟨[s6,s12,s10,s8],4,43,6,10,1,2,6725847026192658,33654170760,6846938897510932,54,729⟩,
 ⟨[s6,s12,s3,s8],4,50,6,10,1,2,7011364403167399,36853589360,7139499328026119,54,780⟩,
 ⟨[s6,s12,s8],5,16,6,10,1,2,5778045027549646,24813706000,5891495867710167,62,531⟩,
 ⟨[s6,s12,s13,s8],5,29,6,10,1,2,6101659382737348,30755483400,6228245577840267,62,626⟩,
 ⟨[s6,s12,s13,s8],5,34,6,10,1,2,6959626736678471,33040782400,7091264991374620,62,663⟩,
 ⟨[s6,s12,s5,s8],5,42,6,10,1,2,7321428962997948,36697260800,7461150513043265,62,722⟩,
 ⟨[s6,s12,s16,s8],2,64,6,10,1,2,8249858827761497,36252126880,8352620699069275,40,883⟩,
 ⟨[s6,s12,s16,s8],3,62,6,10,1,2,10060657365513805,38838157120,10181145038951680,47,868⟩,
 ⟨[s6,s12,s3,s8],4,58,6,10,1,2,8248023299809635,40510067760,8384207428714579,54,839⟩,
 ⟨[s6,s12,s5,s8],5,47,6,10,1,2,8159997497020709,38982559800,8304771106659256,62,758⟩,
 ⟨[s6,s12,s16,s8],6,27,6,10,1,2,8103706947809437,33341513640,8247844227114865,69,612⟩,
 ⟨[s6,s12,s7],2,15,8,10,1,2,2378253330659997,13856196680,2432131445645717,40,524⟩
]
theorem nBatch_76_ok : nBatch_76.all NormalEntry.ok = true := by decide +kernel
def nBatch_77 : List NormalEntry := [
 ⟨[s6,s12,s7],2,24,8,10,1,2,3632175372250362,17969734880,3695032136356460,40,590⟩,
 ⟨[s6,s12,s7],3,15,8,10,1,2,3435323990724737,17356346520,3508722876795842,47,524⟩,
 ⟨[s6,s12,s7],3,19,8,10,1,2,4103498254111807,19184585720,4180904696554552,47,553⟩,
 ⟨[s6,s12,s7],2,30,8,10,1,2,4546900554235348,20712093680,4615743084421698,40,634⟩,
 ⟨[s6,s12,s7],2,35,8,10,1,2,5357313640782924,22997392680,5431144309369484,40,670⟩,
 ⟨[s6,s12,s7],2,41,8,10,1,2,6387579473921469,25739751480,6467395908588281,40,714⟩,
 ⟨[s6,s12,s16,s7],2,44,8,10,1,2,5356409873864280,27110930880,5439219191571218,40,736⟩,
 ⟨[s6,s12,s16,s7],2,48,6,10,1,2,5899821437990244,28939170080,5986621266417350,40,766⟩,
 ⟨[s6,s12,s16,s7],2,51,6,10,1,2,6318936813390087,30310349480,6408729524857319,40,788⟩,
 ⟨[s6,s12,s7],3,23,8,10,1,2,4799682310942675,21012824920,4881096309757060,47,582⟩,
 ⟨[s6,s12,s7],3,25,8,10,1,2,5158277852951003,21926944520,5241695629951208,47,597⟩,
 ⟨[s6,s12,s7],3,26,8,10,1,2,5340201540447696,22384004320,5424621206540811,47,604⟩,
 ⟨[s6,s12,s7],3,27,8,10,1,2,5523875838939407,22841064120,5609297394125432,47,612⟩,
 ⟨[s6,s12,s7],3,28,8,10,1,2,5709300748426136,23298123920,5795724192705071,47,619⟩,
 ⟨[s6,s12,s7],3,30,8,10,1,2,6085402400384652,24212243520,6173829622849407,47,634⟩,
 ⟨[s6,s12,s7],3,31,8,10,1,2,6276079473896123,24669303320,6365508585453788,47,641⟩,
 ⟨[s6,s12,s7],3,32,8,10,1,2,6468506829553365,25126363120,6558937830203940,47,648⟩,
 ⟨[s6,s12,s7],3,34,8,10,1,2,6858613373852906,26040482720,6951048152689301,47,663⟩,
 ⟨[s6,s12,s7],3,39,8,10,1,2,7864515775577769,28325781720,7961959999878714,47,700⟩,
 ⟨[s6,s12,s16,s7],3,42,8,10,1,2,6694188181942346,29696961120,6794638073522021,47,722⟩,
 ⟨[s6,s12,s16,s7],3,44,6,10,1,2,7010973998039546,30611080720,7113427667805041,47,736⟩,
 ⟨[s6,s12,s16,s7],3,48,6,10,1,2,7657785954551981,32439319920,7764247180689116,47,766⟩,
 ⟨[s6,s12,s7],4,30,6,10,1,2,7623878567022368,27712393360,7731890481765528,54,634⟩,
 ⟨[s6,s12,s10,s7],4,43,6,10,1,2,6725847026192658,33654170760,6846938897510932,54,729⟩,
 ⟨[s6,s12,s3,s7],4,50,6,10,1,2,7011364403167399,36853589360,7139499328026119,54,780⟩,
 ⟨[s6,s12,s7],5,16,6,10,1,2,5778045027549646,24813706000,5891495867710167,62,531⟩,
 ⟨[s6,s12,s13,s7],5,29,6,10,1,2,6101659382737348,30755483400,6228245577840267,62,626⟩,
 ⟨[s6,s12,s13,s7],5,34,6,10,1,2,6959626736678471,33040782400,7091264991374620,62,663⟩,
 ⟨[s6,s12,s5,s7],5,42,6,10,1,2,7321428962997948,36697260800,7461150513043265,62,722⟩,
 ⟨[s6,s12,s16,s7],2,64,6,10,1,2,8249858827761497,36252126880,8352620699069275,40,883⟩,
 ⟨[s6,s12,s16,s7],3,62,6,10,1,2,10060657365513805,38838157120,10181145038951680,47,868⟩,
 ⟨[s6,s12,s3,s7],4,58,6,10,1,2,8248023299809635,40510067760,8384207428714579,54,839⟩
]
theorem nBatch_77_ok : nBatch_77.all NormalEntry.ok = true := by decide +kernel
def nBatch_78 : List NormalEntry := [
 ⟨[s6,s12,s5,s7],5,47,6,10,1,2,8159997497020709,38982559800,8304771106659256,62,758⟩,
 ⟨[s6,s12,s16,s7],6,27,6,10,1,2,8103706947809437,33341513640,8247844227114865,69,612⟩,
 ⟨[s14,s15,s16],2,44,8,10,1,1,2197804042843412,18842267472,2326798807608428,121,3076⟩,
 ⟨[s14,s15],3,30,8,10,1,1,2178429457610638,18561905400,2316735128928668,148,2752⟩,
 ⟨[s14,s15],3,31,8,10,1,1,2229467024150598,18807571980,2369313441901394,148,2775⟩,
 ⟨[s14,s15],3,32,8,10,1,1,2280775788184245,19053238560,2422162952367807,148,2798⟩,
 ⟨[s14,s15,s114,s115,s116,s117,s118],3,42,8,10,1,1,3301625225445495,29520890616,3458427864942973,148,1902⟩,
 ⟨[s14,s15,s16,s117,s118,s119],3,42,8,10,1,1,4302182254111399,36674032248,4458992046750509,143,1853⟩,
 ⟨[s14,s15,s16,s276],3,48,8,10,1,1,6981228207264932,49620706632,7147293951175542,116,1510⟩,
 ⟨[s14,s15,s16,s276],3,52,8,10,1,1,7629652582850802,52652512744,7801883361632268,116,1581⟩,
 ⟨[s14,s15],4,30,8,10,1,1,2801683875147831,22292541400,2970811814963399,172,2752⟩,
 ⟨[s14,s15,s169,s170,s171,s172],4,33,8,10,1,1,3179126172261799,26017953424,3352892124026553,172,2278⟩,
 ⟨[s14,s15,s169,s170,s171,s172,s173],4,33,8,10,1,1,3669213793470276,29323887484,3842983051169090,172,2196⟩,
 ⟨[s14,s15,s169,s170,s171,s172],4,36,8,10,1,1,3399972122134097,27026627008,3578373369109597,172,2354⟩,
 ⟨[s14,s15,s16,s277],4,36,8,10,1,1,6928953911332403,53729979832,7107381861660727,163,1869⟩,
 ⟨[s14,s15,s9],4,37,8,10,1,1,3627945586839899,28513486268,3807893082853713,139,1646⟩,
 ⟨[s14,s15,s3],4,50,8,10,1,1,4582879953492571,33288682200,4782914133030019,107,1387⟩,
 ⟨[s14,s15,s195,s196,s197,s198,s199],5,16,8,10,1,1,3143710532847929,28528867736,3321976916564463,195,2206⟩,
 ⟨[s14,s15,s16,s198],5,24,8,10,1,1,3273778293934960,26722568672,3464435060087806,187,2516⟩,
 ⟨[s14,s15,s203,s204,s205,s206,s207],5,29,8,10,1,1,3641293542458521,31308906092,3839700012908397,195,1838⟩,
 ⟨[s14,s15,s16,s206,s207,s208],5,29,8,10,1,1,4878381333709516,41281501948,5076797776755248,187,1782⟩,
 ⟨[s14,s15,s225,s226,s5],5,42,8,10,1,1,4762271410912694,34080736088,4980817959887552,119,1393⟩,
 ⟨[s14,s15,s16],7,1,1,1,1,1,2245842330992661,26373110988,2462261118850349,231,2080⟩,
 ⟨[s14,s15,s16,s276],3,62,8,10,1,1,9350962736376495,60232028024,9538606102335101,116,1758⟩,
 ⟨[s14,s15,s3],4,58,8,10,1,1,5279477432970947,36227264312,5491872648522939,107,1502⟩,
 ⟨[s14,s15,s225,s226,s5],5,46,8,10,1,1,5135988729964403,35550027144,5360732842598005,119,1449⟩,
 ⟨[s6,s15,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3478255234720963,39066696760,3603128130046945,207,1439⟩,
 ⟨[s6,s15],2,41,6,10,1,4,1529931473800720,11218772850,1609733387488902,125,3006⟩,
 ⟨[s6,s15,s16],2,44,6,10,1,4,1665100213305360,12055960840,1747894476042258,121,3076⟩,
 ⟨[s6,s15,s16],2,48,6,10,1,4,1809085426628897,12722017280,1895869037903203,121,3168⟩,
 ⟨[s6,s15,s53,s54,s55,s56,s57],2,51,6,10,1,4,2568571226726000,18967433810,2658352595277562,125,1866⟩,
 ⟨[s6,s15,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,1,4,4588990490493423,34271111445,4678787162722620,120,1717⟩
]
theorem nBatch_78_ok : nBatch_78.all NormalEntry.ok = true := by decide +kernel
def nBatch_79 : List NormalEntry := [
 ⟨[s6,s15,s62,s63,s64,s65],2,54,6,10,1,4,2218398755293811,16376014640,2311169044286929,125,2009⟩,
 ⟨[s6,s15,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,1,4,4851433931003169,35088069690,4944222932051337,120,1739⟩,
 ⟨[s6,s15],3,30,8,10,1,2,1642753935603270,11842375500,1731168788200005,148,2752⟩,
 ⟨[s6,s15],3,31,8,10,1,2,1682926932653395,12000654350,1772343375562090,148,2775⟩,
 ⟨[s6,s15],3,32,8,10,1,2,1723975550526141,12158933200,1814393583746796,148,2798⟩,
 ⟨[s6,s15,s114,s115,s116,s117,s118],3,42,8,10,1,2,2639356854654350,18819499020,2739795868771925,148,1902⟩,
 ⟨[s6,s15,s16,s117,s118,s119],3,42,8,10,1,2,3639913883320254,23353530060,3740357431468869,143,1853⟩,
 ⟨[s6,s15,s122,s123,s124,s125,s126],3,44,8,10,1,2,2649648935060285,19377855640,2752091371600700,148,1786⟩,
 ⟨[s6,s15,s16,s281],3,44,8,10,1,2,5590096160632381,28876081630,5692548095398786,134,1629⟩,
 ⟨[s6,s15,s131,s132,s133,s134,s135],3,48,6,10,1,4,2891785776792281,20494568880,2998235058178376,148,1830⟩,
 ⟨[s6,s15,s16,s276],3,48,6,10,1,4,6249763490624002,31597677300,6356223875118517,116,1510⟩,
 ⟨[s6,s15,s140,s141,s142,s143,s144],3,52,6,10,1,4,3124528398630511,21611282120,3234984524862286,148,1861⟩,
 ⟨[s6,s15,s16,s276],3,52,6,10,1,4,6846823289666931,33531518420,6957291336135006,116,1581⟩,
 ⟨[s6,s15],4,30,8,10,1,2,2128831200630272,14207045500,2236829610025572,172,2752⟩,
 ⟨[s6,s15,s169,s170,s171,s172],4,33,8,10,1,2,2470793721572248,16576092280,2581811580352262,172,2278⟩,
 ⟨[s6,s15,s169,s170,s171,s172,s173],4,33,8,10,1,2,2960881342780726,18671564230,3071901297032690,172,2196⟩,
 ⟨[s6,s15,s169,s170,s171,s172],4,36,8,10,1,2,2656492401873747,17223129760,2770527988029175,172,2354⟩,
 ⟨[s6,s15,s9],4,37,8,10,1,2,2872645867432645,18168140710,2987688092045001,139,1646⟩,
 ⟨[s6,s15,s176,s177,s178,s179,s180],4,43,8,10,1,2,3118377397798087,21463347330,3239457078292931,172,1832⟩,
 ⟨[s6,s15,s3],4,50,6,10,0,1,3669155848516892,21228221500,3797275148007752,107,1387⟩,
 ⟨[s6,s15,s195,s196,s197,s198,s199],5,16,8,10,1,2,2534340566801420,18129559100,2647784722815041,195,2206⟩,
 ⟨[s6,s15,s16,s198],5,24,8,10,1,2,2551809802140274,16999649840,2673332467115403,187,2516⟩,
 ⟨[s6,s15,s203,s204,s205,s206,s207],5,29,8,10,1,2,2846155455898423,19919520990,2972730815038932,195,1838⟩,
 ⟨[s6,s15,s16,s206,s207,s208],5,29,8,10,1,2,4083243247149418,26256224630,4209824942993567,187,1782⟩,
 ⟨[s6,s15,s211,s212,s213,s214,s215],5,34,8,10,1,2,3049938247362099,21315412540,3181564776688388,195,1745⟩,
 ⟨[s6,s15,s211,s212,s213,s214,s215,s216],5,34,8,10,1,2,3907626665575734,24985818620,4039256865308103,195,1688⟩,
 ⟨[s6,s15,s225,s226,s5],5,42,8,10,1,2,3794176358281955,21709764860,3933882920831332,119,1393⟩,
 ⟨[s6,s15,s236,s237,s238,s239],2,64,6,10,1,4,2737762325152441,18532806240,2840506477139579,125,2233⟩,
 ⟨[s6,s15,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,1,4,6148705696815723,40072010080,6251471388006701,120,1928⟩,
 ⟨[s6,s15,s245,s246,s247,s248],3,62,6,10,1,4,3220296518377951,20466117920,3340765819776626,148,2184⟩,
 ⟨[s6,s15,s16,s276],3,62,6,10,1,4,8426307030369825,38366121220,8546794231771800,116,1758⟩,
 ⟨[s6,s15,s3],4,58,6,10,0,1,4247915130630925,23111348140,4384081860816249,107,1502⟩
]
theorem nBatch_79_ok : nBatch_79.all NormalEntry.ok = true := by decide +kernel

end Koala6978.Band78B.RescuePlansN1
