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
 ⟨[s0,s1,s2],3,42,8,10,1,1,5361998757714970,39928122360,5652573293479527,71,1431⟩,
 ⟨[s0,s1,s2],3,44,8,10,1,1,5569691242222923,40837713520,5865942889572424,71,1453⟩,
 ⟨[s0,s1,s2],3,52,8,10,1,1,6424698059379659,44476078160,6743658153068936,71,1542⟩,
 ⟨[s0,s1,s2],4,19,8,10,1,1,4077144979357430,36410060020,4359632096232858,82,1175⟩,
 ⟨[s0,s1,s2],4,25,8,10,1,1,4715218822535070,39138833500,5014762842642538,82,1242⟩,
 ⟨[s0,s1,s2],4,33,8,10,1,1,5599915175092537,42777198140,5922201732842725,82,1331⟩,
 ⟨[s0,s1,s2],4,36,8,10,1,1,5941673942258568,44141584880,6272488951624776,82,1364⟩,
 ⟨[s0,s1,s2],4,37,8,10,1,1,6056805332261617,44596380460,6390463158833165,82,1375⟩,
 ⟨[s0,s1,s2],4,43,8,10,1,1,6760318090677000,47325153940,7111032820480588,82,1442⟩,
 ⟨[s0,s1,s2,s3],4,50,8,10,1,1,7950086281409265,61828052200,8320712050979433,82,1387⟩,
 ⟨[s0,s1,s2],5,12,8,10,1,1,4186925637544146,40168726960,4506682568429845,93,1098⟩,
 ⟨[s4,s1,s2],5,24,8,10,1,1,4986993849068578,40867598160,5305803314666117,93,1231⟩,
 ⟨[s0,s1,s2],5,34,8,10,1,1,6870993791926682,50174229720,7253386452412957,93,1342⟩,
 ⟨[s0,s1,s2,s5],5,42,8,10,1,1,8257009463558282,63320830888,8662188261226749,93,1393⟩,
 ⟨[s6,s1,s2],2,15,8,10,0,1,557979666672235,7103522750,611851028984025,60,1131⟩,
 ⟨[s6,s1,s2],2,24,8,10,0,1,806012731304366,8528032400,868860053707984,60,1231⟩,
 ⟨[s6,s1,s2],3,15,8,10,0,1,852681500060262,9468192750,926072497977597,71,1131⟩,
 ⟨[s6,s1,s2],3,19,8,10,0,1,988665593827166,10101308150,1066062952992341,71,1175⟩,
 ⟨[s6,s1,s2],4,15,8,10,0,1,1147383333448290,11832862750,1240293966971170,82,1131⟩,
 ⟨[s6,s1,s2],5,9,10,10,0,1,1160872028057105,13247859650,1267241618359354,93,1064⟩,
 ⟨[s6,s1,s2],6,8,10,10,0,1,1360200344360515,15454250800,1485049627240537,104,1053⟩,
 ⟨[s6,s1,s2],2,30,8,10,0,1,982451753003679,9477705500,1051283048801849,60,1298⟩,
 ⟨[s6,s1,s2],2,35,6,10,0,1,1136256322280896,10269099750,1210074262574526,60,1353⟩,
 ⟨[s6,s1,s2],2,41,6,10,0,1,1328951262426269,11218772850,1408753176114451,60,1420⟩,
 ⟨[s6,s1,s2],2,48,6,10,0,1,1564968860798593,12326724800,1651752076780419,60,1497⟩,
 ⟨[s6,s1,s2],2,54,6,10,0,1,1776875487683741,13276397900,1869642677060119,60,1564⟩,
 ⟨[s6,s1,s2],3,23,8,10,0,1,1128590559322926,10734423550,1209994279735941,71,1220⟩,
 ⟨[s6,s1,s2],3,25,8,10,0,1,1200030902118648,11050981250,1283437803155583,71,1242⟩,
 ⟨[s6,s1,s2],3,26,8,10,0,1,1236120497170579,11209260100,1320528988519474,71,1253⟩,
 ⟨[s6,s1,s2],3,27,8,10,0,1,1272456396547541,11367538950,1357866478208396,71,1264⟩,
 ⟨[s6,s1,s2],3,28,8,10,0,1,1309038667496708,11525817800,1395450339469523,71,1275⟩,
 ⟨[s6,s1,s2],3,34,6,10,0,1,1533701577128665,12475490900,1626122790973240,71,1342⟩
]
theorem nBatch_40_ok : nBatch_40.all NormalEntry.ok = true := by decide +kernel
def nBatch_41 : List NormalEntry := [
 ⟨[s6,s1,s2],3,39,6,10,0,1,1727696236141457,13266885150,1825125401545832,71,1397⟩,
 ⟨[s6,s1,s2],3,42,6,10,0,1,1847048672149174,13741721700,1947482608489429,71,1431⟩,
 ⟨[s6,s1,s2],3,44,6,10,0,1,1927848437297048,14058279400,2030285554261223,71,1453⟩,
 ⟨[s6,s1,s2],3,52,6,10,0,1,2260899895386438,15324510200,2371349734846293,71,1542⟩,
 ⟨[s6,s1,s2],4,19,8,10,0,1,1311577667176212,12465978150,1408511707598404,82,1175⟩,
 ⟨[s6,s1,s2],4,25,8,10,0,1,1565258339933931,13415651250,1668227490705091,82,1242⟩,
 ⟨[s6,s1,s2],4,36,6,10,0,1,2053364717853463,15156718600,2167398237597731,82,1364⟩,
 ⟨[s6,s1,s2],4,37,6,10,0,1,2099216179410506,15314997450,2214255550879602,82,1375⟩,
 ⟨[s6,s1,s2],4,43,6,10,0,1,2379497501652909,16264670550,2500571983470973,82,1442⟩,
 ⟨[s6,s1,s2,s3],4,50,6,10,0,1,3059133370531740,21228221500,3187252670022600,82,1387⟩,
 ⟨[s6,s1,s2],5,12,10,10,0,1,1300372659741338,13722696200,1409772589456675,93,1098⟩,
 ⟨[s6,s1,s2],5,24,8,10,0,1,1880537371566517,15622042400,2002058658934206,93,1231⟩,
 ⟨[s6,s1,s2],5,34,6,10,0,1,2391099681914581,17204830900,2522722100659230,93,1342⟩,
 ⟨[s6,s1,s2,s5],5,42,6,10,0,1,3153192196558727,21709764860,3292898759108104,93,1393⟩,
 ⟨[s6,s1,s2],6,24,8,10,0,1,2238712953630135,17986712400,2379792229319181,104,1231⟩,
 ⟨[s6,s1,s2,s7,s8],2,30,8,10,0,1,1745081928173303,20712093680,1813924458359653,40,634⟩,
 ⟨[s6,s1,s2,s7,s8],2,35,6,10,0,1,2053496109806438,22997392680,2127326778392998,40,670⟩,
 ⟨[s6,s1,s2,s7,s8],2,41,6,10,0,1,2445035483881129,25739751480,2524851918547941,40,714⟩,
 ⟨[s6,s1,s2,s7,s8],2,48,6,10,0,1,2931393927801086,28939170080,3018193756228192,40,766⟩,
 ⟨[s6,s1,s2,s7,s8],2,54,6,10,0,1,3373611824624588,31681528880,3466397419131946,40,810⟩,
 ⟨[s6,s1,s2,s7,s8],3,23,8,10,0,1,1864864679034992,21012824920,1946278677849377,47,582⟩,
 ⟨[s6,s1,s2,s7,s8],3,25,8,10,0,1,2002280763779040,21926944520,2085698540779245,47,597⟩,
 ⟨[s6,s1,s2,s7,s8],3,26,8,10,0,1,2071963333243573,22384004320,2156382999336688,47,604⟩,
 ⟨[s6,s1,s2,s7,s8],3,27,8,10,0,1,2142295628529752,22841064120,2227717183715777,47,612⟩,
 ⟨[s6,s1,s2,s7,s8],3,28,8,10,0,1,2213277777085940,23298123920,2299701221364875,47,619⟩,
 ⟨[s6,s1,s2,s7,s8],3,34,6,10,0,1,2652811508994696,26040482720,2745246287831091,47,663⟩,
 ⟨[s6,s1,s2,s7,s8],3,39,6,10,0,1,3036959359351295,28325781720,3134403583652240,47,700⟩,
 ⟨[s6,s1,s2,s7,s8],3,42,6,10,0,1,3275244759604410,29696961120,3375694651184085,47,722⟩,
 ⟨[s6,s1,s2,s7,s8],3,44,6,10,0,1,3437350231135415,30611080720,3539803900900910,47,736⟩,
 ⟨[s6,s1,s2,s7,s8],3,52,6,10,0,1,4111761592495967,34267559120,4222230375004742,47,795⟩,
 ⟨[s6,s1,s2,s7,s8],4,19,8,10,0,1,2071914954215068,22684735560,2168859213394670,54,553⟩,
 ⟨[s6,s1,s2,s7,s8],4,25,8,10,0,1,2551651901075388,25427094360,2654633063289658,54,597⟩
]
theorem nBatch_41_ok : nBatch_41.all NormalEntry.ok = true := by decide +kernel
def nBatch_42 : List NormalEntry := [
 ⟨[s6,s1,s2,s7,s8],4,36,6,10,0,1,3491914676120808,30454752160,3605963493898636,54,678⟩,
 ⟨[s6,s1,s2,s9,s7,s8],4,37,6,10,0,1,3579699306614198,30911811960,3694754274897804,54,685⟩,
 ⟨[s6,s1,s2,s10,s7,s8],4,38,6,10,0,1,3646815333208760,31368871760,3762876451998144,54,692⟩,
 ⟨[s6,s1,s2,s10,s7,s8],4,43,6,10,0,1,4103471373820518,33654170760,4224563245138792,54,729⟩,
 ⟨[s6,s1,s2,s3,s7,s8],4,50,6,10,0,1,4623088502765552,36853589360,4751223427624272,54,780⟩,
 ⟨[s6,s1,s2,s7,s8],5,12,10,10,0,1,1928041678342198,22985466800,2037450870828135,62,502⟩,
 ⟨[s6,s1,s2,s7,s8],5,24,8,10,0,1,3006895027983271,28470184400,3128429163492960,62,590⟩,
 ⟨[s6,s1,s2,s7,s8],5,34,6,10,0,1,3977407502554297,33040782400,4109045757250446,62,663⟩,
 ⟨[s6,s1,s2,s5,s7,s8],5,42,6,10,0,1,4720319346605968,36697260800,4860040896651285,62,722⟩,
 ⟨[s6,s1,s2,s7,s8],6,24,8,10,0,1,3543719573124125,31970334240,3684812832435011,69,590⟩,
 ⟨[s11,s12,s1,s2],2,15,8,10,1,2,562588817304241,8352994400,625902589321399,60,1131⟩,
 ⟨[s11,s12,s1,s2],2,24,8,10,1,2,779076703357719,10018096640,852843255632799,60,1231⟩,
 ⟨[s11,s12,s1,s2],3,15,8,10,1,2,841117090744327,11141906400,927441019747939,71,1131⟩,
 ⟨[s11,s12,s1,s2],3,19,8,10,1,2,957273678820819,11881951840,1048260333590535,71,1175⟩,
 ⟨[s11,s12,s1,s2],4,14,8,10,1,2,1085871500443720,13745807040,1194035643579392,82,1120⟩,
 ⟨[s11,s12,s1,s2],4,15,8,10,1,2,1119645568595920,13930818400,1228979654585986,82,1131⟩,
 ⟨[s11,s12,s1,s2],5,9,8,10,1,2,1164728888928997,15609662240,1290027906301945,93,1064⟩,
 ⟨[s11,s12,s1,s2],6,8,8,10,1,2,1366043591687567,18213562880,1513148731889631,104,1053⟩,
 ⟨[s11,s12,s1,s2],2,30,8,10,1,2,932979718775244,11128164800,1013714791222272,60,1298⟩,
 ⟨[s11,s12,s1,s2],2,35,8,10,1,2,1066522868164464,12053221600,1153065040754782,60,1353⟩,
 ⟨[s11,s12,s1,s2],2,48,6,10,1,2,1436243317492410,14458369280,1537883950455282,60,1497⟩,
 ⟨[s11,s12,s1,s2],2,54,6,10,1,2,1617849686058266,15568437440,1726458839193086,60,1564⟩,
 ⟨[s11,s12,s1,s2],3,23,8,10,1,2,1078389145797782,12621997280,1174038526333602,71,1220⟩,
 ⟨[s11,s12,s1,s2],3,25,8,10,1,2,1140101212792822,12992020000,1238081956211694,71,1242⟩,
 ⟨[s11,s12,s1,s2],3,26,8,10,1,2,1171245800691405,13177031360,1270392225551803,71,1253⟩,
 ⟨[s11,s12,s1,s2],3,27,8,10,1,2,1202582773556394,13362042720,1302894879858318,71,1264⟩,
 ⟨[s11,s12,s1,s2],3,28,8,10,1,2,1234112178309349,13547054080,1335589966052799,71,1275⟩,
 ⟨[s11,s12,s1,s2],3,34,8,10,1,2,1427328458492538,14657122240,1535800334885144,71,1342⟩,
 ⟨[s11,s12,s1,s2],3,44,6,10,1,2,1764745219213625,16507235840,1884873910021491,71,1453⟩,
 ⟨[s11,s12,s1,s2],3,52,6,10,1,2,2048531251725281,17987326720,2177985394065355,71,1542⟩,
 ⟨[s11,s12,s1,s2],4,19,8,10,1,2,1258432779019503,14670863840,1372446636427145,82,1175⟩,
 ⟨[s11,s12,s1,s2],4,25,8,10,1,2,1475956343458650,15780932000,1596989857992656,82,1242⟩
]
theorem nBatch_42_ok : nBatch_42.all NormalEntry.ok = true := by decide +kernel
def nBatch_43 : List NormalEntry := [
 ⟨[s11,s12,s1,s2],4,33,8,10,1,2,1776761290792156,17261022880,1907154348161314,82,1331⟩,
 ⟨[s11,s12,s1,s2],4,36,8,10,1,2,1892737513044515,17816056960,2026640398976855,82,1364⟩,
 ⟨[s11,s12,s1,s2],4,37,8,10,1,2,1931781005631384,18001068320,2066853834418118,82,1375⟩,
 ⟨[s11,s12,s1,s2],4,43,6,10,1,2,2170080372640013,19111136480,2312172858553111,82,1442⟩,
 ⟨[s11,s12,s1,s2,s3],4,50,6,10,1,2,2798285940815396,24953542400,2948572574035652,82,1387⟩,
 ⟨[s11,s12,s1,s2],5,12,8,10,1,2,1280688916832727,16164696320,1409510547007461,93,1098⟩,
 ⟨[s11,s12,s1,s2],5,24,8,10,1,2,1769294086665798,18384832640,1912206168047676,93,1231⟩,
 ⟨[s11,s12,s1,s2],5,34,8,10,1,2,2203126952737052,20234946240,2357781076791550,93,1342⟩,
 ⟨[s11,s12,s1,s2],6,24,8,10,1,2,2099367350306164,21173744640,2265327941390308,104,1231⟩,
 ⟨[s11,s12,s1,s2,s8],2,30,8,10,1,2,1695609893944868,24354126368,1776358192353464,40,634⟩,
 ⟨[s11,s12,s1,s2,s8],2,35,8,10,1,2,1983762655690006,27037111888,2070319812170612,40,670⟩,
 ⟨[s11,s12,s1,s2,s8],2,48,6,10,1,2,2802668384494902,34012874240,2904328571962734,40,766⟩,
 ⟨[s11,s12,s1,s2,s8],2,54,6,10,1,2,3214586022999112,37232456864,3323216840153356,40,810⟩,
 ⟨[s11,s12,s1,s2,s8],3,23,8,10,1,2,1814663265509847,24726053264,1910324750101651,47,582⟩,
 ⟨[s11,s12,s1,s2,s8],3,25,8,10,1,2,1942351074453214,25799247472,2040344625099558,47,597⟩,
 ⟨[s11,s12,s1,s2,s8],3,26,8,10,1,2,2007088636764399,26335844576,2106248220438013,47,604⟩,
 ⟨[s11,s12,s1,s2,s8],3,27,8,10,1,2,2072422005538604,26872441680,2172747622239488,47,612⟩,
 ⟨[s11,s12,s1,s2,s8],3,28,8,10,1,2,2138351287898581,27409038784,2239842937626735,47,619⟩,
 ⟨[s11,s12,s1,s2,s8],3,34,8,10,1,2,2546438390358570,30628621408,2654926238250344,47,663⟩,
 ⟨[s11,s12,s1,s2,s8],3,44,6,10,1,2,3274247013051992,35994592448,3394395191216466,47,736⟩,
 ⟨[s11,s12,s1,s2,s8],3,52,6,10,1,2,3899392948834809,40287369280,4028869391217443,47,795⟩,
 ⟨[s11,s12,s1,s2,s8],4,19,8,10,1,2,2018770066058359,26707771472,2132795960373633,54,553⟩,
 ⟨[s11,s12,s1,s2,s8],4,25,8,10,1,2,2462349904600107,29927354096,2583397565556209,54,597⟩,
 ⟨[s11,s12,s1,s2,s8],4,33,8,10,1,2,3087154793979341,34220130928,3217564810456547,54,656⟩,
 ⟨[s11,s12,s1,s2,s8],4,36,8,10,1,2,3331287471311860,35829922240,3465208371109480,54,678⟩,
 ⟨[s11,s12,s1,s2,s9,s8],4,37,8,10,1,2,3412264132835077,36366519344,3547355327072835,54,685⟩,
 ⟨[s11,s12,s1,s2,s10,s8],4,38,8,10,1,2,3472518246758472,36903116448,3608779735436368,54,692⟩,
 ⟨[s11,s12,s1,s2,s10,s8],4,43,6,10,1,2,3894054244807623,39586101968,4036167205686209,54,729⟩,
 ⟨[s11,s12,s1,s2,s3,s8],4,50,6,10,1,2,4362241073049208,43342281696,4512546095008760,54,780⟩,
 ⟨[s11,s12,s1,s2,s8],5,12,8,10,1,2,1908357935433588,27079698368,2037190480610370,62,502⟩,
 ⟨[s11,s12,s1,s2,s8],5,24,8,10,1,2,2895651743082553,33518863616,3038578958495407,62,590⟩,
 ⟨[s11,s12,s1,s2,s13,s8],5,34,8,10,1,2,3789434773376769,38884834656,3944107547319683,62,663⟩
]
theorem nBatch_43_ok : nBatch_43.all NormalEntry.ok = true := by decide +kernel
def nBatch_44 : List NormalEntry := [
 ⟨[s11,s12,s1,s2,s5,s8],5,42,6,10,1,2,4468081064214308,43177611488,4632150284981270,62,722⟩,
 ⟨[s11,s12,s1,s2,s8],6,24,8,10,1,2,3404373969800153,37646970240,3570351034109897,69,590⟩,
 ⟨[s11,s12,s1,s2,s7],2,30,8,10,1,2,1695609893944868,24354126368,1776358192353464,40,634⟩,
 ⟨[s11,s12,s1,s2,s7],2,35,8,10,1,2,1983762655690006,27037111888,2070319812170612,40,670⟩,
 ⟨[s11,s12,s1,s2,s7],2,48,6,10,1,2,2802668384494902,34012874240,2904328571962734,40,766⟩,
 ⟨[s11,s12,s1,s2,s7],2,54,6,10,1,2,3214586022999112,37232456864,3323216840153356,40,810⟩,
 ⟨[s11,s12,s1,s2,s7],3,23,8,10,1,2,1814663265509847,24726053264,1910324750101651,47,582⟩,
 ⟨[s11,s12,s1,s2,s7],3,25,8,10,1,2,1942351074453214,25799247472,2040344625099558,47,597⟩,
 ⟨[s11,s12,s1,s2,s7],3,26,8,10,1,2,2007088636764399,26335844576,2106248220438013,47,604⟩,
 ⟨[s11,s12,s1,s2,s7],3,27,8,10,1,2,2072422005538604,26872441680,2172747622239488,47,612⟩,
 ⟨[s11,s12,s1,s2,s7],3,28,8,10,1,2,2138351287898581,27409038784,2239842937626735,47,619⟩,
 ⟨[s11,s12,s1,s2,s7],3,34,8,10,1,2,2546438390358570,30628621408,2654926238250344,47,663⟩,
 ⟨[s11,s12,s1,s2,s7],3,44,6,10,1,2,3274247013051992,35994592448,3394395191216466,47,736⟩,
 ⟨[s11,s12,s1,s2,s7],3,52,6,10,1,2,3899392948834809,40287369280,4028869391217443,47,795⟩,
 ⟨[s11,s12,s1,s2,s7],4,19,8,10,1,2,2018770066058359,26707771472,2132795960373633,54,553⟩,
 ⟨[s11,s12,s1,s2,s7],4,25,8,10,1,2,2462349904600107,29927354096,2583397565556209,54,597⟩,
 ⟨[s11,s12,s1,s2,s7],4,33,8,10,1,2,3087154793979341,34220130928,3217564810456547,54,656⟩,
 ⟨[s11,s12,s1,s2,s7],4,36,8,10,1,2,3331287471311860,35829922240,3465208371109480,54,678⟩,
 ⟨[s11,s12,s1,s2,s9,s7],4,37,8,10,1,2,3412264132835077,36366519344,3547355327072835,54,685⟩,
 ⟨[s11,s12,s1,s2,s10,s7],4,38,8,10,1,2,3472518246758472,36903116448,3608779735436368,54,692⟩,
 ⟨[s11,s12,s1,s2,s10,s7],4,43,6,10,1,2,3894054244807623,39586101968,4036167205686209,54,729⟩,
 ⟨[s11,s12,s1,s2,s3,s7],4,50,6,10,1,2,4362241073049208,43342281696,4512546095008760,54,780⟩,
 ⟨[s11,s12,s1,s2,s7],5,12,8,10,1,2,1908357935433588,27079698368,2037190480610370,62,502⟩,
 ⟨[s11,s12,s1,s2,s7],5,24,8,10,1,2,2895651743082553,33518863616,3038578958495407,62,590⟩,
 ⟨[s11,s12,s1,s2,s7],5,34,8,10,1,2,3789434773376769,38884834656,3944107547319683,62,663⟩,
 ⟨[s11,s12,s1,s2,s5,s7],5,42,6,10,1,2,4468081064214308,43177611488,4632150284981270,62,722⟩,
 ⟨[s11,s12,s1,s2,s7],6,24,8,10,1,2,3404373969800153,37646970240,3570351034109897,69,590⟩,
 ⟨[s11,s12,s1,s2,s7,s8],2,30,8,10,1,2,1695609893944868,24354126368,1776358192353464,40,634⟩,
 ⟨[s11,s12,s1,s2,s7,s8],2,35,8,10,1,2,1983762655690006,27037111888,2070319812170612,40,670⟩,
 ⟨[s11,s12,s1,s2,s7,s8],2,48,6,10,1,2,2802668384494902,34012874240,2904328571962734,40,766⟩,
 ⟨[s11,s12,s1,s2,s7,s8],2,54,6,10,1,2,3214586022999112,37232456864,3323216840153356,40,810⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,23,8,10,1,2,1814663265509847,24726053264,1910324750101651,47,582⟩
]
theorem nBatch_44_ok : nBatch_44.all NormalEntry.ok = true := by decide +kernel
def nBatch_45 : List NormalEntry := [
 ⟨[s11,s12,s1,s2,s7,s8],3,25,8,10,1,2,1942351074453214,25799247472,2040344625099558,47,597⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,26,8,10,1,2,2007088636764399,26335844576,2106248220438013,47,604⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,27,8,10,1,2,2072422005538604,26872441680,2172747622239488,47,612⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,28,8,10,1,2,2138351287898581,27409038784,2239842937626735,47,619⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,34,8,10,1,2,2546438390358570,30628621408,2654926238250344,47,663⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,44,6,10,1,2,3274247013051992,35994592448,3394395191216466,47,736⟩,
 ⟨[s11,s12,s1,s2,s7,s8],3,52,6,10,1,2,3899392948834809,40287369280,4028869391217443,47,795⟩,
 ⟨[s11,s12,s1,s2,s7,s8],4,19,8,10,1,2,2018770066058359,26707771472,2132795960373633,54,553⟩,
 ⟨[s11,s12,s1,s2,s7,s8],4,25,8,10,1,2,2462349904600107,29927354096,2583397565556209,54,597⟩,
 ⟨[s11,s12,s1,s2,s7,s8],4,33,8,10,1,2,3087154793979341,34220130928,3217564810456547,54,656⟩,
 ⟨[s11,s12,s1,s2,s7,s8],4,36,8,10,1,2,3331287471311860,35829922240,3465208371109480,54,678⟩,
 ⟨[s11,s12,s1,s2,s9,s7,s8],4,37,8,10,1,2,3412264132835077,36366519344,3547355327072835,54,685⟩,
 ⟨[s11,s12,s1,s2,s10,s7,s8],4,38,8,10,1,2,3472518246758472,36903116448,3608779735436368,54,692⟩,
 ⟨[s11,s12,s1,s2,s10,s7,s8],4,43,6,10,1,2,3894054244807623,39586101968,4036167205686209,54,729⟩,
 ⟨[s11,s12,s1,s2,s3,s7,s8],4,50,6,10,1,2,4362241073049208,43342281696,4512546095008760,54,780⟩,
 ⟨[s11,s12,s1,s2,s7,s8],5,12,8,10,1,2,1908357935433588,27079698368,2037190480610370,62,502⟩,
 ⟨[s11,s12,s1,s2,s7,s8],5,24,8,10,1,2,2895651743082553,33518863616,3038578958495407,62,590⟩,
 ⟨[s11,s12,s1,s2,s7,s8],5,34,8,10,1,2,3789434773376769,38884834656,3944107547319683,62,663⟩,
 ⟨[s11,s12,s1,s2,s5,s7,s8],5,42,6,10,1,2,4468081064214308,43177611488,4632150284981270,62,722⟩,
 ⟨[s11,s12,s1,s2,s7,s8],6,24,8,10,1,2,3404373969800153,37646970240,3570351034109897,69,590⟩,
 ⟨[s6,s12,s1,s2],2,15,8,10,1,2,497698484943566,7103522750,551569847255356,60,1131⟩,
 ⟨[s6,s12,s1,s2],2,24,8,10,1,2,695904407380820,8528032400,758751729784438,60,1231⟩,
 ⟨[s6,s12,s1,s2],3,15,8,10,1,2,749283447650338,9468192750,822674445567673,71,1131⟩,
 ⟨[s6,s12,s1,s2],3,19,8,10,1,2,857286185004775,10101308150,934683544169950,71,1175⟩,
 ⟨[s6,s12,s1,s2],4,14,8,10,1,2,969121468912090,11674583900,1061026250710142,82,1120⟩,
 ⟨[s6,s12,s1,s2],4,15,8,10,1,2,1000868511529683,11832862750,1093779145052563,82,1131⟩,
 ⟨[s6,s12,s1,s2],5,9,8,10,1,2,1037304205582216,13247859650,1143673795884465,93,1064⟩,
 ⟨[s6,s12,s1,s2],6,8,8,10,1,2,1217310922434788,15454250800,1342160205314810,104,1053⟩,
 ⟨[s6,s12,s1,s2],2,30,8,10,1,2,835781660302948,9477705500,904612956101118,60,1298⟩,
 ⟨[s6,s12,s1,s2],2,48,6,10,1,2,1292605894093921,12326724800,1379389110075747,60,1497⟩,
 ⟨[s6,s12,s1,s2],2,54,6,10,1,2,1457253185444222,13276397900,1550020374820600,60,1564⟩,
 ⟨[s6,s12,s1,s2],3,23,8,10,1,2,968040925827863,10734423550,1049444646240878,71,1220⟩
]
theorem nBatch_45_ok : nBatch_45.all NormalEntry.ok = true := by decide +kernel
def nBatch_46 : List NormalEntry := [
 ⟨[s6,s12,s1,s2],3,25,8,10,1,2,1024450320155968,11050981250,1107857221192903,71,1242⟩,
 ⟨[s6,s12,s1,s2],3,26,8,10,1,2,1052912995070613,11209260100,1137321486419508,71,1253⟩,
 ⟨[s6,s12,s1,s2],3,27,8,10,1,2,1081547670119602,11367538950,1166957751780457,71,1264⟩,
 ⟨[s6,s12,s1,s2],3,28,8,10,1,2,1110354391029247,11525817800,1196766063002062,71,1275⟩,
 ⟨[s6,s12,s1,s2],3,44,6,10,1,2,1594653082046987,14058279400,1697090199011162,71,1453⟩,
 ⟨[s6,s12,s1,s2],3,52,6,10,1,2,1853310813130835,15324510200,1963760652590690,71,1542⟩,
 ⟨[s6,s12,s1,s2],4,19,8,10,1,2,1130502480225116,12465978150,1227436520647308,82,1175⟩,
 ⟨[s6,s12,s1,s2],4,25,8,10,1,2,1330113465568359,13415651250,1433082616339519,82,1242⟩,
 ⟨[s6,s12,s1,s2],4,36,6,10,1,2,1712119305663045,15156718600,1826152825407313,82,1364⟩,
 ⟨[s6,s12,s1,s2],4,37,6,10,1,2,1747880651064701,15314997450,1862920022533797,82,1375⟩,
 ⟨[s6,s12,s1,s2],4,43,6,10,1,2,1966060442630850,16264670550,2087134924448914,82,1442⟩,
 ⟨[s6,s12,s1,s2,s3],4,50,6,10,1,2,2569862838599958,21228221500,2697982138090818,82,1387⟩,
 ⟨[s6,s12,s1,s2],5,12,8,10,1,2,1143685103341039,13722696200,1253085033056376,93,1098⟩,
 ⟨[s6,s12,s1,s2],5,24,8,10,1,2,1596670424883081,15622042400,1718191712250770,93,1231⟩,
 ⟨[s6,s12,s1,s2],5,34,6,10,1,2,1995415820240961,17204830900,2127038238985610,93,1342⟩,
 ⟨[s6,s12,s1,s2,s5],5,42,6,10,1,2,2662730458648486,21709764860,2802437021197863,93,1393⟩,
 ⟨[s6,s12,s1,s2],6,24,8,10,1,2,1896926454937726,17986712400,2038005730626772,104,1231⟩,
 ⟨[s6,s12,s1,s2,s8],2,15,8,10,1,2,857013202496777,13856196680,910891317482497,40,524⟩,
 ⟨[s6,s12,s1,s2,s8],2,24,8,10,1,2,1286316042289047,17969734880,1349172806395145,40,590⟩,
 ⟨[s6,s12,s1,s2,s8],3,15,8,10,1,2,1237791587083058,17356346520,1311190473154163,47,524⟩,
 ⟨[s6,s12,s1,s2,s8],3,19,8,10,1,2,1466449940533677,19184585720,1543856382976422,47,553⟩,
 ⟨[s6,s12,s1,s2,s8],4,14,8,10,1,2,1552172668182512,20399436560,1644086174833224,54,517⟩,
 ⟨[s6,s12,s1,s2,s8],4,15,8,10,1,2,1618570072841913,20856496360,1711489729998403,54,524⟩,
 ⟨[s6,s12,s1,s2,s8],5,9,8,10,1,2,1549378056167595,21614287400,1655756012897594,62,480⟩,
 ⟨[s6,s12,s1,s2,s8],6,8,8,10,1,2,1782388320038790,24657377440,1907246806045452,69,473⟩,
 ⟨[s6,s12,s1,s2,s8],2,30,8,10,1,2,1598411835472572,20712093680,1667254365658922,40,634⟩,
 ⟨[s6,s12,s1,s2,s8],2,48,6,10,1,2,2659030961096413,28939170080,2745830789523519,40,766⟩,
 ⟨[s6,s12,s1,s2,s8],2,54,6,10,1,2,3053989522385068,31681528880,3146775116892426,40,810⟩,
 ⟨[s6,s12,s1,s2,s8],3,23,8,10,1,2,1704315045539928,21012824920,1785729044354313,47,582⟩,
 ⟨[s6,s12,s1,s2,s8],3,25,8,10,1,2,1826700181816360,21926944520,1910117958816565,47,597⟩,
 ⟨[s6,s12,s1,s2,s8],3,26,8,10,1,2,1888755831143607,22384004320,1973175497236722,47,604⟩,
 ⟨[s6,s12,s1,s2,s8],3,27,8,10,1,2,1951386902101812,22841064120,2036808457287837,47,612⟩
]
theorem nBatch_46_ok : nBatch_46.all NormalEntry.ok = true := by decide +kernel
def nBatch_47 : List NormalEntry := [
 ⟨[s6,s12,s1,s2,s8],3,28,8,10,1,2,2014593500618479,23298123920,2101016944897414,47,619⟩,
 ⟨[s6,s12,s1,s2,s8],3,44,6,10,1,2,3104154875885353,30611080720,3206608545650848,47,736⟩,
 ⟨[s6,s12,s1,s2,s8],3,52,6,10,1,2,3704172510240363,34267559120,3814641292749138,47,795⟩,
 ⟨[s6,s12,s1,s2,s8],4,19,8,10,1,2,1890839767263972,22684735560,1987784026443574,54,553⟩,
 ⟨[s6,s12,s1,s2,s8],4,25,8,10,1,2,2316507026709816,25427094360,2419488188924086,54,597⟩,
 ⟨[s6,s12,s1,s2,s8],4,36,6,10,1,2,3150669263930390,30454752160,3264718081708218,54,678⟩,
 ⟨[s6,s12,s1,s2,s9,s8],4,37,6,10,1,2,3228363778268394,30911811960,3343418746552000,54,685⟩,
 ⟨[s6,s12,s1,s2,s10,s8],4,38,6,10,1,2,3285315340092083,31368871760,3401376458881467,54,692⟩,
 ⟨[s6,s12,s1,s2,s10,s8],4,43,6,10,1,2,3690034314798459,33654170760,3811126186116733,54,729⟩,
 ⟨[s6,s12,s1,s2,s3,s8],4,50,6,10,1,2,4133817970833770,36853589360,4261952895692490,54,780⟩,
 ⟨[s6,s12,s1,s2,s8],5,12,8,10,1,2,1771354121941900,22985466800,1880763314427837,62,502⟩,
 ⟨[s6,s12,s1,s2,s8],5,24,8,10,1,2,2723028081299836,28470184400,2844562216809525,62,590⟩,
 ⟨[s6,s12,s1,s2,s13,s8],5,34,6,10,1,2,3581723640880678,33040782400,3713361895576827,62,663⟩,
 ⟨[s6,s12,s1,s2,s5,s8],5,42,6,10,1,2,4229857608695727,36697260800,4369579158741044,62,722⟩,
 ⟨[s6,s12,s1,s2,s8],6,24,8,10,1,2,3201933074431716,31970334240,3343026333742602,69,590⟩,
 ⟨[s6,s12,s1,s2,s7],2,15,8,10,1,2,857013202496777,13856196680,910891317482497,40,524⟩,
 ⟨[s6,s12,s1,s2,s7],2,24,8,10,1,2,1286316042289047,17969734880,1349172806395145,40,590⟩,
 ⟨[s6,s12,s1,s2,s7],3,15,8,10,1,2,1237791587083058,17356346520,1311190473154163,47,524⟩,
 ⟨[s6,s12,s1,s2,s7],3,19,8,10,1,2,1466449940533677,19184585720,1543856382976422,47,553⟩,
 ⟨[s6,s12,s1,s2,s7],4,14,8,10,1,2,1552172668182512,20399436560,1644086174833224,54,517⟩,
 ⟨[s6,s12,s1,s2,s7],4,15,8,10,1,2,1618570072841913,20856496360,1711489729998403,54,524⟩,
 ⟨[s6,s12,s1,s2,s7],5,9,8,10,1,2,1549378056167595,21614287400,1655756012897594,62,480⟩,
 ⟨[s6,s12,s1,s2,s7],6,8,8,10,1,2,1782388320038790,24657377440,1907246806045452,69,473⟩,
 ⟨[s6,s12,s1,s2,s7],2,30,8,10,1,2,1598411835472572,20712093680,1667254365658922,40,634⟩,
 ⟨[s6,s12,s1,s2,s7],2,48,6,10,1,2,2659030961096413,28939170080,2745830789523519,40,766⟩,
 ⟨[s6,s12,s1,s2,s7],2,54,6,10,1,2,3053989522385068,31681528880,3146775116892426,40,810⟩,
 ⟨[s6,s12,s1,s2,s7],3,23,8,10,1,2,1704315045539928,21012824920,1785729044354313,47,582⟩,
 ⟨[s6,s12,s1,s2,s7],3,25,8,10,1,2,1826700181816360,21926944520,1910117958816565,47,597⟩,
 ⟨[s6,s12,s1,s2,s7],3,26,8,10,1,2,1888755831143607,22384004320,1973175497236722,47,604⟩,
 ⟨[s6,s12,s1,s2,s7],3,27,8,10,1,2,1951386902101812,22841064120,2036808457287837,47,612⟩,
 ⟨[s6,s12,s1,s2,s7],3,28,8,10,1,2,2014593500618479,23298123920,2101016944897414,47,619⟩,
 ⟨[s6,s12,s1,s2,s7],3,44,6,10,1,2,3104154875885353,30611080720,3206608545650848,47,736⟩
]
theorem nBatch_47_ok : nBatch_47.all NormalEntry.ok = true := by decide +kernel
def nBatch_48 : List NormalEntry := [
 ⟨[s6,s12,s1,s2,s7],3,52,6,10,1,2,3704172510240363,34267559120,3814641292749138,47,795⟩,
 ⟨[s6,s12,s1,s2,s7],4,19,8,10,1,2,1890839767263972,22684735560,1987784026443574,54,553⟩,
 ⟨[s6,s12,s1,s2,s7],4,25,8,10,1,2,2316507026709816,25427094360,2419488188924086,54,597⟩,
 ⟨[s6,s12,s1,s2,s7],4,36,6,10,1,2,3150669263930390,30454752160,3264718081708218,54,678⟩,
 ⟨[s6,s12,s1,s2,s9,s7],4,37,6,10,1,2,3228363778268394,30911811960,3343418746552000,54,685⟩,
 ⟨[s6,s12,s1,s2,s10,s7],4,38,6,10,1,2,3285315340092083,31368871760,3401376458881467,54,692⟩,
 ⟨[s6,s12,s1,s2,s10,s7],4,43,6,10,1,2,3690034314798459,33654170760,3811126186116733,54,729⟩,
 ⟨[s6,s12,s1,s2,s3,s7],4,50,6,10,1,2,4133817970833770,36853589360,4261952895692490,54,780⟩,
 ⟨[s6,s12,s1,s2,s7],5,12,8,10,1,2,1771354121941900,22985466800,1880763314427837,62,502⟩,
 ⟨[s6,s12,s1,s2,s7],5,24,8,10,1,2,2723028081299836,28470184400,2844562216809525,62,590⟩,
 ⟨[s6,s12,s1,s2,s7],5,34,6,10,1,2,3581723640880678,33040782400,3713361895576827,62,663⟩,
 ⟨[s6,s12,s1,s2,s5,s7],5,42,6,10,1,2,4229857608695727,36697260800,4369579158741044,62,722⟩,
 ⟨[s6,s12,s1,s2,s7],6,24,8,10,1,2,3201933074431716,31970334240,3343026333742602,69,590⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,15,8,10,1,2,857013202496777,13856196680,910891317482497,40,524⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,24,8,10,1,2,1286316042289047,17969734880,1349172806395145,40,590⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,15,8,10,1,2,1237791587083058,17356346520,1311190473154163,47,524⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,19,8,10,1,2,1466449940533677,19184585720,1543856382976422,47,553⟩,
 ⟨[s6,s12,s1,s2,s7,s8],4,14,8,10,1,2,1552172668182512,20399436560,1644086174833224,54,517⟩,
 ⟨[s6,s12,s1,s2,s7,s8],4,15,8,10,1,2,1618570072841913,20856496360,1711489729998403,54,524⟩,
 ⟨[s6,s12,s1,s2,s7,s8],5,9,8,10,1,2,1549378056167595,21614287400,1655756012897594,62,480⟩,
 ⟨[s6,s12,s1,s2,s7,s8],6,8,8,10,1,2,1782388320038790,24657377440,1907246806045452,69,473⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,30,8,10,1,2,1598411835472572,20712093680,1667254365658922,40,634⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,48,6,10,1,2,2659030961096413,28939170080,2745830789523519,40,766⟩,
 ⟨[s6,s12,s1,s2,s7,s8],2,54,6,10,1,2,3053989522385068,31681528880,3146775116892426,40,810⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,23,8,10,1,2,1704315045539928,21012824920,1785729044354313,47,582⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,25,8,10,1,2,1826700181816360,21926944520,1910117958816565,47,597⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,26,8,10,1,2,1888755831143607,22384004320,1973175497236722,47,604⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,27,8,10,1,2,1951386902101812,22841064120,2036808457287837,47,612⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,28,8,10,1,2,2014593500618479,23298123920,2101016944897414,47,619⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,44,6,10,1,2,3104154875885353,30611080720,3206608545650848,47,736⟩,
 ⟨[s6,s12,s1,s2,s7,s8],3,52,6,10,1,2,3704172510240363,34267559120,3814641292749138,47,795⟩,
 ⟨[s6,s12,s1,s2,s7,s8],4,19,8,10,1,2,1890839767263972,22684735560,1987784026443574,54,553⟩
]
theorem nBatch_48_ok : nBatch_48.all NormalEntry.ok = true := by decide +kernel
def nBatch_49 : List NormalEntry := [
 ⟨[s6,s12,s1,s2,s7,s8],4,25,8,10,1,2,2316507026709816,25427094360,2419488188924086,54,597⟩,
 ⟨[s6,s12,s1,s2,s7,s8],4,36,6,10,1,2,3150669263930390,30454752160,3264718081708218,54,678⟩,
 ⟨[s6,s12,s1,s2,s9,s7,s8],4,37,6,10,1,2,3228363778268394,30911811960,3343418746552000,54,685⟩,
 ⟨[s6,s12,s1,s2,s10,s7,s8],4,38,6,10,1,2,3285315340092083,31368871760,3401376458881467,54,692⟩,
 ⟨[s6,s12,s1,s2,s10,s7,s8],4,43,6,10,1,2,3690034314798459,33654170760,3811126186116733,54,729⟩,
 ⟨[s6,s12,s1,s2,s3,s7,s8],4,50,6,10,1,2,4133817970833770,36853589360,4261952895692490,54,780⟩,
 ⟨[s6,s12,s1,s2,s7,s8],5,12,8,10,1,2,1771354121941900,22985466800,1880763314427837,62,502⟩,
 ⟨[s6,s12,s1,s2,s7,s8],5,24,8,10,1,2,2723028081299836,28470184400,2844562216809525,62,590⟩,
 ⟨[s6,s12,s1,s2,s7,s8],5,34,6,10,1,2,3581723640880678,33040782400,3713361895576827,62,663⟩,
 ⟨[s6,s12,s1,s2,s5,s7,s8],5,42,6,10,1,2,4229857608695727,36697260800,4369579158741044,62,722⟩,
 ⟨[s6,s12,s1,s2,s7,s8],6,24,8,10,1,2,3201933074431716,31970334240,3343026333742602,69,590⟩,
 ⟨[s14,s15,s1,s2],2,15,8,10,1,1,748518149012434,11146270700,832954276534456,60,1131⟩,
 ⟨[s14,s15,s1,s2],2,24,8,10,1,1,1019640339148071,13357269920,1117904831849175,60,1231⟩,
 ⟨[s14,s15,s1,s2],3,15,8,10,1,1,1105031144366542,14876906700,1220225619193082,71,1131⟩,
 ⟨[s14,s15,s1,s2],3,19,8,10,1,1,1250194499029066,15859573020,1371551959586670,71,1175⟩,
 ⟨[s14,s15,s1,s2],4,14,8,10,1,1,1419087537840222,18361876120,1563495352125646,82,1120⟩,
 ⟨[s14,s15,s1,s2],4,15,8,10,1,1,1461544517901100,18607542700,1607497340032158,82,1131⟩,
 ⟨[s14,s15,s1,s2],5,9,8,10,1,1,1526319359696389,20864179220,1693734913580953,93,1064⟩,
 ⟨[s14,s15,s1,s2],6,8,8,10,1,1,1787829404122728,24349148640,1984424206163232,104,1053⟩,
 ⟨[s14,s15,s1,s2],2,30,8,10,1,1,1212084157688684,14831269400,1319567560509176,60,1298⟩,
 ⟨[s14,s15,s1,s2],2,35,8,10,1,1,1379088303648587,16059602300,1494254131568569,60,1353⟩,
 ⟨[s14,s15,s1,s2],2,41,8,10,1,1,1587316268286603,17533601780,1711701006325973,60,1420⟩,
 ⟨[s14,s15,s1,s2],2,48,8,10,1,1,1841035144874568,19253267840,1976175278053224,60,1497⟩,
 ⟨[s14,s15,s1,s2],2,54,8,10,1,1,2067753806512940,20727267320,2212112849810984,60,1564⟩,
 ⟨[s14,s15,s1,s2],3,23,8,10,1,1,1399035821065277,16842239340,1526556267353945,71,1220⟩,
 ⟨[s14,s15,s1,s2],3,25,8,10,1,1,1474956166909337,17333572500,1605558106063537,71,1242⟩,
 ⟨[s14,s15,s1,s2],3,26,8,10,1,1,1513509693264887,17579239080,1645652378851853,71,1253⟩,
 ⟨[s14,s15,s1,s2],3,27,8,10,1,1,1552300280316586,17824905660,1685983712336318,71,1264⟩,
 ⟨[s14,s15,s1,s2],3,28,8,10,1,1,1591327975069124,18070572240,1726552153521622,71,1275⟩,
 ⟨[s14,s15,s1,s2],3,34,8,10,1,1,1830472184662347,19544571720,1974940841711441,71,1342⟩,
 ⟨[s14,s15,s1,s2],3,39,8,10,1,1,2036278252690530,20772904620,2188450641903454,71,1397⟩,
 ⟨[s14,s15,s1,s2],3,42,8,10,1,1,2162606613300271,21509904360,2319401241811493,71,1431⟩
]
theorem nBatch_49_ok : nBatch_49.all NormalEntry.ok = true := by decide +kernel
def nBatch_50 : List NormalEntry := [
 ⟨[s14,s15,s1,s2],3,44,8,10,1,1,2248010791611842,22001237520,2407886912988596,71,1453⟩,
 ⟨[s14,s15,s1,s2],3,52,8,10,1,1,2599110082612135,23966570160,2771312175451017,71,1542⟩,
 ⟨[s14,s15,s1,s2],4,19,8,10,1,1,1633671218669954,19590209020,1785804072183548,82,1175⟩,
 ⟨[s14,s15,s1,s2],4,25,8,10,1,1,1898906117994127,21064208500,2060309018581525,82,1242⟩,
 ⟨[s14,s15,s1,s2],4,33,8,10,1,1,2268469245949497,23029541140,2442232209301967,82,1331⟩,
 ⟨[s14,s15,s1,s2],4,36,8,10,1,1,2410966935121743,23766540880,2589364922011115,82,1364⟩,
 ⟨[s14,s15,s1,s2],4,37,8,10,1,1,2458940268117076,24012207460,2638883262852082,82,1375⟩,
 ⟨[s14,s15,s1,s2],4,43,8,10,1,1,2751758651905020,25486206940,2940971693713830,82,1442⟩,
 ⟨[s14,s15,s1,s2,s3],4,50,8,10,1,1,3445600510561959,33288682200,3645634690099407,82,1387⟩,
 ⟨[s14,s15,s1,s2],5,12,8,10,1,1,1671154386248585,21601178960,1843217747908655,93,1098⟩,
 ⟨[s14,s15,s1,s2],5,24,8,10,1,1,2271183060610643,24549177920,2461837653372737,93,1231⟩,
 ⟨[s14,s15,s1,s2],5,34,8,10,1,1,2800990964475167,27005843720,3007138249822281,93,1342⟩,
 ⟨[s14,s15,s1,s2,s5],5,42,8,10,1,1,3578024093023734,34080736088,3796570641998592,93,1393⟩,
 ⟨[s14,s15,s1,s2],6,24,8,10,1,1,2688365181129686,28279813920,2909816473912110,104,1231⟩,
 ⟨[s14,s15,s1,s2,s8],2,30,8,10,1,1,1974714332858308,32497028384,2082215401437784,40,634⟩,
 ⟨[s14,s15,s1,s2,s8],2,35,8,10,1,1,2296328091174129,36072522224,2411513932014035,40,670⟩,
 ⟨[s14,s15,s1,s2,s8],2,41,8,10,1,1,2703400489741462,40363114832,2827808057293884,40,714⟩,
 ⟨[s14,s15,s1,s2,s8],2,48,8,10,1,1,3207460211877060,45368806208,3342626460594084,40,766⟩,
 ⟨[s14,s15,s1,s2,s8],2,54,8,10,1,1,3664490143453787,49659398816,3808878118883327,40,810⟩,
 ⟨[s14,s15,s1,s2,s8],3,23,8,10,1,1,2135309940777342,33013369680,2262846558196350,47,582⟩,
 ⟨[s14,s15,s1,s2,s8],3,25,8,10,1,1,2277206028569729,34443567216,2407825077718645,47,597⟩,
 ⟨[s14,s15,s1,s2,s8],3,26,8,10,1,1,2349352529337882,35158665984,2481512794351752,47,604⟩,
 ⟨[s14,s15,s1,s2,s8],3,27,8,10,1,1,2422139512298796,35873764752,2555840993177620,47,612⟩,
 ⟨[s14,s15,s1,s2,s8],3,28,8,10,1,1,2495567084658356,36588863520,2630809781402134,47,619⟩,
 ⟨[s14,s15,s1,s2,s8],3,34,8,10,1,1,2949582116528378,40879456128,3094072108461880,47,663⟩,
 ⟨[s14,s15,s1,s2,s8],3,39,8,10,1,1,3345541375900368,44454949968,3497737447158640,47,700⟩,
 ⟨[s14,s15,s1,s2,s8],3,42,8,10,1,1,3590802700755507,46600246272,3747622419608641,47,722⟩,
 ⟨[s14,s15,s1,s2,s8],3,44,8,10,1,1,3757512585450209,48030443808,3917414736033251,47,736⟩,
 ⟨[s14,s15,s1,s2,s8],3,52,8,10,1,1,4449971779721664,53751233952,4622203657224338,47,795⟩,
 ⟨[s14,s15,s1,s2,s8],4,19,8,10,1,1,2394008505708810,35675007280,2546157444020664,54,553⟩,
 ⟨[s14,s15,s1,s2,s8],4,25,8,10,1,1,2885299679135584,39965599888,3046721481114370,54,597⟩,
 ⟨[s14,s15,s1,s2,s8],4,33,8,10,1,1,3578862749136682,45686390032,3752648369338044,54,656⟩
]
theorem nBatch_50_ok : nBatch_50.all NormalEntry.ok = true := by decide +kernel
def nBatch_51 : List NormalEntry := [
 ⟨[s14,s15,s1,s2,s8],4,36,8,10,1,1,3849516893389088,47831686336,4027938945423916,54,678⟩,
 ⟨[s14,s15,s1,s2,s9,s8],4,37,8,10,1,1,3939423395320769,48546785104,4119390924633419,54,685⟩,
 ⟨[s14,s15,s1,s2,s10,s8],4,38,8,10,1,1,4008652025248490,49261883872,4190165031838962,54,692⟩,
 ⟨[s14,s15,s1,s2,s10,s8],4,43,8,10,1,1,4475732524072630,52837377712,4664972917052212,54,729⟩,
 ⟨[s14,s15,s1,s2,s3,s8],4,50,8,10,1,1,5009555642795771,57843069088,5209614376720107,54,780⟩,
 ⟨[s14,s15,s1,s2,s8],5,12,8,10,1,1,2298823404849446,36191348576,2470901356679132,62,502⟩,
 ⟨[s14,s15,s1,s2,s8],5,24,8,10,1,1,3397540717027398,44772533792,3588215533145364,62,590⟩,
 ⟨[s14,s15,s1,s2,s13,s8],5,34,8,10,1,1,4387298785114884,51923521472,4593470988139750,62,663⟩,
 ⟨[s14,s15,s1,s2,s5,s8],5,42,8,10,1,1,5145151243070975,57644311616,5363721355621361,62,722⟩,
 ⟨[s14,s15,s1,s2,s8],6,24,8,10,1,1,3993371800623676,50294566464,4214845108158644,69,590⟩,
 ⟨[s14,s15,s1,s2,s7],2,30,8,10,1,1,1974714332858308,32497028384,2082215401437784,40,634⟩,
 ⟨[s14,s15,s1,s2,s7],2,35,8,10,1,1,2296328091174129,36072522224,2411513932014035,40,670⟩,
 ⟨[s14,s15,s1,s2,s7],2,41,8,10,1,1,2703400489741462,40363114832,2827808057293884,40,714⟩,
 ⟨[s14,s15,s1,s2,s7],2,48,8,10,1,1,3207460211877060,45368806208,3342626460594084,40,766⟩,
 ⟨[s14,s15,s1,s2,s7],2,54,8,10,1,1,3664490143453787,49659398816,3808878118883327,40,810⟩,
 ⟨[s14,s15,s1,s2,s7],3,23,8,10,1,1,2135309940777342,33013369680,2262846558196350,47,582⟩,
 ⟨[s14,s15,s1,s2,s7],3,25,8,10,1,1,2277206028569729,34443567216,2407825077718645,47,597⟩,
 ⟨[s14,s15,s1,s2,s7],3,26,8,10,1,1,2349352529337882,35158665984,2481512794351752,47,604⟩,
 ⟨[s14,s15,s1,s2,s7],3,27,8,10,1,1,2422139512298796,35873764752,2555840993177620,47,612⟩,
 ⟨[s14,s15,s1,s2,s7],3,28,8,10,1,1,2495567084658356,36588863520,2630809781402134,47,619⟩,
 ⟨[s14,s15,s1,s2,s7],3,34,8,10,1,1,2949582116528378,40879456128,3094072108461880,47,663⟩,
 ⟨[s14,s15,s1,s2,s7],3,39,8,10,1,1,3345541375900368,44454949968,3497737447158640,47,700⟩,
 ⟨[s14,s15,s1,s2,s7],3,42,8,10,1,1,3590802700755507,46600246272,3747622419608641,47,722⟩,
 ⟨[s14,s15,s1,s2,s7],3,44,8,10,1,1,3757512585450209,48030443808,3917414736033251,47,736⟩,
 ⟨[s14,s15,s1,s2,s7],3,52,8,10,1,1,4449971779721664,53751233952,4622203657224338,47,795⟩,
 ⟨[s14,s15,s1,s2,s7],4,19,8,10,1,1,2394008505708810,35675007280,2546157444020664,54,553⟩,
 ⟨[s14,s15,s1,s2,s7],4,25,8,10,1,1,2885299679135584,39965599888,3046721481114370,54,597⟩,
 ⟨[s14,s15,s1,s2,s7],4,33,8,10,1,1,3578862749136682,45686390032,3752648369338044,54,656⟩,
 ⟨[s14,s15,s1,s2,s7],4,36,8,10,1,1,3849516893389088,47831686336,4027938945423916,54,678⟩,
 ⟨[s14,s15,s1,s2,s9,s7],4,37,8,10,1,1,3939423395320769,48546785104,4119390924633419,54,685⟩,
 ⟨[s14,s15,s1,s2,s10,s7],4,38,8,10,1,1,4008652025248490,49261883872,4190165031838962,54,692⟩,
 ⟨[s14,s15,s1,s2,s10,s7],4,43,8,10,1,1,4475732524072630,52837377712,4664972917052212,54,729⟩
]
theorem nBatch_51_ok : nBatch_51.all NormalEntry.ok = true := by decide +kernel
def nBatch_52 : List NormalEntry := [
 ⟨[s14,s15,s1,s2,s3,s7],4,50,8,10,1,1,5009555642795771,57843069088,5209614376720107,54,780⟩,
 ⟨[s14,s15,s1,s2,s7],5,12,8,10,1,1,2298823404849446,36191348576,2470901356679132,62,502⟩,
 ⟨[s14,s15,s1,s2,s7],5,24,8,10,1,1,3397540717027398,44772533792,3588215533145364,62,590⟩,
 ⟨[s14,s15,s1,s2,s7],5,34,8,10,1,1,4387298785114884,51923521472,4593470988139750,62,663⟩,
 ⟨[s14,s15,s1,s2,s5,s7],5,42,8,10,1,1,5145151243070975,57644311616,5363721355621361,62,722⟩,
 ⟨[s14,s15,s1,s2,s7],6,24,8,10,1,1,3993371800623676,50294566464,4214845108158644,69,590⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,30,8,10,1,1,1974714332858308,32497028384,2082215401437784,40,634⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,35,8,10,1,1,2296328091174129,36072522224,2411513932014035,40,670⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,41,8,10,1,1,2703400489741462,40363114832,2827808057293884,40,714⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,48,8,10,1,1,3207460211877060,45368806208,3342626460594084,40,766⟩,
 ⟨[s14,s15,s1,s2,s7,s8],2,54,8,10,1,1,3664490143453787,49659398816,3808878118883327,40,810⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,23,8,10,1,1,2135309940777342,33013369680,2262846558196350,47,582⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,25,8,10,1,1,2277206028569729,34443567216,2407825077718645,47,597⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,26,8,10,1,1,2349352529337882,35158665984,2481512794351752,47,604⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,27,8,10,1,1,2422139512298796,35873764752,2555840993177620,47,612⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,28,8,10,1,1,2495567084658356,36588863520,2630809781402134,47,619⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,34,8,10,1,1,2949582116528378,40879456128,3094072108461880,47,663⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,39,8,10,1,1,3345541375900368,44454949968,3497737447158640,47,700⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,42,8,10,1,1,3590802700755507,46600246272,3747622419608641,47,722⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,44,8,10,1,1,3757512585450209,48030443808,3917414736033251,47,736⟩,
 ⟨[s14,s15,s1,s2,s7,s8],3,52,8,10,1,1,4449971779721664,53751233952,4622203657224338,47,795⟩,
 ⟨[s14,s15,s1,s2,s7,s8],4,19,8,10,1,1,2394008505708810,35675007280,2546157444020664,54,553⟩,
 ⟨[s14,s15,s1,s2,s7,s8],4,25,8,10,1,1,2885299679135584,39965599888,3046721481114370,54,597⟩,
 ⟨[s14,s15,s1,s2,s7,s8],4,33,8,10,1,1,3578862749136682,45686390032,3752648369338044,54,656⟩,
 ⟨[s14,s15,s1,s2,s7,s8],4,36,8,10,1,1,3849516893389088,47831686336,4027938945423916,54,678⟩,
 ⟨[s14,s15,s1,s2,s9,s7,s8],4,37,8,10,1,1,3939423395320769,48546785104,4119390924633419,54,685⟩,
 ⟨[s14,s15,s1,s2,s10,s7,s8],4,38,8,10,1,1,4008652025248490,49261883872,4190165031838962,54,692⟩,
 ⟨[s14,s15,s1,s2,s10,s7,s8],4,43,8,10,1,1,4475732524072630,52837377712,4664972917052212,54,729⟩,
 ⟨[s14,s15,s1,s2,s3,s7,s8],4,50,8,10,1,1,5009555642795771,57843069088,5209614376720107,54,780⟩,
 ⟨[s14,s15,s1,s2,s7,s8],5,12,8,10,1,1,2298823404849446,36191348576,2470901356679132,62,502⟩,
 ⟨[s14,s15,s1,s2,s7,s8],5,24,8,10,1,1,3397540717027398,44772533792,3588215533145364,62,590⟩,
 ⟨[s14,s15,s1,s2,s7,s8],5,34,8,10,1,1,4387298785114884,51923521472,4593470988139750,62,663⟩
]
theorem nBatch_52_ok : nBatch_52.all NormalEntry.ok = true := by decide +kernel
def nBatch_53 : List NormalEntry := [
 ⟨[s14,s15,s1,s2,s5,s7,s8],5,42,8,10,1,1,5145151243070975,57644311616,5363721355621361,62,722⟩,
 ⟨[s14,s15,s1,s2,s7,s8],6,24,8,10,1,1,3993371800623676,50294566464,4214845108158644,69,590⟩,
 ⟨[s6,s15,s1,s2],2,15,8,10,1,2,489136396875174,7103522750,543007759186964,60,1131⟩,
 ⟨[s6,s15,s1,s2],2,24,8,10,1,2,679731257681757,8528032400,742578580085375,60,1231⟩,
 ⟨[s6,s15,s1,s2],3,15,8,10,1,2,732238555955683,9468192750,805629553873018,71,1131⟩,
 ⟨[s6,s15,s1,s2],3,19,8,10,1,2,836165782247823,10101308150,913563141412998,71,1175⟩,
 ⟨[s6,s15,s1,s2],4,14,8,10,1,2,944632537174534,11674583900,1036537318972586,82,1120⟩,
 ⟨[s6,s15,s1,s2],4,15,8,10,1,2,975340844176128,11832862750,1068251477699008,82,1131⟩,
 ⟨[s6,s15,s1,s2],5,9,8,10,1,2,1007121334025164,13247859650,1113490924327413,93,1064⟩,
 ⟨[s6,s15,s1,s2],6,8,8,10,1,2,1179774709579769,15454250800,1304623992459791,104,1053⟩,
 ⟨[s6,s15,s1,s2],2,30,8,10,1,2,813591534489529,9477705500,882422830287699,60,1298⟩,
 ⟨[s6,s15,s1,s2],2,35,8,10,1,2,935019639045740,10269099750,1008837579339370,60,1353⟩,
 ⟨[s6,s15,s1,s2],3,23,8,10,1,2,942509745033934,10734423550,1023913465446949,71,1220⟩,
 ⟨[s6,s15,s1,s2],3,25,8,10,1,2,996588023286148,11050981250,1079994924323083,71,1242⟩,
 ⟨[s6,s15,s1,s2],3,26,8,10,1,2,1023853710815527,11209260100,1108262202164422,71,1253⟩,
 ⟨[s6,s15,s1,s2],3,27,8,10,1,2,1051270444314015,11367538950,1136680525974870,71,1264⟩,
 ⟨[s6,s15,s1,s2],3,28,8,10,1,2,1078838265500035,11525817800,1165249937472850,71,1275⟩,
 ⟨[s6,s15,s1,s2],3,34,8,10,1,2,1253003950183700,12475490900,1345425164028275,71,1342⟩,
 ⟨[s6,s15,s1,s2],3,39,8,10,1,2,1406207044324164,13266885150,1503636209728539,71,1397⟩,
 ⟨[s6,s15,s1,s2],3,42,8,10,1,2,1500348174440673,13741721700,1600782110780928,71,1431⟩,
 ⟨[s6,s15,s1,s2],3,44,8,10,1,2,1564033596045932,14058279400,1666470713010107,71,1453⟩,
 ⟨[s6,s15,s1,s2],4,19,8,10,1,2,1099996941812170,12465978150,1196930982234362,82,1175⟩,
 ⟨[s6,s15,s1,s2],4,25,8,10,1,2,1291512492826237,13415651250,1394481643597397,82,1242⟩,
 ⟨[s6,s15,s1,s2],4,33,8,10,1,2,1560147419014467,14681882050,1671163383584251,82,1331⟩,
 ⟨[s6,s15,s1,s2],4,36,8,10,1,2,1667498366574722,15156718600,1781531886318990,82,1364⟩,
 ⟨[s6,s15,s1,s2],4,37,8,10,1,2,1703651877794882,15314997450,1818691249263978,82,1375⟩,
 ⟨[s6,s15,s1,s2],4,43,8,10,1,2,1924456801380681,16264670550,2045531283198745,82,1442⟩,
 ⟨[s6,s15,s1,s2,s3],4,50,6,10,0,1,2531890114119072,21228221500,2660009413609932,82,1387⟩,
 ⟨[s6,s15,s1,s2],5,12,8,10,1,2,1111960672527348,13722696200,1221360602242685,93,1098⟩,
 ⟨[s6,s15,s1,s2],5,24,8,10,1,2,1548958017233933,15622042400,1670479304601622,93,1231⟩,
 ⟨[s6,s15,s1,s2],5,34,8,10,1,2,1938488269044622,17204830900,2070110687789271,93,1342⟩,
 ⟨[s6,s15,s1,s2,s5],5,42,8,10,1,2,2609943565079232,21709764860,2749650127628609,93,1393⟩
]
theorem nBatch_53_ok : nBatch_53.all NormalEntry.ok = true := by decide +kernel
def nBatch_54 : List NormalEntry := [
 ⟨[s6,s15,s1,s2],6,25,8,10,1,2,1881362261711286,18144991250,2023455911950896,104,1242⟩,
 ⟨[s6,s15,s1,s2,s8],2,15,8,10,1,2,848451114428385,13856196680,902329229414105,40,524⟩,
 ⟨[s6,s15,s1,s2,s8],2,24,8,10,1,2,1270142892589984,17969734880,1332999656696082,40,590⟩,
 ⟨[s6,s15,s1,s2,s8],3,15,8,10,1,2,1220746695388403,17356346520,1294145581459508,47,524⟩,
 ⟨[s6,s15,s1,s2,s8],3,19,8,10,1,2,1445329537776725,19184585720,1522735980219470,47,553⟩,
 ⟨[s6,s15,s1,s2,s8],4,14,8,10,1,2,1527683736444956,20399436560,1619597243095668,54,517⟩,
 ⟨[s6,s15,s1,s2,s8],4,15,8,10,1,2,1593042405488358,20856496360,1685962062644848,54,524⟩,
 ⟨[s6,s15,s1,s2,s8],5,9,8,10,1,2,1519195184610543,21614287400,1625573141340542,62,480⟩,
 ⟨[s6,s15,s1,s2,s8],6,8,8,10,1,2,1744852107183770,24657377440,1869710593190432,69,473⟩,
 ⟨[s6,s15,s1,s2,s8],2,30,8,10,1,2,1576221709659153,20712093680,1645064239845503,40,634⟩,
 ⟨[s6,s15,s1,s2,s8],2,35,8,10,1,2,1852259426571282,22997392680,1926090095157842,40,670⟩,
 ⟨[s6,s15,s1,s2,s8],3,23,8,10,1,2,1678783864746000,21012824920,1760197863560385,47,582⟩,
 ⟨[s6,s15,s1,s2,s8],3,25,8,10,1,2,1798837884946540,21926944520,1882255661946745,47,597⟩,
 ⟨[s6,s15,s1,s2,s8],3,26,8,10,1,2,1859696546888522,22384004320,1944116212981637,47,604⟩,
 ⟨[s6,s15,s1,s2,s8],3,27,8,10,1,2,1921109676296226,22841064120,2006531231482251,47,612⟩,
 ⟨[s6,s15,s1,s2,s8],3,28,8,10,1,2,1983077375089267,23298123920,2069500819368202,47,619⟩,
 ⟨[s6,s15,s1,s2,s8],3,34,8,10,1,2,2372113882049732,26040482720,2464548660886127,47,663⟩,
 ⟨[s6,s15,s1,s2,s8],3,39,8,10,1,2,2715470167534002,28325781720,2812914391834947,47,700⟩,
 ⟨[s6,s15,s1,s2,s8],3,42,8,10,1,2,2928544261895910,29696961120,3028994153475585,47,722⟩,
 ⟨[s6,s15,s1,s2,s8],3,44,8,10,1,2,3073535389884298,30611080720,3175989059649793,47,736⟩,
 ⟨[s6,s15,s1,s2,s8],4,19,8,10,1,2,1860334228851026,22684735560,1957278488030628,54,553⟩,
 ⟨[s6,s15,s1,s2,s8],4,25,8,10,1,2,2277906053967694,25427094360,2380887216181964,54,597⟩,
 ⟨[s6,s15,s1,s2,s8],4,33,8,10,1,2,2870540922201651,29083572760,2981571288462145,54,656⟩,
 ⟨[s6,s15,s1,s2,s8],4,36,8,10,1,2,3106048324842067,30454752160,3220097142619895,54,678⟩,
 ⟨[s6,s15,s1,s2,s9,s8],4,37,8,10,1,2,3184135004998574,30911811960,3299189973282180,54,685⟩,
 ⟨[s6,s15,s1,s2,s10,s8],4,38,8,10,1,2,3241491693307703,31368871760,3357552812097087,54,692⟩,
 ⟨[s6,s15,s1,s2,s10,s8],4,43,8,10,1,2,3648430673548291,33654170760,3769522544866565,54,729⟩,
 ⟨[s6,s15,s1,s2,s3,s8],4,50,6,10,0,1,4095845246352884,36853589360,4223980171211604,54,780⟩,
 ⟨[s6,s15,s1,s2,s8],5,12,8,10,1,2,1739629691128209,22985466800,1849038883614146,62,502⟩,
 ⟨[s6,s15,s1,s2,s8],5,24,8,10,1,2,2675315673650687,28470184400,2796849809160376,62,590⟩,
 ⟨[s6,s15,s1,s2,s13,s8],5,34,8,10,1,2,3524796089684338,33040782400,3656434344380487,62,663⟩,
 ⟨[s6,s15,s1,s2,s5,s8],5,42,8,10,1,2,4177070715126473,36697260800,4316792265171790,62,722⟩
]
theorem nBatch_54_ok : nBatch_54.all NormalEntry.ok = true := by decide +kernel
def nBatch_55 : List NormalEntry := [
 ⟨[s6,s15,s1,s2,s8],6,25,8,10,1,2,3236043518106821,32427394040,3378151450749221,69,597⟩,
 ⟨[s6,s15,s1,s2,s7],2,15,8,10,1,2,848451114428385,13856196680,902329229414105,40,524⟩,
 ⟨[s6,s15,s1,s2,s7],2,24,8,10,1,2,1270142892589984,17969734880,1332999656696082,40,590⟩,
 ⟨[s6,s15,s1,s2,s7],3,15,8,10,1,2,1220746695388403,17356346520,1294145581459508,47,524⟩,
 ⟨[s6,s15,s1,s2,s7],3,19,8,10,1,2,1445329537776725,19184585720,1522735980219470,47,553⟩,
 ⟨[s6,s15,s1,s2,s7],4,14,8,10,1,2,1527683736444956,20399436560,1619597243095668,54,517⟩,
 ⟨[s6,s15,s1,s2,s7],4,15,8,10,1,2,1593042405488358,20856496360,1685962062644848,54,524⟩,
 ⟨[s6,s15,s1,s2,s7],5,9,8,10,1,2,1519195184610543,21614287400,1625573141340542,62,480⟩,
 ⟨[s6,s15,s1,s2,s7],6,8,8,10,1,2,1744852107183770,24657377440,1869710593190432,69,473⟩,
 ⟨[s6,s15,s1,s2,s7],2,30,8,10,1,2,1576221709659153,20712093680,1645064239845503,40,634⟩,
 ⟨[s6,s15,s1,s2,s7],2,35,8,10,1,2,1852259426571282,22997392680,1926090095157842,40,670⟩,
 ⟨[s6,s15,s1,s2,s7],3,23,8,10,1,2,1678783864746000,21012824920,1760197863560385,47,582⟩,
 ⟨[s6,s15,s1,s2,s7],3,25,8,10,1,2,1798837884946540,21926944520,1882255661946745,47,597⟩,
 ⟨[s6,s15,s1,s2,s7],3,26,8,10,1,2,1859696546888522,22384004320,1944116212981637,47,604⟩,
 ⟨[s6,s15,s1,s2,s7],3,27,8,10,1,2,1921109676296226,22841064120,2006531231482251,47,612⟩,
 ⟨[s6,s15,s1,s2,s7],3,28,8,10,1,2,1983077375089267,23298123920,2069500819368202,47,619⟩,
 ⟨[s6,s15,s1,s2,s7],3,34,8,10,1,2,2372113882049732,26040482720,2464548660886127,47,663⟩,
 ⟨[s6,s15,s1,s2,s7],3,39,8,10,1,2,2715470167534002,28325781720,2812914391834947,47,700⟩,
 ⟨[s6,s15,s1,s2,s7],3,42,8,10,1,2,2928544261895910,29696961120,3028994153475585,47,722⟩,
 ⟨[s6,s15,s1,s2,s7],3,44,8,10,1,2,3073535389884298,30611080720,3175989059649793,47,736⟩,
 ⟨[s6,s15,s1,s2,s7],4,19,8,10,1,2,1860334228851026,22684735560,1957278488030628,54,553⟩,
 ⟨[s6,s15,s1,s2,s7],4,25,8,10,1,2,2277906053967694,25427094360,2380887216181964,54,597⟩,
 ⟨[s6,s15,s1,s2,s7],4,33,8,10,1,2,2870540922201651,29083572760,2981571288462145,54,656⟩,
 ⟨[s6,s15,s1,s2,s7],4,36,8,10,1,2,3106048324842067,30454752160,3220097142619895,54,678⟩,
 ⟨[s6,s15,s1,s2,s9,s7],4,37,8,10,1,2,3184135004998574,30911811960,3299189973282180,54,685⟩,
 ⟨[s6,s15,s1,s2,s10,s7],4,38,8,10,1,2,3241491693307703,31368871760,3357552812097087,54,692⟩,
 ⟨[s6,s15,s1,s2,s10,s7],4,43,8,10,1,2,3648430673548291,33654170760,3769522544866565,54,729⟩,
 ⟨[s6,s15,s1,s2,s3,s7],4,50,6,10,0,1,4095845246352884,36853589360,4223980171211604,54,780⟩,
 ⟨[s6,s15,s1,s2,s7],5,12,8,10,1,2,1739629691128209,22985466800,1849038883614146,62,502⟩,
 ⟨[s6,s15,s1,s2,s7],5,24,8,10,1,2,2675315673650687,28470184400,2796849809160376,62,590⟩,
 ⟨[s6,s15,s1,s2,s7],5,34,8,10,1,2,3524796089684338,33040782400,3656434344380487,62,663⟩,
 ⟨[s6,s15,s1,s2,s5,s7],5,42,8,10,1,2,4177070715126473,36697260800,4316792265171790,62,722⟩
]
theorem nBatch_55_ok : nBatch_55.all NormalEntry.ok = true := by decide +kernel
def nBatch_56 : List NormalEntry := [
 ⟨[s6,s15,s1,s2,s7],6,25,8,10,1,2,3236043518106821,32427394040,3378151450749221,69,597⟩,
 ⟨[s6,s15,s1,s2,s7,s8],2,15,8,10,1,2,848451114428385,13856196680,902329229414105,40,524⟩,
 ⟨[s6,s15,s1,s2,s7,s8],2,24,8,10,1,2,1270142892589984,17969734880,1332999656696082,40,590⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,15,8,10,1,2,1220746695388403,17356346520,1294145581459508,47,524⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,19,8,10,1,2,1445329537776725,19184585720,1522735980219470,47,553⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,14,8,10,1,2,1527683736444956,20399436560,1619597243095668,54,517⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,15,8,10,1,2,1593042405488358,20856496360,1685962062644848,54,524⟩,
 ⟨[s6,s15,s1,s2,s7,s8],5,9,8,10,1,2,1519195184610543,21614287400,1625573141340542,62,480⟩,
 ⟨[s6,s15,s1,s2,s7,s8],6,8,8,10,1,2,1744852107183770,24657377440,1869710593190432,69,473⟩,
 ⟨[s6,s15,s1,s2,s7,s8],2,30,8,10,1,2,1576221709659153,20712093680,1645064239845503,40,634⟩,
 ⟨[s6,s15,s1,s2,s7,s8],2,35,8,10,1,2,1852259426571282,22997392680,1926090095157842,40,670⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,23,8,10,1,2,1678783864746000,21012824920,1760197863560385,47,582⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,25,8,10,1,2,1798837884946540,21926944520,1882255661946745,47,597⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,26,8,10,1,2,1859696546888522,22384004320,1944116212981637,47,604⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,27,8,10,1,2,1921109676296226,22841064120,2006531231482251,47,612⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,28,8,10,1,2,1983077375089267,23298123920,2069500819368202,47,619⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,34,8,10,1,2,2372113882049732,26040482720,2464548660886127,47,663⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,39,8,10,1,2,2715470167534002,28325781720,2812914391834947,47,700⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,42,8,10,1,2,2928544261895910,29696961120,3028994153475585,47,722⟩,
 ⟨[s6,s15,s1,s2,s7,s8],3,44,8,10,1,2,3073535389884298,30611080720,3175989059649793,47,736⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,19,8,10,1,2,1860334228851026,22684735560,1957278488030628,54,553⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,25,8,10,1,2,2277906053967694,25427094360,2380887216181964,54,597⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,33,8,10,1,2,2870540922201651,29083572760,2981571288462145,54,656⟩,
 ⟨[s6,s15,s1,s2,s7,s8],4,36,8,10,1,2,3106048324842067,30454752160,3220097142619895,54,678⟩,
 ⟨[s6,s15,s1,s2,s9,s7,s8],4,37,8,10,1,2,3184135004998574,30911811960,3299189973282180,54,685⟩,
 ⟨[s6,s15,s1,s2,s10,s7,s8],4,38,8,10,1,2,3241491693307703,31368871760,3357552812097087,54,692⟩,
 ⟨[s6,s15,s1,s2,s10,s7,s8],4,43,8,10,1,2,3648430673548291,33654170760,3769522544866565,54,729⟩,
 ⟨[s6,s15,s1,s2,s3,s7,s8],4,50,6,10,0,1,4095845246352884,36853589360,4223980171211604,54,780⟩,
 ⟨[s6,s15,s1,s2,s7,s8],5,12,8,10,1,2,1739629691128209,22985466800,1849038883614146,62,502⟩,
 ⟨[s6,s15,s1,s2,s7,s8],5,24,8,10,1,2,2675315673650687,28470184400,2796849809160376,62,590⟩,
 ⟨[s6,s15,s1,s2,s7,s8],5,34,8,10,1,2,3524796089684338,33040782400,3656434344380487,62,663⟩,
 ⟨[s6,s15,s1,s2,s5,s7,s8],5,42,8,10,1,2,4177070715126473,36697260800,4316792265171790,62,722⟩
]
theorem nBatch_56_ok : nBatch_56.all NormalEntry.ok = true := by decide +kernel
def nBatch_57 : List NormalEntry := [
 ⟨[s6,s15,s1,s2,s7,s8],6,25,8,10,1,2,3236043518106821,32427394040,3378151450749221,69,597⟩,
 ⟨[s11,s12,s15,s1,s2],2,15,8,10,1,1,545963246154716,8352994400,609277018171874,60,1131⟩,
 ⟨[s11,s12,s15,s1,s2],2,24,8,10,1,1,750900430005249,10018096640,824666982280329,60,1231⟩,
 ⟨[s11,s12,s15,s1,s2],3,15,8,10,1,1,814968388507683,11141906400,901292317511295,71,1131⟩,
 ⟨[s11,s12,s15,s1,s2],3,19,8,10,1,1,925651384951307,11881951840,1016638039721023,71,1175⟩,
 ⟨[s11,s12,s15,s1,s2],4,14,8,10,1,1,1051855409726541,13745807040,1160019552862213,82,1120⟩,
 ⟨[s11,s12,s15,s1,s2],4,15,8,10,1,1,1084304825222024,13930818400,1193638911212090,82,1131⟩,
 ⟨[s11,s12,s15,s1,s2],5,9,8,10,1,1,1129466535233222,15609662240,1254765552606170,93,1064⟩,
 ⟨[s11,s12,s15,s1,s2],6,8,8,10,1,1,1324741010795172,18213562880,1471846150997236,104,1053⟩,
 ⟨[s11,s12,s15,s1,s2],2,30,8,10,1,1,895822999253843,11128164800,976558071700871,60,1298⟩,
 ⟨[s11,s12,s15,s1,s2],2,35,8,10,1,1,1021338227875848,12053221600,1107880400466166,60,1353⟩,
 ⟨[s11,s12,s15,s1,s2],2,41,8,10,1,1,1178466303221827,13163289760,1271976995984093,60,1420⟩,
 ⟨[s11,s12,s15,s1,s2],2,48,8,10,1,1,1370859949208840,14458369280,1472500582171712,60,1497⟩,
 ⟨[s11,s12,s15,s1,s2],3,23,8,10,1,1,1039730248468485,12621997280,1135379629004305,71,1220⟩,
 ⟨[s11,s12,s15,s1,s2],3,25,8,10,1,1,1097805274348934,12992020000,1195786017767806,71,1242⟩,
 ⟨[s11,s12,s15,s1,s2],3,26,8,10,1,1,1127101660199618,13177031360,1226248085060016,71,1253⟩,
 ⟨[s11,s12,s15,s1,s2],3,27,8,10,1,1,1156570641588730,13362042720,1256882747890654,71,1264⟩,
 ⟨[s11,s12,s15,s1,s2],3,28,8,10,1,1,1186212259928273,13547054080,1287690047671723,71,1275⟩,
 ⟨[s11,s12,s15,s1,s2],3,34,8,10,1,1,1367686270694831,14657122240,1476158147087437,71,1342⟩,
 ⟨[s11,s12,s15,s1,s2],3,39,8,10,1,1,1523979804769933,15582179040,1638280088370169,71,1397⟩,
 ⟨[s11,s12,s15,s1,s2],3,42,8,10,1,1,1620687661056349,16137213120,1738484988981163,71,1431⟩,
 ⟨[s11,s12,s15,s1,s2],3,44,8,10,1,1,1686056961389970,16507235840,1806185652197836,71,1453⟩,
 ⟨[s11,s12,s15,s1,s2],3,52,8,10,1,1,1954713703915020,17987326720,2084167846255094,71,1542⟩,
 ⟨[s11,s12,s15,s1,s2],4,19,8,10,1,1,1216424996920027,14670863840,1330438854327669,82,1175⟩,
 ⟨[s11,s12,s15,s1,s2],4,25,8,10,1,1,1420988039546993,15780932000,1542021554080999,82,1242⟩,
 ⟨[s11,s12,s15,s1,s2],4,33,8,10,1,1,1703404085880899,17261022880,1833797143250057,82,1331⟩,
 ⟨[s11,s12,s15,s1,s2],4,36,8,10,1,1,1812157942726563,17816056960,1946060828658903,82,1364⟩,
 ⟨[s11,s12,s15,s1,s2],4,37,8,10,1,1,1848754403452454,18001068320,1983827232239188,82,1375⟩,
 ⟨[s11,s12,s15,s1,s2,s3],4,50,8,10,1,1,2686934603928694,24953542400,2837221237148950,82,1387⟩,
 ⟨[s11,s12,s15,s1,s2],5,12,8,10,1,1,1240811875413902,16164696320,1369633505588636,93,1098⟩,
 ⟨[s11,s12,s15,s1,s2],5,24,8,10,1,1,1704244154853675,18384832640,1847156236235553,93,1231⟩,
 ⟨[s11,s12,s15,s1,s2],5,34,8,10,1,1,2111279436625839,20234946240,2265933560680337,93,1342⟩
]
theorem nBatch_57_ok : nBatch_57.all NormalEntry.ok = true := by decide +kernel
def nBatch_58 : List NormalEntry := [
 ⟨[s11,s12,s15,s1,s2,s5],5,42,8,10,1,1,2787142601997001,25534791296,2951194179943771,93,1393⟩,
 ⟨[s11,s12,s15,s1,s2],6,24,8,10,1,1,2022026207614908,21173744640,2187986798699052,104,1231⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,15,8,10,1,1,905277963707928,16305169808,968599687900494,40,524⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,24,8,10,1,1,1341312064913475,21134543744,1415089733635659,40,590⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,15,8,10,1,1,1303476527940403,20433276432,1389809748314047,47,524⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,19,8,10,1,1,1534815140480209,22579664848,1625812492962933,47,553⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,14,8,10,1,1,1634906608996963,24024785952,1743081031111547,54,517⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,15,8,10,1,1,1702006386534254,24561383056,1811351103088976,54,524⟩,
 ⟨[s11,s12,s15,s1,s2,s8],5,9,8,10,1,1,1641540385818602,25469907056,1766849263436366,62,480⟩,
 ⟨[s11,s12,s15,s1,s2,s8],6,8,8,10,1,1,1889818408399173,29061416576,2036934396454933,69,473⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,30,8,10,1,1,1658453174423467,24354126368,1739201472832063,40,634⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,35,8,10,1,1,1938578015401390,27037111888,2025135171881996,40,670⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,41,8,10,1,1,2294550524676687,30256694512,2388078310843705,40,714⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,48,8,10,1,1,2737285016211333,34012874240,2838945203679165,40,766⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,23,8,10,1,1,1776004368180550,24726053264,1871665852772354,47,582⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,25,8,10,1,1,1900055136009326,25799247472,1998048686655670,47,597⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,26,8,10,1,1,1962944496272613,26335844576,2062104079946227,47,604⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,27,8,10,1,1,2026409873570940,26872441680,2126735490271824,47,612⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,28,8,10,1,1,2090451369517505,27409038784,2191943019245659,47,619⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,34,8,10,1,1,2486796202560863,30628621408,2595284050452637,47,663⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,39,8,10,1,1,2833242927979771,33311606928,2947560941007895,47,700⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,42,8,10,1,1,3048883748511586,34921398240,3166699860621520,47,722⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,44,8,10,1,1,3195558755228336,35994592448,3315706933392810,47,736⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,52,8,10,1,1,3805575401024549,40287369280,3935051843407183,47,795⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,19,8,10,1,1,1976762283958883,26707771472,2090788178274157,54,553⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,25,8,10,1,1,2407381600688450,29927354096,2528429261644552,54,597⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,33,8,10,1,1,3013797589068084,34220130928,3144207605545290,54,656⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,36,8,10,1,1,3250707900993909,35829922240,3384628800791529,54,678⟩,
 ⟨[s11,s12,s15,s1,s2,s9,s8],4,37,8,10,1,1,3329237530656146,36366519344,3464328724893904,54,685⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s8],4,38,8,10,1,1,3387024816692127,36903116448,3523286305370023,54,692⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s8],4,43,8,10,1,1,3798000695590762,39586101968,3940113656469348,54,729⟩,
 ⟨[s11,s12,s15,s1,s2,s3,s8],4,50,8,10,1,1,4250889736162506,43342281696,4401194758122058,54,780⟩
]
theorem nBatch_58_ok : nBatch_58.all NormalEntry.ok = true := by decide +kernel
def nBatch_59 : List NormalEntry := [
 ⟨[s11,s12,s15,s1,s2,s8],5,12,8,10,1,1,1868480894014763,27079698368,1997313439191545,62,502⟩,
 ⟨[s11,s12,s15,s1,s2,s8],5,24,8,10,1,1,2830601811270429,33518863616,2973529026683283,62,590⟩,
 ⟨[s11,s12,s15,s1,s2,s13,s8],5,34,8,10,1,1,3697587257265555,38884834656,3852260031208469,62,663⟩,
 ⟨[s11,s12,s15,s1,s2,s5,s8],5,42,8,10,1,1,4354269752044243,43177611488,4518338972811205,62,722⟩,
 ⟨[s11,s12,s15,s1,s2,s8],6,24,8,10,1,1,3327032827108898,37646970240,3493009891418642,69,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,15,8,10,1,1,905277963707928,16305169808,968599687900494,40,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,24,8,10,1,1,1341312064913475,21134543744,1415089733635659,40,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,15,8,10,1,1,1303476527940403,20433276432,1389809748314047,47,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,19,8,10,1,1,1534815140480209,22579664848,1625812492962933,47,553⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,14,8,10,1,1,1634906608996963,24024785952,1743081031111547,54,517⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,15,8,10,1,1,1702006386534254,24561383056,1811351103088976,54,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,9,8,10,1,1,1641540385818602,25469907056,1766849263436366,62,480⟩,
 ⟨[s11,s12,s15,s1,s2,s7],6,8,8,10,1,1,1889818408399173,29061416576,2036934396454933,69,473⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,30,8,10,1,1,1658453174423467,24354126368,1739201472832063,40,634⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,35,8,10,1,1,1938578015401390,27037111888,2025135171881996,40,670⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,41,8,10,1,1,2294550524676687,30256694512,2388078310843705,40,714⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,48,8,10,1,1,2737285016211333,34012874240,2838945203679165,40,766⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,23,8,10,1,1,1776004368180550,24726053264,1871665852772354,47,582⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,25,8,10,1,1,1900055136009326,25799247472,1998048686655670,47,597⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,26,8,10,1,1,1962944496272613,26335844576,2062104079946227,47,604⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,27,8,10,1,1,2026409873570940,26872441680,2126735490271824,47,612⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,28,8,10,1,1,2090451369517505,27409038784,2191943019245659,47,619⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,34,8,10,1,1,2486796202560863,30628621408,2595284050452637,47,663⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,39,8,10,1,1,2833242927979771,33311606928,2947560941007895,47,700⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,42,8,10,1,1,3048883748511586,34921398240,3166699860621520,47,722⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,44,8,10,1,1,3195558755228336,35994592448,3315706933392810,47,736⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,52,8,10,1,1,3805575401024549,40287369280,3935051843407183,47,795⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,19,8,10,1,1,1976762283958883,26707771472,2090788178274157,54,553⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,25,8,10,1,1,2407381600688450,29927354096,2528429261644552,54,597⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,33,8,10,1,1,3013797589068084,34220130928,3144207605545290,54,656⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,36,8,10,1,1,3250707900993909,35829922240,3384628800791529,54,678⟩,
 ⟨[s11,s12,s15,s1,s2,s9,s7],4,37,8,10,1,1,3329237530656146,36366519344,3464328724893904,54,685⟩
]
theorem nBatch_59_ok : nBatch_59.all NormalEntry.ok = true := by decide +kernel
def nBatch_60 : List NormalEntry := [
 ⟨[s11,s12,s15,s1,s2,s10,s7],4,38,8,10,1,1,3387024816692127,36903116448,3523286305370023,54,692⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s7],4,43,8,10,1,1,3798000695590762,39586101968,3940113656469348,54,729⟩,
 ⟨[s11,s12,s15,s1,s2,s3,s7],4,50,8,10,1,1,4250889736162506,43342281696,4401194758122058,54,780⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,12,8,10,1,1,1868480894014763,27079698368,1997313439191545,62,502⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,24,8,10,1,1,2830601811270429,33518863616,2973529026683283,62,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,34,8,10,1,1,3697587257265555,38884834656,3852260031208469,62,663⟩,
 ⟨[s11,s12,s15,s1,s2,s5,s7],5,42,8,10,1,1,4354269752044243,43177611488,4518338972811205,62,722⟩,
 ⟨[s11,s12,s15,s1,s2,s7],6,24,8,10,1,1,3327032827108898,37646970240,3493009891418642,69,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,15,8,10,1,1,905277963707928,16305169808,968599687900494,40,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,24,8,10,1,1,1341312064913475,21134543744,1415089733635659,40,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,15,8,10,1,1,1303476527940403,20433276432,1389809748314047,47,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,19,8,10,1,1,1534815140480209,22579664848,1625812492962933,47,553⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,14,8,10,1,1,1634906608996963,24024785952,1743081031111547,54,517⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,15,8,10,1,1,1702006386534254,24561383056,1811351103088976,54,524⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],5,9,8,10,1,1,1641540385818602,25469907056,1766849263436366,62,480⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],6,8,8,10,1,1,1889818408399173,29061416576,2036934396454933,69,473⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,30,8,10,1,1,1658453174423467,24354126368,1739201472832063,40,634⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,35,8,10,1,1,1938578015401390,27037111888,2025135171881996,40,670⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,41,8,10,1,1,2294550524676687,30256694512,2388078310843705,40,714⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],2,48,8,10,1,1,2737285016211333,34012874240,2838945203679165,40,766⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,23,8,10,1,1,1776004368180550,24726053264,1871665852772354,47,582⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,25,8,10,1,1,1900055136009326,25799247472,1998048686655670,47,597⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,26,8,10,1,1,1962944496272613,26335844576,2062104079946227,47,604⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,27,8,10,1,1,2026409873570940,26872441680,2126735490271824,47,612⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,28,8,10,1,1,2090451369517505,27409038784,2191943019245659,47,619⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,34,8,10,1,1,2486796202560863,30628621408,2595284050452637,47,663⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,39,8,10,1,1,2833242927979771,33311606928,2947560941007895,47,700⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,42,8,10,1,1,3048883748511586,34921398240,3166699860621520,47,722⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,44,8,10,1,1,3195558755228336,35994592448,3315706933392810,47,736⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],3,52,8,10,1,1,3805575401024549,40287369280,3935051843407183,47,795⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,19,8,10,1,1,1976762283958883,26707771472,2090788178274157,54,553⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,25,8,10,1,1,2407381600688450,29927354096,2528429261644552,54,597⟩
]
theorem nBatch_60_ok : nBatch_60.all NormalEntry.ok = true := by decide +kernel
def nBatch_61 : List NormalEntry := [
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,33,8,10,1,1,3013797589068084,34220130928,3144207605545290,54,656⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],4,36,8,10,1,1,3250707900993909,35829922240,3384628800791529,54,678⟩,
 ⟨[s11,s12,s15,s1,s2,s9,s7,s8],4,37,8,10,1,1,3329237530656146,36366519344,3464328724893904,54,685⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s7,s8],4,38,8,10,1,1,3387024816692127,36903116448,3523286305370023,54,692⟩,
 ⟨[s11,s12,s15,s1,s2,s10,s7,s8],4,43,8,10,1,1,3798000695590762,39586101968,3940113656469348,54,729⟩,
 ⟨[s11,s12,s15,s1,s2,s3,s7,s8],4,50,8,10,1,1,4250889736162506,43342281696,4401194758122058,54,780⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],5,12,8,10,1,1,1868480894014763,27079698368,1997313439191545,62,502⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],5,24,8,10,1,1,2830601811270429,33518863616,2973529026683283,62,590⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],5,34,8,10,1,1,3697587257265555,38884834656,3852260031208469,62,663⟩,
 ⟨[s11,s12,s15,s1,s2,s5,s7,s8],5,42,8,10,1,1,4354269752044243,43177611488,4518338972811205,62,722⟩,
 ⟨[s11,s12,s15,s1,s2,s7,s8],6,24,8,10,1,1,3327032827108898,37646970240,3493009891418642,69,590⟩,
 ⟨[s6,s16],6,6,8,10,0,1,4262084038120426,15187104660,4384904621310880,209,3073⟩,
 ⟨[s11,s12],2,14,6,10,1,2,1065680312815055,8167983040,1127832664803555,221,4158⟩,
 ⟨[s11,s12],3,10,8,10,1,2,1431299977211157,10216849600,1511795499007139,262,3996⟩,
 ⟨[s11,s12],4,9,8,10,1,2,1906816571612303,12820750240,2009131000476005,302,3955⟩,
 ⟨[s11,s12],5,7,8,10,1,2,2279042864183999,15239639520,2401993473022423,343,3874⟩,
 ⟨[s11,s12,s16],6,6,8,10,1,2,2511778115184930,17901816576,2656526382303150,209,3073⟩,
 ⟨[s6,s12],2,14,8,10,1,2,1004253719208454,6945243900,1057127752621152,221,4158⟩,
 ⟨[s6,s12],3,10,8,10,1,2,1353431605462116,8676798500,1421814651819651,262,3996⟩,
 ⟨[s6,s12],4,9,6,10,1,2,1807103812578760,10883189650,1893979335752672,302,3955⟩,
 ⟨[s6,s12],5,7,8,10,1,2,2161291662301971,12931301950,2265641026328828,343,3874⟩,
 ⟨[s6,s12,s16],6,6,8,10,1,2,2374001553511949,15187104660,2496822136702403,209,3073⟩,
 ⟨[s14,s15],2,14,8,10,1,1,923170533932079,10900604120,1006070176434203,125,2381⟩,
 ⟨[s14,s15],3,10,8,10,1,1,1214626827048433,13648573800,1322117569711143,148,2289⟩,
 ⟨[s14,s15],4,9,8,10,1,1,1598656025269021,17133543220,1735338800326275,172,2266⟩,
 ⟨[s14,s15],5,7,8,10,1,1,1901230488525219,20372846060,2065547503892779,195,2219⟩,
 ⟨[s14,s15,s16],6,6,8,10,1,1,2249922680925233,23935769928,2443410499577445,209,2196⟩,
 ⟨[s6,s15],2,14,8,10,1,2,674387769009851,6945243900,727261802422549,125,2381⟩,
 ⟨[s6,s15],3,10,8,10,1,2,895254525004463,8676798500,963637571361998,148,2289⟩,
 ⟨[s6,s15],4,9,8,10,1,2,1186248605067623,10883189650,1273124128241535,172,2266⟩,
 ⟨[s6,s15],5,7,8,10,1,2,1411960971669106,12931301950,1516310335695963,195,2219⟩,
 ⟨[s6,s15,s16],6,6,8,10,1,2,1675509162567558,15187104660,1798329745758012,209,2196⟩
]
theorem nBatch_61_ok : nBatch_61.all NormalEntry.ok = true := by decide +kernel
def nBatch_62 : List NormalEntry := [
 ⟨[s11,s12,s15],2,14,8,10,1,1,729218141037689,8167983040,791370493026189,125,2381⟩,
 ⟨[s11,s12,s15],3,10,8,10,1,1,968597251097996,10216849600,1049092772893978,148,2289⟩,
 ⟨[s11,s12,s15],4,9,8,10,1,1,1282654806247041,12820750240,1384969235110743,172,2266⟩,
 ⟨[s11,s12,s15],5,7,8,10,1,1,1528932220971387,15239639520,1651882829809811,195,2219⟩,
 ⟨[s11,s12,s15,s16],6,6,8,10,1,1,1814512116752057,17901816576,1959260383870277,209,2196⟩,
 ⟨[s6,s12,s15],2,14,8,10,1,2,666262624292384,6945243900,719136657705082,125,2381⟩,
 ⟨[s6,s12,s15],3,10,8,10,1,2,887675738130962,8676798500,956058784488497,148,2289⟩,
 ⟨[s6,s12,s15],4,9,8,10,1,2,1177830095746946,10883189650,1264705618920858,172,2266⟩,
 ⟨[s6,s12,s15],5,7,8,10,1,2,1404170660666937,12931301950,1508520024693794,195,2219⟩,
 ⟨[s6,s12,s15,s16],6,6,8,10,1,2,1667766684268756,15187104660,1790587267459210,209,2196⟩,
 ⟨[s0,s1],2,14,8,10,1,1,1897580070866497,20251610120,2051496987168451,77,1475⟩,
 ⟨[s0,s1],3,10,8,10,1,1,2436294363031701,25374663800,2636035113437154,91,1418⟩,
 ⟨[s0,s1],4,9,8,10,1,1,3157065396662808,31862104220,3411124341484836,105,1404⟩,
 ⟨[s0,s1],5,7,8,10,1,1,3734264001455852,37894749060,4039785539250511,120,1376⟩,
 ⟨[s0,s1],6,6,8,10,1,1,4380351137118921,44382189480,4740169562265815,134,1361⟩,
 ⟨[s6,s1],2,14,8,10,0,1,574186923520461,6945243900,627060956933159,77,1475⟩,
 ⟨[s6,s1],3,10,1,1,0,1,751597443661109,8676798500,819980490018644,91,1418⟩,
 ⟨[s6,s1],4,9,1,1,0,1,995209559129204,10883189650,1082085082303116,105,1404⟩,
 ⟨[s6,s1],5,7,1,1,0,1,1176217023807103,12931301950,1280566387833960,120,1376⟩,
 ⟨[s6,s1],6,6,1,1,0,1,1383760914450747,15137693100,1506581448229641,134,1361⟩,
 ⟨[s11,s12,s1],2,14,8,10,1,2,582011330286914,8167983040,644163682275414,77,1475⟩,
 ⟨[s11,s12,s1],3,10,8,10,1,2,764412374471683,10216849600,844907896267665,91,1418⟩,
 ⟨[s11,s12,s1],4,9,8,10,1,2,1006268663821438,12820750240,1108583092685140,105,1404⟩,
 ⟨[s11,s12,s1],5,7,8,10,1,2,1195383472900539,15239639520,1318334081738963,120,1376⟩,
 ⟨[s11,s12,s1],6,6,1,1,1,2,1404706351119110,17843540160,1549454559960914,134,1361⟩,
 ⟨[s6,s12,s1],2,14,8,10,1,2,518750928384642,6945243900,571624961797340,77,1475⟩,
 ⟨[s6,s12,s1],3,10,8,10,1,2,684257467089011,8676798500,752640513446546,91,1418⟩,
 ⟨[s6,s12,s1],4,9,8,10,1,2,903683924244737,10883189650,990559447418649,105,1404⟩,
 ⟨[s6,s12,s1],5,7,8,10,1,2,1074239838198592,12931301950,1178589202225449,120,1376⟩,
 ⟨[s6,s12,s1],6,6,1,1,1,2,1264009179631249,15137693100,1386829713410143,134,1361⟩,
 ⟨[s14,s15,s1],2,14,8,10,1,1,761625079091266,10900604120,844524721593390,77,1475⟩,
 ⟨[s14,s15,s1],3,10,8,10,1,1,991434131526745,13648573800,1098924874189455,91,1418⟩
]
theorem nBatch_62_ok : nBatch_62.all NormalEntry.ok = true := by decide +kernel
def nBatch_63 : List NormalEntry := [
 ⟨[s14,s15,s1],4,9,8,10,1,1,1296976053460620,17133543220,1433658828517874,105,1404⟩,
 ⟨[s14,s15,s1],5,7,8,10,1,1,1538025919708243,20372846060,1702342935075803,120,1376⟩,
 ⟨[s14,s15,s1],6,6,8,10,1,1,1810694308805034,23857815480,2004182049502798,134,1361⟩,
 ⟨[s6,s15,s1],2,14,8,10,1,2,510841533941638,6945243900,563715567354336,77,1475⟩,
 ⟨[s6,s15,s1],3,10,8,10,1,2,669567933346346,8676798500,737950979703881,91,1418⟩,
 ⟨[s6,s15,s1],4,9,8,10,1,2,881429784137559,10883189650,968305307311471,105,1404⟩,
 ⟨[s6,s15,s1],5,7,8,10,1,2,1045058108931726,12931301950,1149407472958583,120,1376⟩,
 ⟨[s6,s15,s1],6,6,8,10,1,2,1229617979886636,15137693100,1352438513665530,134,1361⟩,
 ⟨[s11,s12,s15,s1],2,14,8,10,1,1,566290065343064,8167983040,628442417331564,77,1475⟩,
 ⟨[s11,s12,s15,s1],3,10,8,10,1,1,743682213908674,10216849600,824177735704656,91,1418⟩,
 ⟨[s11,s12,s15,s1],4,9,8,10,1,1,978807417666340,12820750240,1081121846530042,105,1404⟩,
 ⟨[s11,s12,s15,s1],5,7,8,10,1,1,1163174766789534,15239639520,1286125375627958,120,1376⟩,
 ⟨[s11,s12,s15,s1],6,6,8,10,1,1,1369956499425060,17843540160,1514704708266864,134,1361⟩,
 ⟨[s6,s12,s15,s1],2,14,8,10,1,2,502716389224172,6945243900,555590422636870,77,1475⟩,
 ⟨[s6,s12,s15,s1],3,10,8,10,1,2,661989146472845,8676798500,730372192830380,91,1418⟩,
 ⟨[s6,s12,s15,s1],4,9,8,10,1,2,873011274816881,10883189650,959886797990793,105,1404⟩,
 ⟨[s6,s12,s15,s1],5,7,8,10,1,2,1037267797929557,12931301950,1141617161956414,120,1376⟩,
 ⟨[s6,s12,s15,s1],6,6,8,10,1,2,1221875501587833,15137693100,1344696035366727,134,1361⟩,
 ⟨[s6,s12,s15,s1,s8],2,14,8,10,1,2,943030957109403,13399136880,995911444415081,40,517⟩,
 ⟨[s6,s12,s15,s1,s8],3,10,8,10,1,2,1117940120768187,15071047520,1186329561374742,47,487⟩,
 ⟨[s6,s12,s15,s1,s8],4,9,8,10,1,2,1420294173554073,18114137560,1507176927675895,54,480⟩,
 ⟨[s6,s12,s15,s1,s8],5,7,8,10,1,2,1612983184553337,20700167800,1717340317446044,62,465⟩,
 ⟨[s6,s12,s15,s1,s8],6,6,8,10,1,2,1854348630194185,23743257840,1977177769537819,69,458⟩,
 ⟨[s6,s12,s15,s1,s7],2,14,8,10,1,2,943030957109403,13399136880,995911444415081,40,517⟩,
 ⟨[s6,s12,s15,s1,s7],3,10,8,10,1,2,1117940120768187,15071047520,1186329561374742,47,487⟩,
 ⟨[s6,s12,s15,s1,s7],4,9,8,10,1,2,1420294173554073,18114137560,1507176927675895,54,480⟩,
 ⟨[s6,s12,s15,s1,s7],5,7,8,10,1,2,1612983184553337,20700167800,1717340317446044,62,465⟩,
 ⟨[s6,s12,s15,s1,s7],6,6,8,10,1,2,1854348630194185,23743257840,1977177769537819,69,458⟩,
 ⟨[s17,s2],2,14,8,10,1,1,14400701088438480,59520235040,14853186291142592,60,1120⟩,
 ⟨[s17,s2],3,10,8,10,1,1,18167022928033600,74328829600,18752027310738091,71,1076⟩,
 ⟨[s17,s2],4,9,8,10,1,1,23340237098684447,93215112240,24083324693694165,82,1064⟩,
 ⟨[s17,s2],5,7,8,10,1,1,27447506130757551,110742165520,28340131445964628,93,1042⟩
]
theorem nBatch_63_ok : nBatch_63.all NormalEntry.ok = true := by decide +kernel
def nBatch_64 : List NormalEntry := [
 ⟨[s17,s2],6,6,8,10,1,1,32081146402993064,129628448160,33131833623441028,104,1031⟩,
 ⟨[s6,s2],2,14,6,10,0,1,1050871411424252,6945243900,1103745444836950,60,1120⟩,
 ⟨[s6,s2],3,10,6,10,0,1,1327584585086366,8676798500,1395967631443901,71,1076⟩,
 ⟨[s6,s2],4,9,6,10,0,1,1736760612140636,10883189650,1823636135314548,82,1064⟩,
 ⟨[s6,s2],5,7,8,10,0,1,2024101481575082,12931301950,2128450845601939,93,1042⟩,
 ⟨[s6,s2],6,6,8,10,0,1,2363230928816033,15137693100,2486051462594927,104,1031⟩,
 ⟨[s11,s12,s2],2,14,6,10,1,2,690379574050179,8167983040,752531926038679,60,1120⟩,
 ⟨[s11,s12,s2],3,10,8,10,1,2,883852035001938,10216849600,964347556797920,71,1076⟩,
 ⟨[s11,s12,s2],4,9,8,10,1,2,1154703366987075,12820750240,1257017795850777,82,1064⟩,
 ⟨[s11,s12,s2],5,7,8,10,1,2,1356706117100350,15239639520,1479656725938774,93,1042⟩,
 ⟨[s11,s12,s2],6,6,8,10,1,2,1588817306569098,17843540160,1733565515410902,104,1031⟩,
 ⟨[s6,s12,s2],2,14,8,10,1,2,628952980443578,6945243900,681827013856276,60,1120⟩,
 ⟨[s6,s12,s2],3,10,8,10,1,2,805983663252896,8676798500,874366709610431,71,1076⟩,
 ⟨[s6,s12,s2],4,9,6,10,1,2,1054990607953532,10883189650,1141866131127444,82,1064⟩,
 ⟨[s6,s12,s2],5,7,8,10,1,2,1238954915218322,12931301950,1343304279245179,93,1042⟩,
 ⟨[s6,s12,s2],6,6,8,10,1,2,1451040744896117,15137693100,1573861278675011,104,1031⟩,
 ⟨[s14,s15,s2],2,14,8,10,1,1,768869506377617,10900604120,851769148879741,60,1120⟩,
 ⟨[s14,s15,s2],3,10,8,10,1,1,988463900191224,13648573800,1095954642853934,71,1076⟩,
 ⟨[s14,s15,s2],4,9,8,10,1,1,1287437542176513,17133543220,1424120317233767,82,1064⟩,
 ⟨[s14,s15,s2],5,7,8,10,1,1,1518968551460655,20372846060,1683285566828215,93,1042⟩,
 ⟨[s14,s15,s2],6,6,8,10,1,1,1784892317859273,23857815480,1978380058557037,104,1031⟩,
 ⟨[s6,s15,s2],2,14,8,10,1,2,520086741455390,6945243900,572960774868088,60,1120⟩,
 ⟨[s6,s15,s2],3,10,8,10,1,2,669091598147254,8676798500,737474644504789,71,1076⟩,
 ⟨[s6,s15,s2],4,9,8,10,1,2,875030121975115,10883189650,961905645149027,82,1064⟩,
 ⟨[s6,s15,s2],5,7,8,10,1,2,1029699034604542,12931301950,1134048398631399,93,1042⟩,
 ⟨[s6,s15,s2],6,6,8,10,1,2,1206669470855370,15137693100,1329490004634264,104,1031⟩,
 ⟨[s11,s12,s15,s2],2,14,8,10,1,1,574917113483228,8167983040,637069465471728,60,1120⟩,
 ⟨[s11,s12,s15,s2],3,10,8,10,1,1,742434324240787,10216849600,822929846036769,71,1076⟩,
 ⟨[s11,s12,s15,s2],4,9,8,10,1,1,971436323154533,12820750240,1073750752018235,82,1064⟩,
 ⟨[s11,s12,s15,s2],5,7,8,10,1,1,1146670283906823,15239639520,1269620892745247,93,1042⟩,
 ⟨[s11,s12,s15,s2],6,6,8,10,1,1,1345672425039869,17843540160,1490420633881673,104,1031⟩,
 ⟨[s6,s12,s15,s2],2,14,8,10,1,2,511961596737923,6945243900,564835630150621,60,1120⟩
]
theorem nBatch_64_ok : nBatch_64.all NormalEntry.ok = true := by decide +kernel
def nBatch_65 : List NormalEntry := [
 ⟨[s6,s12,s15,s2],3,10,8,10,1,2,661512811273753,8676798500,729895857631288,71,1076⟩,
 ⟨[s6,s12,s15,s2],4,9,8,10,1,2,866611612654438,10883189650,953487135828350,82,1064⟩,
 ⟨[s6,s12,s15,s2],5,7,8,10,1,2,1021908723602373,12931301950,1126258087629230,93,1042⟩,
 ⟨[s6,s12,s15,s2],6,6,8,10,1,2,1198926992556567,15137693100,1321747526335461,104,1031⟩,
 ⟨[s6,s12,s15,s2,s7],2,14,8,10,1,2,847616003539104,13399136880,900496490844782,40,517⟩,
 ⟨[s6,s12,s15,s2,s7],3,10,8,10,1,2,1008278381920896,15071047520,1076667822527451,47,487⟩,
 ⟨[s6,s12,s15,s2,s7],4,9,8,10,1,2,1282462209331419,18114137560,1369344963453241,54,480⟩,
 ⟨[s6,s12,s15,s2,s7],5,7,8,10,1,2,1458936280340916,20700167800,1563293413233623,62,465⟩,
 ⟨[s6,s12,s15,s2,s7],6,6,8,10,1,2,1678774803949764,23743257840,1801603943293398,69,458⟩,
 ⟨[s0,s1,s2],2,14,8,10,1,1,1855497830526357,20251610120,2009414746828311,60,1120⟩,
 ⟨[s0,s1,s2],3,10,8,10,1,1,2373613470319149,25374663800,2573354220724602,71,1076⟩,
 ⟨[s0,s1,s2],4,9,8,10,1,1,3070344778150796,31862104220,3324403722972824,82,1064⟩,
 ⟨[s0,s1,s2],5,7,8,10,1,1,3627154670333036,37894749060,3932676208127695,93,1042⟩,
 ⟨[s0,s1,s2],6,6,8,10,1,1,4251413670496459,44382189480,4611232095643353,104,1031⟩,
 ⟨[s6,s1,s2],2,14,8,10,0,1,532104683180321,6945243900,584978716593019,60,1120⟩,
 ⟨[s6,s1,s2],3,10,1,1,0,1,688912371820057,8676798500,757295418177592,71,1076⟩,
 ⟨[s6,s1,s2],4,9,1,1,0,1,908484136063055,10883189650,995359659236967,82,1064⟩,
 ⟨[s6,s1,s2],5,7,1,1,0,1,1069103182085660,12931301950,1173452546112517,93,1042⟩,
 ⟨[s6,s1,s2],6,6,1,1,0,1,1254818886042004,15137693100,1377639419820898,104,1031⟩,
 ⟨[s11,s12,s1,s2],2,14,8,10,1,2,539929089946774,8167983040,602081441935274,60,1120⟩,
 ⟨[s11,s12,s1,s2],3,10,8,10,1,2,701727302630631,10216849600,782222824426613,71,1076⟩,
 ⟨[s11,s12,s1,s2],4,9,8,10,1,2,919543240755289,12820750240,1021857669618991,82,1064⟩,
 ⟨[s11,s12,s1,s2],5,7,8,10,1,2,1088269631179096,15239639520,1211220240017520,93,1042⟩,
 ⟨[s11,s12,s1,s2],6,6,1,1,1,2,1275764322710366,17843540160,1420512531552170,104,1031⟩,
 ⟨[s6,s12,s1,s2],2,14,8,10,1,2,476668688044502,6945243900,529542721457200,60,1120⟩,
 ⟨[s6,s12,s1,s2],3,10,8,10,1,2,621572395247959,8676798500,689955441605494,71,1076⟩,
 ⟨[s6,s12,s1,s2],4,9,8,10,1,2,816958501178588,10883189650,903834024352500,82,1064⟩,
 ⟨[s6,s12,s1,s2],5,7,8,10,1,2,967125996477149,12931301950,1071475360504006,93,1042⟩,
 ⟨[s6,s12,s1,s2],6,6,1,1,1,2,1135067151222506,15137693100,1257887685001400,104,1031⟩,
 ⟨[s6,s12,s1,s2,s7],2,14,8,10,1,2,812323094845683,13399136880,865203582151361,40,517⟩,
 ⟨[s6,s12,s1,s2,s7],3,10,8,10,1,2,968337965895102,15071047520,1036727406501657,47,487⟩,
 ⟨[s6,s12,s1,s2,s7],4,9,8,10,1,2,1232809097855569,18114137560,1319691851977391,54,480⟩
]
theorem nBatch_65_ok : nBatch_65.all NormalEntry.ok = true := by decide +kernel
def nBatch_66 : List NormalEntry := [
 ⟨[s6,s12,s1,s2,s7],5,7,8,10,1,2,1404153553215692,20700167800,1508510686108399,62,465⟩,
 ⟨[s6,s12,s1,s2,s7],6,6,1,1,1,2,1614914962615703,23743257840,1737744101959337,69,458⟩,
 ⟨[s14,s15,s1,s2],2,14,8,10,1,1,719542838751126,10900604120,802442481253250,60,1120⟩,
 ⟨[s14,s15,s1,s2],3,10,8,10,1,1,928749059685693,13648573800,1036239802348403,71,1076⟩,
 ⟨[s14,s15,s1,s2],4,9,8,10,1,1,1210250630394470,17133543220,1346933405451724,82,1064⟩,
 ⟨[s14,s15,s1,s2],5,7,8,10,1,1,1430912077986800,20372846060,1595229093354360,93,1042⟩,
 ⟨[s14,s15,s1,s2],6,6,8,10,1,1,1681756842182572,23857815480,1875244582880336,104,1031⟩,
 ⟨[s6,s15,s1,s2],2,14,8,10,1,2,468759293601499,6945243900,521633327014197,60,1120⟩,
 ⟨[s6,s15,s1,s2],3,10,8,10,1,2,606882861505295,8676798500,675265907862830,71,1076⟩,
 ⟨[s6,s15,s1,s2],4,9,8,10,1,2,794704361071409,10883189650,881579884245321,82,1064⟩,
 ⟨[s6,s15,s1,s2],5,7,8,10,1,2,937944267210283,12931301950,1042293631237140,93,1042⟩,
 ⟨[s6,s15,s1,s2],6,6,8,10,1,2,1100675951477893,15137693100,1223496485256787,104,1031⟩,
 ⟨[s6,s15,s1,s2,s7],2,14,8,10,1,2,804413700402680,13399136880,857294187708358,40,517⟩,
 ⟨[s6,s15,s1,s2,s7],3,10,8,10,1,2,953648432152438,15071047520,1022037872758993,47,487⟩,
 ⟨[s6,s15,s1,s2,s7],4,9,8,10,1,2,1210554957748390,18114137560,1297437711870212,54,480⟩,
 ⟨[s6,s15,s1,s2,s7],5,7,8,10,1,2,1374971823948826,20700167800,1479328956841533,62,465⟩,
 ⟨[s6,s15,s1,s2,s7],6,6,8,10,1,2,1580523762871089,23743257840,1703352902214723,69,458⟩,
 ⟨[s11,s12,s15,s1,s2],2,14,8,10,1,1,524207825002925,8167983040,586360176991425,60,1120⟩,
 ⟨[s11,s12,s15,s1,s2],3,10,8,10,1,1,680997142067623,10216849600,761492663863605,71,1076⟩,
 ⟨[s11,s12,s15,s1,s2],4,9,8,10,1,1,892081994600191,12820750240,994396423463893,82,1064⟩,
 ⟨[s11,s12,s15,s1,s2],5,7,8,10,1,1,1056060925068092,15239639520,1179011533906516,93,1042⟩,
 ⟨[s11,s12,s15,s1,s2],6,6,8,10,1,1,1241014471016317,17843540160,1385762679858121,104,1031⟩,
 ⟨[s11,s12,s15,s1,s2,s8],2,14,8,10,1,1,859862231804106,15768572704,922022184382270,40,517⟩,
 ⟨[s11,s12,s15,s1,s2,s8],3,10,8,10,1,1,1027762712714766,17750290912,1108265767952060,47,487⟩,
 ⟨[s11,s12,s15,s1,s2,s8],4,9,8,10,1,1,1307932591277172,21341800432,1410255541191066,54,480⟩,
 ⟨[s11,s12,s15,s1,s2,s8],5,7,8,10,1,1,1493088481806634,24396712848,1616048247718386,62,465⟩,
 ⟨[s11,s12,s15,s1,s2,s8],6,6,8,10,1,1,1720862282409514,27988222368,1865620635933526,69,458⟩,
 ⟨[s11,s12,s15,s1,s2,s7],2,14,8,10,1,1,859862231804106,15768572704,922022184382270,40,517⟩,
 ⟨[s11,s12,s15,s1,s2,s7],3,10,8,10,1,1,1027762712714766,17750290912,1108265767952060,47,487⟩,
 ⟨[s11,s12,s15,s1,s2,s7],4,9,8,10,1,1,1307932591277172,21341800432,1410255541191066,54,480⟩,
 ⟨[s11,s12,s15,s1,s2,s7],5,7,8,10,1,1,1493088481806634,24396712848,1616048247718386,62,465⟩,
 ⟨[s11,s12,s15,s1,s2,s7],6,6,8,10,1,1,1720862282409514,27988222368,1865620635933526,69,458⟩
]
theorem nBatch_66_ok : nBatch_66.all NormalEntry.ok = true := by decide +kernel
def nBatch_67 : List NormalEntry := [
 ⟨[s6,s18,s19,s20,s21,s22],4,14,6,10,0,1,8122640249531884,25113510420,8214558470256456,267,6434⟩,
 ⟨[s6,s23,s24,s25,s26,s27,s28],4,15,6,10,0,1,8873541717746915,34955338955,8966475473746000,237,5016⟩,
 ⟨[s6,s29,s30,s31,s32,s33,s34,s35],5,9,1,1,0,1,4173822242071949,31675290435,4280210259804983,196,2297⟩,
 ⟨[s36,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3917922139431745,51439362260,4082528036788131,207,1439⟩,
 ⟨[s6,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,0,1,3618567105821516,39066696760,3743440001147498,207,1439⟩,
 ⟨[s45,s46,s47,s48,s49,s50],2,41,6,10,1,4,10187405767500407,52288695303,10473639630232392,308,4268⟩,
 ⟨[s6,s46,s47,s48,s49,s50],2,41,6,10,0,1,6328312420446970,18258422830,6408121373785132,308,4268⟩,
 ⟨[s6,s16],2,44,6,10,0,1,4464876688023692,12055960840,4547670950760590,121,3912⟩,
 ⟨[s51,s52,s53,s54,s55,s56],2,51,6,10,1,4,2432798243021506,16715886472,2543100324253848,140,1975⟩,
 ⟨[s51,s52,s53,s54,s55,s56,s57],2,51,6,10,1,4,2894465183104934,18949109152,3004769497559956,131,1866⟩,
 ⟨[s6,s52,s53,s54,s55,s56,s57],2,51,6,10,0,1,2782401210299299,18967433810,2872182578850861,131,1866⟩,
 ⟨[s51,s52,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,1,4,4907566745466730,30246436641,5017882357249241,120,1717⟩,
 ⟨[s6,s52,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,0,1,4795502772661095,34271111445,4885299444890292,120,1717⟩,
 ⟨[s60,s61,s62,s63,s64,s65],2,54,6,10,1,4,2547960579735567,16329764896,2658530743817099,140,2009⟩,
 ⟨[s60,s61,s62,s63,s64,s65,s66],2,54,6,10,1,4,3042881411562437,18285357886,3153453531236959,131,1897⟩,
 ⟨[s6,s61,s62,s63,s64,s65,s66],2,54,6,10,0,1,2965249604783197,19804968740,3058023322730415,131,1897⟩,
 ⟨[s60,s61,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,1,4,5143924446890720,27336598344,5254505617805700,120,1739⟩,
 ⟨[s6,s61,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,0,1,5066292640111481,35088069690,5159081641159649,120,1739⟩,
 ⟨[s6,s69,s70,s71,s72],3,26,6,10,0,1,14151215774825559,28482428820,14235641539343174,632,11860⟩,
 ⟨[s6,s73,s74,s75,s76],3,27,6,10,0,1,10431513035475246,18766161210,10516930515758361,675,10805⟩,
 ⟨[s6,s77,s78,s79,s80],3,28,6,10,0,1,8699406217589143,16318523390,8785822682267548,545,8731⟩,
 ⟨[s6,s81,s82,s83,s84,s85],3,30,6,10,0,1,11425703494195724,24361652640,11514130866069599,458,6481⟩,
 ⟨[s86,s87,s88,s89,s90,s91],3,31,6,10,1,4,11972704674051194,58772118573,12300120922108792,363,4565⟩,
 ⟨[s6,s87,s88,s89,s90,s91],3,31,6,10,0,1,6887681533141403,17323316530,6977103298712278,363,4565⟩,
 ⟨[s92,s93,s94,s95,s96,s97],3,32,6,10,1,4,9516438887739874,50339121112,9818378368668374,308,3991⟩,
 ⟨[s6,s93,s94,s95,s96,s97,s98],3,32,6,10,0,1,7649744244153472,25586046880,7740175704487807,308,3797⟩,
 ⟨[s99,s100,s101,s102,s103,s104],3,34,6,10,1,4,7891860182390473,44330836956,8149432347046641,308,3590⟩,
 ⟨[s99,s100,s101,s102,s103,s104,s105],3,34,6,10,1,4,9480847095378492,59925861024,9738434855058728,261,3440⟩,
 ⟨[s6,s100,s101,s102,s103,s104,s105],3,34,6,10,0,1,6717201245840805,23499157020,6809633483351500,261,3440⟩,
 ⟨[s106,s107,s108,s109,s110,s111],3,39,6,10,1,4,6185645800125859,37562007540,6427951076360057,231,2943⟩,
 ⟨[s6,s107,s108,s109,s110,s111],3,39,6,10,0,1,4040645029558424,16991377350,4138077919454999,231,2943⟩,
 ⟨[s112,s113,s114,s115,s116,s117,s118],3,42,6,10,0,1,3550456017727160,24644256042,3700663505355763,155,1902⟩
]
theorem nBatch_67_ok : nBatch_67.all NormalEntry.ok = true := by decide +kernel
def nBatch_68 : List NormalEntry := [
 ⟨[s6,s113,s114,s115,s116,s117,s118],3,42,6,10,0,1,3067845147524920,18819499020,3168284161642495,155,1902⟩,
 ⟨[s112,s113,s114,s115,s116,s117,s118,s119],3,42,6,10,0,1,4378024500401179,29025828426,4528236369602166,149,1853⟩,
 ⟨[s6,s113,s114,s115,s116,s117,s118,s119],3,42,6,10,0,1,3895413630198939,23353530060,3995857178347554,149,1853⟩,
 ⟨[s120,s121,s122,s123,s124,s125,s126],3,44,6,10,1,2,3209786875262694,22922322396,3353809330830525,155,1786⟩,
 ⟨[s6,s121,s122,s123,s124,s125,s126],3,44,6,10,0,1,2841722277924319,19377855640,2944164714464734,155,1786⟩,
 ⟨[s120,s121,s122,s123,s124,s125,s126,s127,s128],3,44,6,10,1,2,5334352074969608,37510857743,5478389119072786,141,1655⟩,
 ⟨[s6,s121,s122,s123,s124,s125,s126,s127,s128],3,44,6,10,0,1,4966287477631233,35064918130,5068745601234138,141,1655⟩,
 ⟨[s129,s130,s131,s132,s133,s134,s135],3,48,6,10,1,2,3450762221577013,23670663792,3600425405420946,155,1830⟩,
 ⟨[s6,s130,s131,s132,s133,s134,s135],3,48,6,10,0,1,3087040618387265,20494568880,3193489899773360,155,1830⟩,
 ⟨[s129,s130,s131,s132,s133,s134,s135,s136,s137],3,48,6,10,1,2,5682739670628377,36682667094,5832415866475612,141,1686⟩,
 ⟨[s6,s130,s131,s132,s133,s134,s135,s136,s137],3,48,6,10,0,1,5319018067438629,36070655070,5425482924910914,141,1686⟩,
 ⟨[s138,s139,s140,s141,s142,s143,s144],3,52,6,10,0,1,3358466828862926,19239875184,3477780060842437,155,1861⟩,
 ⟨[s6,s139,s140,s141,s142,s143,s144],3,52,6,10,0,1,3320546332252056,21611282120,3431002458483831,155,1861⟩,
 ⟨[s138,s139,s140,s141,s142,s143,s144,s145,s146],3,52,6,10,0,1,5657814328456946,28519036032,5777136839597305,141,1708⟩,
 ⟨[s6,s139,s140,s141,s142,s143,s144,s145,s146],3,52,6,10,0,1,5619893831846076,36746337500,5730365093133231,141,1708⟩,
 ⟨[s6,s147,s148,s149,s150,s151,s152],4,19,6,10,0,1,9290249338848615,35236347570,9387206149640227,237,4879⟩,
 ⟨[s153,s154,s155,s156,s157,s158],4,25,8,10,1,2,9910412525314463,61231960081,10259837169240453,267,4206⟩,
 ⟨[s6,s154,s155,s156,s157,s158,s159],4,25,6,10,0,1,8058615444529723,30585560190,8161601765209823,237,4059⟩,
 ⟨[s160,s161,s162,s163,s164,s165],4,30,8,10,1,2,6318550081436316,39589374600,6574351148910575,211,3123⟩,
 ⟨[s6,s161,s162,s163,s164,s165],4,30,6,10,0,1,4160673276067100,17072039500,4268674550456400,211,3123⟩,
 ⟨[s6,s161,s162,s163,s164,s165,s166],4,30,6,10,0,1,5448607632961665,22436628430,5556614271939895,211,2934⟩,
 ⟨[s167,s168,s169,s170,s171,s172],4,33,6,10,1,4,4036358510255698,28202218344,4229313657709884,190,2278⟩,
 ⟨[s6,s168,s169,s170,s171,s172],4,33,6,10,0,1,3075991975316735,16576092280,3187009834096749,190,2278⟩,
 ⟨[s6,s168,s169,s170,s171,s172,s173],4,33,6,10,0,1,3561473080753472,18671564230,3672493035005436,179,2196⟩,
 ⟨[s167,s168,s169,s170,s171,s172],4,36,6,10,1,4,4355916272943861,29449959648,4555584393448373,190,2354⟩,
 ⟨[s6,s168,s169,s170,s171,s172],4,36,6,10,0,1,3326878798668596,17223129760,3440914384824024,190,2354⟩,
 ⟨[s167,s168,s169,s170,s171,s172],4,37,6,10,1,4,4463911744597758,29865873416,4665817522785712,190,2380⟩,
 ⟨[s174,s175,s176,s177,s178,s179,s180],4,43,6,10,1,2,3715867890517477,26493555357,3872509830232153,179,1832⟩,
 ⟨[s6,s175,s176,s177,s178,s179,s180],4,43,6,10,0,1,3358539010160383,21463347330,3479618690655227,179,1832⟩,
 ⟨[s174,s175,s176,s177,s178,s179,s180,s181,s182],4,43,6,10,1,2,6349583243919103,47469560385,6506246159638807,163,1702⟩,
 ⟨[s6,s175,s176,s177,s178,s179,s180,s181,s182],4,43,6,10,0,1,5992254363562009,39393889715,6113351974599238,163,1702⟩,
 ⟨[s183,s184,s185,s186,s187,s188,s189],4,50,6,10,0,1,3737243418330171,20908240900,3868720391013107,179,1852⟩
]
theorem nBatch_68_ok : nBatch_68.all NormalEntry.ok = true := by decide +kernel
def nBatch_69 : List NormalEntry := [
 ⟨[s6,s184,s185,s186,s187,s188,s189],4,50,6,10,0,1,3707805236546994,23417595500,3835926725411854,179,1852⟩,
 ⟨[s183,s184,s185,s186,s187,s188,s189,s190,s191],4,50,6,10,0,1,6334812572790519,31757411822,6466300394644377,163,1702⟩,
 ⟨[s6,s16,s3],4,50,6,10,0,1,9280958198158154,21228221500,9409077497649014,107,1387⟩,
 ⟨[s192,s29,s30,s31,s32,s33],5,12,8,10,1,2,4091371157508026,34499341712,4352157249102647,216,2546⟩,
 ⟨[s6,s29,s30,s31,s32,s33,s34,s35],5,12,1,1,0,1,4742650218972894,33294857130,4852069720849161,196,2366⟩,
 ⟨[s193,s194,s195,s196,s197,s198,s199],5,16,8,10,1,2,4240772744834479,37062658248,4471360766785328,203,2206⟩,
 ⟨[s6,s194,s195,s196,s197,s198,s199,s200],5,16,8,10,0,1,4475794987491819,30783739730,4589251797686070,196,2145⟩,
 ⟨[s193,s194,s195,s196,s197,s198],5,24,8,10,1,2,4640065679996459,34370672352,4883844344354052,216,2516⟩,
 ⟨[s6,s194,s195,s196,s197,s198],5,24,8,10,0,1,3323499856929760,16999649840,3445022521904889,216,2516⟩,
 ⟨[s201,s202,s203,s204,s205,s206,s207],5,29,6,10,1,4,3627230117698969,26573720448,3798407816774046,203,1838⟩,
 ⟨[s6,s202,s203,s204,s205,s206,s207],5,29,8,10,1,4,3167275446371242,19919520990,3293850805511751,203,1838⟩,
 ⟨[s6,s202,s203,s204,s205,s206,s207,s208],5,29,8,10,1,4,4250147934045923,26256224630,4376729629890072,196,1782⟩,
 ⟨[s209,s210,s211,s212,s213,s214,s215],5,34,6,10,1,4,3538205646611175,23764824424,3690481170691896,203,1745⟩,
 ⟨[s6,s210,s211,s212,s213,s214,s215],5,34,6,10,0,1,3307450607474047,21315412540,3439077136800336,203,1745⟩,
 ⟨[s209,s210,s211,s212,s213,s214,s215,s216,s217],5,34,6,10,1,4,6208703506868946,44735602438,6361000001727681,185,1623⟩,
 ⟨[s6,s210,s211,s212,s213,s214,s215,s216,s217],5,34,6,10,0,1,5977948467731819,40784110300,6109594465755868,185,1623⟩,
 ⟨[s218,s219,s220,s221,s222,s223,s224],5,42,6,10,0,1,3849837756207023,22705023908,3994786851758468,203,1782⟩,
 ⟨[s6,s225,s226,s5],5,42,6,10,0,1,6086107767889069,21709764860,6225814330438446,119,1393⟩,
 ⟨[s227,s228,s229,s230,s231,s232,s233],6,24,8,10,1,2,3844481302502582,27084019176,4028997734089540,227,1866⟩,
 ⟨[s6,s228,s229,s230,s231,s232,s233],6,24,8,10,0,1,3419456338320923,20888299440,3560538515597009,227,1866⟩,
 ⟨[s234,s235,s236,s237,s238,s239],2,64,6,10,0,1,3193708817154255,18343294848,3318808151257237,140,2233⟩,
 ⟨[s234,s235,s236,s237,s238,s239,s240],2,64,6,10,0,1,3846218449468624,20469187968,3971319909464726,131,2107⟩,
 ⟨[s6,s235,s236,s237,s238,s239,s240],2,64,6,10,0,1,3743085054974941,22596751840,3845833270907679,131,2107⟩,
 ⟨[s234,s235,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,0,1,6558355695333138,29610681216,6683466296822488,120,1928⟩,
 ⟨[s6,s235,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,0,1,6455222300839454,40072010080,6557987992030432,120,1928⟩,
 ⟨[s243,s244,s245,s246,s247,s248],3,62,6,10,0,1,3573548248826748,19067276976,3705739297914083,165,2184⟩,
 ⟨[s243,s244,s245,s246,s247,s248,s249],3,62,6,10,0,1,4174048668906599,21121561416,4306241772278374,155,2061⟩,
 ⟨[s6,s244,s245,s246,s247,s248,s249],3,62,6,10,0,1,4133654013246150,24403065220,4254127251592125,155,2061⟩,
 ⟨[s243,s244,s245,s246,s247,s248,s249,s250,s251],3,62,6,10,0,1,7053887371830256,29955132192,7186089308772807,141,1886⟩,
 ⟨[s6,s244,s245,s246,s247,s248,s249,s250,s251],3,62,6,10,0,1,7013492716169806,41332221640,7133982883672201,141,1886⟩,
 ⟨[s252,s253,s254,s255,s256,s257,s258],4,58,6,10,0,1,4273994026002497,21174326256,4409783814579193,179,1966⟩,
 ⟨[s252,s253,s254,s255,s256,s257,s258,s259,s260],4,58,6,10,0,1,7153044442207892,29389420272,7288842445878604,163,1800⟩
]
theorem nBatch_69_ok : nBatch_69.all NormalEntry.ok = true := by decide +kernel
def nBatch_70 : List NormalEntry := [
 ⟨[s6,s16,s3],4,58,6,10,0,1,10710592294195009,23111348140,10846759024380333,107,1502⟩,
 ⟨[s261,s262,s263,s264,s265,s266,s267],5,47,6,10,0,1,3907000330106717,20582985504,4041378999659626,203,1759⟩,
 ⟨[s6,s225,s226,s5],5,47,6,10,0,1,6745577708012460,22886719010,6890335221810217,119,1463⟩,
 ⟨[s6,s268,s269,s270,s271,s272,s273],6,27,6,10,0,1,3075791568413257,21725834370,3219917232039415,227,1527⟩,
 ⟨[s6,s268,s269,s270,s271,s272,s273,s274,s275],6,27,6,10,0,1,5179043378357497,38369632425,5323185685781710,207,1412⟩,
 ⟨[s6,s16,s8],2,44,6,10,0,1,7565380139977714,27110930880,7648189457684652,40,736⟩,
 ⟨[s6,s16,s8],2,48,6,10,0,1,8324889264543459,28939170080,8411689092970565,40,766⟩,
 ⟨[s6,s16,s8],2,51,6,10,0,1,8910333818080058,30310349480,9000126529547290,40,788⟩,
 ⟨[s6,s8],3,25,6,10,0,1,12534634052042332,21926944520,12618051829042537,47,597⟩,
 ⟨[s6,s8],3,30,6,10,0,1,14825980351967558,24212243520,14914407574432313,47,634⟩,
 ⟨[s6,s8],3,31,6,10,0,1,15297449873135675,24669303320,15386878984693340,47,641⟩,
 ⟨[s6,s8],3,32,6,10,0,1,15773318425424072,25126363120,15863749426074647,47,648⟩,
 ⟨[s6,s8],3,34,6,10,0,1,16738255115359826,26040482720,16830689894196221,47,663⟩,
 ⟨[s6,s8],3,39,6,10,0,1,19227596184413411,28325781720,19325040408714356,47,700⟩,
 ⟨[s6,s16,s8],3,42,6,10,0,1,9560391448576278,29696961120,9660841340155953,47,722⟩,
 ⟨[s6,s16,s8],3,44,6,10,0,1,10005614902341690,30611080720,10108068572107185,47,736⟩,
 ⟨[s6,s16,s8],3,48,6,10,0,1,10914134877444980,32439319920,11020596103582115,47,766⟩,
 ⟨[s6,s16,s8],3,52,6,10,0,1,11846750824254888,34267559120,11957219606763663,47,795⟩,
 ⟨[s6,s16,s8],5,29,6,10,0,1,10576163154752020,30755483400,10702749349854939,62,626⟩,
 ⟨[s6,s16,s8],2,64,6,10,0,1,11603888038189154,36252126880,11706649909496932,40,883⟩,
 ⟨[s6,s16,s8],3,62,6,10,0,1,14283712508168847,38838157120,14404200181606722,47,868⟩,
 ⟨[s6,s3,s8],4,58,6,10,0,1,16030347109486922,40510067760,16166531238391866,54,839⟩,
 ⟨[s6,s16,s8],5,47,6,10,0,1,15788731400461782,38982559800,15933505010100329,62,758⟩,
 ⟨[s6,s16,s8],6,27,6,10,0,1,11834051323296478,33341513640,11978188602601906,69,612⟩,
 ⟨[s6,s16,s7],2,44,6,10,0,1,7565380139977714,27110930880,7648189457684652,40,736⟩,
 ⟨[s6,s16,s7],2,48,6,10,0,1,8324889264543459,28939170080,8411689092970565,40,766⟩,
 ⟨[s6,s16,s7],2,51,6,10,0,1,8910333818080058,30310349480,9000126529547290,40,788⟩,
 ⟨[s6,s7],3,30,6,10,0,1,14825980351967558,24212243520,14914407574432313,47,634⟩,
 ⟨[s6,s7],3,31,6,10,0,1,15297449873135675,24669303320,15386878984693340,47,641⟩,
 ⟨[s6,s7],3,32,6,10,0,1,15773318425424072,25126363120,15863749426074647,47,648⟩,
 ⟨[s6,s16,s7],3,42,6,10,0,1,9560391448576278,29696961120,9660841340155953,47,722⟩,
 ⟨[s6,s16,s7],3,44,6,10,0,1,10005614902341690,30611080720,10108068572107185,47,736⟩
]
theorem nBatch_70_ok : nBatch_70.all NormalEntry.ok = true := by decide +kernel
def nBatch_71 : List NormalEntry := [
 ⟨[s6,s16,s7],3,48,6,10,0,1,10914134877444980,32439319920,11020596103582115,47,766⟩,
 ⟨[s6,s16,s7],3,52,6,10,0,1,11846750824254888,34267559120,11957219606763663,47,795⟩,
 ⟨[s6,s16,s7],5,29,6,10,0,1,10576163154752020,30755483400,10702749349854939,62,626⟩,
 ⟨[s6,s16,s7],2,64,6,10,0,1,11603888038189154,36252126880,11706649909496932,40,883⟩,
 ⟨[s6,s16,s7],3,62,6,10,0,1,14283712508168847,38838157120,14404200181606722,47,868⟩,
 ⟨[s6,s3,s7],4,58,6,10,0,1,16030347109486922,40510067760,16166531238391866,54,839⟩,
 ⟨[s6,s16,s7],5,47,6,10,0,1,15788731400461782,38982559800,15933505010100329,62,758⟩,
 ⟨[s6,s16,s7],6,27,6,10,0,1,11834051323296478,33341513640,11978188602601906,69,612⟩,
 ⟨[s11,s12,s29,s30,s31,s32,s33,s34,s35],5,9,8,10,1,2,4067905195572338,37324139634,4193225927422680,196,2297⟩,
 ⟨[s11,s12,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3721446469520734,46044305888,3868579440465806,207,1439⟩,
 ⟨[s11,s12,s46,s47,s48,s49,s50],2,41,6,10,1,2,4592357418581379,21465913088,4685876413966973,221,4268⟩,
 ⟨[s11,s12,s16],2,44,6,10,1,2,2388606406541837,14145684224,2485601786750461,121,3912⟩,
 ⟨[s11,s12,s52,s53,s54,s55,s56,s57],2,51,6,10,1,2,2845879457039467,22285486016,2951011622170969,131,1866⟩,
 ⟨[s11,s12,s52,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,1,2,4858981019401263,40324016310,4964131223063059,120,1717⟩,
 ⟨[s11,s12,s61,s62,s63,s64,s65,s66],2,54,6,10,1,2,3031504692191946,23268289664,3140121545178990,131,1897⟩,
 ⟨[s11,s12,s61,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,1,2,5132547727520230,41289002820,5241182601220430,120,1739⟩,
 ⟨[s11,s12],3,30,6,10,1,2,2609044234014236,13917076800,2712853384640738,262,4809⟩,
 ⟨[s11,s12,s87,s88,s89,s90,s91],3,31,6,10,1,2,4689781346942394,20379681408,4794762456603670,262,4565⟩,
 ⟨[s11,s12,s93,s94,s95,s96,s97,s98],3,32,6,10,1,2,6350895708824684,30101370112,6457052036604830,262,3797⟩,
 ⟨[s11,s12,s100,s101,s102,s103,s104,s105],3,34,6,10,1,2,5664253731814640,27642131016,5772738593216022,261,3440⟩,
 ⟨[s11,s12,s107,s108,s109,s110,s111],3,39,6,10,1,2,3545714556225720,19974876960,3660019232523876,231,2943⟩,
 ⟨[s11,s12,s113,s114,s115,s116,s117,s118],3,42,6,10,1,2,2959043668262654,22125987072,3076846984961420,155,1902⟩,
 ⟨[s11,s12,s113,s114,s115,s116,s117,s118,s119],3,42,6,10,1,2,3786612150936673,27473462016,3904420815110383,149,1853⟩,
 ⟨[s11,s12,s121,s122,s123,s124,s125,s126],3,44,6,10,1,2,2923859438751860,22781189504,3043994403513390,155,1786⟩,
 ⟨[s11,s12,s121,s122,s123,s124,s125,s126,s127,s128],3,44,6,10,1,2,5048424638458774,41260945912,5168578082976712,141,1655⟩,
 ⟨[s11,s12,s130,s131,s132,s133,s134,s135],3,48,6,10,1,2,3176378595312443,24091594368,3301176856199501,155,1830⟩,
 ⟨[s11,s12,s16,s276],3,48,6,10,1,2,8313156928059025,37172085216,8437968269436931,116,1510⟩,
 ⟨[s11,s12,s16,s276],3,52,6,10,1,2,9065479323051104,39445000176,9194954923064634,116,1581⟩,
 ⟨[s11,s12],4,19,6,10,1,2,2598993033050985,14670863840,2713006890458627,302,4362⟩,
 ⟨[s11,s12,s154,s155,s156,s157,s158,s159],4,25,6,10,1,2,6868646143697514,35988306784,6989699865606304,237,4059⟩,
 ⟨[s11,s12,s161,s162,s163,s164,s165],4,30,6,10,1,2,3694885845173307,20084987200,3821772452977683,211,3123⟩,
 ⟨[s11,s12,s161,s162,s163,s164,s165,s166],4,30,6,10,1,2,4982820202067871,26400271708,5109713125156755,211,2934⟩
]
theorem nBatch_71_ok : nBatch_71.all NormalEntry.ok = true := by decide +kernel
def nBatch_72 : List NormalEntry := [
 ⟨[s11,s12,s168,s169,s170,s171,s172],4,33,6,10,1,2,2914204531294761,19495070608,3044599822711647,190,2278⟩,
 ⟨[s11,s12,s168,s169,s170,s171,s172,s173],4,33,6,10,1,2,3399685636731498,21966488128,3530083399565904,179,2196⟩,
 ⟨[s11,s12,s168,s169,s170,s171,s172],4,36,6,10,1,2,3134567876015760,20253199936,3268473199091076,190,2354⟩,
 ⟨[s11,s12,s16,s277],4,36,6,10,1,2,8350500566754208,40244661208,8484425881290796,163,1869⟩,
 ⟨[s11,s12,s175,s176,s177,s178,s179,s180],4,43,6,10,1,2,3449016756255233,25242500288,3591115373532139,179,1832⟩,
 ⟨[s11,s12,s175,s176,s177,s178,s179,s180,s181,s182],4,43,6,10,1,2,6082732109656858,46359678482,6224851844111958,163,1702⟩,
 ⟨[s11,s12,s16,s3],4,50,6,10,1,2,5265545017744691,24953542400,5415831650964947,107,1387⟩,
 ⟨[s11,s12,s29,s30,s31,s32,s33,s34,s35],5,12,8,10,1,2,4605894547982600,39222947592,4734739236408606,196,2366⟩,
 ⟨[s11,s12,s194,s195,s196,s197,s198,s199,s200],5,16,8,10,1,2,4402757706690195,36255260848,4536295504453065,196,2145⟩,
 ⟨[s11,s12,s194,s195,s196,s197,s198],5,24,6,10,1,2,3184287887060656,20009594624,3327201593204518,216,2516⟩,
 ⟨[s11,s12,s202,s203,s204,s205,s206,s207],5,29,8,10,1,2,3226582394839972,23444995264,3375369632663984,203,1838⟩,
 ⟨[s11,s12,s202,s203,s204,s205,s206,s207,s208],5,29,8,10,1,2,4309454882514653,30908455920,4458249583799321,196,1782⟩,
 ⟨[s11,s12,s210,s211,s212,s213,s214,s215],5,34,6,10,1,2,3403185315545259,25083001344,3557844287654861,203,1745⟩,
 ⟨[s11,s12,s210,s211,s212,s213,s214,s215,s216,s217],5,34,6,10,1,2,6073683175803030,48008349084,6228365073260372,185,1623⟩,
 ⟨[s11,s12,s225,s226,s5],5,42,6,10,1,2,4927647115811304,25534791296,5091698693758074,119,1393⟩,
 ⟨[s11,s12,s16],7,1,1,1,1,2,2506565834201936,19717108096,2668372221562128,231,2963⟩,
 ⟨[s11,s12,s235,s236,s237,s238,s239,s240],2,64,6,10,1,2,3796165898976860,26544301824,3916398378149044,131,2107⟩,
 ⟨[s11,s12,s235,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,1,2,6508303144841373,47154770688,6628556234482421,120,1928⟩,
 ⟨[s11,s12,s16,s3],4,58,6,10,1,2,6083942247679143,27161205504,6243589151306775,107,1502⟩,
 ⟨[s261,s262,s263,s264,s265,s266,s267],5,46,6,10,0,1,3813041659769924,20292073472,3945770871625549,203,1735⟩,
 ⟨[s261,s262,s263,s264,s265,s266,s267,s278,s279],5,46,6,10,0,1,6219727943838370,29207703174,6352466071323697,185,1592⟩,
 ⟨[s11,s12,s225,s226,s5],5,46,6,10,1,2,5335896051081029,26638622848,5504644809882959,119,1449⟩,
 ⟨[s280,s268,s269,s270,s271,s272,s273],6,26,6,10,0,1,3033584011793994,20427672130,3173945549647568,227,1503⟩,
 ⟨[s280,s268,s269,s270,s271,s272,s273,s274,s275],6,26,6,10,0,1,5052301406014907,35378734840,5192677894931191,207,1390⟩,
 ⟨[s11,s12,s16,s8],2,44,6,10,1,2,5489109858495859,31866485824,5586122959506083,40,736⟩,
 ⟨[s11,s12,s16,s8],2,48,6,10,1,2,6043372864796737,34012874240,6145033052264569,40,766⟩,
 ⟨[s11,s12,s16,s8],2,51,6,10,1,2,6470869645530313,35622665552,6576015147841351,40,788⟩,
 ⟨[s11,s12,s8],3,30,6,10,1,2,6214573720370807,28482232992,6318397436153501,47,634⟩,
 ⟨[s11,s12,s8],3,31,6,10,1,2,6408031693618999,29018830096,6513021442428963,47,641⟩,
 ⟨[s11,s12,s8],3,32,6,10,1,2,6603260305713035,29555427200,6709416087550269,47,648⟩,
 ⟨[s11,s12,s16,s8],3,44,6,10,1,2,7180960203773984,35994592448,7301108381938458,47,736⟩,
 ⟨[s11,s12,s16,s8],3,48,6,10,1,2,7840163447544646,38140980864,7964975757818200,47,766⟩
]
theorem nBatch_72_ok : nBatch_72.all NormalEntry.ok = true := by decide +kernel
def nBatch_73 : List NormalEntry := [
 ⟨[s11,s12,s8],4,30,6,10,1,2,7785115352897209,32610339616,7912014486054001,54,634⟩,
 ⟨[s11,s12,s10,s8],4,43,6,10,1,2,6929765338221950,39586101968,7071878299100536,54,729⟩,
 ⟨[s11,s12,s3,s8],4,50,6,10,1,2,7239681589574710,43342281696,7389986611534262,54,780⟩,
 ⟨[s11,s12,s8],5,16,6,10,1,2,5924047775159800,29226086784,6057578543748606,62,531⟩,
 ⟨[s11,s12,s13,s8],5,29,6,10,1,2,6291496598123371,36201849136,6440296592801255,62,626⟩,
 ⟨[s11,s12,s13,s8],5,34,6,10,1,2,7167230035787655,38884834656,7321902809730569,62,663⟩,
 ⟨[s11,s12,s5,s8],5,42,6,10,1,2,7558534905049011,43177611488,7722604125815973,62,722⟩,
 ⟨[s11,s12,s16,s8],7,1,1,1,1,2,3487510374144259,29433343472,3649326477739827,76,421⟩,
 ⟨[s11,s12,s16,s8],2,64,6,10,1,2,8440231821757123,42598427904,8560480355055387,40,883⟩,
 ⟨[s11,s12,s16,s8],3,62,6,10,1,2,10288972709347961,45653340320,10430109482003295,47,868⟩,
 ⟨[s11,s12,s3,s8],4,58,6,10,1,2,8505435597243096,47635058528,8665102974723752,54,839⟩,
 ⟨[s11,s12,s5,s8],5,46,6,10,1,2,8242427541124398,45323999904,8411194985303384,62,751⟩,
 ⟨[s11,s12,s16,s8],6,26,6,10,1,2,8095920227196365,38720164448,8264254926037857,69,604⟩,
 ⟨[s11,s12,s16,s7],2,44,6,10,1,2,5489109858495859,31866485824,5586122959506083,40,736⟩,
 ⟨[s11,s12,s16,s7],2,48,6,10,1,2,6043372864796737,34012874240,6145033052264569,40,766⟩,
 ⟨[s11,s12,s16,s7],2,51,6,10,1,2,6470869645530313,35622665552,6576015147841351,40,788⟩,
 ⟨[s11,s12,s7],3,30,6,10,1,2,6214573720370807,28482232992,6318397436153501,47,634⟩,
 ⟨[s11,s12,s7],3,31,6,10,1,2,6408031693618999,29018830096,6513021442428963,47,641⟩,
 ⟨[s11,s12,s7],3,32,6,10,1,2,6603260305713035,29555427200,6709416087550269,47,648⟩,
 ⟨[s11,s12,s16,s7],3,44,6,10,1,2,7180960203773984,35994592448,7301108381938458,47,736⟩,
 ⟨[s11,s12,s16,s7],3,48,6,10,1,2,7840163447544646,38140980864,7964975757818200,47,766⟩,
 ⟨[s11,s12,s7],4,30,6,10,1,2,7785115352897209,32610339616,7912014486054001,54,634⟩,
 ⟨[s11,s12,s10,s7],4,43,6,10,1,2,6929765338221950,39586101968,7071878299100536,54,729⟩,
 ⟨[s11,s12,s3,s7],4,50,6,10,1,2,7239681589574710,43342281696,7389986611534262,54,780⟩,
 ⟨[s11,s12,s7],5,16,6,10,1,2,5924047775159800,29226086784,6057578543748606,62,531⟩,
 ⟨[s11,s12,s13,s7],5,29,6,10,1,2,6291496598123371,36201849136,6440296592801255,62,626⟩,
 ⟨[s11,s12,s13,s7],5,34,6,10,1,2,7167230035787655,38884834656,7321902809730569,62,663⟩,
 ⟨[s11,s12,s5,s7],5,42,6,10,1,2,7558534905049011,43177611488,7722604125815973,62,722⟩,
 ⟨[s11,s12,s16,s7],7,1,1,1,1,2,3487510374144259,29433343472,3649326477739827,76,421⟩,
 ⟨[s11,s12,s16,s7],2,64,6,10,1,2,8440231821757123,42598427904,8560480355055387,40,883⟩,
 ⟨[s11,s12,s16,s7],3,62,6,10,1,2,10288972709347961,45653340320,10430109482003295,47,868⟩,
 ⟨[s11,s12,s3,s7],4,58,6,10,1,2,8505435597243096,47635058528,8665102974723752,54,839⟩
]
theorem nBatch_73_ok : nBatch_73.all NormalEntry.ok = true := by decide +kernel
def nBatch_74 : List NormalEntry := [
 ⟨[s11,s12,s5,s7],5,46,6,10,1,2,8242427541124398,45323999904,8411194985303384,62,751⟩,
 ⟨[s11,s12,s16,s7],6,26,6,10,1,2,8095920227196365,38720164448,8264254926037857,69,604⟩,
 ⟨[s6,s12],2,15,8,10,1,2,1047353030475118,7103522750,1101224392786908,221,4199⟩,
 ⟨[s6,s12],2,24,8,10,1,2,1447534673956472,8528032400,1510381996360090,221,4565⟩,
 ⟨[s6,s12],3,15,8,10,1,2,1624779331464787,9468192750,1698170329382122,262,4199⟩,
 ⟨[s6,s12],3,19,8,10,1,2,1846772490287922,10101308150,1924169849453097,262,4362⟩,
 ⟨[s6,s12,s29,s30,s31,s32,s33,s34,s35],5,9,8,10,1,2,3944004183571965,31675290435,4050392201304999,196,2297⟩,
 ⟨[s6,s12,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3574692880224462,39066696760,3699565775550444,207,1439⟩,
 ⟨[s6,s12],2,30,8,10,1,2,1726609940398338,9477705500,1795441236196508,221,4809⟩,
 ⟨[s6,s12],2,35,8,10,1,2,1966681848236139,10269099750,2040499788529769,221,5012⟩,
 ⟨[s6,s12,s46,s47,s48,s49,s50],2,41,8,10,1,2,4467540113007194,18258422830,4547349066345356,221,4268⟩,
 ⟨[s6,s12,s16],2,44,8,10,1,2,2255828371983726,12055960840,2338622634720624,121,3912⟩,
 ⟨[s6,s12,s52,s53,s54,s55,s56,s57],2,51,6,10,1,2,2693854311452145,18967433810,2783635680003707,131,1866⟩,
 ⟨[s6,s12,s52,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,1,2,4706955873813941,34271111445,4796752546043138,120,1717⟩,
 ⟨[s6,s12,s61,s62,s63,s64,s65,s66],2,54,6,10,1,2,2870908191577903,19804968740,2963681909525121,131,1897⟩,
 ⟨[s6,s12,s61,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,1,2,4971951226906186,35088069690,5064740227954354,120,1739⟩,
 ⟨[s6,s12],3,23,8,10,1,2,2073134569977404,10734423550,2154538290390419,262,4524⟩,
 ⟨[s6,s12],3,25,8,10,1,2,2187954005650952,11050981250,2271360906687887,262,4606⟩,
 ⟨[s6,s12],3,26,8,10,1,2,2245773259388660,11209260100,2330181750737555,262,4646⟩,
 ⟨[s6,s12],3,27,8,10,1,2,2303865570533233,11367538950,2389275652194088,262,4687⟩,
 ⟨[s6,s12],3,28,8,10,1,2,2362231040976215,11525817800,2448642712949030,262,4728⟩,
 ⟨[s6,s12],3,30,8,10,1,2,2479780950888813,11842375500,2568195803485548,262,4809⟩,
 ⟨[s6,s12,s87,s88,s89,s90,s91],3,31,8,10,1,2,4557734240960334,17323316530,4647156006531209,262,4565⟩,
 ⟨[s6,s12,s93,s94,s95,s96,s97,s98],3,32,8,10,1,2,6216044396349171,25586046880,6306475856683506,262,3797⟩,
 ⟨[s6,s12,s100,s101,s102,s103,s104,s105],3,34,8,10,1,2,5523732851856036,23499157020,5616165089366731,261,3440⟩,
 ⟨[s6,s12,s107,s108,s109,s110,s111],3,39,8,10,1,2,3390663020607799,16991377350,3488095910504374,231,2943⟩,
 ⟨[s6,s12,s113,s114,s115,s116,s117,s118],3,42,8,10,1,2,2795029121503444,18819499020,2895468135621019,155,1902⟩,
 ⟨[s6,s12,s113,s114,s115,s116,s117,s118,s119],3,42,8,10,1,2,3622597604177462,23353530060,3723041152326077,149,1853⟩,
 ⟨[s6,s12,s121,s122,s123,s124,s125,s126],3,44,6,10,1,2,2753262156355691,19377855640,2855704592896106,155,1786⟩,
 ⟨[s6,s12,s121,s122,s123,s124,s125,s126,s127,s128],3,44,6,10,1,2,4877827356062605,35064918130,4980285479665510,141,1655⟩,
 ⟨[s6,s12,s130,s131,s132,s133,s134,s135],3,48,6,10,1,2,2993882030803163,20494568880,3100331312189258,155,1830⟩,
 ⟨[s6,s12,s16,s276],3,48,6,10,1,2,8130663867870367,31597677300,8237124252364882,116,1510⟩
]
theorem nBatch_74_ok : nBatch_74.all NormalEntry.ok = true := by decide +kernel
def nBatch_75 : List NormalEntry := [
 ⟨[s6,s12,s139,s140,s141,s142,s143,s144],3,52,6,10,1,2,3223690090825580,21611282120,3334146217057355,155,1861⟩,
 ⟨[s6,s12,s16,s276],3,52,6,10,1,2,8870258884456658,33531518420,8980726930924733,116,1581⟩,
 ⟨[s6,s12],4,19,6,10,1,2,2471051006769541,12465978150,2567985047191733,302,4362⟩,
 ⟨[s6,s12,s154,s155,s156,s157,s158,s159],4,25,6,10,1,2,6722786432093743,30585560190,6825772752773843,237,4059⟩,
 ⟨[s6,s12,s161,s162,s163,s164,s165],4,30,6,10,1,2,3533533632807949,17072039500,3641534907197249,211,3123⟩,
 ⟨[s6,s12,s161,s162,s163,s164,s165,s166],4,30,6,10,1,2,4821467989702514,22436628430,4929474628680744,211,2934⟩,
 ⟨[s6,s12,s168,s169,s170,s171,s172],4,33,6,10,1,2,2743311975486868,16576092280,2854329834266882,190,2278⟩,
 ⟨[s6,s12,s168,s169,s170,s171,s172,s173],4,33,6,10,1,2,3228793080923605,18671564230,3339813035175569,179,2196⟩,
 ⟨[s6,s12,s168,s169,s170,s171,s172],4,36,6,10,1,2,2953951344939635,17223129760,3067986931095063,190,2354⟩,
 ⟨[s6,s12,s175,s176,s177,s178,s179,s180],4,43,6,10,1,2,3244040765651739,21463347330,3365120446146583,179,1832⟩,
 ⟨[s6,s12,s175,s176,s177,s178,s179,s180,s181,s182],4,43,6,10,1,2,5877756119053365,39393889715,5998853730090594,163,1702⟩,
 ⟨[s6,s12,s16,s3],4,50,6,10,1,2,5037121915529253,21228221500,5165241215020113,107,1387⟩,
 ⟨[s6,s12,s29,s30,s31,s32,s33,s34,s35],5,12,6,10,1,2,4472596985723154,33294857130,4582016487599421,196,2366⟩,
 ⟨[s6,s12,s194,s195,s196,s197,s198,s199,s200],5,16,8,10,1,2,4256690233942930,30783739730,4370147044137181,196,2145⟩,
 ⟨[s6,s12,s194,s195,s196,s197,s198],5,24,6,10,1,2,3011627365680126,16999649840,3133150030655255,216,2516⟩,
 ⟨[s6,s12,s202,s203,s204,s205,s206,s207],5,29,8,10,1,2,3036351896012274,19919520990,3162927255152783,203,1838⟩,
 ⟨[s6,s12,s202,s203,s204,s205,s206,s207,s208],5,29,8,10,1,2,4119224383686955,26256224630,4245806079531104,196,1782⟩,
 ⟨[s6,s12,s210,s211,s212,s213,s214,s215],5,34,6,10,1,2,3193131388106408,21315412540,3324757917432697,203,1745⟩,
 ⟨[s6,s12,s210,s211,s212,s213,s214,s215,s216,s217],5,34,6,10,1,2,5863629248364180,40784110300,5995275246388229,185,1623⟩,
 ⟨[s6,s12,s225,s226,s5],5,42,6,10,1,2,4690430406272762,21709764860,4830136968822139,119,1393⟩,
 ⟨[s6,s12,s235,s236,s237,s238,s239,s240],2,64,6,10,1,2,3605671985425555,22596751840,3708420201358293,131,2107⟩,
 ⟨[s6,s12,s235,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,1,2,6317809231290068,40072010080,6420574922481046,120,1928⟩,
 ⟨[s6,s12,s244,s245,s246,s247,s248,s249],3,62,6,10,1,2,3994087429340260,24403065220,4114560667686235,155,2061⟩,
 ⟨[s6,s12,s244,s245,s246,s247,s248,s249,s250,s251],3,62,6,10,1,2,6873926132263917,41332221640,6994416299766312,141,1886⟩,
 ⟨[s6,s12,s16,s3],4,58,6,10,1,2,5826405592643578,23111348140,5962572322828902,107,1502⟩,
 ⟨[s6,s12,s225,s226,s5],5,47,6,10,1,2,5182933289234282,22886719010,5327690803032039,119,1463⟩,
 ⟨[s6,s12,s268,s269,s270,s271,s272,s273],6,27,6,10,1,2,2995550950780377,21725834370,3139676614406535,227,1527⟩,
 ⟨[s6,s12,s268,s269,s270,s271,s272,s273,s274,s275],6,27,6,10,1,2,5098802760724617,38369632425,5242945068148830,207,1412⟩,
 ⟨[s6,s12,s8],2,15,8,10,1,2,2378219509749311,13856196680,2432097624735031,40,524⟩,
 ⟨[s6,s12,s8],2,24,8,10,1,2,3632122956919907,17969734880,3694979721026005,40,590⟩,
 ⟨[s6,s12,s8],3,15,8,10,1,2,3435272049989838,17356346520,3508670936060943,47,524⟩,
 ⟨[s6,s12,s8],3,19,8,10,1,2,4103436057957795,19184585720,4180842500400540,47,553⟩
]
theorem nBatch_75_ok : nBatch_75.all NormalEntry.ok = true := by decide +kernel
def nBatch_76 : List NormalEntry := [
 ⟨[s6,s12,s8],2,30,8,10,1,2,4546834648457672,20712093680,4615677178644022,40,634⟩,
 ⟨[s6,s12,s8],2,35,8,10,1,2,5357235822150688,22997392680,5431066490737248,40,670⟩,
 ⟨[s6,s12,s8],2,41,8,10,1,2,6387486437397116,25739751480,6467302872063928,40,714⟩,
 ⟨[s6,s12,s16,s8],2,44,8,10,1,2,5356331823937748,27110930880,5439141141644686,40,736⟩,
 ⟨[s6,s12,s16,s8],2,48,6,10,1,2,5899735441398248,28939170080,5986535269825354,40,766⟩,
 ⟨[s6,s12,s16,s8],2,51,6,10,1,2,6318844499942991,30310349480,6408637211410223,40,788⟩,
 ⟨[s6,s12,s8],3,23,8,10,1,2,4799609428381683,21012824920,4881023427196068,47,582⟩,
 ⟨[s6,s12,s8],3,25,8,10,1,2,5158199783463132,21926944520,5241617560463337,47,597⟩,
 ⟨[s6,s12,s8],3,26,8,10,1,2,5340120680333179,22384004320,5424540346426294,47,604⟩,
 ⟨[s6,s12,s8],3,27,8,10,1,2,5523792161261502,22841064120,5609213716447527,47,612⟩,
 ⟨[s6,s12,s8],3,28,8,10,1,2,5709214550716477,23298123920,5795637994995412,47,619⟩,
 ⟨[s6,s12,s8],3,30,8,10,1,2,6085310437245384,24212243520,6173737659710139,47,634⟩,
 ⟨[s6,s12,s8],3,31,8,10,1,2,6275984587636939,24669303320,6365413699194604,47,641⟩,
 ⟨[s6,s12,s8],3,32,8,10,1,2,6468408993237522,25126363120,6558839993888097,47,648⟩,
 ⟨[s6,s12,s8],3,34,8,10,1,2,6858509556613520,26040482720,6950944335449915,47,663⟩,
 ⟨[s6,s12,s8],3,39,8,10,1,2,7864396883199732,28325781720,7961841107500677,47,700⟩,
 ⟨[s6,s12,s16,s8],3,42,8,10,1,2,6694087104984054,29696961120,6794536996563729,47,722⟩,
 ⟨[s6,s12,s16,s8],3,44,6,10,1,2,7010868066607345,30611080720,7113321736372840,47,736⟩,
 ⟨[s6,s12,s16,s8],3,48,6,10,1,2,7657670387355988,32439319920,7764131613493123,47,766⟩,
 ⟨[s6,s12,s8],4,30,6,10,1,2,7623763140531851,27712393360,7731775055275011,54,634⟩,
 ⟨[s6,s12,s10,s8],4,43,6,10,1,2,6725745408212787,33654170760,6846837279531061,54,729⟩,
 ⟨[s6,s12,s3,s8],4,50,6,10,1,2,7011258487359272,36853589360,7139393412217992,54,780⟩,
 ⟨[s6,s12,s8],5,16,6,10,1,2,5777956926411396,24813706000,5891407766571917,62,531⟩,
 ⟨[s6,s12,s13,s8],5,29,6,10,1,2,6101566917787826,30755483400,6228153112890745,62,626⟩,
 ⟨[s6,s12,s13,s8],5,34,6,10,1,2,6959521108092383,33040782400,7091159362788532,62,663⟩,
 ⟨[s6,s12,s5,s8],5,42,6,10,1,2,7321318195510468,36697260800,7461039745555785,62,722⟩,
 ⟨[s6,s12,s16,s8],2,64,6,10,1,2,8249737908205818,36252126880,8352499779513596,40,883⟩,
 ⟨[s6,s12,s16,s8],3,62,6,10,1,2,10060505576608226,38838157120,10180993250046101,47,868⟩,
 ⟨[s6,s12,s3,s8],4,58,6,10,1,2,8247898942207531,40510067760,8384083071112475,54,839⟩,
 ⟨[s6,s12,s5,s8],5,47,6,10,1,2,8159873877556070,38982559800,8304647487194617,62,758⟩,
 ⟨[s6,s12,s16,s8],6,27,6,10,1,2,8103585812096285,33341513640,8247723091401713,69,612⟩,
 ⟨[s6,s12,s7],2,15,8,10,1,2,2378219509749311,13856196680,2432097624735031,40,524⟩
]
theorem nBatch_76_ok : nBatch_76.all NormalEntry.ok = true := by decide +kernel
def nBatch_77 : List NormalEntry := [
 ⟨[s6,s12,s7],2,24,8,10,1,2,3632122956919907,17969734880,3694979721026005,40,590⟩,
 ⟨[s6,s12,s7],3,15,8,10,1,2,3435272049989838,17356346520,3508670936060943,47,524⟩,
 ⟨[s6,s12,s7],3,19,8,10,1,2,4103436057957795,19184585720,4180842500400540,47,553⟩,
 ⟨[s6,s12,s7],2,30,8,10,1,2,4546834648457672,20712093680,4615677178644022,40,634⟩,
 ⟨[s6,s12,s7],2,35,8,10,1,2,5357235822150688,22997392680,5431066490737248,40,670⟩,
 ⟨[s6,s12,s7],2,41,8,10,1,2,6387486437397116,25739751480,6467302872063928,40,714⟩,
 ⟨[s6,s12,s16,s7],2,44,8,10,1,2,5356331823937748,27110930880,5439141141644686,40,736⟩,
 ⟨[s6,s12,s16,s7],2,48,6,10,1,2,5899735441398248,28939170080,5986535269825354,40,766⟩,
 ⟨[s6,s12,s16,s7],2,51,6,10,1,2,6318844499942991,30310349480,6408637211410223,40,788⟩,
 ⟨[s6,s12,s7],3,23,8,10,1,2,4799609428381683,21012824920,4881023427196068,47,582⟩,
 ⟨[s6,s12,s7],3,25,8,10,1,2,5158199783463132,21926944520,5241617560463337,47,597⟩,
 ⟨[s6,s12,s7],3,26,8,10,1,2,5340120680333179,22384004320,5424540346426294,47,604⟩,
 ⟨[s6,s12,s7],3,27,8,10,1,2,5523792161261502,22841064120,5609213716447527,47,612⟩,
 ⟨[s6,s12,s7],3,28,8,10,1,2,5709214550716477,23298123920,5795637994995412,47,619⟩,
 ⟨[s6,s12,s7],3,30,8,10,1,2,6085310437245384,24212243520,6173737659710139,47,634⟩,
 ⟨[s6,s12,s7],3,31,8,10,1,2,6275984587636939,24669303320,6365413699194604,47,641⟩,
 ⟨[s6,s12,s7],3,32,8,10,1,2,6468408993237522,25126363120,6558839993888097,47,648⟩,
 ⟨[s6,s12,s7],3,34,8,10,1,2,6858509556613520,26040482720,6950944335449915,47,663⟩,
 ⟨[s6,s12,s7],3,39,8,10,1,2,7864396883199732,28325781720,7961841107500677,47,700⟩,
 ⟨[s6,s12,s16,s7],3,42,8,10,1,2,6694087104984054,29696961120,6794536996563729,47,722⟩,
 ⟨[s6,s12,s16,s7],3,44,6,10,1,2,7010868066607345,30611080720,7113321736372840,47,736⟩,
 ⟨[s6,s12,s16,s7],3,48,6,10,1,2,7657670387355988,32439319920,7764131613493123,47,766⟩,
 ⟨[s6,s12,s7],4,30,6,10,1,2,7623763140531851,27712393360,7731775055275011,54,634⟩,
 ⟨[s6,s12,s10,s7],4,43,6,10,1,2,6725745408212787,33654170760,6846837279531061,54,729⟩,
 ⟨[s6,s12,s3,s7],4,50,6,10,1,2,7011258487359272,36853589360,7139393412217992,54,780⟩,
 ⟨[s6,s12,s7],5,16,6,10,1,2,5777956926411396,24813706000,5891407766571917,62,531⟩,
 ⟨[s6,s12,s13,s7],5,29,6,10,1,2,6101566917787826,30755483400,6228153112890745,62,626⟩,
 ⟨[s6,s12,s13,s7],5,34,6,10,1,2,6959521108092383,33040782400,7091159362788532,62,663⟩,
 ⟨[s6,s12,s5,s7],5,42,6,10,1,2,7321318195510468,36697260800,7461039745555785,62,722⟩,
 ⟨[s6,s12,s16,s7],2,64,6,10,1,2,8249737908205818,36252126880,8352499779513596,40,883⟩,
 ⟨[s6,s12,s16,s7],3,62,6,10,1,2,10060505576608226,38838157120,10180993250046101,47,868⟩,
 ⟨[s6,s12,s3,s7],4,58,6,10,1,2,8247898942207531,40510067760,8384083071112475,54,839⟩
]
theorem nBatch_77_ok : nBatch_77.all NormalEntry.ok = true := by decide +kernel
def nBatch_78 : List NormalEntry := [
 ⟨[s6,s12,s5,s7],5,47,6,10,1,2,8159873877556070,38982559800,8304647487194617,62,758⟩,
 ⟨[s6,s12,s16,s7],6,27,6,10,1,2,8103585812096285,33341513640,8247723091401713,69,612⟩,
 ⟨[s14,s15,s16],2,44,8,10,1,1,2197771936819936,18842267472,2326766701584952,121,3076⟩,
 ⟨[s14,s15],3,30,8,10,1,1,2178396564277700,18561905400,2316702235595730,148,2752⟩,
 ⟨[s14,s15],3,31,8,10,1,1,2229433351909284,18807571980,2369279769660080,148,2775⟩,
 ⟨[s14,s15],3,32,8,10,1,1,2280741332916655,19053238560,2422128497100217,148,2798⟩,
 ⟨[s14,s15,s114,s115,s116,s117,s118],3,42,8,10,1,1,3301575589167860,29520890616,3458378228665338,148,1902⟩,
 ⟨[s14,s15,s16,s117,s118,s119],3,42,8,10,1,1,4302117504095524,36674032248,4458927296734634,143,1853⟩,
 ⟨[s14,s15,s16,s276],3,48,8,10,1,1,6981123065607893,49620706632,7147188809518503,116,1510⟩,
 ⟨[s14,s15,s16,s276],3,52,8,10,1,1,7629537781528567,52652512744,7801768560310033,116,1581⟩,
 ⟨[s14,s15],4,30,8,10,1,1,2801641512088734,22292541400,2970769451904302,172,2752⟩,
 ⟨[s14,s15,s169,s170,s171,s172],4,33,8,10,1,1,3179078103473932,26017953424,3352844055238686,172,2278⟩,
 ⟨[s14,s15,s169,s170,s171,s172,s173],4,33,8,10,1,1,3669158369361032,29323887484,3842927627059846,172,2196⟩,
 ⟨[s14,s15,s169,s170,s171,s172],4,36,8,10,1,1,3399920775655035,27026627008,3578322022630535,172,2354⟩,
 ⟨[s14,s15,s16,s277],4,36,8,10,1,1,6928849242992160,53729979832,7107277193320484,163,1869⟩,
 ⟨[s14,s15,s9],4,37,8,10,1,1,3627890801131518,28513486268,3807838297145332,139,1646⟩,
 ⟨[s14,s15,s3],4,50,8,10,1,1,4582810807282462,33288682200,4782844986819910,107,1387⟩,
 ⟨[s14,s15,s195,s196,s197,s198,s199],5,16,8,10,1,1,3143662793908017,28528867736,3321929177624551,195,2206⟩,
 ⟨[s14,s15,s16,s198],5,24,8,10,1,1,3273728723430512,26722568672,3464385489583358,187,2516⟩,
 ⟨[s14,s15,s203,s204,s205,s206,s207],5,29,8,10,1,1,3641238625608117,31308906092,3839645096057993,195,1838⟩,
 ⟨[s14,s15,s16,s206,s207,s208],5,29,8,10,1,1,4878307628115553,41281501948,5076724071161285,187,1782⟩,
 ⟨[s14,s15,s225,s226,s5],5,42,8,10,1,1,4762199477189518,34080736088,4980746026164376,119,1393⟩,
 ⟨[s14,s15,s16],7,1,1,1,1,1,2245808682742655,26373110988,2462227470600343,231,2080⟩,
 ⟨[s14,s15,s16,s276],3,62,8,10,1,1,9350821908205943,60232028024,9538465274164549,116,1758⟩,
 ⟨[s14,s15,s3],4,58,8,10,1,1,5279397881982063,36227264312,5491793097534055,107,1502⟩,
 ⟨[s14,s15,s225,s226,s5],5,46,8,10,1,1,5135911085875117,35550027144,5360655198508719,119,1449⟩,
 ⟨[s6,s15,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3478203249565510,39066696760,3603076144891492,207,1439⟩,
 ⟨[s6,s15],2,41,6,10,1,4,1529909329312006,11218772850,1609711243000188,125,3006⟩,
 ⟨[s6,s15,s16],2,44,6,10,1,4,1665076055997092,12055960840,1747870318733990,121,3076⟩,
 ⟨[s6,s15,s16],2,48,6,10,1,4,1809059164581971,12722017280,1895842775856277,121,3168⟩,
 ⟨[s6,s15,s53,s54,s55,s56,s57],2,51,6,10,1,4,2568533128847433,18967433810,2658314497398995,125,1866⟩,
 ⟨[s6,s15,s53,s54,s55,s56,s57,s58,s59],2,51,6,10,1,4,4588922566552655,34271111445,4678719238781852,120,1717⟩
]
theorem nBatch_78_ok : nBatch_78.all NormalEntry.ok = true := by decide +kernel
def nBatch_79 : List NormalEntry := [
 ⟨[s6,s15,s62,s63,s64,s65],2,54,6,10,1,4,2218365753382787,16376014640,2311136042375905,125,2009⟩,
 ⟨[s6,s15,s62,s63,s64,s65,s66,s67,s68],2,54,6,10,1,4,4851361956690250,35088069690,4944150957738418,120,1739⟩,
 ⟨[s6,s15],3,30,8,10,1,2,1642729073966995,11842375500,1731143926563730,148,2752⟩,
 ⟨[s6,s15],3,31,8,10,1,2,1682901455691209,12000654350,1772317898599904,148,2775⟩,
 ⟨[s6,s15],3,32,8,10,1,2,1723949444495130,12158933200,1814367477715785,148,2798⟩,
 ⟨[s6,s15,s114,s115,s116,s117,s118],3,42,8,10,1,2,2639317150308263,18819499020,2739756164425838,148,1902⟩,
 ⟨[s6,s15,s16,s117,s118,s119],3,42,8,10,1,2,3639859065235927,23353530060,3740302613384542,143,1853⟩,
 ⟨[s6,s15,s122,s123,s124,s125,s126],3,44,8,10,1,2,2649609065845792,19377855640,2752051502386207,148,1786⟩,
 ⟨[s6,s15,s16,s281],3,44,8,10,1,2,5590011836939143,28876081630,5692463771705548,134,1629⟩,
 ⟨[s6,s15,s131,s132,s133,s134,s135],3,48,6,10,1,4,2891742270101555,20494568880,2998191551487650,148,1830⟩,
 ⟨[s6,s15,s16,s276],3,48,6,10,1,4,6249669267501126,31597677300,6356129651995641,116,1510⟩,
 ⟨[s6,s15,s140,s141,s142,s143,s144],3,52,6,10,1,4,3124481450370218,21611282120,3234937576601993,148,1861⟩,
 ⟨[s6,s15,s16,s276],3,52,6,10,1,4,6846720176233650,33531518420,6957188222701725,116,1581⟩,
 ⟨[s6,s15],4,30,8,10,1,2,2128798928134616,14207045500,2236797337529916,172,2752⟩,
 ⟨[s6,s15,s169,s170,s171,s172],4,33,8,10,1,2,2470756276538902,16576092280,2581774135318916,172,2278⟩,
 ⟨[s6,s15,s169,s170,s171,s172,s173],4,33,8,10,1,2,2960836542426002,18671564230,3071856496677966,172,2196⟩,
 ⟨[s6,s15,s169,s170,s171,s172],4,36,8,10,1,2,2656452207108014,17223129760,2770487793263442,172,2354⟩,
 ⟨[s6,s15,s9],4,37,8,10,1,2,2872602410809323,18168140710,2987644635421679,139,1646⟩,
 ⟨[s6,s15,s176,s177,s178,s179,s180],4,43,8,10,1,2,3118330428280163,21463347330,3239410108775007,172,1832⟩,
 ⟨[s6,s15,s3],4,50,6,10,0,1,3669100410839575,21228221500,3797219710330435,107,1387⟩,
 ⟨[s6,s15,s195,s196,s197,s198,s199],5,16,8,10,1,2,2534301968766981,18129559100,2647746124780602,195,2206⟩,
 ⟨[s6,s15,s16,s198],5,24,8,10,1,2,2551771058796265,16999649840,2673293723771394,187,2516⟩,
 ⟨[s6,s15,s203,s204,s205,s206,s207],5,29,8,10,1,2,2846112463724126,19919520990,2972687822864635,195,1838⟩,
 ⟨[s6,s15,s16,s206,s207,s208],5,29,8,10,1,2,4083181466231562,26256224630,4209763162075711,187,1782⟩,
 ⟨[s6,s15,s211,s212,s213,s214,s215],5,34,8,10,1,2,3049892030134632,21315412540,3181518559460921,195,1745⟩,
 ⟨[s6,s15,s211,s212,s213,s214,s215,s216],5,34,8,10,1,2,3907567521434792,24985818620,4039197721167161,195,1688⟩,
 ⟨[s6,s15,s225,s226,s5],5,42,8,10,1,2,3794118949245016,21709764860,3933825511794393,119,1393⟩,
 ⟨[s6,s15,s236,s237,s238,s239],2,64,6,10,1,4,2737721749647289,18532806240,2840465901634427,125,2233⟩,
 ⟨[s6,s15,s236,s237,s238,s239,s240,s241,s242],2,64,6,10,1,4,6148614579160815,40072010080,6251380270351793,120,1928⟩,
 ⟨[s6,s15,s245,s246,s247,s248],3,62,6,10,1,4,3220247945780430,20466117920,3340717247179105,148,2184⟩,
 ⟨[s6,s15,s16,s276],3,62,6,10,1,4,8426180014162178,38366121220,8546667215564153,116,1758⟩,
 ⟨[s6,s15,s3],4,58,6,10,0,1,4247851052371976,23111348140,4384017782557300,107,1502⟩
]
theorem nBatch_79_ok : nBatch_79.all NormalEntry.ok = true := by decide +kernel

end Koala6978.Band78B.RescuePlansN1
