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
 ⟨[s0,s1,s2],3,27,8,10,0,1,1158010324920915,9772350120,1240504004980358,67,1257⟩,
 ⟨[s0,s1,s2],3,28,8,10,0,1,1191262382342330,9913179680,1274744851025437,67,1267⟩,
 ⟨[s0,s1,s2],3,39,6,10,0,1,1572075918677057,11462304840,1666435062220468,67,1379⟩,
 ⟨[s0,s1,s2],3,42,6,10,0,1,1680721678618871,11884793520,1778047188033274,67,1409⟩,
 ⟨[s0,s1,s2],3,44,6,10,0,1,1754291863223422,12166452640,1853594949885153,67,1429⟩,
 ⟨[s0,s1,s2],3,52,6,10,0,1,2057690574699082,13293089120,2164903970350125,67,1511⟩,
 ⟨[s0,s1,s2],4,19,8,10,0,1,1192672948644861,10635697640,1285936082299536,77,1175⟩,
 ⟨[s0,s1,s2],4,25,8,10,0,1,1422334742003518,11480675000,1521556175877385,77,1236⟩,
 ⟨[s0,s1,s2],4,36,6,10,0,1,1864689942210407,13029800160,1974834926486126,77,1348⟩,
 ⟨[s0,s1,s2],4,37,6,10,0,1,1906272036939428,13170629720,2017410071251679,77,1358⟩,
 ⟨[s0,s1,s2],4,43,6,10,0,1,2160551581062421,14015607080,2277647915593864,77,1419⟩,
 ⟨[s0,s1,s2,s3],4,50,6,10,0,1,2913166242917289,19436547200,3037218362837656,77,1410⟩,
 ⟨[s0,s1,s2],5,12,10,10,0,1,1183632467312959,11639874720,1288594183406378,87,1104⟩,
 ⟨[s0,s1,s2],5,24,8,10,0,1,1707353874551490,13329829440,1824283328037709,87,1226⟩,
 ⟨[s0,s1,s2],7,3,10,10,0,1,1196410425741175,14352376680,1329619498747306,108,1012⟩,
 ⟨[s0,s1,s2],6,24,8,10,0,1,2031220448675619,15319813440,2166850971810722,98,1226⟩,
 ⟨[s0,s1,s2,s4,s5],2,30,8,10,0,1,1693230504956474,20116886146,1759975824792163,40,639⟩,
 ⟨[s0,s1,s2,s4,s5],2,41,6,10,0,1,2364923301655212,25008512303,2442501763310654,40,719⟩,
 ⟨[s0,s1,s2,s4,s5],2,48,6,10,0,1,2830592127650765,28121365312,2915064406827868,40,771⟩,
 ⟨[s0,s1,s2,s4,s5],2,54,6,10,0,1,3253401228781279,30789525034,3343782494405520,40,815⟩,
 ⟨[s0,s1,s2,s4,s5],3,23,8,10,0,1,1815593750692885,20392076905,1894143459302697,47,588⟩,
 ⟨[s0,s1,s2,s4,s5],3,25,8,10,0,1,1947858303313333,21281463479,2028386196897927,47,602⟩,
 ⟨[s0,s1,s2,s4,s5],3,26,8,10,0,1,2014900691773775,21726156766,2096417677845760,47,610⟩,
 ⟨[s0,s1,s2,s4,s5],3,27,8,10,0,1,2082549861444948,22170850053,2165055940004324,47,617⟩,
 ⟨[s0,s1,s2,s4,s5],3,28,8,10,0,1,2150805935551542,22615543340,2234301106598309,47,624⟩,
 ⟨[s0,s1,s2,s4,s5],3,39,6,10,0,1,2941666424259387,27507169497,3036041612667455,47,705⟩,
 ⟨[s0,s1,s2,s4,s5],3,42,6,10,0,1,3170098766482345,28841249358,3267441232352586,47,727⟩,
 ⟨[s0,s1,s2,s4,s5],3,44,6,10,0,1,3325420812825224,29730635932,3424741463670247,47,741⟩,
 ⟨[s0,s1,s2,s4,s5],3,52,6,10,0,1,3970980672358239,33288182228,4078214063102390,47,800⟩,
 ⟨[s0,s1,s2,s4,s5],4,19,8,10,0,1,2021735542210615,22001347525,2115010041515175,54,558⟩,
 ⟨[s0,s1,s2,s4,s5],4,25,8,10,0,1,2483530404265061,24669507247,2582765026971175,54,602⟩,
 ⟨[s0,s1,s2,s4,s5],4,36,6,10,0,1,3386884139021668,29561133404,3497045654630631,54,683⟩
]
theorem nBatch_40_ok : nBatch_40.all NormalEntry.ok = true := by decide +kernel
def nBatch_41 : List NormalEntry := [
 ⟨[s0,s1,s2,s6,s4,s5],4,37,6,10,0,1,3454501794466239,30005826691,3565656663975461,54,690⟩,
 ⟨[s0,s1,s2,s7,s4,s5],4,38,6,10,0,1,3535987870749950,30450519978,3648136094159431,54,698⟩,
 ⟨[s0,s1,s2,s7,s4,s5],4,43,6,10,0,1,3973913493830651,32673986413,4091028486741427,54,734⟩,
 ⟨[s0,s1,s2,s3,s4,s5],4,50,6,10,0,1,4496806391395535,35786839422,4620874861608124,54,785⟩,
 ⟨[s0,s1,s2,s4,s5],5,12,10,10,0,1,1889647626430881,22276538284,1994619979187864,62,507⟩,
 ⟨[s0,s1,s2,s4,s5],5,24,8,10,0,1,2928672673511725,27612857728,3045616410026232,62,595⟩,
 ⟨[s0,s1,s2,s8,s4,s5],5,42,6,10,0,1,4604228568009344,35617336894,4739129380160137,62,727⟩,
 ⟨[s0,s1,s2,s4,s5],6,24,8,10,0,1,3452298634994706,31000901496,3587944839217865,69,595⟩,
 ⟨[s0,s1,s2,s4,s5],7,3,10,10,0,1,1708990343436527,25050386237,1842210114452215,76,441⟩,
 ⟨[s9,s10,s1,s2],2,15,8,10,1,2,521289766823710,7310229750,583566972746313,57,1134⟩,
 ⟨[s9,s10,s1,s2],2,24,8,10,1,2,720198955284486,8804415600,792813712399403,57,1226⟩,
 ⟨[s9,s10,s1,s2],3,15,8,10,1,2,776994946606920,9720189750,861860050690040,67,1134⟩,
 ⟨[s9,s10,s1,s2],3,19,8,10,1,2,882584363301616,10384272350,972060980232792,67,1175⟩,
 ⟨[s9,s10,s1,s2],4,14,8,10,1,2,1001875021822588,11964129100,1108170884441343,77,1124⟩,
 ⟨[s9,s10,s1,s2],4,15,8,10,1,2,1032700323129036,12130149750,1140153325372673,77,1134⟩,
 ⟨[s9,s10,s1,s2],5,9,8,10,1,2,1076019563243558,13543985850,1199092057421212,87,1073⟩,
 ⟨[s9,s10,s1,s2],6,8,8,10,1,2,1262088504512481,15787925200,1406557665922826,98,1063⟩,
 ⟨[s9,s10,s1,s2],2,30,8,10,1,2,862182781984781,9800539500,941689239894574,57,1287⟩,
 ⟨[s9,s10,s1,s2],2,35,8,10,1,2,985473842229920,10630642750,1070723384135443,57,1338⟩,
 ⟨[s9,s10,s1,s2],2,48,6,10,1,2,1327179833969678,12788911200,1427361394264099,57,1470⟩,
 ⟨[s9,s10,s1,s2],2,54,6,10,1,2,1495194372738848,13785035100,1602267633828145,57,1531⟩,
 ⟨[s9,s10,s1,s2],3,23,8,10,1,2,993600501946722,11048354950,1087688631725954,67,1216⟩,
 ⟨[s9,s10,s1,s2],3,25,8,10,1,2,1050193209348956,11380396250,1146587095552216,67,1236⟩,
 ⟨[s9,s10,s1,s2],3,26,8,10,1,2,1078760696213965,11546416900,1176307460629239,67,1246⟩,
 ⟨[s9,s10,s1,s2],3,27,8,10,1,2,1107508952495963,11712437550,1206208595123251,67,1257⟩,
 ⟨[s9,s10,s1,s2],3,28,8,10,1,2,1136438020888329,11878458200,1236290541727631,67,1267⟩,
 ⟨[s9,s10,s1,s2],3,34,8,10,1,2,1313808377380864,12874582100,1420578167492250,67,1328⟩,
 ⟨[s9,s10,s1,s2],3,52,6,10,1,2,1884964426100390,15862953800,2012486024028028,67,1511⟩,
 ⟨[s9,s10,s1,s2],4,19,8,10,1,2,1158318656896576,12794232350,1270400217639741,77,1175⟩,
 ⟨[s9,s10,s1,s2],4,25,8,10,1,2,1356975571003398,13790356250,1475999969495855,77,1236⟩,
 ⟨[s9,s10,s1,s2],4,33,8,10,1,2,1631974516728706,15118521450,1760256032220219,77,1318⟩,
 ⟨[s9,s10,s1,s2],4,36,8,10,1,2,1738081830462102,15616583400,1869834764828261,77,1348⟩
]
theorem nBatch_41_ok : nBatch_41.all NormalEntry.ok = true := by decide +kernel
def nBatch_42 : List NormalEntry := [
 ⟨[s9,s10,s1,s2],4,37,8,10,1,2,1773812457447563,15782604050,1906722531438604,77,1358⟩,
 ⟨[s9,s10,s1,s2,s3],4,50,6,10,1,2,2700342698890505,23312018000,2848300959150512,77,1410⟩,
 ⟨[s9,s10,s1,s2],5,12,8,10,1,2,1181495098078687,14042047800,1308051795369591,87,1104⟩,
 ⟨[s9,s10,s1,s2],5,24,8,10,1,2,1625022012033435,16034295600,1765515521777339,87,1226⟩,
 ⟨[s9,s10,s1,s2],5,34,8,10,1,2,2020517442203993,17694502100,2172624962325397,87,1328⟩,
 ⟨[s9,s10,s1,s2],7,3,10,10,1,2,1246094126372792,17367781950,1407271736736148,108,1012⟩,
 ⟨[s9,s10,s1,s2],6,24,8,10,1,2,1926630441428193,18444255600,2089750202048426,98,1226⟩,
 ⟨[s9,s10,s1,s2,s5],2,30,8,10,1,2,1658500865530840,24131062420,1738021653963553,40,639⟩,
 ⟨[s9,s10,s1,s2,s5],2,35,8,10,1,2,1937440383623565,26785215100,2022706080101438,40,676⟩,
 ⟨[s9,s10,s1,s2,s5],2,48,6,10,1,2,2728156264370198,33686012068,2828358721765487,40,771⟩,
 ⟨[s9,s10,s1,s2,s5],2,54,6,10,1,2,3124999806338784,36870995284,3232096153388265,40,815⟩,
 ⟨[s9,s10,s1,s2,s5],3,23,8,10,1,2,1781912529965237,24518321838,1876014129711357,47,588⟩,
 ⟨[s9,s10,s1,s2,s5],3,25,8,10,1,2,1905861347335751,25579982910,2002269433125671,47,602⟩,
 ⟨[s9,s10,s1,s2,s5],3,26,8,10,1,2,1968675114964378,26110813446,2066236443776198,47,610⟩,
 ⟨[s9,s10,s1,s2,s5],3,27,8,10,1,2,2032048489019996,26641643982,2130763060853716,47,617⟩,
 ⟨[s9,s10,s1,s2,s5],3,28,8,10,1,2,2095981574097542,27172474518,2195849388953162,47,624⟩,
 ⟨[s9,s10,s1,s2,s5],3,34,8,10,1,2,2491331304236629,30357457734,2598118577223649,47,668⟩,
 ⟨[s9,s10,s1,s2,s5],3,52,6,10,1,2,3798254523759546,39912407382,3925800171140766,47,800⟩,
 ⟨[s9,s10,s1,s2,s5],4,19,8,10,1,2,1987381250462330,26498072864,2099476515046009,54,558⟩,
 ⟨[s9,s10,s1,s2,s5],4,25,8,10,1,2,2418171233264941,29683056080,2537211524457228,54,602⟩,
 ⟨[s9,s10,s1,s2,s5],4,33,8,10,1,2,3023895780136659,33929700368,3152196106807090,54,661⟩,
 ⟨[s9,s10,s1,s2,s5],4,36,8,10,1,2,3260276027273362,35522191976,3392048867248097,54,683⟩,
 ⟨[s9,s10,s1,s2,s6,s5],4,37,8,10,1,2,3322042214974374,36053022512,3454972559383877,54,690⟩,
 ⟨[s9,s10,s1,s2,s7,s5],4,38,8,10,1,2,3397629626475575,36583853048,3531717475319846,54,698⟩,
 ⟨[s9,s10,s1,s2,s7,s5],4,43,6,10,1,2,3808256741551675,39238005728,3948132112569786,54,734⟩,
 ⟨[s9,s10,s1,s2,s3,s5],4,50,6,10,1,2,4283982847368751,42953819480,4431960749430238,54,785⟩,
 ⟨[s9,s10,s1,s2,s5],5,12,8,10,1,2,1887510257196609,26885332282,2014079797771995,62,507⟩,
 ⟨[s9,s10,s1,s2,s5],5,24,8,10,1,2,2846340810993670,33255298714,2986851541740688,62,595⟩,
 ⟨[s9,s10,s1,s2,s11,s5],5,34,8,10,1,2,3712927941618251,38563604074,3865056330841629,62,668⟩,
 ⟨[s9,s10,s1,s2,s8,s5],5,42,6,10,1,2,4404186865124270,42810248362,4565609381128736,62,727⟩,
 ⟨[s9,s10,s1,s2,s5],6,24,8,10,1,2,3347708627747280,37358371884,3510847302483797,69,595⟩,
 ⟨[s9,s10,s1,s2,s5],7,3,10,10,1,2,1758674044068144,30314003798,1919864600653348,76,441⟩
]
theorem nBatch_42_ok : nBatch_42.all NormalEntry.ok = true := by decide +kernel
def nBatch_43 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s4],2,30,8,10,1,2,1658500865530840,24131062420,1738021653963553,40,639⟩,
 ⟨[s9,s10,s1,s2,s4],2,35,8,10,1,2,1937440383623565,26785215100,2022706080101438,40,676⟩,
 ⟨[s9,s10,s1,s2,s4],2,48,6,10,1,2,2728156264370198,33686012068,2828358721765487,40,771⟩,
 ⟨[s9,s10,s1,s2,s4],2,54,6,10,1,2,3124999806338784,36870995284,3232096153388265,40,815⟩,
 ⟨[s9,s10,s1,s2,s4],3,23,8,10,1,2,1781912529965237,24518321838,1876014129711357,47,588⟩,
 ⟨[s9,s10,s1,s2,s4],3,25,8,10,1,2,1905861347335751,25579982910,2002269433125671,47,602⟩,
 ⟨[s9,s10,s1,s2,s4],3,26,8,10,1,2,1968675114964378,26110813446,2066236443776198,47,610⟩,
 ⟨[s9,s10,s1,s2,s4],3,27,8,10,1,2,2032048489019996,26641643982,2130763060853716,47,617⟩,
 ⟨[s9,s10,s1,s2,s4],3,28,8,10,1,2,2095981574097542,27172474518,2195849388953162,47,624⟩,
 ⟨[s9,s10,s1,s2,s4],3,34,8,10,1,2,2491331304236629,30357457734,2598118577223649,47,668⟩,
 ⟨[s9,s10,s1,s2,s4],3,52,6,10,1,2,3798254523759546,39912407382,3925800171140766,47,800⟩,
 ⟨[s9,s10,s1,s2,s4],4,19,8,10,1,2,1987381250462330,26498072864,2099476515046009,54,558⟩,
 ⟨[s9,s10,s1,s2,s4],4,25,8,10,1,2,2418171233264941,29683056080,2537211524457228,54,602⟩,
 ⟨[s9,s10,s1,s2,s4],4,33,8,10,1,2,3023895780136659,33929700368,3152196106807090,54,661⟩,
 ⟨[s9,s10,s1,s2,s4],4,36,8,10,1,2,3260276027273362,35522191976,3392048867248097,54,683⟩,
 ⟨[s9,s10,s1,s2,s6,s4],4,37,8,10,1,2,3322042214974374,36053022512,3454972559383877,54,690⟩,
 ⟨[s9,s10,s1,s2,s7,s4],4,38,8,10,1,2,3397629626475575,36583853048,3531717475319846,54,698⟩,
 ⟨[s9,s10,s1,s2,s7,s4],4,43,6,10,1,2,3808256741551675,39238005728,3948132112569786,54,734⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,50,6,10,1,2,4283982847368751,42953819480,4431960749430238,54,785⟩,
 ⟨[s9,s10,s1,s2,s4],5,12,8,10,1,2,1887510257196609,26885332282,2014079797771995,62,507⟩,
 ⟨[s9,s10,s1,s2,s4],5,24,8,10,1,2,2846340810993670,33255298714,2986851541740688,62,595⟩,
 ⟨[s9,s10,s1,s2,s4],5,34,8,10,1,2,3712927941618251,38563604074,3865056330841629,62,668⟩,
 ⟨[s9,s10,s1,s2,s8,s4],5,42,6,10,1,2,4404186865124270,42810248362,4565609381128736,62,727⟩,
 ⟨[s9,s10,s1,s2,s4],6,24,8,10,1,2,3347708627747280,37358371884,3510847302483797,69,595⟩,
 ⟨[s9,s10,s1,s2,s4],7,3,10,10,1,2,1758674044068144,30314003798,1919864600653348,76,441⟩,
 ⟨[s9,s10,s1,s2,s4,s5],2,30,8,10,1,2,1658500865530840,24131062420,1738021653963553,40,639⟩,
 ⟨[s9,s10,s1,s2,s4,s5],2,35,8,10,1,2,1937440383623565,26785215100,2022706080101438,40,676⟩,
 ⟨[s9,s10,s1,s2,s4,s5],2,48,6,10,1,2,2728156264370198,33686012068,2828358721765487,40,771⟩,
 ⟨[s9,s10,s1,s2,s4,s5],2,54,6,10,1,2,3124999806338784,36870995284,3232096153388265,40,815⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,23,8,10,1,2,1781912529965237,24518321838,1876014129711357,47,588⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,25,8,10,1,2,1905861347335751,25579982910,2002269433125671,47,602⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,26,8,10,1,2,1968675114964378,26110813446,2066236443776198,47,610⟩
]
theorem nBatch_43_ok : nBatch_43.all NormalEntry.ok = true := by decide +kernel
def nBatch_44 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s4,s5],3,27,8,10,1,2,2032048489019996,26641643982,2130763060853716,47,617⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,28,8,10,1,2,2095981574097542,27172474518,2195849388953162,47,624⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,34,8,10,1,2,2491331304236629,30357457734,2598118577223649,47,668⟩,
 ⟨[s9,s10,s1,s2,s4,s5],3,52,6,10,1,2,3798254523759546,39912407382,3925800171140766,47,800⟩,
 ⟨[s9,s10,s1,s2,s4,s5],4,19,8,10,1,2,1987381250462330,26498072864,2099476515046009,54,558⟩,
 ⟨[s9,s10,s1,s2,s4,s5],4,25,8,10,1,2,2418171233264941,29683056080,2537211524457228,54,602⟩,
 ⟨[s9,s10,s1,s2,s4,s5],4,33,8,10,1,2,3023895780136659,33929700368,3152196106807090,54,661⟩,
 ⟨[s9,s10,s1,s2,s4,s5],4,36,8,10,1,2,3260276027273362,35522191976,3392048867248097,54,683⟩,
 ⟨[s9,s10,s1,s2,s6,s4,s5],4,37,8,10,1,2,3322042214974374,36053022512,3454972559383877,54,690⟩,
 ⟨[s9,s10,s1,s2,s7,s4,s5],4,38,8,10,1,2,3397629626475575,36583853048,3531717475319846,54,698⟩,
 ⟨[s9,s10,s1,s2,s7,s4,s5],4,43,6,10,1,2,3808256741551675,39238005728,3948132112569786,54,734⟩,
 ⟨[s9,s10,s1,s2,s3,s4,s5],4,50,6,10,1,2,4283982847368751,42953819480,4431960749430238,54,785⟩,
 ⟨[s9,s10,s1,s2,s4,s5],5,12,8,10,1,2,1887510257196609,26885332282,2014079797771995,62,507⟩,
 ⟨[s9,s10,s1,s2,s4,s5],5,24,8,10,1,2,2846340810993670,33255298714,2986851541740688,62,595⟩,
 ⟨[s9,s10,s1,s2,s4,s5],5,34,8,10,1,2,3712927941618251,38563604074,3865056330841629,62,668⟩,
 ⟨[s9,s10,s1,s2,s8,s4,s5],5,42,6,10,1,2,4404186865124270,42810248362,4565609381128736,62,727⟩,
 ⟨[s9,s10,s1,s2,s4,s5],6,24,8,10,1,2,3347708627747280,37358371884,3510847302483797,69,595⟩,
 ⟨[s9,s10,s1,s2,s4,s5],7,3,10,10,1,2,1758674044068144,30314003798,1919864600653348,76,441⟩,
 ⟨[s0,s10,s1,s2],2,15,8,10,1,2,452130260690591,6092411400,504095760332994,57,1134⟩,
 ⟨[s0,s10,s1,s2],2,24,8,10,1,2,632842129908276,7359877440,693668374447843,57,1226⟩,
 ⟨[s0,s10,s1,s2],3,15,8,10,1,2,678766869017614,8082395400,749395085593089,67,1134⟩,
 ⟨[s0,s10,s1,s2],3,19,8,10,1,2,776639114676535,8645713640,851222485746666,67,1175⟩,
 ⟨[s0,s10,s1,s2],4,14,8,10,1,2,877212044780425,9931549840,965509928252440,77,1124⟩,
 ⟨[s0,s10,s1,s2],4,15,8,10,1,2,905403568197298,10072379400,994694501705845,77,1134⟩,
 ⟨[s0,s10,s1,s2],5,9,8,10,1,2,939066474934165,11217386040,1041036256679384,87,1073⟩,
 ⟨[s0,s10,s1,s2],6,8,8,10,1,2,1101954050982075,13066540480,1221559408320890,98,1063⟩,
 ⟨[s0,s10,s1,s2],2,30,8,10,1,2,760556986774452,8204854800,827290394578795,57,1287⟩,
 ⟨[s0,s10,s1,s2],2,48,6,10,1,2,1178720557467187,10739786880,1263175455065858,57,1470⟩,
 ⟨[s0,s10,s1,s2],2,54,6,10,1,2,1329639320679441,11584764240,1420001381542888,57,1531⟩,
 ⟨[s0,s10,s1,s2],3,23,8,10,1,2,877085693642100,9209031880,955624219206887,67,1216⟩,
 ⟨[s0,s10,s1,s2],3,25,8,10,1,2,928274378643869,9490691000,1008790481455984,67,1236⟩,
 ⟨[s0,s10,s1,s2],3,26,8,10,1,2,954110044401766,9631520560,1035614935837545,67,1246⟩
]
theorem nBatch_44_ok : nBatch_44.all NormalEntry.ok = true := by decide +kernel
def nBatch_45 : List NormalEntry := [
 ⟨[s0,s10,s1,s2],3,27,8,10,1,2,980106605914309,9772350120,1062600285973752,67,1257⟩,
 ⟨[s0,s10,s1,s2],3,28,8,10,1,2,1006264104701607,9913179680,1089746573384714,67,1267⟩,
 ⟨[s0,s10,s1,s2],3,52,6,10,1,2,1682503408561258,13293089120,1789716804212301,67,1511⟩,
 ⟨[s0,s10,s1,s2],4,19,8,10,1,2,1022440643268913,10635697640,1115703776923588,77,1175⟩,
 ⟨[s0,s10,s1,s2],4,25,8,10,1,2,1202823154173127,11480675000,1302044588046994,77,1236⟩,
 ⟨[s0,s10,s1,s2,s3],4,50,6,10,1,2,2462437532855323,19436547200,2586489652775690,77,1410⟩,
 ⟨[s0,s10,s1,s2],5,12,8,10,1,2,1034728683053613,11639874720,1139690399147032,87,1104⟩,
 ⟨[s0,s10,s1,s2],5,24,8,10,1,2,1442114838663285,13329829440,1559044292149504,87,1226⟩,
 ⟨[s0,s10,s1,s2],7,3,10,10,1,2,1082276339054688,14352376680,1215485412060819,108,1012⟩,
 ⟨[s0,s10,s1,s2],6,24,8,10,1,2,1711873030659982,15319813440,1847503553795085,98,1226⟩,
 ⟨[s0,s10,s1,s2,s5],2,15,8,10,1,2,838328676887341,13446486841,890301530605185,40,529⟩,
 ⟨[s0,s10,s1,s2,s5],2,24,8,10,1,2,1254883771777929,17448726424,1315720105166480,40,595⟩,
 ⟨[s0,s10,s1,s2,s5],3,15,8,10,1,2,1212808068171633,16834530609,1283445036882317,47,529⟩,
 ⟨[s0,s10,s1,s2,s5],3,19,8,10,1,2,1434785030238379,18613303757,1509378368898627,47,558⟩,
 ⟨[s0,s10,s1,s2,s5],4,14,8,10,1,2,1523248482785206,19777881090,1611556212588471,54,522⟩,
 ⟨[s0,s10,s1,s2,s5],4,15,8,10,1,2,1587287550308587,20222574377,1676588634012111,54,529⟩,
 ⟨[s0,s10,s1,s2,s5],5,9,8,10,1,2,1524779564108077,20942458423,1626759070925679,62,485⟩,
 ⟨[s0,s10,s1,s2,s5],6,8,8,10,1,2,1755787828512870,23885808904,1875404005120109,69,478⟩,
 ⟨[s0,s10,s1,s2,s5],2,30,8,10,1,2,1556875070320511,20116886146,1623620390156200,40,639⟩,
 ⟨[s0,s10,s1,s2,s5],2,48,6,10,1,2,2579696987867707,28121365312,2664169267044810,40,771⟩,
 ⟨[s0,s10,s1,s2,s5],2,54,6,10,1,2,2959444754279377,30789525034,3049826019903618,40,815⟩,
 ⟨[s0,s10,s1,s2,s5],3,23,8,10,1,2,1665397721660615,20392076905,1743947430270427,47,588⟩,
 ⟨[s0,s10,s1,s2,s5],3,25,8,10,1,2,1783942516630664,21281463479,1864470410215258,47,602⟩,
 ⟨[s0,s10,s1,s2,s5],3,26,8,10,1,2,1844024463152179,21726156766,1925541449224164,47,610⟩,
 ⟨[s0,s10,s1,s2,s5],3,27,8,10,1,2,1904646142438341,22170850053,1987152220997717,47,617⟩,
 ⟨[s0,s10,s1,s2,s5],3,28,8,10,1,2,1965807657910819,22615543340,2049302828957586,47,624⟩,
 ⟨[s0,s10,s1,s2,s5],3,52,6,10,1,2,3595793506220415,33288182228,3703026896964566,47,800⟩,
 ⟨[s0,s10,s1,s2,s5],4,19,8,10,1,2,1851503236834667,22001347525,1944777736139227,54,558⟩,
 ⟨[s0,s10,s1,s2,s5],4,25,8,10,1,2,2264018816434670,24669507247,2363253439140784,54,602⟩,
 ⟨[s0,s10,s1,s2,s6,s5],4,37,6,10,1,2,3129258198075928,30005826691,3240413067585150,54,690⟩,
 ⟨[s0,s10,s1,s2,s7,s5],4,38,6,10,1,2,3201493783934042,30450519978,3313642007343523,54,698⟩,
 ⟨[s0,s10,s1,s2,s7,s5],4,43,6,10,1,2,3592161481787475,32673986413,3709276474698251,54,734⟩
]
theorem nBatch_45_ok : nBatch_45.all NormalEntry.ok = true := by decide +kernel
def nBatch_46 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s3,s5],4,50,6,10,1,2,4046077681333569,35786839422,4170146151546158,54,785⟩,
 ⟨[s0,s10,s1,s2,s5],5,12,8,10,1,2,1740743842171535,22276538284,1845716194928518,62,507⟩,
 ⟨[s0,s10,s1,s2,s5],5,24,8,10,1,2,2663433637623520,27612857728,2780377374138027,62,595⟩,
 ⟨[s0,s10,s1,s2,s8,s5],5,42,6,10,1,2,4151102743018324,35617336894,4286003555169117,62,727⟩,
 ⟨[s0,s10,s1,s2,s5],6,24,8,10,1,2,3132951216979069,31000901496,3268597421202228,69,595⟩,
 ⟨[s0,s10,s1,s2,s5],7,3,10,10,1,2,1594856256750040,25050386237,1728076027765728,76,441⟩,
 ⟨[s0,s10,s1,s2,s4],2,15,8,10,1,2,838328676887341,13446486841,890301530605185,40,529⟩,
 ⟨[s0,s10,s1,s2,s4],2,24,8,10,1,2,1254883771777929,17448726424,1315720105166480,40,595⟩,
 ⟨[s0,s10,s1,s2,s4],3,15,8,10,1,2,1212808068171633,16834530609,1283445036882317,47,529⟩,
 ⟨[s0,s10,s1,s2,s4],3,19,8,10,1,2,1434785030238379,18613303757,1509378368898627,47,558⟩,
 ⟨[s0,s10,s1,s2,s4],4,14,8,10,1,2,1523248482785206,19777881090,1611556212588471,54,522⟩,
 ⟨[s0,s10,s1,s2,s4],4,15,8,10,1,2,1587287550308587,20222574377,1676588634012111,54,529⟩,
 ⟨[s0,s10,s1,s2,s4],5,9,8,10,1,2,1524779564108077,20942458423,1626759070925679,62,485⟩,
 ⟨[s0,s10,s1,s2,s4],6,8,8,10,1,2,1755787828512870,23885808904,1875404005120109,69,478⟩,
 ⟨[s0,s10,s1,s2,s4],2,30,8,10,1,2,1556875070320511,20116886146,1623620390156200,40,639⟩,
 ⟨[s0,s10,s1,s2,s4],2,48,6,10,1,2,2579696987867707,28121365312,2664169267044810,40,771⟩,
 ⟨[s0,s10,s1,s2,s4],2,54,6,10,1,2,2959444754279377,30789525034,3049826019903618,40,815⟩,
 ⟨[s0,s10,s1,s2,s4],3,23,8,10,1,2,1665397721660615,20392076905,1743947430270427,47,588⟩,
 ⟨[s0,s10,s1,s2,s4],3,25,8,10,1,2,1783942516630664,21281463479,1864470410215258,47,602⟩,
 ⟨[s0,s10,s1,s2,s4],3,26,8,10,1,2,1844024463152179,21726156766,1925541449224164,47,610⟩,
 ⟨[s0,s10,s1,s2,s4],3,27,8,10,1,2,1904646142438341,22170850053,1987152220997717,47,617⟩,
 ⟨[s0,s10,s1,s2,s4],3,28,8,10,1,2,1965807657910819,22615543340,2049302828957586,47,624⟩,
 ⟨[s0,s10,s1,s2,s4],3,52,6,10,1,2,3595793506220415,33288182228,3703026896964566,47,800⟩,
 ⟨[s0,s10,s1,s2,s4],4,19,8,10,1,2,1851503236834667,22001347525,1944777736139227,54,558⟩,
 ⟨[s0,s10,s1,s2,s4],4,25,8,10,1,2,2264018816434670,24669507247,2363253439140784,54,602⟩,
 ⟨[s0,s10,s1,s2,s6,s4],4,37,6,10,1,2,3129258198075928,30005826691,3240413067585150,54,690⟩,
 ⟨[s0,s10,s1,s2,s7,s4],4,38,6,10,1,2,3201493783934042,30450519978,3313642007343523,54,698⟩,
 ⟨[s0,s10,s1,s2,s7,s4],4,43,6,10,1,2,3592161481787475,32673986413,3709276474698251,54,734⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,50,6,10,1,2,4046077681333569,35786839422,4170146151546158,54,785⟩,
 ⟨[s0,s10,s1,s2,s4],5,12,8,10,1,2,1740743842171535,22276538284,1845716194928518,62,507⟩,
 ⟨[s0,s10,s1,s2,s4],5,24,8,10,1,2,2663433637623520,27612857728,2780377374138027,62,595⟩,
 ⟨[s0,s10,s1,s2,s8,s4],5,42,6,10,1,2,4151102743018324,35617336894,4286003555169117,62,727⟩
]
theorem nBatch_46_ok : nBatch_46.all NormalEntry.ok = true := by decide +kernel
def nBatch_47 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s4],6,24,8,10,1,2,3132951216979069,31000901496,3268597421202228,69,595⟩,
 ⟨[s0,s10,s1,s2,s4],7,3,10,10,1,2,1594856256750040,25050386237,1728076027765728,76,441⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,15,8,10,1,2,838328676887341,13446486841,890301530605185,40,529⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,24,8,10,1,2,1254883771777929,17448726424,1315720105166480,40,595⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,15,8,10,1,2,1212808068171633,16834530609,1283445036882317,47,529⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,19,8,10,1,2,1434785030238379,18613303757,1509378368898627,47,558⟩,
 ⟨[s0,s10,s1,s2,s4,s5],4,14,8,10,1,2,1523248482785206,19777881090,1611556212588471,54,522⟩,
 ⟨[s0,s10,s1,s2,s4,s5],4,15,8,10,1,2,1587287550308587,20222574377,1676588634012111,54,529⟩,
 ⟨[s0,s10,s1,s2,s4,s5],5,9,8,10,1,2,1524779564108077,20942458423,1626759070925679,62,485⟩,
 ⟨[s0,s10,s1,s2,s4,s5],6,8,8,10,1,2,1755787828512870,23885808904,1875404005120109,69,478⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,30,8,10,1,2,1556875070320511,20116886146,1623620390156200,40,639⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,48,6,10,1,2,2579696987867707,28121365312,2664169267044810,40,771⟩,
 ⟨[s0,s10,s1,s2,s4,s5],2,54,6,10,1,2,2959444754279377,30789525034,3049826019903618,40,815⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,23,8,10,1,2,1665397721660615,20392076905,1743947430270427,47,588⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,25,8,10,1,2,1783942516630664,21281463479,1864470410215258,47,602⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,26,8,10,1,2,1844024463152179,21726156766,1925541449224164,47,610⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,27,8,10,1,2,1904646142438341,22170850053,1987152220997717,47,617⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,28,8,10,1,2,1965807657910819,22615543340,2049302828957586,47,624⟩,
 ⟨[s0,s10,s1,s2,s4,s5],3,52,6,10,1,2,3595793506220415,33288182228,3703026896964566,47,800⟩,
 ⟨[s0,s10,s1,s2,s4,s5],4,19,8,10,1,2,1851503236834667,22001347525,1944777736139227,54,558⟩,
 ⟨[s0,s10,s1,s2,s4,s5],4,25,8,10,1,2,2264018816434670,24669507247,2363253439140784,54,602⟩,
 ⟨[s0,s10,s1,s2,s6,s4,s5],4,37,6,10,1,2,3129258198075928,30005826691,3240413067585150,54,690⟩,
 ⟨[s0,s10,s1,s2,s7,s4,s5],4,38,6,10,1,2,3201493783934042,30450519978,3313642007343523,54,698⟩,
 ⟨[s0,s10,s1,s2,s7,s4,s5],4,43,6,10,1,2,3592161481787475,32673986413,3709276474698251,54,734⟩,
 ⟨[s0,s10,s1,s2,s3,s4,s5],4,50,6,10,1,2,4046077681333569,35786839422,4170146151546158,54,785⟩,
 ⟨[s0,s10,s1,s2,s4,s5],5,12,8,10,1,2,1740743842171535,22276538284,1845716194928518,62,507⟩,
 ⟨[s0,s10,s1,s2,s4,s5],5,24,8,10,1,2,2663433637623520,27612857728,2780377374138027,62,595⟩,
 ⟨[s0,s10,s1,s2,s8,s4,s5],5,42,6,10,1,2,4151102743018324,35617336894,4286003555169117,62,727⟩,
 ⟨[s0,s10,s1,s2,s4,s5],6,24,8,10,1,2,3132951216979069,31000901496,3268597421202228,69,595⟩,
 ⟨[s0,s10,s1,s2,s4,s5],7,3,10,10,1,2,1594856256750040,25050386237,1728076027765728,76,441⟩,
 ⟨[s12,s13,s1,s2],2,15,8,10,1,1,704683736899034,9824732550,788221515474477,57,1134⟩,
 ⟨[s12,s13,s1,s2],2,24,8,10,1,1,952961607320771,11772618480,1049733020867118,57,1226⟩
]
theorem nBatch_47_ok : nBatch_47.all NormalEntry.ok = true := by decide +kernel
def nBatch_48 : List NormalEntry := [
 ⟨[s12,s13,s1,s2],3,15,8,10,1,1,1039564363936794,13113860550,1153906923850289,67,1134⟩,
 ⟨[s12,s13,s1,s2],3,19,8,10,1,1,1171801697462394,13979587630,1292042918569985,67,1175⟩,
 ⟨[s12,s13,s1,s2],4,14,8,10,1,1,1335913142532138,16186556780,1479581557072293,77,1124⟩,
 ⟨[s12,s13,s1,s2],4,15,8,10,1,1,1374445370738318,16402988550,1519592711989865,77,1134⟩,
 ⟨[s12,s13,s1,s2],5,9,8,10,1,1,1445295856017543,18393525930,1612348849861582,87,1073⟩,
 ⟨[s12,s13,s1,s2],6,8,8,10,1,1,1694978145151989,21466222160,1891322902319744,98,1063⟩,
 ⟨[s12,s13,s1,s2],2,30,8,10,1,1,1128593184172322,13071209100,1234187021032605,57,1287⟩,
 ⟨[s12,s13,s1,s2],2,35,8,10,1,1,1281216802358949,14153367950,1394162658647512,57,1338⟩,
 ⟨[s12,s13,s1,s2],2,41,8,10,1,1,1471375823011455,15451958570,1593144102613954,57,1399⟩,
 ⟨[s12,s13,s1,s2],2,48,8,10,1,1,1702894260116067,16966980960,1834955366918158,57,1470⟩,
 ⟨[s12,s13,s1,s2],2,54,8,10,1,1,1909623971210057,18265571580,2050507501326084,57,1531⟩,
 ⟨[s12,s13,s1,s2],3,23,8,10,1,1,1307335389389999,14845314710,1433475271691686,67,1216⟩,
 ⟨[s12,s13,s1,s2],3,25,8,10,1,1,1376338390392685,15278178250,1505427603291420,67,1236⟩,
 ⟨[s12,s13,s1,s2],3,26,8,10,1,1,1411148903881951,15494610020,1541712782079210,67,1246⟩,
 ⟨[s12,s13,s1,s2],3,27,8,10,1,1,1446346955549005,15711041790,1578385499044788,67,1257⟩,
 ⟨[s12,s13,s1,s2],3,28,8,10,1,1,1481865420796607,15927473560,1615378629590914,67,1267⟩,
 ⟨[s12,s13,s1,s2],3,34,8,10,1,1,1699437349778307,17226064180,1841798550363758,67,1328⟩,
 ⟨[s12,s13,s1,s2],3,39,8,10,1,1,1886589585284336,18308223030,2036324112362407,67,1379⟩,
 ⟨[s12,s13,s1,s2],3,42,8,10,1,1,2001430261055500,18957518340,2155588784029143,67,1409⟩,
 ⟨[s12,s13,s1,s2],3,44,8,10,1,1,2079052908288209,19390381880,2236160761858900,67,1429⟩,
 ⟨[s12,s13,s1,s2],3,52,8,10,1,1,2398041440396320,21121836040,2566946616355203,67,1511⟩,
 ⟨[s12,s13,s1,s2],4,19,8,10,1,1,1530634553421298,17268715630,1681697601518413,77,1175⟩,
 ⟨[s12,s13,s1,s2],4,25,8,10,1,1,1771099022947107,18567306250,1931035631312574,77,1236⟩,
 ⟨[s12,s13,s1,s2],4,33,8,10,1,1,2105758856427098,20298760410,2277526878483701,77,1318⟩,
 ⟨[s12,s13,s1,s2],4,36,8,10,1,1,2234943343641471,20948055720,2411148145832250,77,1348⟩,
 ⟨[s12,s13,s1,s2],4,37,8,10,1,1,2278429713394850,21164487490,2456113442297021,77,1358⟩,
 ⟨[s12,s13,s1,s2],4,43,8,10,1,1,2543809381157137,22463078110,2730366670327660,77,1419⟩,
 ⟨[s12,s13,s1,s2,s3],4,50,8,10,1,1,3308668984831034,31308672400,3505586091553201,77,1410⟩,
 ⟨[s12,s13,s1,s2],5,12,8,10,1,1,1576384205782409,19042821240,1747886763999228,87,1104⟩,
 ⟨[s12,s13,s1,s2],5,24,8,10,1,1,2119279622405176,21640002480,2308580438113115,87,1226⟩,
 ⟨[s12,s13,s1,s2],5,34,8,10,1,1,2597778788013006,23804320180,2801911484963545,87,1328⟩,
 ⟨[s12,s13,s1,s2],7,4,8,10,1,1,1777729861629242,23889623080,1998882726444989,108,1023⟩
]
theorem nBatch_48_ok : nBatch_48.all NormalEntry.ok = true := by decide +kernel
def nBatch_49 : List NormalEntry := [
 ⟨[s12,s13,s1,s2],6,24,8,10,1,1,2508053463705460,24929130480,2728197413467263,98,1226⟩,
 ⟨[s12,s13,s1,s2,s5],2,30,8,10,1,1,1924911267718380,32415578702,2030524448948265,40,639⟩,
 ⟨[s12,s13,s1,s2,s5],2,35,8,10,1,1,2233183343752593,35951542117,2346150998215323,40,676⟩,
 ⟨[s12,s13,s1,s2,s5],2,41,8,10,1,1,2622622123657704,40194698215,2744415145999848,40,719⟩,
 ⟨[s12,s13,s1,s2,s5],2,48,8,10,1,1,3103870690516587,45145046996,3235959975384714,40,771⟩,
 ⟨[s12,s13,s1,s2,s5],2,54,8,10,1,1,3539429404809993,49388203094,3680344057557534,40,815⟩,
 ⟨[s12,s13,s1,s2,s5],3,23,8,10,1,1,2095647417408514,33065129027,2221805519524518,47,588⟩,
 ⟨[s12,s13,s1,s2,s5],3,25,8,10,1,1,2232006528379480,34479514393,2361114942614358,47,602⟩,
 ⟨[s12,s13,s1,s2,s5],3,26,8,10,1,1,2301063322632364,35186707076,2431646892926679,47,610⟩,
 ⟨[s12,s13,s1,s2,s5],3,27,8,10,1,1,2370886492073038,35893899759,2502945218426790,47,617⟩,
 ⟨[s12,s13,s1,s2,s5],3,28,8,10,1,1,2441408974005819,36601092442,2574942856419008,47,624⟩,
 ⟨[s12,s13,s1,s2,s5],3,34,8,10,1,1,2876960276634073,40844248540,3019345095403884,47,668⟩,
 ⟨[s12,s13,s1,s2,s5],3,39,8,10,1,1,3256180090866667,44380211955,3405940689933663,47,705⟩,
 ⟨[s12,s13,s1,s2,s5],3,42,8,10,1,1,3490807348918974,46501790004,3644993416164281,47,727⟩,
 ⟨[s12,s13,s1,s2,s5],3,44,8,10,1,1,3650181857890011,47916175370,3807318237254192,47,741⟩,
 ⟨[s12,s13,s1,s2,s5],3,52,8,10,1,1,4311331538055476,53573716834,4480269165895153,47,800⟩,
 ⟨[s12,s13,s1,s2,s5],4,19,8,10,1,1,2359697146987051,35836257401,2510778762625937,54,558⟩,
 ⟨[s12,s13,s1,s2,s5],4,25,8,10,1,1,2832294685208650,40079413499,2992252805681366,54,602⟩,
 ⟨[s12,s13,s1,s2,s5],4,33,8,10,1,1,3497680119835051,45736954963,3669473580086207,54,661⟩,
 ⟨[s12,s13,s1,s2,s5],4,36,8,10,1,1,3757137540452731,47858533012,3933369253120802,54,683⟩,
 ⟨[s12,s13,s1,s2,s6,s5],4,37,8,10,1,1,3826659470921661,48565725695,4004370601062037,54,690⟩,
 ⟨[s12,s13,s1,s2,s7,s5],4,38,8,10,1,1,3910034300532923,49272918378,4089224848145604,54,698⟩,
 ⟨[s12,s13,s1,s2,s7,s5],4,43,8,10,1,1,4357171293925367,52808881793,4543758928899573,54,734⟩,
 ⟨[s12,s13,s1,s2,s3,s5],4,50,8,10,1,1,4892309133309280,57759230574,5089252690589621,54,785⟩,
 ⟨[s12,s13,s1,s2,s5],5,12,8,10,1,1,2282399364900331,36485807726,2453919366103636,62,507⟩,
 ⟨[s12,s13,s1,s2,s5],5,24,8,10,1,1,3340598421365411,44972119922,3529922569190792,62,595⟩,
 ⟨[s12,s13,s1,s2,s11,s5],5,34,8,10,1,1,4290189287427265,52044046752,4494350224104376,62,668⟩,
 ⟨[s12,s13,s1,s2,s8,s5],5,42,8,10,1,1,5046413381393738,57701588216,5262443749152233,62,727⟩,
 ⟨[s12,s13,s1,s2,s5],6,24,8,10,1,1,3929131650024548,50572019028,4149301242674899,69,595⟩,
 ⟨[s12,s13,s1,s2,s5],7,4,8,10,1,1,2332666516474821,42028064474,2553837519731962,76,448⟩,
 ⟨[s12,s13,s1,s2,s4],2,30,8,10,1,1,1924911267718380,32415578702,2030524448948265,40,639⟩,
 ⟨[s12,s13,s1,s2,s4],2,35,8,10,1,1,2233183343752593,35951542117,2346150998215323,40,676⟩
]
theorem nBatch_49_ok : nBatch_49.all NormalEntry.ok = true := by decide +kernel
def nBatch_50 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s4],2,41,8,10,1,1,2622622123657704,40194698215,2744415145999848,40,719⟩,
 ⟨[s12,s13,s1,s2,s4],2,48,8,10,1,1,3103870690516587,45145046996,3235959975384714,40,771⟩,
 ⟨[s12,s13,s1,s2,s4],2,54,8,10,1,1,3539429404809993,49388203094,3680344057557534,40,815⟩,
 ⟨[s12,s13,s1,s2,s4],3,23,8,10,1,1,2095647417408514,33065129027,2221805519524518,47,588⟩,
 ⟨[s12,s13,s1,s2,s4],3,25,8,10,1,1,2232006528379480,34479514393,2361114942614358,47,602⟩,
 ⟨[s12,s13,s1,s2,s4],3,26,8,10,1,1,2301063322632364,35186707076,2431646892926679,47,610⟩,
 ⟨[s12,s13,s1,s2,s4],3,27,8,10,1,1,2370886492073038,35893899759,2502945218426790,47,617⟩,
 ⟨[s12,s13,s1,s2,s4],3,28,8,10,1,1,2441408974005819,36601092442,2574942856419008,47,624⟩,
 ⟨[s12,s13,s1,s2,s4],3,34,8,10,1,1,2876960276634073,40844248540,3019345095403884,47,668⟩,
 ⟨[s12,s13,s1,s2,s4],3,39,8,10,1,1,3256180090866667,44380211955,3405940689933663,47,705⟩,
 ⟨[s12,s13,s1,s2,s4],3,42,8,10,1,1,3490807348918974,46501790004,3644993416164281,47,727⟩,
 ⟨[s12,s13,s1,s2,s4],3,44,8,10,1,1,3650181857890011,47916175370,3807318237254192,47,741⟩,
 ⟨[s12,s13,s1,s2,s4],3,52,8,10,1,1,4311331538055476,53573716834,4480269165895153,47,800⟩,
 ⟨[s12,s13,s1,s2,s4],4,19,8,10,1,1,2359697146987051,35836257401,2510778762625937,54,558⟩,
 ⟨[s12,s13,s1,s2,s4],4,25,8,10,1,1,2832294685208650,40079413499,2992252805681366,54,602⟩,
 ⟨[s12,s13,s1,s2,s4],4,33,8,10,1,1,3497680119835051,45736954963,3669473580086207,54,661⟩,
 ⟨[s12,s13,s1,s2,s4],4,36,8,10,1,1,3757137540452731,47858533012,3933369253120802,54,683⟩,
 ⟨[s12,s13,s1,s2,s6,s4],4,37,8,10,1,1,3826659470921661,48565725695,4004370601062037,54,690⟩,
 ⟨[s12,s13,s1,s2,s7,s4],4,38,8,10,1,1,3910034300532923,49272918378,4089224848145604,54,698⟩,
 ⟨[s12,s13,s1,s2,s7,s4],4,43,8,10,1,1,4357171293925367,52808881793,4543758928899573,54,734⟩,
 ⟨[s12,s13,s1,s2,s3,s4],4,50,8,10,1,1,4892309133309280,57759230574,5089252690589621,54,785⟩,
 ⟨[s12,s13,s1,s2,s4],5,12,8,10,1,1,2282399364900331,36485807726,2453919366103636,62,507⟩,
 ⟨[s12,s13,s1,s2,s4],5,24,8,10,1,1,3340598421365411,44972119922,3529922569190792,62,595⟩,
 ⟨[s12,s13,s1,s2,s4],5,34,8,10,1,1,4290189287427265,52044046752,4494350224104376,62,668⟩,
 ⟨[s12,s13,s1,s2,s8,s4],5,42,8,10,1,1,5046413381393738,57701588216,5262443749152233,62,727⟩,
 ⟨[s12,s13,s1,s2,s4],6,24,8,10,1,1,3929131650024548,50572019028,4149301242674899,69,595⟩,
 ⟨[s12,s13,s1,s2,s4],7,4,8,10,1,1,2332666516474821,42028064474,2553837519731962,76,448⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,30,8,10,1,1,1924911267718380,32415578702,2030524448948265,40,639⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,35,8,10,1,1,2233183343752593,35951542117,2346150998215323,40,676⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,41,8,10,1,1,2622622123657704,40194698215,2744415145999848,40,719⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,48,8,10,1,1,3103870690516587,45145046996,3235959975384714,40,771⟩,
 ⟨[s12,s13,s1,s2,s4,s5],2,54,8,10,1,1,3539429404809993,49388203094,3680344057557534,40,815⟩
]
theorem nBatch_50_ok : nBatch_50.all NormalEntry.ok = true := by decide +kernel
def nBatch_51 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s4,s5],3,23,8,10,1,1,2095647417408514,33065129027,2221805519524518,47,588⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,25,8,10,1,1,2232006528379480,34479514393,2361114942614358,47,602⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,26,8,10,1,1,2301063322632364,35186707076,2431646892926679,47,610⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,27,8,10,1,1,2370886492073038,35893899759,2502945218426790,47,617⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,28,8,10,1,1,2441408974005819,36601092442,2574942856419008,47,624⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,34,8,10,1,1,2876960276634073,40844248540,3019345095403884,47,668⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,39,8,10,1,1,3256180090866667,44380211955,3405940689933663,47,705⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,42,8,10,1,1,3490807348918974,46501790004,3644993416164281,47,727⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,44,8,10,1,1,3650181857890011,47916175370,3807318237254192,47,741⟩,
 ⟨[s12,s13,s1,s2,s4,s5],3,52,8,10,1,1,4311331538055476,53573716834,4480269165895153,47,800⟩,
 ⟨[s12,s13,s1,s2,s4,s5],4,19,8,10,1,1,2359697146987051,35836257401,2510778762625937,54,558⟩,
 ⟨[s12,s13,s1,s2,s4,s5],4,25,8,10,1,1,2832294685208650,40079413499,2992252805681366,54,602⟩,
 ⟨[s12,s13,s1,s2,s4,s5],4,33,8,10,1,1,3497680119835051,45736954963,3669473580086207,54,661⟩,
 ⟨[s12,s13,s1,s2,s4,s5],4,36,8,10,1,1,3757137540452731,47858533012,3933369253120802,54,683⟩,
 ⟨[s12,s13,s1,s2,s6,s4,s5],4,37,8,10,1,1,3826659470921661,48565725695,4004370601062037,54,690⟩,
 ⟨[s12,s13,s1,s2,s7,s4,s5],4,38,8,10,1,1,3910034300532923,49272918378,4089224848145604,54,698⟩,
 ⟨[s12,s13,s1,s2,s7,s4,s5],4,43,8,10,1,1,4357171293925367,52808881793,4543758928899573,54,734⟩,
 ⟨[s12,s13,s1,s2,s3,s4,s5],4,50,8,10,1,1,4892309133309280,57759230574,5089252690589621,54,785⟩,
 ⟨[s12,s13,s1,s2,s4,s5],5,12,8,10,1,1,2282399364900331,36485807726,2453919366103636,62,507⟩,
 ⟨[s12,s13,s1,s2,s4,s5],5,24,8,10,1,1,3340598421365411,44972119922,3529922569190792,62,595⟩,
 ⟨[s12,s13,s1,s2,s4,s5],5,34,8,10,1,1,4290189287427265,52044046752,4494350224104376,62,668⟩,
 ⟨[s12,s13,s1,s2,s8,s4,s5],5,42,8,10,1,1,5046413381393738,57701588216,5262443749152233,62,727⟩,
 ⟨[s12,s13,s1,s2,s4,s5],6,24,8,10,1,1,3929131650024548,50572019028,4149301242674899,69,595⟩,
 ⟨[s12,s13,s1,s2,s4,s5],7,4,8,10,1,1,2332666516474821,42028064474,2553837519731962,76,448⟩,
 ⟨[s0,s13,s1,s2],2,15,8,10,1,2,444006907725443,6092411400,495972407367846,57,1134⟩,
 ⟨[s0,s13,s1,s2],2,24,8,10,1,2,617813037193599,7359877440,678639281733166,57,1226⟩,
 ⟨[s0,s13,s1,s2],3,15,8,10,1,2,662066914493094,8082395400,732695131068569,67,1134⟩,
 ⟨[s0,s13,s1,s2],3,19,8,10,1,2,756161463174620,8645713640,830744834244751,67,1175⟩,
 ⟨[s0,s13,s1,s2],4,14,8,10,1,2,852622855790411,9931549840,940920739262426,77,1124⟩,
 ⟨[s0,s13,s1,s2],4,15,8,10,1,2,880127037642391,10072379400,969417971150938,77,1134⟩,
 ⟨[s0,s13,s1,s2],5,9,8,10,1,2,908778318263143,11217386040,1010748100008362,87,1073⟩,
 ⟨[s0,s13,s1,s2],6,8,8,10,1,2,1064306161532594,13066540480,1183911518871409,98,1063⟩
]
theorem nBatch_51_ok : nBatch_51.all NormalEntry.ok = true := by decide +kernel
def nBatch_52 : List NormalEntry := [
 ⟨[s0,s13,s1,s2],2,30,8,10,1,2,740028016184229,8204854800,806761423988572,57,1287⟩,
 ⟨[s0,s13,s1,s2],2,35,8,10,1,2,848667947437918,8909002600,920323991296241,57,1338⟩,
 ⟨[s0,s13,s1,s2],2,41,8,10,1,2,987533885500063,9753979960,1065097092623162,57,1399⟩,
 ⟨[s0,s13,s1,s2],3,23,8,10,1,2,852511748036732,9209031880,931050273601519,67,1216⟩,
 ⟨[s0,s13,s1,s2],3,25,8,10,1,2,901532810300007,9490691000,982048913112122,67,1236⟩,
 ⟨[s0,s13,s1,s2],3,26,8,10,1,2,926254797962561,9631520560,1007759689398340,67,1246⟩,
 ⟨[s0,s13,s1,s2],3,27,8,10,1,2,951117769079431,9772350120,1033611449138874,67,1257⟩,
 ⟨[s0,s13,s1,s2],3,28,8,10,1,2,976121761521436,9913179680,1059604230204543,67,1267⟩,
 ⟨[s0,s13,s1,s2],3,34,8,10,1,2,1131373354355567,10758157040,1220788554780658,67,1328⟩,
 ⟨[s0,s13,s1,s2],3,39,8,10,1,2,1270034226653678,11462304840,1364393370197089,67,1379⟩,
 ⟨[s0,s13,s1,s2],3,42,8,10,1,2,1355287013750598,11884793520,1452612523165001,67,1409⟩,
 ⟨[s0,s13,s1,s2],3,44,8,10,1,2,1412978955305963,12166452640,1512282041967694,67,1429⟩,
 ⟨[s0,s13,s1,s2],4,19,8,10,1,2,992478812188112,10635697640,1085741945842787,77,1175⟩,
 ⟨[s0,s13,s1,s2],4,25,8,10,1,2,1165236000733846,11480675000,1264457434607713,77,1236⟩,
 ⟨[s0,s13,s1,s2],4,33,8,10,1,2,1404560393284500,12607311480,1511726227450623,77,1318⟩,
 ⟨[s0,s13,s1,s2],4,36,8,10,1,2,1501263419798287,13029800160,1611408404074006,77,1348⟩,
 ⟨[s0,s13,s1,s2],4,37,8,10,1,2,1533840457344446,13170629720,1644978491656697,77,1358⟩,
 ⟨[s0,s13,s1,s2],4,43,8,10,1,2,1732901259093749,14015607080,1849997593625192,77,1419⟩,
 ⟨[s0,s13,s1,s2,s3],4,50,6,10,0,1,2426929964478536,19436547200,2550982084398903,77,1410⟩,
 ⟨[s0,s13,s1,s2],5,12,8,10,1,2,1002810396186975,11639874720,1107772112280394,87,1104⟩,
 ⟨[s0,s13,s1,s2],5,24,8,10,1,2,1395229693033051,13329829440,1512159146519270,87,1226⟩,
 ⟨[s0,s13,s1,s2],5,34,8,10,1,2,1741873371448367,14738125040,1868775939428586,87,1328⟩,
 ⟨[s0,s13,s1,s2],7,4,8,10,1,2,1092445469302435,14493206240,1226660376583702,108,1023⟩,
 ⟨[s0,s13,s1,s2],6,25,8,10,1,2,1692643125682374,15460643000,1829275221679745,98,1236⟩,
 ⟨[s0,s13,s1,s2,s5],2,15,8,10,1,2,830205323922193,13446486841,882178177640037,40,529⟩,
 ⟨[s0,s13,s1,s2,s5],2,24,8,10,1,2,1239854679063252,17448726424,1300691012451803,40,595⟩,
 ⟨[s0,s13,s1,s2,s5],3,15,8,10,1,2,1196108113647114,16834530609,1266745082357798,47,529⟩,
 ⟨[s0,s13,s1,s2,s5],3,19,8,10,1,2,1414307378736464,18613303757,1488900717396712,47,558⟩,
 ⟨[s0,s13,s1,s2,s5],4,14,8,10,1,2,1498659293795192,19777881090,1586967023598457,54,522⟩,
 ⟨[s0,s13,s1,s2,s5],4,15,8,10,1,2,1562011019753680,20222574377,1651312103457204,54,529⟩,
 ⟨[s0,s13,s1,s2,s5],5,9,8,10,1,2,1494491407437056,20942458423,1596470914254658,62,485⟩,
 ⟨[s0,s13,s1,s2,s5],6,8,8,10,1,2,1718139939063389,23885808904,1837756115670628,69,478⟩
]
theorem nBatch_52_ok : nBatch_52.all NormalEntry.ok = true := by decide +kernel
def nBatch_53 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s5],2,30,8,10,1,2,1536346099730288,20116886146,1603091419565977,40,639⟩,
 ⟨[s0,s13,s1,s2,s5],2,35,8,10,1,2,1800634488831562,22340352581,1872303964039866,40,676⟩,
 ⟨[s0,s13,s1,s2,s5],2,41,8,10,1,2,2138780186146312,25008512303,2216358647801754,40,719⟩,
 ⟨[s0,s13,s1,s2,s5],3,23,8,10,1,2,1640823776055247,20392076905,1719373484665059,47,588⟩,
 ⟨[s0,s13,s1,s2,s5],3,25,8,10,1,2,1757200948286803,21281463479,1837728841871397,47,602⟩,
 ⟨[s0,s13,s1,s2,s5],3,26,8,10,1,2,1816169216712974,21726156766,1897686202784959,47,610⟩,
 ⟨[s0,s13,s1,s2,s5],3,27,8,10,1,2,1875657305603464,22170850053,1958163384162840,47,617⟩,
 ⟨[s0,s13,s1,s2,s5],3,28,8,10,1,2,1935665314730648,22615543340,2019160485777415,47,624⟩,
 ⟨[s0,s13,s1,s2,s5],3,34,8,10,1,2,2308896281211333,25283703062,2398326007182446,47,668⟩,
 ⟨[s0,s13,s1,s2,s5],3,39,8,10,1,2,2639624732236009,27507169497,2733999920644077,47,705⟩,
 ⟨[s0,s13,s1,s2,s5],3,42,8,10,1,2,2844664101614072,28841249358,2942006567484313,47,727⟩,
 ⟨[s0,s13,s1,s2,s5],3,44,8,10,1,2,2984107904907766,29730635932,3083428555752789,47,741⟩,
 ⟨[s0,s13,s1,s2,s5],4,19,8,10,1,2,1821541405753865,22001347525,1914815905058425,54,558⟩,
 ⟨[s0,s13,s1,s2,s5],4,25,8,10,1,2,2226431662995389,24669507247,2325666285701503,54,602⟩,
 ⟨[s0,s13,s1,s2,s5],4,33,8,10,1,2,2796481656692453,28227053543,2903663110600639,54,661⟩,
 ⟨[s0,s13,s1,s2,s5],4,36,8,10,1,2,3023457616609547,29561133404,3133619132218510,54,683⟩,
 ⟨[s0,s13,s1,s2,s6,s5],4,37,8,10,1,2,3082070214871257,30005826691,3193225084380479,54,690⟩,
 ⟨[s0,s13,s1,s2,s7,s5],4,38,8,10,1,2,3154494623622207,30450519978,3266642847031688,54,698⟩,
 ⟨[s0,s13,s1,s2,s7,s5],4,43,8,10,1,2,3546263171861979,32673986413,3663378164772755,54,734⟩,
 ⟨[s0,s13,s1,s2,s3,s5],4,50,6,10,0,1,4010570112956783,35786839422,4134638583169372,54,785⟩,
 ⟨[s0,s13,s1,s2,s5],5,12,8,10,1,2,1708825555304897,22276538284,1813797908061880,62,507⟩,
 ⟨[s0,s13,s1,s2,s5],5,24,8,10,1,2,2616548491993286,27612857728,2733492228507793,62,595⟩,
 ⟨[s0,s13,s1,s2,s11,s5],5,34,8,10,1,2,3434283870862625,32059790598,3561203760508402,62,668⟩,
 ⟨[s0,s13,s1,s2,s8,s5],5,42,8,10,1,2,4093051763169923,35617336894,4227952575320716,62,727⟩,
 ⟨[s0,s13,s1,s2,s5],6,25,8,10,1,2,3164894178890496,31445594783,3301542259839650,69,602⟩,
 ⟨[s0,s13,s1,s2,s5],7,4,8,10,1,2,1653868750356597,25495079524,1788094659511148,76,448⟩,
 ⟨[s0,s13,s1,s2,s4],2,15,8,10,1,2,830205323922193,13446486841,882178177640037,40,529⟩,
 ⟨[s0,s13,s1,s2,s4],2,24,8,10,1,2,1239854679063252,17448726424,1300691012451803,40,595⟩,
 ⟨[s0,s13,s1,s2,s4],3,15,8,10,1,2,1196108113647114,16834530609,1266745082357798,47,529⟩,
 ⟨[s0,s13,s1,s2,s4],3,19,8,10,1,2,1414307378736464,18613303757,1488900717396712,47,558⟩,
 ⟨[s0,s13,s1,s2,s4],4,14,8,10,1,2,1498659293795192,19777881090,1586967023598457,54,522⟩,
 ⟨[s0,s13,s1,s2,s4],4,15,8,10,1,2,1562011019753680,20222574377,1651312103457204,54,529⟩
]
theorem nBatch_53_ok : nBatch_53.all NormalEntry.ok = true := by decide +kernel
def nBatch_54 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s4],5,9,8,10,1,2,1494491407437056,20942458423,1596470914254658,62,485⟩,
 ⟨[s0,s13,s1,s2,s4],6,8,8,10,1,2,1718139939063389,23885808904,1837756115670628,69,478⟩,
 ⟨[s0,s13,s1,s2,s4],2,30,8,10,1,2,1536346099730288,20116886146,1603091419565977,40,639⟩,
 ⟨[s0,s13,s1,s2,s4],2,35,8,10,1,2,1800634488831562,22340352581,1872303964039866,40,676⟩,
 ⟨[s0,s13,s1,s2,s4],2,41,8,10,1,2,2138780186146312,25008512303,2216358647801754,40,719⟩,
 ⟨[s0,s13,s1,s2,s4],3,23,8,10,1,2,1640823776055247,20392076905,1719373484665059,47,588⟩,
 ⟨[s0,s13,s1,s2,s4],3,25,8,10,1,2,1757200948286803,21281463479,1837728841871397,47,602⟩,
 ⟨[s0,s13,s1,s2,s4],3,26,8,10,1,2,1816169216712974,21726156766,1897686202784959,47,610⟩,
 ⟨[s0,s13,s1,s2,s4],3,27,8,10,1,2,1875657305603464,22170850053,1958163384162840,47,617⟩,
 ⟨[s0,s13,s1,s2,s4],3,28,8,10,1,2,1935665314730648,22615543340,2019160485777415,47,624⟩,
 ⟨[s0,s13,s1,s2,s4],3,34,8,10,1,2,2308896281211333,25283703062,2398326007182446,47,668⟩,
 ⟨[s0,s13,s1,s2,s4],3,39,8,10,1,2,2639624732236009,27507169497,2733999920644077,47,705⟩,
 ⟨[s0,s13,s1,s2,s4],3,42,8,10,1,2,2844664101614072,28841249358,2942006567484313,47,727⟩,
 ⟨[s0,s13,s1,s2,s4],3,44,8,10,1,2,2984107904907766,29730635932,3083428555752789,47,741⟩,
 ⟨[s0,s13,s1,s2,s4],4,19,8,10,1,2,1821541405753865,22001347525,1914815905058425,54,558⟩,
 ⟨[s0,s13,s1,s2,s4],4,25,8,10,1,2,2226431662995389,24669507247,2325666285701503,54,602⟩,
 ⟨[s0,s13,s1,s2,s4],4,33,8,10,1,2,2796481656692453,28227053543,2903663110600639,54,661⟩,
 ⟨[s0,s13,s1,s2,s4],4,36,8,10,1,2,3023457616609547,29561133404,3133619132218510,54,683⟩,
 ⟨[s0,s13,s1,s2,s6,s4],4,37,8,10,1,2,3082070214871257,30005826691,3193225084380479,54,690⟩,
 ⟨[s0,s13,s1,s2,s7,s4],4,38,8,10,1,2,3154494623622207,30450519978,3266642847031688,54,698⟩,
 ⟨[s0,s13,s1,s2,s7,s4],4,43,8,10,1,2,3546263171861979,32673986413,3663378164772755,54,734⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,50,6,10,0,1,4010570112956783,35786839422,4134638583169372,54,785⟩,
 ⟨[s0,s13,s1,s2,s4],5,12,8,10,1,2,1708825555304897,22276538284,1813797908061880,62,507⟩,
 ⟨[s0,s13,s1,s2,s4],5,24,8,10,1,2,2616548491993286,27612857728,2733492228507793,62,595⟩,
 ⟨[s0,s13,s1,s2,s4],5,34,8,10,1,2,3434283870862625,32059790598,3561203760508402,62,668⟩,
 ⟨[s0,s13,s1,s2,s8,s4],5,42,8,10,1,2,4093051763169923,35617336894,4227952575320716,62,727⟩,
 ⟨[s0,s13,s1,s2,s4],6,25,8,10,1,2,3164894178890496,31445594783,3301542259839650,69,602⟩,
 ⟨[s0,s13,s1,s2,s4],7,4,8,10,1,2,1653868750356597,25495079524,1788094659511148,76,448⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,15,8,10,1,2,830205323922193,13446486841,882178177640037,40,529⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,24,8,10,1,2,1239854679063252,17448726424,1300691012451803,40,595⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,15,8,10,1,2,1196108113647114,16834530609,1266745082357798,47,529⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,19,8,10,1,2,1414307378736464,18613303757,1488900717396712,47,558⟩
]
theorem nBatch_54_ok : nBatch_54.all NormalEntry.ok = true := by decide +kernel
def nBatch_55 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s4,s5],4,14,8,10,1,2,1498659293795192,19777881090,1586967023598457,54,522⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,15,8,10,1,2,1562011019753680,20222574377,1651312103457204,54,529⟩,
 ⟨[s0,s13,s1,s2,s4,s5],5,9,8,10,1,2,1494491407437056,20942458423,1596470914254658,62,485⟩,
 ⟨[s0,s13,s1,s2,s4,s5],6,8,8,10,1,2,1718139939063389,23885808904,1837756115670628,69,478⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,30,8,10,1,2,1536346099730288,20116886146,1603091419565977,40,639⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,35,8,10,1,2,1800634488831562,22340352581,1872303964039866,40,676⟩,
 ⟨[s0,s13,s1,s2,s4,s5],2,41,8,10,1,2,2138780186146312,25008512303,2216358647801754,40,719⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,23,8,10,1,2,1640823776055247,20392076905,1719373484665059,47,588⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,25,8,10,1,2,1757200948286803,21281463479,1837728841871397,47,602⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,26,8,10,1,2,1816169216712974,21726156766,1897686202784959,47,610⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,27,8,10,1,2,1875657305603464,22170850053,1958163384162840,47,617⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,28,8,10,1,2,1935665314730648,22615543340,2019160485777415,47,624⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,34,8,10,1,2,2308896281211333,25283703062,2398326007182446,47,668⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,39,8,10,1,2,2639624732236009,27507169497,2733999920644077,47,705⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,42,8,10,1,2,2844664101614072,28841249358,2942006567484313,47,727⟩,
 ⟨[s0,s13,s1,s2,s4,s5],3,44,8,10,1,2,2984107904907766,29730635932,3083428555752789,47,741⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,19,8,10,1,2,1821541405753865,22001347525,1914815905058425,54,558⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,25,8,10,1,2,2226431662995389,24669507247,2325666285701503,54,602⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,33,8,10,1,2,2796481656692453,28227053543,2903663110600639,54,661⟩,
 ⟨[s0,s13,s1,s2,s4,s5],4,36,8,10,1,2,3023457616609547,29561133404,3133619132218510,54,683⟩,
 ⟨[s0,s13,s1,s2,s6,s4,s5],4,37,8,10,1,2,3082070214871257,30005826691,3193225084380479,54,690⟩,
 ⟨[s0,s13,s1,s2,s7,s4,s5],4,38,8,10,1,2,3154494623622207,30450519978,3266642847031688,54,698⟩,
 ⟨[s0,s13,s1,s2,s7,s4,s5],4,43,8,10,1,2,3546263171861979,32673986413,3663378164772755,54,734⟩,
 ⟨[s0,s13,s1,s2,s3,s4,s5],4,50,6,10,0,1,4010570112956783,35786839422,4134638583169372,54,785⟩,
 ⟨[s0,s13,s1,s2,s4,s5],5,12,8,10,1,2,1708825555304897,22276538284,1813797908061880,62,507⟩,
 ⟨[s0,s13,s1,s2,s4,s5],5,24,8,10,1,2,2616548491993286,27612857728,2733492228507793,62,595⟩,
 ⟨[s0,s13,s1,s2,s4,s5],5,34,8,10,1,2,3434283870862625,32059790598,3561203760508402,62,668⟩,
 ⟨[s0,s13,s1,s2,s8,s4,s5],5,42,8,10,1,2,4093051763169923,35617336894,4227952575320716,62,727⟩,
 ⟨[s0,s13,s1,s2,s4,s5],6,25,8,10,1,2,3164894178890496,31445594783,3301542259839650,69,602⟩,
 ⟨[s0,s13,s1,s2,s4,s5],7,4,8,10,1,2,1653868750356597,25495079524,1788094659511148,76,448⟩,
 ⟨[s9,s10,s13,s1,s2],2,15,8,10,1,1,505402162217018,7310229750,567679368139621,57,1134⟩,
 ⟨[s9,s10,s13,s1,s2],2,24,8,10,1,1,693871784892847,8804415600,766486542007764,57,1226⟩
]
theorem nBatch_55_ok : nBatch_55.all NormalEntry.ok = true := by decide +kernel
def nBatch_56 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2],3,15,8,10,1,1,751926284164803,9720189750,836791388247923,67,1134⟩,
 ⟨[s9,s10,s13,s1,s2],3,19,8,10,1,1,852890474024563,10384272350,942367090955739,67,1175⟩,
 ⟨[s9,s10,s13,s1,s2],4,14,8,10,1,1,969219905088084,11964129100,1075515767706839,77,1124⟩,
 ⟨[s9,s10,s13,s1,s2],4,15,8,10,1,1,998768914316464,12130149750,1106221916560101,77,1134⟩,
 ⟨[s9,s10,s13,s1,s2],5,9,8,10,1,1,1042171339099658,13543985850,1165243833277312,87,1073⟩,
 ⟨[s9,s10,s13,s1,s2],6,8,8,10,1,1,1222430675095192,15787925200,1366899836505537,98,1063⟩,
 ⟨[s9,s10,s13,s1,s2],2,30,8,10,1,1,827448048157789,9800539500,906954506067582,57,1287⟩,
 ⟨[s9,s10,s13,s1,s2],2,35,8,10,1,1,943217261890188,10630642750,1028466803795711,57,1338⟩,
 ⟨[s9,s10,s13,s1,s2],2,41,8,10,1,1,1087487053488386,11626766650,1179628296188785,57,1399⟩,
 ⟨[s9,s10,s13,s1,s2],2,48,8,10,1,1,1264838312027150,12788911200,1365019872321571,57,1470⟩,
 ⟨[s9,s10,s13,s1,s2],3,23,8,10,1,1,957323312575553,11048354950,1051411442354785,67,1216⟩,
 ⟨[s9,s10,s13,s1,s2],3,25,8,10,1,1,1010511886336273,11380396250,1106905772539533,67,1236⟩,
 ⟨[s9,s10,s13,s1,s2],3,26,8,10,1,1,1037349188647130,11546416900,1134895953062404,67,1246⟩,
 ⟨[s9,s10,s13,s1,s2],3,27,8,10,1,1,1064348513552649,11712437550,1163048156179937,67,1257⟩,
 ⟨[s9,s10,s13,s1,s2],3,28,8,10,1,1,1091509898545520,11878458200,1191362419384822,67,1267⟩,
 ⟨[s9,s10,s13,s1,s2],3,34,8,10,1,1,1257880496894467,12874582100,1364650287005853,67,1328⟩,
 ⟨[s9,s10,s13,s1,s2],3,39,8,10,1,1,1400978329786603,13704685350,1513512510958059,67,1379⟩,
 ⟨[s9,s10,s13,s1,s2],3,42,8,10,1,1,1488847483187270,14202747300,1604840298994768,67,1409⟩,
 ⟨[s9,s10,s13,s1,s2],3,44,8,10,1,1,1548819711808848,14534788600,1667118284040374,67,1429⟩,
 ⟨[s9,s10,s13,s1,s2],3,52,8,10,1,1,1795443684340538,15862953800,1922965282268176,67,1511⟩,
 ⟨[s9,s10,s13,s1,s2],4,19,8,10,1,1,1118767309849791,12794232350,1230848870592956,77,1175⟩,
 ⟨[s9,s10,s13,s1,s2],4,25,8,10,1,1,1305294519026809,13790356250,1424318917519266,77,1236⟩,
 ⟨[s9,s10,s13,s1,s2],4,33,8,10,1,1,1563070705314328,15118521450,1691352220805841,77,1318⟩,
 ⟨[s9,s10,s13,s1,s2],4,36,8,10,1,1,1662410159823268,15616583400,1794163094189427,77,1348⟩,
 ⟨[s9,s10,s13,s1,s2],4,37,8,10,1,1,1695847342097247,15782604050,1828757416088288,77,1358⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,50,8,10,1,1,2594058360210923,23312018000,2742016620470930,77,1410⟩,
 ⟨[s9,s10,s13,s1,s2],5,12,8,10,1,1,1143192978989880,14042047800,1269749676280784,87,1104⟩,
 ⟨[s9,s10,s13,s1,s2],5,24,8,10,1,1,1563766789724381,16034295600,1704260299468285,87,1226⟩,
 ⟨[s9,s10,s13,s1,s2],5,34,8,10,1,1,1934163322369577,17694502100,2086270842490981,87,1328⟩,
 ⟨[s9,s10,s13,s1,s2],7,5,8,10,1,1,1308691270618693,17699823250,1472208728709021,108,1033⟩,
 ⟨[s9,s10,s13,s1,s2],7,7,8,10,1,1,1393353531743016,18031864550,1559210837560316,108,1053⟩,
 ⟨[s9,s10,s13,s1,s2],6,24,8,10,1,1,1853732542240177,18444255600,2016852302860410,98,1226⟩
]
theorem nBatch_56_ok : nBatch_56.all NormalEntry.ok = true := by decide +kernel
def nBatch_57 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s5],2,15,8,10,1,1,891600578413767,16168604380,953886642711000,40,529⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,24,8,10,1,1,1315913426762499,20946079204,1388540325541020,40,595⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,15,8,10,1,1,1285967483318823,20271677550,1370843138889743,47,529⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,19,8,10,1,1,1511036389586408,22394999694,1600525017244928,47,558⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,14,8,10,1,1,1615256343092864,23843920184,1721564085502703,54,522⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,15,8,10,1,1,1680652896427754,24374750720,1788118143272361,54,529⟩,
 ⟨[s9,s10,s13,s1,s2,s5],5,9,8,10,1,1,1627884428273571,25292840674,1750968671306049,62,485⟩,
 ⟨[s9,s10,s13,s1,s2,s5],6,8,8,10,1,1,1876264452625987,28865083308,2020746691194440,69,478⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,30,8,10,1,1,1623766131703848,24131062420,1703286920136561,40,639⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,35,8,10,1,1,1895183803283833,26785215100,1980449499761706,40,676⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,41,8,10,1,1,2238733354134635,29970198316,2330892940266700,40,719⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,48,8,10,1,1,2665814742427670,33686012068,2766017199822959,40,771⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,23,8,10,1,1,1745635340594069,24518321838,1839736940340189,47,588⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,25,8,10,1,1,1866180024323069,25579982910,1962588110112989,47,602⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,26,8,10,1,1,1927263607397543,26110813446,2024824936209363,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,27,8,10,1,1,1988888050076682,26641643982,2087602621910402,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,28,8,10,1,1,2051053451754732,27172474518,2150921266610352,47,624⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,34,8,10,1,1,2435403423750233,30357457734,2542190696737253,47,668⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,39,8,10,1,1,2770568835368934,33011610414,2883122323465454,47,705⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,42,8,10,1,1,2978224571050744,34604102022,3094237788212964,47,727⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,44,8,10,1,1,3119948661410650,35665763094,3238268364616670,47,741⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,52,8,10,1,1,3708733781999695,39912407382,3836279429380915,47,800⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,19,8,10,1,1,1947829903415544,26498072864,2059925167999223,54,558⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,25,8,10,1,1,2366490181288352,29683056080,2485530472480639,54,602⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,33,8,10,1,1,2954991968722281,33929700368,3083292295392712,54,661⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,36,8,10,1,1,3184604356634528,35522191976,3316377196609263,54,683⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s5],4,37,8,10,1,1,3244077099624058,36053022512,3377007444033561,54,690⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s5],4,38,8,10,1,1,3317352313366979,36583853048,3451440162211250,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s5],4,43,8,10,1,1,3713681373591151,39238005728,3853556744609262,54,734⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s5],4,50,8,10,1,1,4177698508689169,42953819480,4325676410750656,54,785⟩,
 ⟨[s9,s10,s13,s1,s2,s5],5,12,8,10,1,1,1849208138107802,26885332282,1975777678683188,62,507⟩,
 ⟨[s9,s10,s13,s1,s2,s5],5,24,8,10,1,1,2785085588684616,33255298714,2925596319431634,62,595⟩
]
theorem nBatch_57_ok : nBatch_57.all NormalEntry.ok = true := by decide +kernel
def nBatch_58 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s11,s5],5,34,8,10,1,1,3626573821783835,38563604074,3778702211007213,62,668⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s5],5,42,8,10,1,1,4291983734789870,42810248362,4453406250794336,62,727⟩,
 ⟨[s9,s10,s13,s1,s2,s5],6,24,8,10,1,1,3274810728559265,37358371884,3437949403295782,69,595⟩,
 ⟨[s9,s10,s13,s1,s2,s5],7,5,8,10,1,1,1919621622027310,31375664870,2083152755959258,76,456⟩,
 ⟨[s9,s10,s13,s1,s2,s5],7,7,8,10,1,1,2104149666849313,32437325942,2270021378128005,76,470⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,15,8,10,1,1,891600578413767,16168604380,953886642711000,40,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,24,8,10,1,1,1315913426762499,20946079204,1388540325541020,40,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,15,8,10,1,1,1285967483318823,20271677550,1370843138889743,47,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,19,8,10,1,1,1511036389586408,22394999694,1600525017244928,47,558⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,14,8,10,1,1,1615256343092864,23843920184,1721564085502703,54,522⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,15,8,10,1,1,1680652896427754,24374750720,1788118143272361,54,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,9,8,10,1,1,1627884428273571,25292840674,1750968671306049,62,485⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,8,8,10,1,1,1876264452625987,28865083308,2020746691194440,69,478⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,30,8,10,1,1,1623766131703848,24131062420,1703286920136561,40,639⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,35,8,10,1,1,1895183803283833,26785215100,1980449499761706,40,676⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,41,8,10,1,1,2238733354134635,29970198316,2330892940266700,40,719⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,48,8,10,1,1,2665814742427670,33686012068,2766017199822959,40,771⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,23,8,10,1,1,1745635340594069,24518321838,1839736940340189,47,588⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,25,8,10,1,1,1866180024323069,25579982910,1962588110112989,47,602⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,26,8,10,1,1,1927263607397543,26110813446,2024824936209363,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,27,8,10,1,1,1988888050076682,26641643982,2087602621910402,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,28,8,10,1,1,2051053451754732,27172474518,2150921266610352,47,624⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,34,8,10,1,1,2435403423750233,30357457734,2542190696737253,47,668⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,39,8,10,1,1,2770568835368934,33011610414,2883122323465454,47,705⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,42,8,10,1,1,2978224571050744,34604102022,3094237788212964,47,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,44,8,10,1,1,3119948661410650,35665763094,3238268364616670,47,741⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,52,8,10,1,1,3708733781999695,39912407382,3836279429380915,47,800⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,19,8,10,1,1,1947829903415544,26498072864,2059925167999223,54,558⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,25,8,10,1,1,2366490181288352,29683056080,2485530472480639,54,602⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,33,8,10,1,1,2954991968722281,33929700368,3083292295392712,54,661⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,36,8,10,1,1,3184604356634528,35522191976,3316377196609263,54,683⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s4],4,37,8,10,1,1,3244077099624058,36053022512,3377007444033561,54,690⟩
]
theorem nBatch_58_ok : nBatch_58.all NormalEntry.ok = true := by decide +kernel
def nBatch_59 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s7,s4],4,38,8,10,1,1,3317352313366979,36583853048,3451440162211250,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s4],4,43,8,10,1,1,3713681373591151,39238005728,3853556744609262,54,734⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,50,8,10,1,1,4177698508689169,42953819480,4325676410750656,54,785⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,12,8,10,1,1,1849208138107802,26885332282,1975777678683188,62,507⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,24,8,10,1,1,2785085588684616,33255298714,2925596319431634,62,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,34,8,10,1,1,3626573821783835,38563604074,3778702211007213,62,668⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s4],5,42,8,10,1,1,4291983734789870,42810248362,4453406250794336,62,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,24,8,10,1,1,3274810728559265,37358371884,3437949403295782,69,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4],7,5,8,10,1,1,1919621622027310,31375664870,2083152755959258,76,456⟩,
 ⟨[s9,s10,s13,s1,s2,s4],7,7,8,10,1,1,2104149666849313,32437325942,2270021378128005,76,470⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,15,8,10,1,1,891600578413767,16168604380,953886642711000,40,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,24,8,10,1,1,1315913426762499,20946079204,1388540325541020,40,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,15,8,10,1,1,1285967483318823,20271677550,1370843138889743,47,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,19,8,10,1,1,1511036389586408,22394999694,1600525017244928,47,558⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,14,8,10,1,1,1615256343092864,23843920184,1721564085502703,54,522⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,15,8,10,1,1,1680652896427754,24374750720,1788118143272361,54,529⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],5,9,8,10,1,1,1627884428273571,25292840674,1750968671306049,62,485⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],6,8,8,10,1,1,1876264452625987,28865083308,2020746691194440,69,478⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,30,8,10,1,1,1623766131703848,24131062420,1703286920136561,40,639⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,35,8,10,1,1,1895183803283833,26785215100,1980449499761706,40,676⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,41,8,10,1,1,2238733354134635,29970198316,2330892940266700,40,719⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],2,48,8,10,1,1,2665814742427670,33686012068,2766017199822959,40,771⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,23,8,10,1,1,1745635340594069,24518321838,1839736940340189,47,588⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,25,8,10,1,1,1866180024323069,25579982910,1962588110112989,47,602⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,26,8,10,1,1,1927263607397543,26110813446,2024824936209363,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,27,8,10,1,1,1988888050076682,26641643982,2087602621910402,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,28,8,10,1,1,2051053451754732,27172474518,2150921266610352,47,624⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,34,8,10,1,1,2435403423750233,30357457734,2542190696737253,47,668⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,39,8,10,1,1,2770568835368934,33011610414,2883122323465454,47,705⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,42,8,10,1,1,2978224571050744,34604102022,3094237788212964,47,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,44,8,10,1,1,3119948661410650,35665763094,3238268364616670,47,741⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],3,52,8,10,1,1,3708733781999695,39912407382,3836279429380915,47,800⟩
]
theorem nBatch_59_ok : nBatch_59.all NormalEntry.ok = true := by decide +kernel
def nBatch_60 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,19,8,10,1,1,1947829903415544,26498072864,2059925167999223,54,558⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,25,8,10,1,1,2366490181288352,29683056080,2485530472480639,54,602⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,33,8,10,1,1,2954991968722281,33929700368,3083292295392712,54,661⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],4,36,8,10,1,1,3184604356634528,35522191976,3316377196609263,54,683⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s4,s5],4,37,8,10,1,1,3244077099624058,36053022512,3377007444033561,54,690⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s4,s5],4,38,8,10,1,1,3317352313366979,36583853048,3451440162211250,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s4,s5],4,43,8,10,1,1,3713681373591151,39238005728,3853556744609262,54,734⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4,s5],4,50,8,10,1,1,4177698508689169,42953819480,4325676410750656,54,785⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],5,12,8,10,1,1,1849208138107802,26885332282,1975777678683188,62,507⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],5,24,8,10,1,1,2785085588684616,33255298714,2925596319431634,62,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],5,34,8,10,1,1,3626573821783835,38563604074,3778702211007213,62,668⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s4,s5],5,42,8,10,1,1,4291983734789870,42810248362,4453406250794336,62,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],6,24,8,10,1,1,3274810728559265,37358371884,3437949403295782,69,595⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],7,5,8,10,1,1,1919621622027310,31375664870,2083152755959258,76,456⟩,
 ⟨[s9,s10,s13,s1,s2,s4,s5],7,7,8,10,1,1,2104149666849313,32437325942,2270021378128005,76,470⟩,
 ⟨[s0,s14],6,6,8,10,0,1,3938453591350307,12853273968,4056055871357194,226,3084⟩,
 ⟨[s9,s10],2,14,6,10,1,2,955616437166769,7144209100,1016745026290226,217,4069⟩,
 ⟨[s9,s10],3,10,8,10,1,2,1272269574299950,8890086500,1351370287323000,256,3913⟩,
 ⟨[s9,s10],4,9,8,10,1,2,1689232476516497,11134025850,1789742641010842,295,3874⟩,
 ⟨[s9,s10],5,7,8,10,1,2,2014006563976570,13211944550,2134756256078724,334,3796⟩,
 ⟨[s9,s10,s14],6,6,8,10,1,2,2280174144290918,15538710420,2422312063626547,226,3084⟩,
 ⟨[s0,s10],2,14,8,10,1,2,890451556187648,5951581840,941432528619255,217,4069⟩,
 ⟨[s0,s10],3,10,8,10,1,2,1188943226586714,7378247600,1254627500043869,256,3913⟩,
 ⟨[s0,s10],4,9,8,10,1,2,1582221908121405,9227402040,1665554541410760,295,3874⟩,
 ⟨[s0,s10],5,7,8,10,1,2,1887199818817158,10935726920,1987174977663577,334,3796⟩,
 ⟨[s0,s10,s14],6,6,8,10,1,2,2131540792290152,12853273968,2249143072297039,226,3084⟩,
 ⟨[s12,s13],2,14,8,10,1,1,851154768759618,9608300780,933222143449405,119,2356⟩,
 ⟨[s12,s13],3,10,8,10,1,1,1120935247866934,12031701700,1227904481287809,140,2272⟩,
 ⟨[s12,s13],4,9,8,10,1,1,1474891457100463,15104397930,1611165238083658,161,2251⟩,
 ⟨[s12,s13],5,7,8,10,1,1,1756703401508473,17960662390,1920790019103992,182,2208⟩,
 ⟨[s12,s13],6,6,8,10,1,1,2074790398704608,21033358620,2268160256798107,203,2187⟩,
 ⟨[s0,s13],2,14,8,10,1,2,600666316181147,5951581840,651647288612754,119,2356⟩
]
theorem nBatch_60_ok : nBatch_60.all NormalEntry.ok = true := by decide +kernel
def nBatch_61 : List NormalEntry := [
 ⟨[s0,s13],3,10,8,10,1,2,793518398442696,7378247600,859202671899851,140,2272⟩,
 ⟨[s0,s13],4,9,8,10,1,2,1049605048695604,9227402040,1132937681984959,161,2251⟩,
 ⟨[s0,s13],5,7,8,10,1,2,1248527505178682,10935726920,1348502664025101,182,2208⟩,
 ⟨[s0,s13],6,6,8,10,1,2,1472322443014858,12784881360,1589924654629137,203,2187⟩,
 ⟨[s9,s10,s13],2,14,8,10,1,1,659844202018431,7144209100,720972791141888,119,2356⟩,
 ⟨[s9,s10,s13],3,10,8,10,1,1,873292453486441,8890086500,952393166509491,140,2272⟩,
 ⟨[s9,s10,s13],4,9,8,10,1,1,1154626643054858,11134025850,1255136807549203,161,2251⟩,
 ⟨[s9,s10,s13],5,7,8,10,1,1,1376067827669320,13211944550,1496817519771474,182,2208⟩,
 ⟨[s9,s10,s13],6,6,8,10,1,1,1623906920485017,15455883900,1766044756994126,203,2187⟩,
 ⟨[s0,s10,s13],2,14,8,10,1,2,592605838672821,5951581840,643586811104428,119,2356⟩,
 ⟨[s0,s10,s13],3,10,8,10,1,2,786215637082113,7378247600,851899910539268,140,2272⟩,
 ⟨[s0,s10,s13],4,9,8,10,1,2,1041641813490256,9227402040,1124974446779611,161,2251⟩,
 ⟨[s0,s10,s13],5,7,8,10,1,2,1241252180506327,10935726920,1341227339352746,182,2208⟩,
 ⟨[s0,s10,s13],6,6,8,10,1,2,1465159282778810,12784881360,1582761494393089,203,2187⟩,
 ⟨[s15,s1],2,14,8,10,1,1,1794229099517926,17693112020,1945292572109230,73,1448⟩,
 ⟨[s15,s1],3,10,8,10,1,1,2311868115975359,22144690300,2508665261525593,86,1395⟩,
 ⟨[s15,s1],4,9,8,10,1,1,2998648191345156,27794898870,3249308853609922,100,1382⟩,
 ⟨[s15,s1],5,7,8,10,1,1,3554256096148897,33045564010,3856046179203409,113,1356⟩,
 ⟨[s15,s1],6,6,8,10,1,1,4173563205018358,38695772580,4529195497723062,126,1342⟩,
 ⟨[s0,s1],2,14,8,10,0,1,519503163000858,5951581840,570484135432465,73,1448⟩,
 ⟨[s0,s1],3,10,1,1,0,1,675647603953615,7378247600,741331877410770,86,1395⟩,
 ⟨[s0,s1],4,9,1,1,0,1,894232295685604,9227402040,977564928974959,100,1382⟩,
 ⟨[s0,s1],5,7,1,1,0,1,1056198423741597,10935726920,1156173582588016,113,1356⟩,
 ⟨[s0,s1],6,6,1,1,0,1,1242222142888171,12784881360,1359824354502450,126,1342⟩,
 ⟨[s9,s10,s1],2,14,8,10,1,2,533236292080223,7144209100,594364881203680,73,1448⟩,
 ⟨[s9,s10,s1],3,10,8,10,1,2,697362812194833,8890086500,776463525217883,86,1395⟩,
 ⟨[s9,s10,s1],4,9,8,10,1,2,916230879877860,11134025850,1016741044372205,100,1382⟩,
 ⟨[s9,s10,s1],5,7,1,1,1,2,1087306176407163,13211944550,1208055868509317,113,1356⟩,
 ⟨[s9,s10,s1],6,6,1,1,1,2,1276591277993722,15455883900,1418729114502831,126,1342⟩,
 ⟨[s0,s10,s1],2,14,8,10,1,2,466069428642084,5951581840,517050401073691,73,1448⟩,
 ⟨[s0,s10,s1],3,10,8,10,1,2,611539693670403,7378247600,677223967127558,86,1395⟩,
 ⟨[s0,s10,s1],4,9,8,10,1,2,806078655410093,9227402040,889411288699448,100,1382⟩
]
theorem nBatch_61_ok : nBatch_61.all NormalEntry.ok = true := by decide +kernel
def nBatch_62 : List NormalEntry := [
 ⟨[s0,s10,s1],5,7,8,10,1,2,957084198064832,10935726920,1057059356911251,113,1356⟩,
 ⟨[s0,s10,s1],6,6,1,1,1,2,1124822187828094,12784881360,1242424399442373,126,1342⟩,
 ⟨[s12,s13,s1],2,14,8,10,1,1,710957078985485,9608300780,793024453675272,73,1448⟩,
 ⟨[s12,s13,s1],3,10,8,10,1,1,926947437412553,12031701700,1033916670833428,86,1395⟩,
 ⟨[s12,s13,s1],4,9,8,10,1,1,1212432591600114,15104397930,1348706372583309,100,1382⟩,
 ⟨[s12,s13,s1],5,7,8,10,1,1,1440031398140570,17960662390,1604118015736089,113,1356⟩,
 ⟨[s12,s13,s1],6,6,8,10,1,1,1696591850904706,21033358620,1889961708998205,126,1342⟩,
 ⟨[s0,s13,s1],2,14,8,10,1,2,458361709693588,5951581840,509342682125195,73,1448⟩,
 ⟨[s0,s13,s1],3,10,8,10,1,2,596864444682437,7378247600,662548718139592,86,1395⟩,
 ⟨[s0,s13,s1],4,9,8,10,1,2,783774882035627,9227402040,867107515324982,100,1382⟩,
 ⟨[s0,s13,s1],5,7,8,10,1,2,927857910754234,10935726920,1027833069600653,113,1356⟩,
 ⟨[s0,s13,s1],6,6,8,10,1,2,1090867029784068,12784881360,1208469241398347,126,1342⟩,
 ⟨[s9,s10,s13,s1],2,14,8,10,1,1,518227568332225,7144209100,579356157455682,73,1448⟩,
 ⟨[s9,s10,s13,s1],3,10,8,10,1,1,677506787213948,8890086500,756607500236998,86,1395⟩,
 ⟨[s9,s10,s13,s1],4,9,8,10,1,1,889893661596306,11134025850,990403826090651,100,1382⟩,
 ⟨[s9,s10,s13,s1],5,7,8,10,1,1,1056697417090714,13211944550,1177447109192868,113,1356⟩,
 ⟨[s9,s10,s13,s1],6,6,8,10,1,1,1243969629221004,15455883900,1386107465730113,126,1342⟩,
 ⟨[s0,s10,s13,s1],2,14,8,10,1,2,450301232185262,5951581840,501282204616869,73,1448⟩,
 ⟨[s0,s10,s13,s1],3,10,8,10,1,2,589561683321855,7378247600,655245956779010,86,1395⟩,
 ⟨[s0,s10,s13,s1],4,9,8,10,1,2,775811646830278,9227402040,859144280119633,100,1382⟩,
 ⟨[s0,s10,s13,s1],5,7,8,10,1,2,920582586081879,10935726920,1020557744928298,113,1356⟩,
 ⟨[s0,s10,s13,s1],6,6,8,10,1,2,1083703869548021,12784881360,1201306081162300,126,1342⟩,
 ⟨[s0,s10,s13,s1,s5],2,14,8,10,1,2,915955167295533,13001793554,966943189938854,40,522⟩,
 ⟨[s0,s10,s13,s1,s5],3,10,8,10,1,2,1088187014459725,14611064174,1153878520733454,47,492⟩,
 ⟨[s0,s10,s13,s1,s5],4,9,8,10,1,2,1383964083514792,17554414655,1467305043816762,54,485⟩,
 ⟨[s0,s10,s13,s1,s5],5,7,8,10,1,2,1573685137998116,20053071849,1673669414189464,62,470⟩,
 ⟨[s0,s10,s13,s1,s5],6,6,8,10,1,2,1810605741664295,22996422330,1928218164819544,69,463⟩,
 ⟨[s0,s10,s13,s1,s4],2,14,8,10,1,2,915955167295533,13001793554,966943189938854,40,522⟩,
 ⟨[s0,s10,s13,s1,s4],3,10,8,10,1,2,1088187014459725,14611064174,1153878520733454,47,492⟩,
 ⟨[s0,s10,s13,s1,s4],4,9,8,10,1,2,1383964083514792,17554414655,1467305043816762,54,485⟩,
 ⟨[s0,s10,s13,s1,s4],5,7,8,10,1,2,1573685137998116,20053071849,1673669414189464,62,470⟩,
 ⟨[s0,s10,s13,s1,s4],6,6,8,10,1,2,1810605741664295,22996422330,1928218164819544,69,463⟩
]
theorem nBatch_62_ok : nBatch_62.all NormalEntry.ok = true := by decide +kernel
def nBatch_63 : List NormalEntry := [
 ⟨[s16,s2],2,14,8,10,1,1,14339170733029991,53107575100,14792463452951331,57,1124⟩,
 ⟨[s16,s2],3,10,8,10,1,1,18289123726172990,66442776500,18879395851968662,67,1084⟩,
 ⟨[s16,s2],4,9,8,10,1,1,23584923933972813,83383046850,24336633188693495,77,1073⟩,
 ⟨[s16,s2],5,7,8,10,1,1,27874945021024194,99121627550,28779914682313408,87,1053⟩,
 ⟨[s16,s2],6,6,8,10,1,1,32667823563607599,116061897900,33734209046757483,98,1043⟩,
 ⟨[s0,s2],2,14,6,10,0,1,983572298749188,5951581840,1034553271180795,57,1124⟩,
 ⟨[s0,s2],3,10,6,10,0,1,1243297257890518,7378247600,1308981531347673,67,1084⟩,
 ⟨[s0,s2],4,9,8,10,0,1,1626871894711477,9227402040,1710204528000832,77,1073⟩,
 ⟨[s0,s2],5,7,8,10,0,1,1898640922799667,10935726920,1998616081646086,87,1053⟩,
 ⟨[s0,s2],6,6,8,10,0,1,2218609262494474,12784881360,2336211474108753,98,1043⟩,
 ⟨[s9,s10,s2],2,14,6,10,1,2,647655563097413,7144209100,708784152220870,57,1124⟩,
 ⟨[s9,s10,s2],3,10,8,10,1,2,828753266704554,8890086500,907853979727604,67,1084⟩,
 ⟨[s9,s10,s2],4,9,8,10,1,2,1082400427213998,11134025850,1182910591708343,77,1073⟩,
 ⟨[s9,s10,s2],5,7,8,10,1,2,1272777177265271,13211944550,1393526869367425,87,1053⟩,
 ⟨[s9,s10,s2],6,6,8,10,1,2,1491233745186322,15455883900,1633371581695431,98,1043⟩,
 ⟨[s0,s10,s2],2,14,8,10,1,2,582490682118292,5951581840,633471654549899,57,1124⟩,
 ⟨[s0,s10,s2],3,10,8,10,1,2,745426918991317,7378247600,811111192448472,67,1084⟩,
 ⟨[s0,s10,s2],4,9,8,10,1,2,975389858818907,9227402040,1058722492108262,77,1073⟩,
 ⟨[s0,s10,s2],5,7,8,10,1,2,1145970432105859,10935726920,1245945590952278,87,1053⟩,
 ⟨[s0,s10,s2],6,6,8,10,1,2,1342600393185557,12784881360,1460202604799836,98,1043⟩,
 ⟨[s12,s13,s2],2,14,8,10,1,1,726481555877125,9608300780,808548930566912,57,1124⟩,
 ⟨[s12,s13,s2],3,10,8,10,1,1,938453898407749,12031701700,1045423131828624,67,1084⟩,
 ⟨[s12,s13,s2],4,9,8,10,1,1,1223829878851897,15104397930,1360103659835092,77,1073⟩,
 ⟨[s12,s13,s2],5,7,8,10,1,1,1449107836175906,17960662390,1613194453771425,87,1053⟩,
 ⟨[s12,s13,s2],6,6,8,10,1,1,1705532511808350,21033358620,1898902369901849,98,1043⟩,
 ⟨[s0,s13,s2],2,14,8,10,1,2,475993103298654,5951581840,526974075730261,57,1124⟩,
 ⟨[s0,s13,s2],3,10,8,10,1,2,611037048983511,7378247600,676721322440666,67,1084⟩,
 ⟨[s0,s13,s2],4,9,8,10,1,2,798543470447039,9227402040,881876103736394,77,1073⟩,
 ⟨[s0,s13,s2],5,7,8,10,1,2,939996891498706,10935726920,1039972050345125,87,1053⟩,
 ⟨[s0,s13,s2],6,6,8,10,1,2,1101860413471399,12784881360,1219462625085678,98,1043⟩,
 ⟨[s9,s10,s13,s2],2,14,8,10,1,1,535170989135938,7144209100,596299578259395,57,1124⟩,
 ⟨[s9,s10,s13,s2],3,10,8,10,1,1,690811104027256,8890086500,769911817050306,67,1084⟩
]
theorem nBatch_63_ok : nBatch_63.all NormalEntry.ok = true := by decide +kernel
def nBatch_64 : List NormalEntry := [
 ⟨[s9,s10,s13,s2],4,9,8,10,1,1,903565064806292,11134025850,1004075229300637,77,1073⟩,
 ⟨[s9,s10,s13,s2],5,7,8,10,1,1,1067537213989344,13211944550,1188286906091498,87,1053⟩,
 ⟨[s9,s10,s13,s2],6,6,8,10,1,1,1253444890941559,15455883900,1395582727450668,98,1043⟩,
 ⟨[s0,s10,s13,s2],2,14,8,10,1,2,467932625790328,5951581840,518913598221935,57,1124⟩,
 ⟨[s0,s10,s13,s2],3,10,8,10,1,2,603734287622928,7378247600,669418561080083,67,1084⟩,
 ⟨[s0,s10,s13,s2],4,9,8,10,1,2,790580235241690,9227402040,873912868531045,77,1073⟩,
 ⟨[s0,s10,s13,s2],5,7,8,10,1,2,932721566826351,10935726920,1032696725672770,87,1053⟩,
 ⟨[s0,s10,s13,s2],6,6,8,10,1,2,1094697253235352,12784881360,1212299464849631,98,1043⟩,
 ⟨[s0,s10,s13,s2,s4],2,14,8,10,1,2,829820441703009,13001793554,880808464346330,40,522⟩,
 ⟨[s0,s10,s13,s2,s4],3,10,8,10,1,2,991168389597053,14611064174,1056859895870782,47,492⟩,
 ⟨[s0,s10,s13,s2,s4],4,9,8,10,1,2,1263061387729172,17554414655,1346402348031142,54,485⟩,
 ⟨[s0,s10,s13,s2,s4],5,7,8,10,1,2,1440127507039241,20053071849,1540111783230589,62,470⟩,
 ⟨[s0,s10,s13,s2,s4],6,6,8,10,1,2,1659444523786561,22996422330,1777056946941810,69,463⟩,
 ⟨[s15,s1,s2],2,14,8,10,1,1,1761584548698811,17693112020,1912648021290115,57,1124⟩,
 ⟨[s15,s1,s2],3,10,8,10,1,1,2264112949697477,22144690300,2460910095247711,67,1084⟩,
 ⟨[s15,s1,s2],4,9,8,10,1,1,2932889443392873,27794898870,3183550105657639,77,1073⟩,
 ⟨[s15,s1,s2],5,7,8,10,1,1,3473469165372122,33045564010,3775259248426634,87,1053⟩,
 ⟨[s15,s1,s2],6,6,8,10,1,1,4076585431776012,38695772580,4432217724480716,98,1043⟩,
 ⟨[s0,s1,s2],2,14,8,10,0,1,486673514427467,5951581840,537654486859074,57,1124⟩,
 ⟨[s0,s1,s2],3,10,1,1,0,1,627603337780498,7378247600,693287611237653,67,1084⟩,
 ⟨[s0,s1,s2],4,9,1,1,0,1,828141950133265,9227402040,911474583422620,77,1073⟩,
 ⟨[s0,s1,s2],5,7,1,1,0,1,975100794429927,10935726920,1075075953276346,87,1053⟩,
 ⟨[s0,s1,s2],6,6,1,1,0,1,1144930451493824,12784881360,1262532663108103,98,1043⟩,
 ⟨[s9,s10,s1,s2],2,14,8,10,1,2,500406643506832,7144209100,561535232630289,57,1124⟩,
 ⟨[s9,s10,s1,s2],3,10,8,10,1,2,649318546021716,8890086500,728419259044766,67,1084⟩,
 ⟨[s9,s10,s1,s2],4,9,8,10,1,2,850140534325520,11134025850,950650698819865,77,1073⟩,
 ⟨[s9,s10,s1,s2],5,7,1,1,1,2,1006208547095493,13211944550,1126958239197647,87,1053⟩,
 ⟨[s9,s10,s1,s2],6,6,1,1,1,2,1179299586599375,15455883900,1321437423108484,98,1043⟩,
 ⟨[s0,s10,s1,s2],2,14,8,10,1,2,433239780068693,5951581840,484220752500300,57,1124⟩,
 ⟨[s0,s10,s1,s2],3,10,8,10,1,2,563495427497286,7378247600,629179700954441,67,1084⟩,
 ⟨[s0,s10,s1,s2],4,9,8,10,1,2,739988309857753,9227402040,823320943147108,77,1073⟩,
 ⟨[s0,s10,s1,s2],5,7,8,10,1,2,875986568753162,10935726920,975961727599581,87,1053⟩
]
theorem nBatch_64_ok : nBatch_64.all NormalEntry.ok = true := by decide +kernel
def nBatch_65 : List NormalEntry := [
 ⟨[s0,s10,s1,s2],6,6,1,1,1,2,1027530496433747,12784881360,1145132708048026,98,1043⟩,
 ⟨[s0,s10,s1,s2,s4],2,14,8,10,1,2,795127595981375,13001793554,846115618624696,40,522⟩,
 ⟨[s0,s10,s1,s2,s4],3,10,8,10,1,2,950929529471411,14611064174,1016621035745140,47,492⟩,
 ⟨[s0,s10,s1,s2,s4],4,9,8,10,1,2,1212469462345235,17554414655,1295810422647205,54,485⟩,
 ⟨[s0,s10,s1,s2,s4],5,7,8,10,1,2,1383392508966052,20053071849,1483376785157400,62,470⟩,
 ⟨[s0,s10,s1,s2,s4],6,6,1,1,1,2,1592277766984956,22996422330,1709890190140205,69,463⟩,
 ⟨[s12,s13,s1,s2],2,14,8,10,1,1,678127430412095,9608300780,760194805101882,57,1124⟩,
 ⟨[s12,s13,s1,s2],3,10,8,10,1,1,878903171239437,12031701700,985872404660312,67,1084⟩,
 ⟨[s12,s13,s1,s2],4,9,8,10,1,1,1146342246047775,15104397930,1282616027030970,77,1073⟩,
 ⟨[s12,s13,s1,s2],5,7,8,10,1,1,1359177530657043,17960662390,1523264148252562,87,1053⟩,
 ⟨[s12,s13,s1,s2],6,6,8,10,1,1,1599614077662360,21033358620,1792983935755859,98,1043⟩,
 ⟨[s0,s13,s1,s2],2,14,8,10,1,2,425532061120198,5951581840,476513033551805,57,1124⟩,
 ⟨[s0,s13,s1,s2],3,10,8,10,1,2,548820178509321,7378247600,614504451966476,67,1084⟩,
 ⟨[s0,s13,s1,s2],4,9,8,10,1,2,717684536483287,9227402040,801017169772642,77,1073⟩,
 ⟨[s0,s13,s1,s2],5,7,8,10,1,2,846760281442564,10935726920,946735440288983,87,1053⟩,
 ⟨[s0,s13,s1,s2],6,6,8,10,1,2,993575338389722,12784881360,1111177550004001,98,1043⟩,
 ⟨[s0,s13,s1,s2,s4],2,14,8,10,1,2,787419877032879,13001793554,838407899676200,40,522⟩,
 ⟨[s0,s13,s1,s2,s4],3,10,8,10,1,2,936254280483445,14611064174,1001945786757174,47,492⟩,
 ⟨[s0,s13,s1,s2,s4],4,9,8,10,1,2,1190165688970768,17554414655,1273506649272738,54,485⟩,
 ⟨[s0,s13,s1,s2,s4],5,7,8,10,1,2,1354166221655454,20053071849,1454150497846802,62,470⟩,
 ⟨[s0,s13,s1,s2,s4],6,6,8,10,1,2,1558322608940931,22996422330,1675935032096180,69,463⟩,
 ⟨[s9,s10,s13,s1,s2],2,14,8,10,1,1,485397919758834,7144209100,546526508882291,57,1124⟩,
 ⟨[s9,s10,s13,s1,s2],3,10,8,10,1,1,629462521040831,8890086500,708563234063881,67,1084⟩,
 ⟨[s9,s10,s13,s1,s2],4,9,8,10,1,1,823803316043966,11134025850,924313480538311,77,1073⟩,
 ⟨[s9,s10,s13,s1,s2],5,7,8,10,1,1,975599787779044,13211944550,1096349479881198,87,1053⟩,
 ⟨[s9,s10,s13,s1,s2],6,6,8,10,1,1,1146677937826658,15455883900,1288815774335767,98,1043⟩,
 ⟨[s9,s10,s13,s1,s2,s5],2,14,8,10,1,1,847285735671515,15637773844,908422818359716,40,522⟩,
 ⟨[s9,s10,s13,s1,s2,s5],3,10,8,10,1,1,1016896623014956,17617524870,1096006063476376,47,492⟩,
 ⟨[s9,s10,s13,s1,s2,s5],4,9,8,10,1,1,1296284468531447,21189767504,1396804688767446,54,485⟩,
 ⟨[s9,s10,s13,s1,s2,s5],5,7,8,10,1,1,1483005727991934,24231179602,1603766439329140,62,470⟩,
 ⟨[s9,s10,s13,s1,s2,s5],6,6,8,10,1,1,1711425208377867,27803422236,1853575392425312,69,463⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,14,8,10,1,1,847285735671515,15637773844,908422818359716,40,522⟩
]
theorem nBatch_65_ok : nBatch_65.all NormalEntry.ok = true := by decide +kernel
def nBatch_66 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s4],3,10,8,10,1,1,1016896623014956,17617524870,1096006063476376,47,492⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,9,8,10,1,1,1296284468531447,21189767504,1396804688767446,54,485⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,7,8,10,1,1,1483005727991934,24231179602,1603766439329140,62,470⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,6,8,10,1,1,1711425208377867,27803422236,1853575392425312,69,463⟩,
 ⟨[s0,s17,s18,s19,s20,s21,s22],4,14,6,10,0,1,13158397971329736,42295284968,13246728218536879,267,6381⟩,
 ⟨[s0,s23,s24,s25,s26,s27,s28,s29],4,15,6,10,0,1,14631270857909898,57855079518,14720609574118563,237,4957⟩,
 ⟨[s0,s30,s31,s32,s33,s34,s35,s36],5,9,1,1,0,1,4276832528674538,30954268441,4378822047302158,196,2342⟩,
 ⟨[s37,s38,s39,s40,s41,s42,s43],6,8,8,10,1,2,2116447323280798,19522710688,2283463093560504,227,1557⟩,
 ⟨[s37,s38,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,2,3998227740580235,52805114128,4165276793263381,207,1455⟩,
 ⟨[s0,s38,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,0,1,3654734951583123,37843575016,3774365085956474,207,1455⟩,
 ⟨[s46,s47,s48,s49,s50,s51],2,41,6,10,1,4,10976641601103075,50225688794,11269269781604960,308,4418⟩,
 ⟨[s0,s47,s48,s49,s50,s51],2,41,6,10,0,1,6757054514828022,16483669448,6834624451640609,308,4418⟩,
 ⟨[s0,s14],2,44,6,10,0,1,4353613308614046,10678014432,4434130598915325,130,3990⟩,
 ⟨[s52,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,3082288604830609,20691980586,3223153253838015,131,1874⟩,
 ⟨[s0,s53,s54,s55,s56,s57,s58],2,51,6,10,0,1,2684713061478932,17056660536,2772127435094967,131,1874⟩,
 ⟨[s52,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,5195519331994162,34881849327,5336398170870309,120,1725⟩,
 ⟨[s0,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,0,1,4797943788642485,33133825207,4885374239423191,120,1725⟩,
 ⟨[s61,s62,s63,s64,s65,s66,s67],2,54,6,10,1,4,2968120266263058,16817218992,3079104274852120,131,1902⟩,
 ⟨[s0,s62,s63,s64,s65,s66,s67],2,54,6,10,0,1,2859311733876481,17825877744,2949680035853432,131,1902⟩,
 ⟨[s61,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,4,5169601436383485,27779597184,5280596407350739,120,1745⟩,
 ⟨[s0,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,0,1,5060792903996908,33871296448,5151177251392563,120,1745⟩,
 ⟨[s0,s70],3,25,6,10,0,1,9813506691510759,22677313234,9894035980945108,659,11228⟩,
 ⟨[s0,s71],3,26,6,10,0,1,4635611894869523,10016617376,4717117171402118,659,11328⟩,
 ⟨[s0,s71],3,27,6,10,0,1,4763912607946817,10172258352,4846406687914492,659,11428⟩,
 ⟨[s0,s72,s73,s74,s75,s76,s77],3,28,6,10,0,1,10403140342285221,18727988544,10486631625777192,659,9566⟩,
 ⟨[s0,s78,s79,s80,s81,s82],3,30,6,10,0,1,12905884933605966,26109353940,12991360894051541,463,7209⟩,
 ⟨[s83,s84,s85,s86,s87,s88],3,31,6,10,1,4,13412567716475552,68055783392,13760409677347571,363,4882⟩,
 ⟨[s0,s84,s85,s86,s87,s88,s89],3,31,6,10,0,1,10940872859257396,29915739885,11027341273883020,363,4641⟩,
 ⟨[s90,s91,s92,s93,s94,s95,s96],3,32,6,10,1,4,12799520503172687,83597033477,13108895316202324,308,4009⟩,
 ⟨[s0,s91,s92,s93,s94,s95,s96],3,32,6,10,0,1,8351227992002212,26025473656,8438681164155711,308,4009⟩,
 ⟨[s97,s98,s99,s100,s101,s102],3,34,6,10,1,4,9146525042311184,45266893624,9446122066031886,308,3700⟩,
 ⟨[s0,s98,s99,s100,s101,s102],3,34,6,10,0,1,5165305076524056,15307068448,5254724825860555,308,3700⟩
]
theorem nBatch_66_ok : nBatch_66.all NormalEntry.ok = true := by decide +kernel
def nBatch_67 : List NormalEntry := [
 ⟨[s103,s104,s105,s106,s107,s108],3,39,6,10,1,4,6278997621177483,34624927620,6524265903705985,231,3094⟩,
 ⟨[s0,s104,s105,s106,s107,s108],3,39,6,10,0,1,3996329256977555,15022805160,4090691961021286,231,3094⟩,
 ⟨[s109,s110,s111,s112,s113,s114],3,42,6,10,0,1,3104906238362508,20407997184,3258069040988525,165,2029⟩,
 ⟨[s109,s110,s111,s112,s113,s114,s115],3,42,6,10,0,1,3555852454057077,23120530644,3709017969216554,155,1942⟩,
 ⟨[s0,s110,s111,s112,s113,s114,s115],3,42,6,10,0,1,2994314385210205,16738992912,3091644748824000,155,1942⟩,
 ⟨[s109,s110,s111,s112,s113,s114,s115,s116],3,42,6,10,0,1,4500279457381173,30197775780,4653452049785786,149,1900⟩,
 ⟨[s0,s110,s111,s112,s113,s114,s115,s116],3,42,6,10,0,1,3938741388534301,22637598570,4036077650753754,149,1900⟩,
 ⟨[s117,s118,s119,s120,s121,s122,s123],3,44,6,10,1,2,3160107853858795,21025341092,3304972172198994,155,1799⟩,
 ⟨[s0,s118,s119,s120,s121,s122,s123],3,44,6,10,0,1,2750026574132887,17251804384,2849334746146362,155,1799⟩,
 ⟨[s117,s118,s119,s120,s121,s122,s123,s124,s125],3,44,6,10,1,2,5406204946917696,38377161738,5551086617078541,141,1670⟩,
 ⟨[s0,s118,s119,s120,s121,s122,s123,s124,s125],3,44,6,10,0,1,4996123667191789,34048765288,5095448636166168,141,1670⟩,
 ⟨[s126,s127,s128,s129,s130,s131],3,48,6,10,1,2,2943893115014803,19393788960,3094146489083454,165,1945⟩,
 ⟨[s126,s127,s128,s129,s130,s131,s132],3,48,6,10,1,2,3383790998258032,21642201360,3534046620739083,155,1839⟩,
 ⟨[s0,s127,s128,s129,s130,s131,s132],3,48,6,10,0,1,2980005988809249,18277427328,3083269777622084,155,1839⟩,
 ⟨[s126,s127,s128,s129,s130,s131,s132,s133,s134],3,48,6,10,1,2,5734250979367607,37297314582,5884522256961880,141,1696⟩,
 ⟨[s0,s127,s128,s129,s130,s131,s132,s133,s134],3,48,6,10,0,1,5330465969918824,34914692304,5433746395996635,141,1696⟩,
 ⟨[s135,s136,s137,s138,s139,s140],3,52,6,10,0,1,2796897763226563,15708689632,2916827499597860,165,1978⟩,
 ⟨[s135,s136,s137,s138,s139,s140,s141],3,52,6,10,0,1,3276791314358624,17666355212,3396723008395501,155,1867⟩,
 ⟨[s0,s136,s137,s138,s139,s140,s141],3,52,6,10,0,1,3199577013581367,19303050272,3306796419193562,155,1867⟩,
 ⟨[s135,s136,s137,s138,s139,s140,s141,s142,s143],3,52,6,10,0,1,5693137811360932,28997726039,5813080836768636,141,1714⟩,
 ⟨[s0,s136,s137,s138,s139,s140,s141,s142,s143],3,52,6,10,0,1,5615923510583674,35479475924,5723159092621521,141,1714⟩,
 ⟨[s0,s144,s145,s146,s147,s148],4,19,6,10,0,1,6544402492163335,20384504369,6637675374624739,267,5199⟩,
 ⟨[s149,s150,s151,s152,s153,s154,s155],4,25,8,10,1,2,13188477748603359,113810870017,13552486389361790,237,4223⟩,
 ⟨[s0,s150,s151,s152,s153,s154,s155],4,25,6,10,0,1,8413238214565468,30653981664,8512478821745999,237,4223⟩,
 ⟨[s156,s157,s158,s159,s160,s161],4,30,8,10,1,2,6533636819053832,37000793700,6796543334636035,264,3197⟩,
 ⟨[s0,s157,s158,s159,s160,s161],4,30,6,10,0,1,4190585303677567,14923669200,4294774726580494,264,3197⟩,
 ⟨[s0,s157,s158,s159,s160,s161,s162],4,30,6,10,0,1,5704265622700531,22220936614,5808462342870872,237,3015⟩,
 ⟨[s163,s164,s165,s166,s167,s168],4,33,6,10,1,4,4044666424239847,26487858528,4244983578798633,190,2351⟩,
 ⟨[s0,s164,s165,s166,s167,s168],4,33,6,10,0,1,2936595559685879,14418118368,3043763204658890,190,2351⟩,
 ⟨[s0,s164,s165,s166,s167,s168,s169],4,33,6,10,0,1,3590308330971340,16976129185,3697478533955168,179,2274⟩,
 ⟨[s163,s164,s165,s166,s167,s168],4,36,6,10,1,4,4361620065008463,27665640576,4568650122660911,190,2427⟩,
 ⟨[s0,s164,s165,s166,s167,s168],4,36,6,10,0,1,3177396067640266,15005225856,3287543027341681,190,2427⟩
]
theorem nBatch_67_ok : nBatch_67.all NormalEntry.ok = true := by decide +kernel
def nBatch_68 : List NormalEntry := [
 ⟨[s163,s164,s165,s166,s167,s168],4,37,6,10,1,4,4469115744540210,28058234592,4678383436557212,190,2453⟩,
 ⟨[s170,s171,s172,s173,s174,s175,s176],4,43,6,10,1,2,3848234588978996,27558481126,4021999950609452,179,1847⟩,
 ⟨[s0,s171,s172,s173,s174,s175,s176],4,43,6,10,0,1,3258188491243144,18985382648,3375289795550155,179,1847⟩,
 ⟨[s170,s171,s172,s173,s174,s175,s176,s177,s178],4,43,6,10,1,2,6630651648047803,55140140339,6804444591337472,163,1718⟩,
 ⟨[s0,s171,s172,s173,s174,s175,s176,s177,s178],4,43,6,10,0,1,6040605550311951,38308198633,6157726177434947,163,1718⟩,
 ⟨[s179,s180,s181,s182,s183,s184,s185],4,50,6,10,0,1,3652898224433926,19216714200,3785379199032910,179,1859⟩,
 ⟨[s0,s180,s181,s182,s183,s184,s185],4,50,6,10,0,1,3574691690499905,20780222800,3698745154095872,179,1859⟩,
 ⟨[s179,s180,s181,s182,s183,s184,s185,s186,s187],4,50,6,10,0,1,6386417819721282,32384187222,6518911961793288,163,1709⟩,
 ⟨[s0,s180,s181,s182,s183,s184,s185,s186,s187],4,50,6,10,0,1,6308211285787260,37909693498,6432281878853925,163,1709⟩,
 ⟨[s188,s30,s31,s32,s33,s34],5,12,8,10,1,2,4099137331788722,31679367840,4368091862593065,216,2593⟩,
 ⟨[s0,s30,s31,s32,s33,s34,s35,s36],5,12,1,1,0,1,4852791138081314,32545245268,4957773759545281,196,2411⟩,
 ⟨[s189,s190,s191,s192,s193,s194],5,16,8,10,1,2,3712751792666762,28679339808,3950202959559141,216,2352⟩,
 ⟨[s0,s190,s191,s192,s193,s194,s195,s196],5,16,8,10,0,1,4563593678611892,30080842808,4672562518152759,196,2183⟩,
 ⟨[s189,s190,s191,s192,s193,s194],5,24,8,10,1,2,4597540139130282,31727879712,4848187688960365,216,2555⟩,
 ⟨[s0,s190,s191,s192,s193,s194],5,24,8,10,0,1,3143289422093692,14646779904,3260220192530375,216,2555⟩,
 ⟨[s197,s198,s199,s200,s201,s202,s203],5,29,6,10,1,4,3635690555711054,24678693059,3810669670753785,203,1860⟩,
 ⟨[s0,s198,s199,s200,s201,s202,s203],5,29,8,10,0,1,3100583827106377,17385686344,3222503189548700,203,1860⟩,
 ⟨[s0,s198,s199,s200,s201,s202,s203,s204],5,29,8,10,0,1,4287701567180059,25567629948,4409629111565986,196,1803⟩,
 ⟨[s205,s206,s207,s208,s209,s210,s211],5,34,6,10,1,4,3451614314939635,21986770450,3606519483420770,203,1760⟩,
 ⟨[s0,s206,s207,s208,s209,s210,s211],5,34,6,10,0,1,3152720620517851,18667715024,3279627118088054,203,1760⟩,
 ⟨[s0,s206,s207,s208,s209,s210,s211,s212],5,34,6,10,0,1,4165710565664707,24005849414,4292622401369300,196,1703⟩,
 ⟨[s213,s214,s215,s216,s217,s218,s219],5,42,6,10,0,1,3712692617321908,20899943532,3859301858818049,203,1792⟩,
 ⟨[s0,s220,s221,s8],5,42,6,10,0,1,5937458024239441,18960862416,6072342179915756,119,1420⟩,
 ⟨[s222,s223,s224,s225,s226,s227,s228],6,24,8,10,1,2,3827472790207529,24732959592,4014313602165199,227,1881⟩,
 ⟨[s0,s223,s224,s225,s226,s227,s228],6,24,8,10,0,1,3344255984000799,18093641664,3479889280964126,227,1881⟩,
 ⟨[s0,s229,s230,s231,s232,s233],2,68,6,10,0,1,3219752866038681,17287737728,3323902039212920,140,2339⟩,
 ⟨[s0,s229,s230,s231,s232,s233,s234,s235,s236],2,68,6,10,0,1,7083800382199982,40714292608,7187972981929101,120,2020⟩,
 ⟨[s0,s237,s238,s239,s240,s241],3,66,6,10,0,1,3594448775208010,18886316736,3715508833204125,165,2290⟩,
 ⟨[s0,s237,s238,s239,s240,s241,s242,s243,s244],3,66,6,10,0,1,7678547173905819,41954551728,7799630300136926,141,1978⟩,
 ⟨[s245,s246,s247,s248,s249,s250],4,62,6,10,0,1,3972340448265277,18280615360,4115167197211305,190,2190⟩,
 ⟨[s245,s246,s247,s248,s249,s250,s251],4,62,6,10,0,1,4562997611304468,20346111260,4705826425746396,179,2066⟩,
 ⟨[s0,s246,s247,s248,s249,s250,s251],4,62,6,10,0,1,4520730804969213,23857091632,4656702255917676,179,2066⟩
]
theorem nBatch_68_ok : nBatch_68.all NormalEntry.ok = true := by decide +kernel
def nBatch_69 : List NormalEntry := [
 ⟨[s245,s246,s247,s248,s249,s250,s251,s252,s253],4,62,6,10,0,1,7906144396049983,31395796160,8048984260176811,163,1891⟩,
 ⟨[s0,s246,s247,s248,s249,s250,s251,s252,s253],4,62,6,10,0,1,7863877589714727,42103919704,7999867287491262,163,1891⟩,
 ⟨[s0,s254,s255,s256,s257,s258,s259],5,51,6,10,0,1,4093167664814785,23026612536,4237030421819780,203,1860⟩,
 ⟨[s0,s220,s221,s8],5,51,6,10,0,1,7143211495786741,20891778648,7287072117957848,119,1547⟩,
 ⟨[s0,s260,s261,s262,s263,s264,s265],6,32,6,10,0,1,3330746525044147,20144887552,3474393329515026,227,1656⟩,
 ⟨[s0,s260,s261,s262,s263,s264,s265,s266,s267],6,32,6,10,0,1,6105126153772183,40117524928,6248792930880438,207,1530⟩,
 ⟨[s268,s269,s270,s271,s272,s273,s274,s275,s276],7,8,8,10,1,2,3335255474609128,38828687956,3486429572149303,228,1211⟩,
 ⟨[s0,s269,s270,s271,s272,s273,s274,s275,s276],7,8,8,10,1,2,3217228359599463,35610542464,3355487157999258,228,1211⟩,
 ⟨[s0,s14,s5],2,44,6,10,0,1,7654693553991978,26342592164,7735226508870989,40,741⟩,
 ⟨[s0,s14,s5],2,48,6,10,0,1,8432112530596445,28121365312,8516584809773548,40,771⟩,
 ⟨[s0,s14,s5],2,51,6,10,0,1,9031881495306965,29455445173,9119308267707637,40,793⟩,
 ⟨[s0,s5],3,25,6,10,0,1,12125874427768899,21281463479,12206402321353493,47,602⟩,
 ⟨[s0,s5],3,26,6,10,0,1,12560872721606194,21726156766,12642389707678179,47,610⟩,
 ⟨[s0,s5],3,27,6,10,0,1,13000146607109681,22170850053,13082652685669057,47,617⟩,
 ⟨[s0,s5],3,28,6,10,0,1,13443696878503855,22615543340,13527192049550622,47,624⟩,
 ⟨[s0,s5],3,30,6,10,0,1,14343622618814157,23504929914,14429095974835706,47,639⟩,
 ⟨[s0,s5],3,31,6,10,0,1,14799999687151642,23949623201,14886462135660582,47,646⟩,
 ⟨[s0,s5],3,32,6,10,0,1,15260651541958457,24394316488,15348103082954788,47,654⟩,
 ⟨[s0,s5],3,34,6,10,0,1,16194782026570663,25283703062,16284211752541776,47,668⟩,
 ⟨[s0,s5],3,39,6,10,0,1,18604932801404575,27507169497,18699307989812643,47,705⟩,
 ⟨[s0,s14,s5],3,42,6,10,0,1,9618196716457972,28841249358,9715539182328213,47,727⟩,
 ⟨[s0,s14,s5],3,44,6,10,0,1,10071623364744691,29730635932,10170944015589714,47,741⟩,
 ⟨[s0,s14,s5],3,48,6,10,0,1,10997569207152557,31509409080,11100846227947144,47,771⟩,
 ⟨[s0,s14,s5],3,52,6,10,0,1,11948970302379761,33288182228,12056203693123912,47,800⟩,
 ⟨[s0,s14,s5],5,29,6,10,0,1,10545950773051612,29836324163,10667882586131754,62,632⟩,
 ⟨[s0,s14,s5],2,68,6,10,0,1,12701040451905730,37015231052,12805209352573293,40,917⟩,
 ⟨[s0,s14,s5],3,66,6,10,0,1,15479337630591415,39513888246,15600418316159040,47,903⟩,
 ⟨[s0,s14,s5],4,62,6,10,0,1,17524142307626271,41123158866,17660131024641968,54,873⟩,
 ⟨[s0,s14,s5],5,51,6,10,0,1,17062436758629680,39619576477,17206316108598616,62,793⟩,
 ⟨[s0,s14,s5],6,32,6,10,0,1,13360572589140333,34558447792,13504233807171452,69,654⟩,
 ⟨[s0,s14,s5],7,8,6,10,0,1,7204374537742409,27273852672,7342624999452412,76,478⟩,
 ⟨[s0,s14,s4],2,44,6,10,0,1,7654693553991978,26342592164,7735226508870989,40,741⟩
]
theorem nBatch_69_ok : nBatch_69.all NormalEntry.ok = true := by decide +kernel
def nBatch_70 : List NormalEntry := [
 ⟨[s0,s14,s4],2,48,6,10,0,1,8432112530596445,28121365312,8516584809773548,40,771⟩,
 ⟨[s0,s14,s4],2,51,6,10,0,1,9031881495306965,29455445173,9119308267707637,40,793⟩,
 ⟨[s0,s4],3,26,6,10,0,1,12560872721606194,21726156766,12642389707678179,47,610⟩,
 ⟨[s0,s4],3,30,6,10,0,1,14343622618814157,23504929914,14429095974835706,47,639⟩,
 ⟨[s0,s4],3,31,6,10,0,1,14799999687151642,23949623201,14886462135660582,47,646⟩,
 ⟨[s0,s4],3,32,6,10,0,1,15260651541958457,24394316488,15348103082954788,47,654⟩,
 ⟨[s0,s4],3,34,6,10,0,1,16194782026570663,25283703062,16284211752541776,47,668⟩,
 ⟨[s0,s4],3,39,6,10,0,1,18604932801404575,27507169497,18699307989812643,47,705⟩,
 ⟨[s0,s14,s4],3,42,6,10,0,1,9618196716457972,28841249358,9715539182328213,47,727⟩,
 ⟨[s0,s14,s4],3,44,6,10,0,1,10071623364744691,29730635932,10170944015589714,47,741⟩,
 ⟨[s0,s14,s4],3,48,6,10,0,1,10997569207152557,31509409080,11100846227947144,47,771⟩,
 ⟨[s0,s14,s4],3,52,6,10,0,1,11948970302379761,33288182228,12056203693123912,47,800⟩,
 ⟨[s0,s14,s4],5,29,6,10,0,1,10545950773051612,29836324163,10667882586131754,62,632⟩,
 ⟨[s0,s14,s4],2,68,6,10,0,1,12701040451905730,37015231052,12805209352573293,40,917⟩,
 ⟨[s0,s14,s4],3,66,6,10,0,1,15479337630591415,39513888246,15600418316159040,47,903⟩,
 ⟨[s0,s14,s4],4,62,6,10,0,1,17524142307626271,41123158866,17660131024641968,54,873⟩,
 ⟨[s0,s14,s4],5,51,6,10,0,1,17062436758629680,39619576477,17206316108598616,62,793⟩,
 ⟨[s0,s14,s4],6,32,6,10,0,1,13360572589140333,34558447792,13504233807171452,69,654⟩,
 ⟨[s0,s14,s4],7,8,6,10,0,1,7204374537742409,27273852672,7342624999452412,76,478⟩,
 ⟨[s9,s10,s30,s31,s32,s33,s34,s35,s36],5,9,8,10,1,2,4155495773675931,37379724316,4278592103592051,196,2342⟩,
 ⟨[s9,s10,s38,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,2,3757302181434538,45732292892,3901801287212575,207,1455⟩,
 ⟨[s9,s10,s47,s48,s49,s50,s51],2,41,6,10,1,2,4442676675904434,19776722870,4534826068561053,217,4418⟩,
 ⟨[s9,s10,s14],2,44,6,10,1,2,2277328503526426,12732223080,2372916204018743,130,3990⟩,
 ⟨[s9,s10,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,2745784028201590,20425338090,2849418577258389,131,1874⟩,
 ⟨[s9,s10,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,4859014755365142,39826948360,4962668706032211,120,1725⟩,
 ⟨[s9,s10,s62,s63,s64,s65,s66,s67],2,54,6,10,1,2,2923494707921468,21343303860,3030575527279525,131,1902⟩,
 ⟨[s9,s10,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,2,5124975878041895,40725498760,5232076079594852,120,1745⟩,
 ⟨[s9,s10],3,30,6,10,1,2,2338010232941582,12210499500,2440168510204912,256,4693⟩,
 ⟨[s9,s10],3,31,6,10,1,2,2394286372955382,12376520150,2497597528430726,256,4732⟩,
 ⟨[s9,s10,s91,s92,s93,s94,s95,s96],3,32,6,10,1,2,6865450786572793,31264244026,6969933541963377,256,4009⟩,
 ⟨[s9,s10,s98,s99,s100,s101,s102],3,34,6,10,1,2,4018270903247334,18383518120,4125046202294740,256,3700⟩,
 ⟨[s9,s10,s104,s105,s106,s107,s108],3,39,6,10,1,2,3478205514609889,18016611150,3590744007707145,231,3094⟩
]
theorem nBatch_70_ok : nBatch_70.all NormalEntry.ok = true := by decide +kernel
def nBatch_71 : List NormalEntry := [
 ⟨[s9,s10,s110,s111,s112,s113,s114,s115],3,42,6,10,1,2,2885426379059380,20081400780,3001425073520358,155,1942⟩,
 ⟨[s9,s10,s110,s111,s112,s113,s114,s115,s116],3,42,6,10,1,2,3829853382383475,27196163694,3945859191607367,149,1900⟩,
 ⟨[s9,s10,s118,s119,s120,s121,s122,s123],3,44,6,10,1,2,2826444473824543,20693377960,2944749204645429,155,1799⟩,
 ⟨[s9,s10,s118,s119,s120,s121,s122,s123,s124,s125],3,44,6,10,1,2,5072541566883444,40935126164,5190866539452534,141,1670⟩,
 ⟨[s9,s10,s127,s128,s129,s130,s131,s132],3,48,6,10,1,2,3065341817005704,21917332320,3188258620546406,155,1839⟩,
 ⟨[s9,s10,s14,s277],3,48,6,10,1,2,8467769417338793,37286297826,8590701589845001,116,1538⟩,
 ⟨[s9,s10],4,19,6,10,1,2,2311884207350374,12794232350,2423965768093539,295,4264⟩,
 ⟨[s9,s10,s150,s151,s152,s153,s154,s155],4,25,6,10,1,2,7040001506479383,36848714710,7159048963330300,237,4223⟩,
 ⟨[s9,s10,s157,s158,s159,s160,s161],4,30,6,10,1,2,3684642224255173,17937325500,3809455637738040,264,3197⟩,
 ⟨[s9,s10,s157,s158,s159,s160,s161,s162],4,30,6,10,1,2,5198322543278136,26712050620,5323144731486123,237,3015⟩,
 ⟨[s9,s10,s164,s165,s166,s167,s168],4,33,6,10,1,2,2766449384645237,17311489920,2894733093105220,190,2351⟩,
 ⟨[s9,s10,s164,s165,s166,s167,s168,s169],4,33,6,10,1,2,3420162155930698,20402088814,3548448954989575,179,2274⟩,
 ⟨[s9,s10,s164,s165,s166,s167,s168],4,36,6,10,1,2,2976624679050272,18008912640,3108380005745671,190,2427⟩,
 ⟨[s9,s10,s171,s172,s173,s174,s175,s176],4,43,6,10,1,2,3341759836040634,22797349370,3481618766402387,179,1847⟩,
 ⟨[s9,s10,s171,s172,s173,s174,s175,s176,s177,s178],4,43,6,10,1,2,6124176895109440,46071532244,6264059099654067,163,1718⟩,
 ⟨[s9,s10,s30,s31,s32,s33,s34,s35,s36],5,12,8,10,1,2,4699032218732810,39270707038,4825614144682952,196,2411⟩,
 ⟨[s9,s10,s190,s191,s192,s193,s194,s195,s196],5,16,8,10,1,2,4481082982243697,36267117190,4612306844672391,196,2183⟩,
 ⟨[s9,s10,s190,s191,s192,s193,s194],5,24,6,10,1,2,2992723037131226,17629181760,3133218141761290,216,2555⟩,
 ⟨[s9,s10,s198,s199,s200,s201,s202,s203],5,29,6,10,1,2,3155191508245832,20923469110,3301496082248746,203,1860⟩,
 ⟨[s9,s10,s198,s199,s200,s201,s202,s203,s204],5,29,6,10,1,2,4342309248319513,30779667534,4488623678520851,196,1803⟩,
 ⟨[s9,s10,s206,s207,s208,s209,s210,s211],5,34,6,10,1,2,3249336632800247,22453412060,3401448911831611,203,1760⟩,
 ⟨[s9,s10,s206,s207,s208,s209,s210,s211,s212],5,34,6,10,1,2,4262326577947104,28897273078,4414445300839486,196,1703⟩,
 ⟨[s9,s10,s220,s221,s8],5,42,6,10,1,2,4814473820940303,22772184540,4975876298880947,119,1420⟩,
 ⟨[s9,s10,s223,s224,s225,s226,s227,s228],6,24,6,10,1,2,3404207060610303,21803486160,3567330180461096,227,1881⟩,
 ⟨[s278,s229,s230,s231,s232,s233],2,66,6,10,0,1,3237355533219085,17048869056,3365990545590359,140,2289⟩,
 ⟨[s9,s10,s229,s230,s231,s232,s233],2,66,6,10,1,2,3131045760624266,20163219840,3251906809240255,140,2289⟩,
 ⟨[s278,s229,s230,s231,s232,s233,s234,s235,s236],2,66,6,10,0,1,6909010949624381,30733923336,7037659647049935,120,1977⟩,
 ⟨[s9,s10,s229,s230,s231,s232,s233,s234,s235,s236],2,66,6,10,1,2,6802701177029562,47677453464,6923589739879175,120,1977⟩,
 ⟨[s279,s237,s238,s239,s240,s241],3,64,6,10,0,1,3552576533930318,17680526656,3688418227108449,165,2240⟩,
 ⟨[s9,s10,s237,s238,s239,s240,s241],3,64,6,10,1,2,3538927894146699,22108231360,3680288283648265,165,2240⟩,
 ⟨[s279,s237,s238,s239,s240,s241,s242,s243,s244],3,64,6,10,0,1,7429370514479253,31116003824,7565225643134552,141,1934⟩,
 ⟨[s9,s10,s237,s238,s239,s240,s241,s242,s243,s244],3,64,6,10,1,2,7415721874695634,49188243728,7557109344209568,141,1934⟩
]
theorem nBatch_71_ok : nBatch_71.all NormalEntry.ok = true := by decide +kernel
def nBatch_72 : List NormalEntry := [
 ⟨[s280,s254,s255,s256,s257,s258,s259],5,49,6,10,0,1,3911302525058922,19321107867,4049755974156685,203,1813⟩,
 ⟨[s280,s254,s255,s256,s257,s258,s259,s281,s282],5,49,6,10,0,1,6791650727987916,31065929154,6930115921906966,185,1663⟩,
 ⟨[s9,s10,s220,s221,s8],5,49,6,10,1,2,5544111522470191,24559248630,5713644432594625,119,1518⟩,
 ⟨[s283,s260,s261,s262,s263,s264,s265],6,31,6,10,0,1,3379893524765206,20146199813,3529979325352848,227,1632⟩,
 ⟨[s283,s260,s261,s262,s263,s264,s265,s266,s267],6,31,6,10,0,1,6058725169508206,39457189382,6208830281085417,207,1509⟩,
 ⟨[s9,s10,s14,s5],2,44,6,10,1,2,5578408748904358,31562689924,5674015279863519,40,741⟩,
 ⟨[s9,s10,s14,s5],2,48,6,10,1,2,6146822643277552,33686012068,6247025100672841,40,771⟩,
 ⟨[s9,s10,s14,s5],2,51,6,10,1,2,6585572072722596,35278503676,6689221474944981,40,793⟩,
 ⟨[s9,s10,s5],3,30,6,10,1,2,6108383040582555,28234135590,6210557341481975,47,639⟩,
 ⟨[s9,s10,s5],3,31,6,10,1,2,6298023756544714,28764966126,6401351300466034,47,646⟩,
 ⟨[s9,s10,s5],3,32,6,10,1,2,6489390536075536,29295796662,6593871323018756,47,654⟩,
 ⟨[s9,s10,s14,s5],3,44,6,10,1,2,7274933971091543,35665763094,7393253674297563,47,741⟩,
 ⟨[s9,s10,s14,s5],3,48,6,10,1,2,7948761897271342,37789085238,8071694572564962,47,771⟩,
 ⟨[s9,s10,s5],4,30,6,10,1,2,7650071246694654,32337208760,7774899060060781,54,639⟩,
 ⟨[s9,s10,s7,s5],4,43,6,10,1,2,6884459076737050,39238005728,7024334447755161,54,734⟩,
 ⟨[s9,s10,s3,s5],4,50,6,10,1,2,7387397290183162,42953819480,7535375192244649,54,785⟩,
 ⟨[s9,s10,s5],5,16,6,10,1,2,5830756939465657,29008654426,5961973543431587,62,536⟩,
 ⟨[s9,s10,s11,s5],5,29,6,10,1,2,6276521183512218,35909451394,6422840743497416,62,632⟩,
 ⟨[s9,s10,s11,s5],5,34,6,10,1,2,7145677867443860,38563604074,7297806256667238,62,668⟩,
 ⟨[s9,s10,s8,s5],5,42,6,10,1,2,7518448344679196,42810248362,7679870860683662,62,727⟩,
 ⟨[s9,s10,s14,s5],7,2,8,10,1,2,3705992311053864,29783173262,3866012578965696,76,434⟩,
 ⟨[s9,s10,s14,s5],2,66,6,10,1,2,8939255451372320,43240961716,9060139577730185,40,903⟩,
 ⟨[s9,s10,s14,s5],3,64,6,10,1,2,10833625012941542,46282373814,10975009576585562,47,888⟩,
 ⟨[s9,s10,s3,s5],4,62,6,10,1,2,9400466058197420,49323785912,9562334013476123,54,873⟩,
 ⟨[s9,s10,s8,s5],5,49,6,10,1,2,8714897929372187,46526062114,8884452806310105,62,778⟩,
 ⟨[s9,s10,s14,s5],6,31,6,10,1,2,9277696260501261,41074185636,9448997126061306,69,646⟩,
 ⟨[s9,s10,s14,s5],7,8,6,10,1,2,5054671110564928,32968156478,5221713110516992,76,478⟩,
 ⟨[s9,s10,s14,s4],2,44,6,10,1,2,5578408748904358,31562689924,5674015279863519,40,741⟩,
 ⟨[s9,s10,s14,s4],2,48,6,10,1,2,6146822643277552,33686012068,6247025100672841,40,771⟩,
 ⟨[s9,s10,s14,s4],2,51,6,10,1,2,6585572072722596,35278503676,6689221474944981,40,793⟩,
 ⟨[s9,s10,s4],3,30,6,10,1,2,6108383040582555,28234135590,6210557341481975,47,639⟩,
 ⟨[s9,s10,s4],3,31,6,10,1,2,6298023756544714,28764966126,6401351300466034,47,646⟩
]
theorem nBatch_72_ok : nBatch_72.all NormalEntry.ok = true := by decide +kernel
def nBatch_73 : List NormalEntry := [
 ⟨[s9,s10,s4],3,32,6,10,1,2,6489390536075536,29295796662,6593871323018756,47,654⟩,
 ⟨[s9,s10,s14,s4],3,44,6,10,1,2,7274933971091543,35665763094,7393253674297563,47,741⟩,
 ⟨[s9,s10,s14,s4],3,48,6,10,1,2,7948761897271342,37789085238,8071694572564962,47,771⟩,
 ⟨[s9,s10,s4],4,30,6,10,1,2,7650071246694654,32337208760,7774899060060781,54,639⟩,
 ⟨[s9,s10,s7,s4],4,43,6,10,1,2,6884459076737050,39238005728,7024334447755161,54,734⟩,
 ⟨[s9,s10,s3,s4],4,50,6,10,1,2,7387397290183162,42953819480,7535375192244649,54,785⟩,
 ⟨[s9,s10,s4],5,16,6,10,1,2,5830756939465657,29008654426,5961973543431587,62,536⟩,
 ⟨[s9,s10,s11,s4],5,29,6,10,1,2,6276521183512218,35909451394,6422840743497416,62,632⟩,
 ⟨[s9,s10,s11,s4],5,34,6,10,1,2,7145677867443860,38563604074,7297806256667238,62,668⟩,
 ⟨[s9,s10,s8,s4],5,42,6,10,1,2,7518448344679196,42810248362,7679870860683662,62,727⟩,
 ⟨[s9,s10,s14,s4],7,2,8,10,1,2,3705992311053864,29783173262,3866012578965696,76,434⟩,
 ⟨[s9,s10,s14,s4],2,66,6,10,1,2,8939255451372320,43240961716,9060139577730185,40,903⟩,
 ⟨[s9,s10,s14,s4],3,64,6,10,1,2,10833625012941542,46282373814,10975009576585562,47,888⟩,
 ⟨[s9,s10,s3,s4],4,62,6,10,1,2,9400466058197420,49323785912,9562334013476123,54,873⟩,
 ⟨[s9,s10,s8,s4],5,49,6,10,1,2,8714897929372187,46526062114,8884452806310105,62,778⟩,
 ⟨[s9,s10,s14,s4],6,31,6,10,1,2,9277696260501261,41074185636,9448997126061306,69,646⟩,
 ⟨[s9,s10,s14,s4],7,8,6,10,1,2,5054671110564928,32968156478,5221713110516992,76,478⟩,
 ⟨[s0,s10],2,15,8,10,1,2,929356974671370,6092411400,981322474313773,217,4108⟩,
 ⟨[s0,s10],2,24,8,10,1,2,1291421678401901,7359877440,1352247922941468,217,4459⟩,
 ⟨[s0,s10],3,15,8,10,1,2,1432336349143701,8082395400,1502964565719176,256,4108⟩,
 ⟨[s0,s10],3,19,8,10,1,2,1631817079281682,8645713640,1706400450351813,256,4264⟩,
 ⟨[s0,s10],4,14,8,10,1,2,1875804879545419,9931549840,1964102763017434,295,4069⟩,
 ⟨[s0,s10],4,15,8,10,1,2,1935315814468692,10072379400,2024606747977239,295,4108⟩,
 ⟨[s0,s10,s30,s31,s32,s33,s34,s35,s36],5,9,8,10,1,2,4022387083975492,30954268441,4124376602603112,196,2342⟩,
 ⟨[s0,s10,s38,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,2,3599580611327035,37843575016,3719210745700386,207,1455⟩,
 ⟨[s0,s10],2,30,8,10,1,2,1544713780198617,8204854800,1611447188002960,217,4693⟩,
 ⟨[s0,s10],2,35,8,10,1,2,1763072447809677,8909002600,1834728491668000,217,4888⟩,
 ⟨[s0,s10,s47,s48,s49,s50,s51],2,41,8,10,1,2,4313033556401068,16483669448,4390603493213655,217,4418⟩,
 ⟨[s0,s10,s14],2,44,8,10,1,2,2139626821375883,10678014432,2220144111677162,130,3990⟩,
 ⟨[s0,s10,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,2588866247734850,17056660536,2676280621350885,131,1874⟩,
 ⟨[s0,s10,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,4702096974898403,33133825207,4789527425679109,120,1725⟩,
 ⟨[s0,s10,s62,s63,s64,s65,s66,s67],2,54,6,10,1,2,2757939655862061,17825877744,2848307957839012,131,1902⟩
]
theorem nBatch_73_ok : nBatch_73.all NormalEntry.ok = true := by decide +kernel
def nBatch_74 : List NormalEntry := [
 ⟨[s0,s10,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,2,4959420825982488,33871296448,5049805173378143,120,1745⟩,
 ⟨[s0,s10],3,23,8,10,1,2,1835534506351087,9209031880,1914073031915874,256,4420⟩,
 ⟨[s0,s10],3,25,8,10,1,2,1938982026686450,9490691000,2019498129498565,256,4498⟩,
 ⟨[s0,s10],3,26,8,10,1,2,1991102931811914,9631520560,2072607823247693,256,4537⟩,
 ⟨[s0,s10],3,27,8,10,1,2,2043488630351914,9772350120,2125982310411357,256,4576⟩,
 ⟨[s0,s10],3,28,8,10,1,2,2096139214071271,9913179680,2179621682754378,256,4615⟩,
 ⟨[s0,s10],3,30,8,10,1,2,2202234578798664,10194838800,2287694624729099,256,4693⟩,
 ⟨[s0,s10],3,31,8,10,1,2,2255679543911050,10335668360,2342128378465149,256,4732⟩,
 ⟨[s0,s10,s91,s92,s93,s94,s95,s96],3,32,8,10,1,2,6723992910137973,26025473656,6811446082291472,256,4009⟩,
 ⟨[s0,s10,s98,s99,s100,s101,s102],3,34,8,10,1,2,3871051311044509,15307068448,3960471060381008,256,3700⟩,
 ⟨[s0,s10,s104,s105,s106,s107,s108],3,39,8,10,1,2,3316233841549507,15022805160,3410596545593238,231,3094⟩,
 ⟨[s0,s10,s110,s111,s112,s113,s114,s115],3,42,8,10,1,2,2714364973770999,16738992912,2811695337384794,155,1942⟩,
 ⟨[s0,s10,s110,s111,s112,s113,s114,s115,s116],3,42,8,10,1,2,3658791977095094,22637598570,3756128239314547,149,1900⟩,
 ⟨[s0,s10,s118,s119,s120,s121,s122,s123],3,44,8,10,1,2,2649026014958953,17251804384,2748334186972428,155,1799⟩,
 ⟨[s0,s10,s118,s119,s120,s121,s122,s123,s124,s125],3,44,8,10,1,2,4895123108017854,34048765288,4994448076992233,141,1670⟩,
 ⟨[s0,s10,s127,s128,s129,s130,s131,s132],3,48,6,10,1,2,2875739857426653,18277427328,2979003646239488,155,1839⟩,
 ⟨[s0,s10,s14,s277],3,48,6,10,1,2,8278167457759741,31039952808,8381444009098056,116,1538⟩,
 ⟨[s0,s10,s136,s137,s138,s139,s140,s141],3,52,6,10,1,2,3092035950936401,19303050272,3199255356548596,155,1867⟩,
 ⟨[s0,s10,s136,s137,s138,s139,s140,s141,s142,s143],3,52,6,10,1,2,5508382447938708,35479475924,5615618029976555,141,1714⟩,
 ⟨[s0,s10],4,19,8,10,1,2,2176007590193547,10635697640,2269270723848222,295,4264⟩,
 ⟨[s0,s10,s150,s151,s152,s153,s154,s155],4,25,8,10,1,2,6885850580264049,30653981664,6985091187444580,237,4223⟩,
 ⟨[s0,s10,s157,s158,s159,s160,s161],4,30,8,10,1,2,3514716182345287,14923669200,3618905605248214,264,3197⟩,
 ⟨[s0,s10,s157,s158,s159,s160,s161,s162],4,30,8,10,1,2,5028396501368250,22220936614,5132593221538591,237,3015⟩,
 ⟨[s0,s10,s164,s165,s166,s167,s168],4,33,8,10,1,2,2586819788829317,14418118368,2693987433802328,190,2351⟩,
 ⟨[s0,s10,s164,s165,s166,s167,s168,s169],4,33,8,10,1,2,3240532560114779,16976129185,3347702763098607,179,2274⟩,
 ⟨[s0,s10,s164,s165,s166,s167,s168],4,36,8,10,1,2,2787112666367230,15005225856,2897259626068645,190,2427⟩,
 ⟨[s0,s10,s14,s6],4,37,8,10,1,2,3913367842422082,16452628288,4024509158732901,158,1649⟩,
 ⟨[s0,s10,s171,s172,s173,s174,s175,s176],4,43,8,10,1,2,3128021987384085,18985382648,3245123291691096,179,1847⟩,
 ⟨[s0,s10,s171,s172,s173,s174,s175,s176,s177,s178],4,43,8,10,1,2,5910439046452891,38308198633,6027559673575887,163,1718⟩,
 ⟨[s0,s10,s180,s181,s182,s183,s184,s185],4,50,6,10,1,2,3454108717125272,20780222800,3578162180721239,179,1859⟩,
 ⟨[s0,s10,s180,s181,s182,s183,s184,s185,s186,s187],4,50,6,10,1,2,6187628312412628,37909693498,6311698905479293,163,1709⟩,
 ⟨[s0,s10,s30,s31,s32,s33,s34,s35,s36],5,12,6,10,1,2,4556316940483610,32545245268,4661299561947577,196,2411⟩
]
theorem nBatch_74_ok : nBatch_74.all NormalEntry.ok = true := by decide +kernel
def nBatch_75 : List NormalEntry := [
 ⟨[s0,s10,s190,s191,s192,s193,s194,s195,s196],5,16,8,10,1,2,4325291463220551,30080842808,4434260302761418,196,2183⟩,
 ⟨[s0,s10,s190,s191,s192,s193,s194],5,24,6,10,1,2,2809811841127024,14646779904,2926742611563707,216,2555⟩,
 ⟨[s0,s10,s198,s199,s200,s201,s202,s203],5,29,6,10,1,2,2954687073502360,17385686344,3076606435944683,203,1860⟩,
 ⟨[s0,s10,s198,s199,s200,s201,s202,s203,s204],5,29,6,10,1,2,4141804813576041,25567629948,4263732357961968,196,1803⟩,
 ⟨[s0,s10,s206,s207,s208,s209,s210,s211],5,34,8,10,1,2,3028368440178695,18667715024,3155274937748898,203,1760⟩,
 ⟨[s0,s10,s206,s207,s208,s209,s210,s211,s212],5,34,8,10,1,2,4041358385325551,24005849414,4168270221030144,196,1703⟩,
 ⟨[s0,s10,s220,s221,s8],5,42,6,10,1,2,4565902997076109,18960862416,4700787152752424,119,1420⟩,
 ⟨[s0,s10,s223,s224,s225,s226,s227,s228],6,24,6,10,1,2,3189400956767173,18093641664,3325034253730500,227,1881⟩,
 ⟨[s0,s10,s229,s230,s231,s232,s233],2,68,6,10,1,2,3051804758948690,17287737728,3155953932122929,140,2339⟩,
 ⟨[s0,s10,s229,s230,s231,s232,s233,s234,s235,s236],2,68,6,10,1,2,6915852275109991,40714292608,7020024874839110,120,2020⟩,
 ⟨[s0,s10,s237,s238,s239,s240,s241],3,66,6,10,1,2,3421536984518362,18886316736,3542597042514477,165,2290⟩,
 ⟨[s0,s10,s237,s238,s239,s240,s241,s242,s243,s244],3,66,6,10,1,2,7505635383216171,41954551728,7626718509447278,141,1978⟩,
 ⟨[s0,s10,s246,s247,s248,s249,s250,s251],4,64,6,10,1,2,4537883455254095,24369903104,4675841237427974,179,2114⟩,
 ⟨[s0,s10,s246,s247,s248,s249,s250,s251,s252,s253],4,64,6,10,1,2,8047286789576528,43168674176,8185263370521479,163,1935⟩,
 ⟨[s0,s10,s220,s221,s8],5,54,6,10,1,2,5786867662237565,21535417392,5933720439906936,119,1589⟩,
 ⟨[s0,s10,s260,s261,s262,s263,s264,s265],6,34,6,10,1,2,3397156299308699,20657699024,3542806480656466,227,1704⟩,
 ⟨[s0,s10,s260,s261,s262,s263,s264,s265,s266,s267],6,34,6,10,1,2,6366113859431658,41311467704,6511784694548105,207,1574⟩,
 ⟨[s0,s10,s269,s270,s271,s272,s273,s274,s275,s276],7,8,8,10,1,2,3189969865841879,35610542464,3328228664241674,228,1211⟩,
 ⟨[s0,s10,s5],2,15,8,10,1,2,2337302845646132,13446486841,2389275699363976,40,529⟩,
 ⟨[s0,s10,s5],2,24,8,10,1,2,3567887176007790,17448726424,3628723509396341,40,595⟩,
 ⟨[s0,s10,s5],3,15,8,10,1,2,3375249718055292,16834530609,3445886686765976,47,529⟩,
 ⟨[s0,s10,s5],3,19,8,10,1,2,4030335067303814,18613303757,4104928405964062,47,558⟩,
 ⟨[s0,s10,s5],4,14,8,10,1,2,4222385658584251,19777881090,4310693388387516,54,522⟩,
 ⟨[s0,s10,s5],4,15,8,10,1,2,4413196681317114,20222574377,4502497765020638,54,529⟩,
 ⟨[s0,s10,s5],2,30,8,10,1,2,4465069658947168,20116886146,4531814978782857,40,639⟩,
 ⟨[s0,s10,s5],2,35,8,10,1,2,5259651237654282,22340352581,5331320712862586,40,676⟩,
 ⟨[s0,s10,s5],2,41,8,10,1,2,6269464041531483,25008512303,6347042503186925,40,719⟩,
 ⟨[s0,s10,s14,s5],2,44,8,10,1,2,5440707066753816,26342592164,5521240021632827,40,741⟩,
 ⟨[s0,s10,s14,s5],2,48,6,10,1,2,5998363366775061,28121365312,6082835645952164,40,771⟩,
 ⟨[s0,s10,s14,s5],2,51,6,10,1,2,6428654292255856,29455445173,6516081064656528,40,793⟩,
 ⟨[s0,s10,s5],3,23,8,10,1,2,4712724664381111,20392076905,4791274372990923,47,588⟩,
 ⟨[s0,s10,s5],3,25,8,10,1,2,5064158712182870,21281463479,5144686605767464,47,602⟩
]
theorem nBatch_75_ok : nBatch_75.all NormalEntry.ok = true := by decide +kernel
def nBatch_76 : List NormalEntry := [
 ⟨[s0,s10,s5],3,26,8,10,1,2,5242435353524699,21726156766,5323952339596684,47,610⟩,
 ⟨[s0,s10,s5],3,27,8,10,1,2,5422418509287183,22170850053,5504924587846559,47,617⟩,
 ⟨[s0,s10,s5],3,28,8,10,1,2,5604108498536819,22615543340,5687603669583586,47,624⟩,
 ⟨[s0,s10,s5],3,30,8,10,1,2,5972607386439637,23504929914,6058080742461186,47,639⟩,
 ⟨[s0,s10,s5],3,31,8,10,1,2,6159416927500382,23949623201,6245879376009322,47,646⟩,
 ⟨[s0,s10,s5],3,32,8,10,1,2,6347932659640715,24394316488,6435384200637046,47,654⟩,
 ⟨[s0,s10,s5],3,34,8,10,1,2,6730083667183350,25283703062,6819513393154463,47,668⟩,
 ⟨[s0,s10,s5],3,39,8,10,1,2,7715325873554682,27507169497,7809701061962750,47,705⟩,
 ⟨[s0,s10,s14,s5],3,42,8,10,1,2,6774067102293949,28841249358,6871409568164190,47,727⟩,
 ⟨[s0,s10,s14,s5],3,44,8,10,1,2,7097713376788294,29730635932,7197034027633317,47,741⟩,
 ⟨[s0,s10,s14,s5],3,48,6,10,1,2,7759159937692290,31509409080,7862436958486877,47,771⟩,
 ⟨[s0,s10,s5],4,19,8,10,1,2,5193506255943990,22001347525,5286780755248550,54,558⟩,
 ⟨[s0,s10,s5],4,25,8,10,1,2,6415166258719543,24669507247,6514400881425657,54,602⟩,
 ⟨[s0,s10,s5],4,30,8,10,1,2,7480145204784768,26892973682,7584346596992177,54,639⟩,
 ⟨[s0,s10,s5],4,33,8,10,1,2,8139610903495085,28227053543,8246792357403271,54,661⟩,
 ⟨[s0,s10,s7,s5],4,43,8,10,1,2,6671192513633032,32673986413,6788307506543808,54,734⟩,
 ⟨[s0,s10,s3,s5],4,50,6,10,1,2,7149492124147980,35786839422,7273560594360569,54,785⟩,
 ⟨[s0,s10,s5],5,16,6,10,1,2,5674962053699815,24055311432,5783924867709306,62,536⟩,
 ⟨[s0,s10,s11,s5],5,29,6,10,1,2,6076016748768746,29836324163,6197948561848888,62,632⟩,
 ⟨[s0,s10,s11,s5],5,34,6,10,1,2,6927083619975454,32059790598,7054003509621231,62,668⟩,
 ⟨[s0,s10,s8,s5],5,42,6,10,1,2,7269877520815002,35617336894,7404778332965795,62,727⟩,
 ⟨[s0,s10,s14,s5],2,68,6,10,1,2,9064993663981534,37015231052,9169162564649097,40,917⟩,
 ⟨[s0,s10,s14,s5],3,66,6,10,1,2,10965587262659010,39513888246,11086667948226635,47,903⟩,
 ⟨[s0,s10,s3,s5],4,64,6,10,1,2,9462670415498756,42012545440,9600645840314971,54,888⟩,
 ⟨[s0,s10,s8,s5],5,54,6,10,1,2,9306523268803127,40953656338,9453395464711444,62,815⟩,
 ⟨[s0,s10,s14,s5],6,34,6,10,1,2,9717925362483847,35447834366,9863590333966956,69,668⟩,
 ⟨[s0,s10,s14,s5],7,8,6,10,1,2,4873262045385566,27273852672,5011512507095569,76,478⟩,
 ⟨[s0,s10,s4],2,15,8,10,1,2,2337302845646132,13446486841,2389275699363976,40,529⟩,
 ⟨[s0,s10,s4],2,24,8,10,1,2,3567887176007790,17448726424,3628723509396341,40,595⟩,
 ⟨[s0,s10,s4],3,15,8,10,1,2,3375249718055292,16834530609,3445886686765976,47,529⟩,
 ⟨[s0,s10,s4],3,19,8,10,1,2,4030335067303814,18613303757,4104928405964062,47,558⟩,
 ⟨[s0,s10,s4],4,14,8,10,1,2,4222385658584251,19777881090,4310693388387516,54,522⟩
]
theorem nBatch_76_ok : nBatch_76.all NormalEntry.ok = true := by decide +kernel
def nBatch_77 : List NormalEntry := [
 ⟨[s0,s10,s4],4,15,8,10,1,2,4413196681317114,20222574377,4502497765020638,54,529⟩,
 ⟨[s0,s10,s4],2,30,8,10,1,2,4465069658947168,20116886146,4531814978782857,40,639⟩,
 ⟨[s0,s10,s4],2,35,8,10,1,2,5259651237654282,22340352581,5331320712862586,40,676⟩,
 ⟨[s0,s10,s4],2,41,8,10,1,2,6269464041531483,25008512303,6347042503186925,40,719⟩,
 ⟨[s0,s10,s14,s4],2,44,8,10,1,2,5440707066753816,26342592164,5521240021632827,40,741⟩,
 ⟨[s0,s10,s14,s4],2,48,6,10,1,2,5998363366775061,28121365312,6082835645952164,40,771⟩,
 ⟨[s0,s10,s14,s4],2,51,6,10,1,2,6428654292255856,29455445173,6516081064656528,40,793⟩,
 ⟨[s0,s10,s4],3,23,8,10,1,2,4712724664381111,20392076905,4791274372990923,47,588⟩,
 ⟨[s0,s10,s4],3,25,8,10,1,2,5064158712182870,21281463479,5144686605767464,47,602⟩,
 ⟨[s0,s10,s4],3,26,8,10,1,2,5242435353524699,21726156766,5323952339596684,47,610⟩,
 ⟨[s0,s10,s4],3,27,8,10,1,2,5422418509287183,22170850053,5504924587846559,47,617⟩,
 ⟨[s0,s10,s4],3,28,8,10,1,2,5604108498536819,22615543340,5687603669583586,47,624⟩,
 ⟨[s0,s10,s4],3,30,8,10,1,2,5972607386439637,23504929914,6058080742461186,47,639⟩,
 ⟨[s0,s10,s4],3,31,8,10,1,2,6159416927500382,23949623201,6245879376009322,47,646⟩,
 ⟨[s0,s10,s4],3,32,8,10,1,2,6347932659640715,24394316488,6435384200637046,47,654⟩,
 ⟨[s0,s10,s4],3,34,8,10,1,2,6730083667183350,25283703062,6819513393154463,47,668⟩,
 ⟨[s0,s10,s4],3,39,8,10,1,2,7715325873554682,27507169497,7809701061962750,47,705⟩,
 ⟨[s0,s10,s14,s4],3,42,8,10,1,2,6774067102293949,28841249358,6871409568164190,47,727⟩,
 ⟨[s0,s10,s14,s4],3,44,8,10,1,2,7097713376788294,29730635932,7197034027633317,47,741⟩,
 ⟨[s0,s10,s14,s4],3,48,6,10,1,2,7759159937692290,31509409080,7862436958486877,47,771⟩,
 ⟨[s0,s10,s4],4,19,8,10,1,2,5193506255943990,22001347525,5286780755248550,54,558⟩,
 ⟨[s0,s10,s4],4,25,8,10,1,2,6415166258719543,24669507247,6514400881425657,54,602⟩,
 ⟨[s0,s10,s4],4,30,8,10,1,2,7480145204784768,26892973682,7584346596992177,54,639⟩,
 ⟨[s0,s10,s4],4,33,8,10,1,2,8139610903495085,28227053543,8246792357403271,54,661⟩,
 ⟨[s0,s10,s7,s4],4,43,8,10,1,2,6671192513633032,32673986413,6788307506543808,54,734⟩,
 ⟨[s0,s10,s3,s4],4,50,6,10,1,2,7149492124147980,35786839422,7273560594360569,54,785⟩,
 ⟨[s0,s10,s4],5,16,6,10,1,2,5674962053699815,24055311432,5783924867709306,62,536⟩,
 ⟨[s0,s10,s11,s4],5,29,6,10,1,2,6076016748768746,29836324163,6197948561848888,62,632⟩,
 ⟨[s0,s10,s11,s4],5,34,6,10,1,2,6927083619975454,32059790598,7054003509621231,62,668⟩,
 ⟨[s0,s10,s8,s4],5,42,6,10,1,2,7269877520815002,35617336894,7404778332965795,62,727⟩,
 ⟨[s0,s10,s14,s4],2,68,6,10,1,2,9064993663981534,37015231052,9169162564649097,40,917⟩,
 ⟨[s0,s10,s14,s4],3,66,6,10,1,2,10965587262659010,39513888246,11086667948226635,47,903⟩
]
theorem nBatch_77_ok : nBatch_77.all NormalEntry.ok = true := by decide +kernel
def nBatch_78 : List NormalEntry := [
 ⟨[s0,s10,s3,s4],4,64,6,10,1,2,9462670415498756,42012545440,9600645840314971,54,888⟩,
 ⟨[s0,s10,s8,s4],5,54,6,10,1,2,9306523268803127,40953656338,9453395464711444,62,815⟩,
 ⟨[s0,s10,s14,s4],6,34,6,10,1,2,9717925362483847,35447834366,9863590333966956,69,668⟩,
 ⟨[s0,s10,s14,s4],7,8,6,10,1,2,4873262045385566,27273852672,5011512507095569,76,478⟩,
 ⟨[s12,s13,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,1,4096446027231161,62196105140,4292831514281896,203,1455⟩,
 ⟨[s12,s13],2,44,8,10,1,1,1973292096630515,16101253880,2099471587889982,119,2991⟩,
 ⟨[s12,s13],2,48,8,10,1,1,2139635379367822,16966980960,2271696486169913,119,3075⟩,
 ⟨[s12,s13,s54,s55,s56,s57,s58],2,51,8,10,1,1,3008804599353097,27358759962,3145286660295848,119,1874⟩,
 ⟨[s12,s13,s54,s55,s56,s57,s58,s59,s60],2,51,8,10,1,1,5116557944940214,53684527739,5253066331650742,119,1725⟩,
 ⟨[s12,s13],3,30,8,10,1,1,1985851186803340,16360337100,2122313726194695,140,2695⟩,
 ⟨[s12,s13],3,31,8,10,1,1,2031679551266965,16576768870,2169616755956844,140,2716⟩,
 ⟨[s12,s13],3,32,8,10,1,1,2077753809229025,16793200640,2217165679217428,140,2737⟩,
 ⟨[s12,s13,s111,s112,s113,s114],3,42,8,10,1,1,2698695723984427,22766761344,2852858056201074,140,2029⟩,
 ⟨[s12,s13,s111,s112,s113,s114,s115],3,42,8,10,1,1,3161704520418943,26980740204,3315871066614450,140,1942⟩,
 ⟨[s12,s13,s119,s120,s121,s122,s123],3,44,8,10,1,1,3166108031762048,27795661928,3323224290612787,140,1799⟩,
 ⟨[s12,s13,s119,s120,s121,s122,s123,s124,s125],3,44,8,10,1,1,5395795859275525,55197298892,5552939519763228,140,1670⟩,
 ⟨[s12,s13,s128,s129,s130,s131,s132],3,48,8,10,1,1,3434688929398721,29425505376,3597704613559924,140,1839⟩,
 ⟨[s12,s13,s277],3,48,8,10,1,1,6845392852189173,50206101090,7008429316946090,116,1538⟩,
 ⟨[s12,s13,s277],3,52,8,10,1,1,7471170231475376,53238578542,7640107524176761,116,1609⟩,
 ⟨[s12,s13],4,30,8,10,1,1,2549621662154803,19649465100,2716952904077230,161,2695⟩,
 ⟨[s12,s13,s165,s166,s167,s168],4,33,8,10,1,1,2960478726544558,23291737056,3132249741577807,161,2351⟩,
 ⟨[s12,s13,s165,s166,s167,s168,s169],4,33,8,10,1,1,3610027173160403,27493516571,3781802389973167,161,2274⟩,
 ⟨[s12,s13,s165,s166,s167,s168],4,36,8,10,1,1,3163018139453351,24213121152,3339226206709562,161,2427⟩,
 ⟨[s12,s13,s284],4,36,8,10,1,1,6848390507510661,54617049084,7024628978694804,161,1910⟩,
 ⟨[s12,s13,s6],4,37,8,10,1,1,3526178819812349,26589110696,3703867973337726,158,1649⟩,
 ⟨[s12,s13,s172,s173,s174,s175,s176],4,43,8,10,1,1,3757797304722464,30677329066,3944362808143943,161,1847⟩,
 ⟨[s12,s13,s191,s192,s193,s194,s195],5,16,8,10,1,1,3128265662866910,28930347244,3305709995379693,182,2244⟩,
 ⟨[s12,s13],5,24,8,10,1,1,2746929953781785,21640002480,2936230769489724,182,2568⟩,
 ⟨[s12,s13,s199,s200,s201,s202,s203],5,29,8,10,1,1,3514737426863283,28262004998,3711459723036190,182,1860⟩,
 ⟨[s12,s13,s199,s200,s201,s202,s203,s204],5,29,8,10,1,1,4680302894724034,41596123842,4877038525015785,182,1803⟩,
 ⟨[s12,s13,s207,s208,s209,s210,s211,s212],5,34,8,10,1,1,4695826881595258,39047175100,4899974821400717,182,1703⟩,
 ⟨[s12,s13,s220,s221,s8],5,42,8,10,1,1,4545135760970613,30653138172,4761139080279064,119,1420⟩
]
theorem nBatch_78_ok : nBatch_78.all NormalEntry.ok = true := by decide +kernel
def nBatch_79 : List NormalEntry := [
 ⟨[s12,s13,s224,s225,s226,s227,s228],6,24,6,10,1,1,3773864491775098,29513828688,3994013026235109,203,1881⟩,
 ⟨[s12,s13],7,2,1,1,1,1,2165573719363894,23456759540,2383743162279649,225,2103⟩,
 ⟨[s12,s13,s230,s231,s232,s233],2,66,8,10,1,1,3405997179145558,26848706112,3564531541842749,119,2289⟩,
 ⟨[s12,s13,s277],3,64,8,10,1,1,9466645519184199,62336010898,9653285295718988,116,1821⟩,
 ⟨[s12,s13,s220,s221,s8],5,49,8,10,1,1,5193521758671034,33021054534,5419908247743277,119,1518⟩,
 ⟨[s0,s13,s39,s40,s41,s42,s43,s44,s45],6,8,8,10,1,2,3470565938860635,37843575016,3590196073233986,203,1455⟩,
 ⟨[s0,s13],2,44,6,10,1,4,1462525037488709,10176468640,1543041826244196,119,2991⟩,
 ⟨[s0,s13],2,48,6,10,1,4,1588353754111029,10739786880,1672808651709700,119,3075⟩,
 ⟨[s0,s13,s54,s55,s56,s57,s58],2,51,6,10,1,4,2426403269596096,17056660536,2513817643212131,119,1874⟩,
 ⟨[s0,s13,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,4,4534156615183213,33133825207,4621587065963919,119,1725⟩,
 ⟨[s0,s13,s63,s64,s65,s66],2,54,6,10,1,4,2064585479441578,14547902784,2154950503443569,119,2015⟩,
 ⟨[s0,s13,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,4,4789157123770595,33871296448,4879541471166250,119,1745⟩,
 ⟨[s0,s13],3,30,8,10,1,2,1458864206077541,10194838800,1544324252007976,140,2695⟩,
 ⟨[s0,s13],3,31,8,10,1,2,1493963712548087,10335668360,1580412547102186,140,2716⟩,
 ⟨[s0,s13],3,32,8,10,1,2,1529237655461933,10476497920,1616675278639696,140,2737⟩,
 ⟨[s0,s13,s111,s112,s113,s114],3,42,8,10,1,2,2052552476679524,14189456832,2149880290757239,140,2029⟩,
 ⟨[s0,s13,s111,s112,s113,s114,s115],3,42,8,10,1,2,2515561273114040,16738992912,2612891636727835,140,1942⟩,
 ⟨[s0,s13,s119,s120,s121,s122,s123],3,44,8,10,1,2,2500034078779802,17251804384,2599342250793277,140,1799⟩,
 ⟨[s0,s13,s119,s120,s121,s122,s123,s124,s125],3,44,8,10,1,2,4729721906293279,34048765288,4829046875267658,140,1670⟩,
 ⟨[s0,s13,s128,s129,s130,s131,s132],3,48,8,10,1,2,2728260495604877,18277427328,2831524284417712,140,1839⟩,
 ⟨[s0,s13,s277],3,48,8,10,1,2,6138964418395329,31039952808,6242240969733644,116,1538⟩,
 ⟨[s0,s13,s137,s138,s139,s140],3,52,6,10,1,4,2444371437005899,16146481792,2551587686049614,140,1978⟩,
 ⟨[s0,s13,s277],3,52,6,10,1,4,6722703339367190,32930018588,6829936371947701,116,1609⟩,
 ⟨[s0,s13],4,30,8,10,1,2,1884212628313841,12184822800,1988399312370368,161,2695⟩,
 ⟨[s0,s13,s165,s166,s167,s168],4,33,8,10,1,2,2259280263401960,14418118368,2366447908374971,161,2351⟩,
 ⟨[s0,s13,s165,s166,s167,s168,s169],4,33,8,10,1,2,2908828710017805,16976129185,3015998913001633,161,2274⟩,
 ⟨[s0,s13,s165,s166,s167,s168],4,36,8,10,1,2,2429338215610167,15005225856,2539485175311582,161,2427⟩,
 ⟨[s0,s13,s6],4,37,8,10,1,2,2781589563761944,16452628288,2892730880072763,158,1649⟩,
 ⟨[s0,s13,s172,s173,s174,s175,s176],4,43,8,10,1,2,2946889182659077,18985382648,3063990486966088,161,1847⟩,
 ⟨[s0,s13,s181,s182,s183,s184,s185],4,50,8,10,1,2,3302175754774084,20780222800,3426229218370051,161,1859⟩,
 ⟨[s0,s13,s191,s192,s193,s194,s195],5,16,8,10,1,2,2508900601971491,17711329520,2617857071999070,182,2244⟩,
 ⟨[s0,s13],5,24,8,10,1,2,2023870674950892,13329829440,2140800128437111,182,2568⟩
]
theorem nBatch_79_ok : nBatch_79.all NormalEntry.ok = true := by decide +kernel

end Koala6978.Band78A2.RescuePlansN1
