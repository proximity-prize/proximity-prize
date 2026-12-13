import ProximityPrize.SubmissionLower.Band78A1_RescuePlansCore

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.RescuePlansN1
open Koala6978.Band78A1.RescuePlans (StageId NormalEntry)

private abbrev s0 : StageId := .h0 ⟨0, by decide⟩
private abbrev s1 : StageId := .hR ⟨3, by decide⟩
private abbrev s2 : StageId := .hR ⟨4, by decide⟩
private abbrev s3 : StageId := .wd
private abbrev s4 : StageId := .dd
private abbrev s5 : StageId := .solo ⟨14, by decide⟩
private abbrev s6 : StageId := .solo ⟨15, by decide⟩
private abbrev s7 : StageId := .solo ⟨16, by decide⟩
private abbrev s8 : StageId := .solo ⟨31, by decide⟩
private abbrev s9 : StageId := .h0 ⟨1, by decide⟩
private abbrev s10 : StageId := .hR ⟨1, by decide⟩
private abbrev s11 : StageId := .solo ⟨30, by decide⟩
private abbrev s12 : StageId := .h0 ⟨2, by decide⟩
private abbrev s13 : StageId := .hR ⟨2, by decide⟩
private abbrev s14 : StageId := .k3
private abbrev s15 : StageId := .h0 ⟨3, by decide⟩
private abbrev s16 : StageId := .h0 ⟨4, by decide⟩
private abbrev s17 : StageId := .solo ⟨159, by decide⟩
private abbrev s18 : StageId := .solo ⟨160, by decide⟩
private abbrev s19 : StageId := .solo ⟨161, by decide⟩
private abbrev s20 : StageId := .solo ⟨162, by decide⟩
private abbrev s21 : StageId := .solo ⟨163, by decide⟩
private abbrev s22 : StageId := .solo ⟨164, by decide⟩
private abbrev s23 : StageId := .solo ⟨165, by decide⟩
private abbrev s24 : StageId := .solo ⟨166, by decide⟩
private abbrev s25 : StageId := .solo ⟨167, by decide⟩
private abbrev s26 : StageId := .solo ⟨168, by decide⟩
private abbrev s27 : StageId := .solo ⟨169, by decide⟩
private abbrev s28 : StageId := .solo ⟨170, by decide⟩
private abbrev s29 : StageId := .solo ⟨226, by decide⟩
private abbrev s30 : StageId := .solo ⟨227, by decide⟩
private abbrev s31 : StageId := .solo ⟨228, by decide⟩
private abbrev s32 : StageId := .solo ⟨229, by decide⟩
private abbrev s33 : StageId := .solo ⟨230, by decide⟩
private abbrev s34 : StageId := .solo ⟨231, by decide⟩
private abbrev s35 : StageId := .solo ⟨232, by decide⟩
private abbrev s36 : StageId := .solo ⟨274, by decide⟩
private abbrev s37 : StageId := .solo ⟨275, by decide⟩
private abbrev s38 : StageId := .solo ⟨276, by decide⟩
private abbrev s39 : StageId := .solo ⟨277, by decide⟩
private abbrev s40 : StageId := .solo ⟨278, by decide⟩
private abbrev s41 : StageId := .solo ⟨279, by decide⟩
private abbrev s42 : StageId := .solo ⟨280, by decide⟩
private abbrev s43 : StageId := .solo ⟨281, by decide⟩
private abbrev s44 : StageId := .solo ⟨282, by decide⟩
private abbrev s45 : StageId := .solo ⟨35, by decide⟩
private abbrev s46 : StageId := .solo ⟨36, by decide⟩
private abbrev s47 : StageId := .solo ⟨37, by decide⟩
private abbrev s48 : StageId := .solo ⟨38, by decide⟩
private abbrev s49 : StageId := .solo ⟨39, by decide⟩
private abbrev s50 : StageId := .solo ⟨40, by decide⟩
private abbrev s51 : StageId := .solo ⟨41, by decide⟩
private abbrev s52 : StageId := .solo ⟨58, by decide⟩
private abbrev s53 : StageId := .solo ⟨59, by decide⟩
private abbrev s54 : StageId := .solo ⟨60, by decide⟩
private abbrev s55 : StageId := .solo ⟨61, by decide⟩
private abbrev s56 : StageId := .solo ⟨62, by decide⟩
private abbrev s57 : StageId := .solo ⟨63, by decide⟩
private abbrev s58 : StageId := .solo ⟨64, by decide⟩
private abbrev s59 : StageId := .solo ⟨65, by decide⟩
private abbrev s60 : StageId := .solo ⟨66, by decide⟩
private abbrev s61 : StageId := .solo ⟨67, by decide⟩
private abbrev s62 : StageId := .solo ⟨68, by decide⟩
private abbrev s63 : StageId := .solo ⟨69, by decide⟩
private abbrev s64 : StageId := .solo ⟨70, by decide⟩
private abbrev s65 : StageId := .solo ⟨71, by decide⟩
private abbrev s66 : StageId := .solo ⟨72, by decide⟩
private abbrev s67 : StageId := .solo ⟨73, by decide⟩
private abbrev s68 : StageId := .solo ⟨74, by decide⟩
private abbrev s69 : StageId := .solo ⟨75, by decide⟩
private abbrev s70 : StageId := .cls ⟨0, by decide⟩
private abbrev s71 : StageId := .solo ⟨85, by decide⟩
private abbrev s72 : StageId := .solo ⟨86, by decide⟩
private abbrev s73 : StageId := .solo ⟨87, by decide⟩
private abbrev s74 : StageId := .cls ⟨1, by decide⟩
private abbrev s75 : StageId := .cls ⟨2, by decide⟩
private abbrev s76 : StageId := .cls ⟨3, by decide⟩
private abbrev s77 : StageId := .solo ⟨5, by decide⟩
private abbrev s78 : StageId := .solo ⟨88, by decide⟩
private abbrev s79 : StageId := .solo ⟨89, by decide⟩
private abbrev s80 : StageId := .solo ⟨90, by decide⟩
private abbrev s81 : StageId := .solo ⟨91, by decide⟩
private abbrev s82 : StageId := .solo ⟨92, by decide⟩
private abbrev s83 : StageId := .solo ⟨93, by decide⟩
private abbrev s84 : StageId := .solo ⟨95, by decide⟩
private abbrev s85 : StageId := .solo ⟨96, by decide⟩
private abbrev s86 : StageId := .solo ⟨97, by decide⟩
private abbrev s87 : StageId := .solo ⟨98, by decide⟩
private abbrev s88 : StageId := .solo ⟨99, by decide⟩
private abbrev s89 : StageId := .solo ⟨94, by decide⟩
private abbrev s90 : StageId := .solo ⟨100, by decide⟩
private abbrev s91 : StageId := .solo ⟨101, by decide⟩
private abbrev s92 : StageId := .solo ⟨102, by decide⟩
private abbrev s93 : StageId := .solo ⟨103, by decide⟩
private abbrev s94 : StageId := .solo ⟨104, by decide⟩
private abbrev s95 : StageId := .solo ⟨105, by decide⟩
private abbrev s96 : StageId := .solo ⟨106, by decide⟩
private abbrev s97 : StageId := .solo ⟨107, by decide⟩
private abbrev s98 : StageId := .solo ⟨108, by decide⟩
private abbrev s99 : StageId := .solo ⟨109, by decide⟩
private abbrev s100 : StageId := .solo ⟨110, by decide⟩
private abbrev s101 : StageId := .solo ⟨111, by decide⟩
private abbrev s102 : StageId := .solo ⟨112, by decide⟩
private abbrev s103 : StageId := .solo ⟨113, by decide⟩
private abbrev s104 : StageId := .solo ⟨114, by decide⟩
private abbrev s105 : StageId := .solo ⟨115, by decide⟩
private abbrev s106 : StageId := .solo ⟨116, by decide⟩
private abbrev s107 : StageId := .solo ⟨117, by decide⟩
private abbrev s108 : StageId := .solo ⟨118, by decide⟩
private abbrev s109 : StageId := .solo ⟨119, by decide⟩
private abbrev s110 : StageId := .solo ⟨120, by decide⟩
private abbrev s111 : StageId := .solo ⟨121, by decide⟩
private abbrev s112 : StageId := .solo ⟨122, by decide⟩
private abbrev s113 : StageId := .solo ⟨123, by decide⟩
private abbrev s114 : StageId := .solo ⟨124, by decide⟩
private abbrev s115 : StageId := .solo ⟨125, by decide⟩
private abbrev s116 : StageId := .solo ⟨126, by decide⟩
private abbrev s117 : StageId := .solo ⟨127, by decide⟩
private abbrev s118 : StageId := .solo ⟨128, by decide⟩
private abbrev s119 : StageId := .solo ⟨129, by decide⟩
private abbrev s120 : StageId := .solo ⟨130, by decide⟩
private abbrev s121 : StageId := .solo ⟨131, by decide⟩
private abbrev s122 : StageId := .solo ⟨132, by decide⟩
private abbrev s123 : StageId := .solo ⟨133, by decide⟩
private abbrev s124 : StageId := .solo ⟨134, by decide⟩
private abbrev s125 : StageId := .solo ⟨135, by decide⟩
private abbrev s126 : StageId := .solo ⟨136, by decide⟩
private abbrev s127 : StageId := .solo ⟨137, by decide⟩
private abbrev s128 : StageId := .solo ⟨138, by decide⟩
private abbrev s129 : StageId := .solo ⟨139, by decide⟩
private abbrev s130 : StageId := .solo ⟨140, by decide⟩
private abbrev s131 : StageId := .solo ⟨141, by decide⟩
private abbrev s132 : StageId := .solo ⟨142, by decide⟩
private abbrev s133 : StageId := .solo ⟨143, by decide⟩
private abbrev s134 : StageId := .solo ⟨144, by decide⟩
private abbrev s135 : StageId := .solo ⟨145, by decide⟩
private abbrev s136 : StageId := .solo ⟨146, by decide⟩
private abbrev s137 : StageId := .solo ⟨147, by decide⟩
private abbrev s138 : StageId := .solo ⟨148, by decide⟩
private abbrev s139 : StageId := .solo ⟨149, by decide⟩
private abbrev s140 : StageId := .solo ⟨171, by decide⟩
private abbrev s141 : StageId := .solo ⟨172, by decide⟩
private abbrev s142 : StageId := .solo ⟨173, by decide⟩
private abbrev s143 : StageId := .solo ⟨174, by decide⟩
private abbrev s144 : StageId := .solo ⟨175, by decide⟩
private abbrev s145 : StageId := .solo ⟨176, by decide⟩
private abbrev s146 : StageId := .solo ⟨177, by decide⟩
private abbrev s147 : StageId := .solo ⟨178, by decide⟩
private abbrev s148 : StageId := .solo ⟨179, by decide⟩
private abbrev s149 : StageId := .solo ⟨180, by decide⟩
private abbrev s150 : StageId := .solo ⟨181, by decide⟩
private abbrev s151 : StageId := .solo ⟨182, by decide⟩
private abbrev s152 : StageId := .solo ⟨183, by decide⟩
private abbrev s153 : StageId := .solo ⟨184, by decide⟩
private abbrev s154 : StageId := .solo ⟨185, by decide⟩
private abbrev s155 : StageId := .solo ⟨186, by decide⟩
private abbrev s156 : StageId := .solo ⟨187, by decide⟩
private abbrev s157 : StageId := .solo ⟨188, by decide⟩
private abbrev s158 : StageId := .solo ⟨189, by decide⟩
private abbrev s159 : StageId := .solo ⟨190, by decide⟩
private abbrev s160 : StageId := .solo ⟨191, by decide⟩
private abbrev s161 : StageId := .solo ⟨192, by decide⟩
private abbrev s162 : StageId := .solo ⟨193, by decide⟩
private abbrev s163 : StageId := .solo ⟨194, by decide⟩
private abbrev s164 : StageId := .solo ⟨195, by decide⟩
private abbrev s165 : StageId := .solo ⟨196, by decide⟩
private abbrev s166 : StageId := .solo ⟨197, by decide⟩
private abbrev s167 : StageId := .solo ⟨198, by decide⟩
private abbrev s168 : StageId := .solo ⟨199, by decide⟩
private abbrev s169 : StageId := .solo ⟨200, by decide⟩
private abbrev s170 : StageId := .solo ⟨201, by decide⟩
private abbrev s171 : StageId := .solo ⟨202, by decide⟩
private abbrev s172 : StageId := .solo ⟨203, by decide⟩
private abbrev s173 : StageId := .solo ⟨204, by decide⟩
private abbrev s174 : StageId := .solo ⟨205, by decide⟩
private abbrev s175 : StageId := .solo ⟨206, by decide⟩
private abbrev s176 : StageId := .solo ⟨208, by decide⟩
private abbrev s177 : StageId := .solo ⟨209, by decide⟩
private abbrev s178 : StageId := .solo ⟨210, by decide⟩
private abbrev s179 : StageId := .solo ⟨211, by decide⟩
private abbrev s180 : StageId := .solo ⟨212, by decide⟩
private abbrev s181 : StageId := .solo ⟨213, by decide⟩
private abbrev s182 : StageId := .solo ⟨214, by decide⟩
private abbrev s183 : StageId := .solo ⟨215, by decide⟩
private abbrev s184 : StageId := .solo ⟨216, by decide⟩
private abbrev s185 : StageId := .solo ⟨233, by decide⟩
private abbrev s186 : StageId := .solo ⟨234, by decide⟩
private abbrev s187 : StageId := .solo ⟨235, by decide⟩
private abbrev s188 : StageId := .solo ⟨236, by decide⟩
private abbrev s189 : StageId := .solo ⟨237, by decide⟩
private abbrev s190 : StageId := .solo ⟨238, by decide⟩
private abbrev s191 : StageId := .solo ⟨239, by decide⟩
private abbrev s192 : StageId := .solo ⟨240, by decide⟩
private abbrev s193 : StageId := .solo ⟨241, by decide⟩
private abbrev s194 : StageId := .solo ⟨242, by decide⟩
private abbrev s195 : StageId := .solo ⟨243, by decide⟩
private abbrev s196 : StageId := .solo ⟨244, by decide⟩
private abbrev s197 : StageId := .solo ⟨245, by decide⟩
private abbrev s198 : StageId := .solo ⟨246, by decide⟩
private abbrev s199 : StageId := .solo ⟨247, by decide⟩
private abbrev s200 : StageId := .solo ⟨248, by decide⟩
private abbrev s201 : StageId := .solo ⟨249, by decide⟩
private abbrev s202 : StageId := .solo ⟨250, by decide⟩
private abbrev s203 : StageId := .solo ⟨251, by decide⟩
private abbrev s204 : StageId := .solo ⟨252, by decide⟩
private abbrev s205 : StageId := .solo ⟨253, by decide⟩
private abbrev s206 : StageId := .solo ⟨254, by decide⟩
private abbrev s207 : StageId := .solo ⟨255, by decide⟩
private abbrev s208 : StageId := .solo ⟨256, by decide⟩
private abbrev s209 : StageId := .solo ⟨258, by decide⟩
private abbrev s210 : StageId := .solo ⟨259, by decide⟩
private abbrev s211 : StageId := .solo ⟨260, by decide⟩
private abbrev s212 : StageId := .solo ⟨261, by decide⟩
private abbrev s213 : StageId := .solo ⟨262, by decide⟩
private abbrev s214 : StageId := .solo ⟨263, by decide⟩
private abbrev s215 : StageId := .solo ⟨264, by decide⟩
private abbrev s216 : StageId := .solo ⟨18, by decide⟩
private abbrev s217 : StageId := .solo ⟨19, by decide⟩
private abbrev s218 : StageId := .solo ⟨283, by decide⟩
private abbrev s219 : StageId := .solo ⟨284, by decide⟩
private abbrev s220 : StageId := .solo ⟨285, by decide⟩
private abbrev s221 : StageId := .solo ⟨286, by decide⟩
private abbrev s222 : StageId := .solo ⟨287, by decide⟩
private abbrev s223 : StageId := .solo ⟨288, by decide⟩
private abbrev s224 : StageId := .solo ⟨289, by decide⟩
private abbrev s225 : StageId := .solo ⟨76, by decide⟩
private abbrev s226 : StageId := .solo ⟨77, by decide⟩
private abbrev s227 : StageId := .solo ⟨78, by decide⟩
private abbrev s228 : StageId := .solo ⟨79, by decide⟩
private abbrev s229 : StageId := .solo ⟨80, by decide⟩
private abbrev s230 : StageId := .solo ⟨81, by decide⟩
private abbrev s231 : StageId := .solo ⟨82, by decide⟩
private abbrev s232 : StageId := .solo ⟨83, by decide⟩
private abbrev s233 : StageId := .solo ⟨84, by decide⟩
private abbrev s234 : StageId := .solo ⟨151, by decide⟩
private abbrev s235 : StageId := .solo ⟨152, by decide⟩
private abbrev s236 : StageId := .solo ⟨153, by decide⟩
private abbrev s237 : StageId := .solo ⟨154, by decide⟩
private abbrev s238 : StageId := .solo ⟨155, by decide⟩
private abbrev s239 : StageId := .solo ⟨156, by decide⟩
private abbrev s240 : StageId := .solo ⟨157, by decide⟩
private abbrev s241 : StageId := .solo ⟨158, by decide⟩
private abbrev s242 : StageId := .solo ⟨217, by decide⟩
private abbrev s243 : StageId := .solo ⟨218, by decide⟩
private abbrev s244 : StageId := .solo ⟨219, by decide⟩
private abbrev s245 : StageId := .solo ⟨220, by decide⟩
private abbrev s246 : StageId := .solo ⟨221, by decide⟩
private abbrev s247 : StageId := .solo ⟨222, by decide⟩
private abbrev s248 : StageId := .solo ⟨223, by decide⟩
private abbrev s249 : StageId := .solo ⟨224, by decide⟩
private abbrev s250 : StageId := .solo ⟨225, by decide⟩
private abbrev s251 : StageId := .solo ⟨266, by decide⟩
private abbrev s252 : StageId := .solo ⟨267, by decide⟩
private abbrev s253 : StageId := .solo ⟨268, by decide⟩
private abbrev s254 : StageId := .solo ⟨269, by decide⟩
private abbrev s255 : StageId := .solo ⟨270, by decide⟩
private abbrev s256 : StageId := .solo ⟨271, by decide⟩
private abbrev s257 : StageId := .solo ⟨291, by decide⟩
private abbrev s258 : StageId := .solo ⟨292, by decide⟩
private abbrev s259 : StageId := .solo ⟨293, by decide⟩
private abbrev s260 : StageId := .solo ⟨294, by decide⟩
private abbrev s261 : StageId := .solo ⟨295, by decide⟩
private abbrev s262 : StageId := .solo ⟨296, by decide⟩
private abbrev s263 : StageId := .solo ⟨297, by decide⟩
private abbrev s264 : StageId := .solo ⟨298, by decide⟩
private abbrev s265 : StageId := .solo ⟨299, by decide⟩
private abbrev s266 : StageId := .solo ⟨300, by decide⟩
private abbrev s267 : StageId := .solo ⟨301, by decide⟩
private abbrev s268 : StageId := .solo ⟨302, by decide⟩
private abbrev s269 : StageId := .solo ⟨303, by decide⟩
private abbrev s270 : StageId := .solo ⟨304, by decide⟩
private abbrev s271 : StageId := .solo ⟨305, by decide⟩
private abbrev s272 : StageId := .solo ⟨306, by decide⟩
private abbrev s273 : StageId := .solo ⟨307, by decide⟩
private abbrev s274 : StageId := .solo ⟨29, by decide⟩
private abbrev s275 : StageId := .solo ⟨13, by decide⟩
private abbrev s276 : StageId := .solo ⟨150, by decide⟩
private abbrev s277 : StageId := .solo ⟨265, by decide⟩
private abbrev s278 : StageId := .solo ⟨272, by decide⟩
private abbrev s279 : StageId := .solo ⟨273, by decide⟩
private abbrev s280 : StageId := .solo ⟨290, by decide⟩

def nBatch_40 : List NormalEntry := [
 ⟨[s0,s1,s2],5,12,10,10,0,1,1225463987501094,12049952040,1332748583687509,87,1128⟩,
 ⟨[s0,s1,s2],5,24,8,10,0,1,1759733581081373,13767274080,1878985942030524,87,1250⟩,
 ⟨[s0,s1,s2],7,3,10,10,0,1,1246823826557055,14895012510,1383284900217954,108,1037⟩,
 ⟨[s0,s1,s2],6,24,8,10,0,1,2094768701848923,15833800080,2233186702991570,98,1250⟩,
 ⟨[s0,s1,s2,s3,s4],2,30,8,10,0,1,1732567696627614,20714374818,1800242601963739,40,647⟩,
 ⟨[s0,s1,s2,s3,s4],2,41,6,10,0,1,2414697627879416,25715669985,2493205784706702,40,727⟩,
 ⟨[s0,s1,s2,s3,s4],2,48,6,10,0,1,2887024087622419,28898312364,2972426131762262,40,779⟩,
 ⟨[s0,s1,s2,s3,s4],2,54,6,10,0,1,3315549604544389,31626291546,3406860694952138,40,823⟩,
 ⟨[s0,s1,s2,s3,s4],3,23,8,10,0,1,1865924351840407,21068971893,1945868219358057,47,595⟩,
 ⟨[s0,s1,s2,s3,s4],3,25,8,10,0,1,2000654316300626,21978298287,2082576388733314,47,610⟩,
 ⟨[s0,s1,s2,s3,s4],3,26,8,10,0,1,2068929907254291,22432961484,2151841082144498,47,617⟩,
 ⟨[s0,s1,s2,s3,s4],3,27,8,10,0,1,2137812405307464,22887624681,2221712682655190,47,625⟩,
 ⟨[s0,s1,s2,s3,s4],3,28,8,10,0,1,2207302059313023,23342287878,2292191439118268,47,632⟩,
 ⟨[s0,s1,s2,s3,s4],3,39,6,10,0,1,3011748450636224,28343583045,3107517957474178,47,713⟩,
 ⟨[s0,s1,s2,s3,s4],3,42,6,10,0,1,3243891383343466,29707572636,3342628197553977,47,735⟩,
 ⟨[s0,s1,s2,s3,s4],3,44,6,10,0,1,3401688449445315,30616899030,3502403468570864,47,749⟩,
 ⟨[s0,s1,s2,s3,s4],3,52,6,10,0,1,4057157815038525,34254204606,4165785653824226,47,808⟩,
 ⟨[s0,s1,s2,s3,s4],4,19,8,10,0,1,2083612012051866,22787558559,2178745273582050,54,566⟩,
 ⟨[s0,s1,s2,s3,s4],4,25,8,10,0,1,2554520663574951,25515537741,2655614108327457,54,610⟩,
 ⟨[s0,s1,s2,s5,s3,s4],4,37,6,10,0,1,3546344769227751,30971496105,3659358580424901,54,698⟩,
 ⟨[s0,s1,s2,s6,s3,s4],4,38,6,10,0,1,3631058683408961,31426159302,3745065858476498,54,705⟩,
 ⟨[s0,s1,s2,s6,s3,s4],4,43,6,10,0,1,4077168521946460,33699475287,4196142516365932,54,742⟩,
 ⟨[s0,s1,s2,s7,s3,s4],4,50,6,10,0,1,4600346469167060,36882117666,4726274010679241,54,793⟩,
 ⟨[s0,s1,s2,s3,s4],5,12,10,10,0,1,1955368215041931,23142155634,2062663903431940,62,515⟩,
 ⟨[s0,s1,s2,s3,s4],5,24,8,10,0,1,3016049825247413,28598113998,3135317017036482,62,603⟩,
 ⟨[s0,s1,s2,s8,s3,s4],5,42,6,10,0,1,4733703569518941,36782051544,4870928016406600,62,735⟩,
 ⟨[s0,s1,s2,s3,s4],6,24,8,10,0,1,3557581293266690,32135353452,3696015595962709,69,603⟩,
 ⟨[s0,s1,s2,s3,s4],7,3,10,10,0,1,1782261789254014,26124665769,1918734092568172,76,449⟩,
 ⟨[s9,s10,s1,s2],2,15,8,10,1,2,537973903498874,7539297000,601401919967137,57,1159⟩,
 ⟨[s9,s10,s1,s2],2,24,8,10,1,2,740306217519403,9058027200,814071809726760,57,1250⟩,
 ⟨[s9,s10,s1,s2],3,15,8,10,1,2,803567769521905,10043337000,890159068967865,67,1159⟩,
 ⟨[s9,s10,s1,s2],3,19,8,10,1,2,910840709148462,10718328200,1002043532352158,67,1199⟩
]
theorem nBatch_40_ok : nBatch_40.all NormalEntry.ok = true := by decide +kernel
def nBatch_41 : List NormalEntry := [
 ⟨[s9,s10,s1,s2],4,14,8,10,1,2,1037715754680097,12378629200,1146313194751452,77,1149⟩,
 ⟨[s9,s10,s1,s2],4,15,8,10,1,2,1069162250672719,12547377000,1178916833096376,77,1159⟩,
 ⟨[s9,s10,s1,s2],5,9,8,10,1,2,1118004976954373,14038930200,1243954419764707,87,1098⟩,
 ⟨[s9,s10,s1,s2],6,8,8,10,1,2,1312489496368004,16374222400,1460410988500789,98,1088⟩,
 ⟨[s9,s10,s1,s2],2,30,8,10,1,2,884778701752815,10070514000,965436011119568,57,1311⟩,
 ⟨[s9,s10,s1,s2],2,35,8,10,1,2,1010145624284021,10914253000,1096546031283604,57,1362⟩,
 ⟨[s9,s10,s1,s2],2,48,6,10,1,2,1357257584325458,13107974400,1458590045170399,57,1494⟩,
 ⟨[s9,s10,s1,s2],2,54,6,10,1,2,1527771482253926,14120461200,1635995660258263,57,1556⟩,
 ⟨[s9,s10,s1,s2],3,23,8,10,1,2,1023961251012774,11393319400,1119775597974206,67,1240⟩,
 ⟨[s9,s10,s1,s2],3,25,8,10,1,2,1081606605897782,11730815000,1179726714738082,67,1261⟩,
 ⟨[s9,s10,s1,s2],3,26,8,10,1,2,1110700570653328,11899562800,1209973560433062,67,1271⟩,
 ⟨[s9,s10,s1,s2],3,27,8,10,1,2,1139975336052964,12068310600,1240401206772132,67,1281⟩,
 ⟨[s9,s10,s1,s2],3,28,8,10,1,2,1169430988597638,12237058400,1271009740256240,67,1291⟩,
 ⟨[s9,s10,s1,s2],3,34,8,10,1,2,1349962449645852,13249545200,1458458486941058,67,1352⟩,
 ⟨[s9,s10,s1,s2],3,52,6,10,1,2,1930617800961756,16287005600,2059865695166774,67,1535⟩,
 ⟨[s9,s10,s1,s2],4,19,8,10,1,2,1196796303199809,13222368200,1311179455032674,77,1199⟩,
 ⟨[s9,s10,s1,s2],4,25,8,10,1,2,1399280999223413,14234855000,1520607005170090,77,1261⟩,
 ⟨[s9,s10,s1,s2],4,33,8,10,1,2,1679387911744182,15584837400,1809971056509275,77,1342⟩,
 ⟨[s9,s10,s1,s2],4,36,8,10,1,2,1787411901604542,16091080800,1921466473426541,77,1372⟩,
 ⟨[s9,s10,s1,s2],4,37,8,10,1,2,1823781619625620,16259828600,1958993333799921,77,1383⟩,
 ⟨[s9,s10,s1,s2,s7],4,50,6,10,1,2,2768384917501606,23961896000,2918644990601833,77,1429⟩,
 ⟨[s9,s10,s1,s2],5,12,8,10,1,2,1225662851691404,14545173600,1355096505797248,87,1128⟩,
 ⟨[s9,s10,s1,s2],5,24,8,10,1,2,1677469080545485,16570147200,1820839579833369,87,1250⟩,
 ⟨[s9,s10,s1,s2],5,34,8,10,1,2,2080467281690164,18257625200,2235451818629748,87,1352⟩,
 ⟨[s9,s10,s1,s2],7,3,10,10,1,2,1299849516829229,18034523400,1465054829095105,108,1037⟩,
 ⟨[s9,s10,s1,s2],6,24,8,10,1,2,1989856861027676,19074187200,2156428996009069,98,1250⟩,
 ⟨[s9,s10,s1,s2,s4],2,30,8,10,1,2,1698792189164509,24860573440,1779464288590702,40,647⟩,
 ⟨[s9,s10,s1,s2,s4],2,35,8,10,1,2,1982236918233662,27575293960,2068653986274205,40,683⟩,
 ⟨[s9,s10,s1,s2,s4],2,48,6,10,1,2,2784693337516039,34633567312,2886047323953892,40,779⟩,
 ⟨[s9,s10,s1,s2,s4],2,54,6,10,1,2,3186968861191210,37891231936,3295216809966283,40,823⟩,
 ⟨[s9,s10,s1,s2,s4],3,23,8,10,1,2,1833163960183242,25346089872,1928992259915146,47,595⟩,
 ⟨[s9,s10,s1,s2,s4],3,25,8,10,1,2,1959429232721394,26431978080,2057564042724774,47,610⟩
]
theorem nBatch_41_ok : nBatch_41.all NormalEntry.ok = true := by decide +kernel
def nBatch_42 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s4],3,26,8,10,1,2,2023401676947627,26974922184,2122689742086745,47,617⟩,
 ⟨[s9,s10,s1,s2,s4],3,27,8,10,1,2,2087933852723463,27517866288,2188375172998319,47,625⟩,
 ⟨[s9,s10,s1,s2,s4],3,28,8,10,1,2,2153025971321795,28060810392,2254620546732389,47,632⟩,
 ⟨[s9,s10,s1,s2,s4],3,34,8,10,1,2,2555334828790298,31318475016,2663848935015320,47,676⟩,
 ⟨[s9,s10,s1,s2,s4],3,52,6,10,1,2,3883184982392910,41091468888,4012457681061216,47,808⟩,
 ⟨[s9,s10,s1,s2,s4],4,19,8,10,1,2,2050224649193189,27460438616,2164622039096470,54,566⟩,
 ⟨[s9,s10,s1,s2,s4],4,25,8,10,1,2,2489516157477742,30718103240,2610858646672659,54,610⟩,
 ⟨[s9,s10,s1,s2,s4],4,33,8,10,1,2,3106589185496067,35061656072,3237191807079832,54,669⟩,
 ⟨[s9,s10,s1,s2,s4],4,36,8,10,1,2,3347228816671365,36690488384,3481303987900948,54,691⟩,
 ⟨[s9,s10,s1,s2,s5,s4],4,37,8,10,1,2,3413013239548909,37233432488,3548245927327098,54,698⟩,
 ⟨[s9,s10,s1,s2,s6,s4],4,38,8,10,1,2,3491726167045966,37776376592,3628116371372761,54,705⟩,
 ⟨[s9,s10,s1,s2,s6,s4],4,43,6,10,1,2,3911282647337223,40491097112,4053460434407048,54,742⟩,
 ⟨[s9,s10,s1,s2,s7,s4],4,50,6,10,1,2,4385318936855003,44291705840,4535599339765070,54,793⟩,
 ⟨[s9,s10,s1,s2,s4],5,12,8,10,1,2,1955567079232241,27945955048,2085014134119533,62,515⟩,
 ⟨[s9,s10,s1,s2,s4],5,24,8,10,1,2,2933785324711526,34461284296,3077173715136506,62,603⟩,
 ⟨[s9,s10,s1,s2,s11,s4],5,34,8,10,1,2,3817149419258705,39890725336,3972155589298425,62,676⟩,
 ⟨[s9,s10,s1,s2,s8,s4],5,42,6,10,1,2,4532867444254939,44234278168,4697167837986451,62,735⟩,
 ⟨[s9,s10,s1,s2,s4],6,24,8,10,1,2,3452669452445443,38747409456,3619261260649092,69,603⟩,
 ⟨[s9,s10,s1,s2,s4],7,3,10,10,1,2,1835287479526188,31631708432,2000506388977096,76,449⟩,
 ⟨[s9,s10,s1,s2,s3],2,30,8,10,1,2,1698792189164509,24860573440,1779464288590702,40,647⟩,
 ⟨[s9,s10,s1,s2,s3],2,35,8,10,1,2,1982236918233662,27575293960,2068653986274205,40,683⟩,
 ⟨[s9,s10,s1,s2,s3],2,48,6,10,1,2,2784693337516039,34633567312,2886047323953892,40,779⟩,
 ⟨[s9,s10,s1,s2,s3],2,54,6,10,1,2,3186968861191210,37891231936,3295216809966283,40,823⟩,
 ⟨[s9,s10,s1,s2,s3],3,23,8,10,1,2,1833163960183242,25346089872,1928992259915146,47,595⟩,
 ⟨[s9,s10,s1,s2,s3],3,25,8,10,1,2,1959429232721394,26431978080,2057564042724774,47,610⟩,
 ⟨[s9,s10,s1,s2,s3],3,26,8,10,1,2,2023401676947627,26974922184,2122689742086745,47,617⟩,
 ⟨[s9,s10,s1,s2,s3],3,27,8,10,1,2,2087933852723463,27517866288,2188375172998319,47,625⟩,
 ⟨[s9,s10,s1,s2,s3],3,28,8,10,1,2,2153025971321795,28060810392,2254620546732389,47,632⟩,
 ⟨[s9,s10,s1,s2,s3],3,34,8,10,1,2,2555334828790298,31318475016,2663848935015320,47,676⟩,
 ⟨[s9,s10,s1,s2,s3],3,52,6,10,1,2,3883184982392910,41091468888,4012457681061216,47,808⟩,
 ⟨[s9,s10,s1,s2,s3],4,19,8,10,1,2,2050224649193189,27460438616,2164622039096470,54,566⟩,
 ⟨[s9,s10,s1,s2,s3],4,25,8,10,1,2,2489516157477742,30718103240,2610858646672659,54,610⟩
]
theorem nBatch_42_ok : nBatch_42.all NormalEntry.ok = true := by decide +kernel
def nBatch_43 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s3],4,33,8,10,1,2,3106589185496067,35061656072,3237191807079832,54,669⟩,
 ⟨[s9,s10,s1,s2,s3],4,36,8,10,1,2,3347228816671365,36690488384,3481303987900948,54,691⟩,
 ⟨[s9,s10,s1,s2,s5,s3],4,37,8,10,1,2,3413013239548909,37233432488,3548245927327098,54,698⟩,
 ⟨[s9,s10,s1,s2,s6,s3],4,38,8,10,1,2,3491726167045966,37776376592,3628116371372761,54,705⟩,
 ⟨[s9,s10,s1,s2,s6,s3],4,43,6,10,1,2,3911282647337223,40491097112,4053460434407048,54,742⟩,
 ⟨[s9,s10,s1,s2,s7,s3],4,50,6,10,1,2,4385318936855003,44291705840,4535599339765070,54,793⟩,
 ⟨[s9,s10,s1,s2,s3],5,12,8,10,1,2,1955567079232241,27945955048,2085014134119533,62,515⟩,
 ⟨[s9,s10,s1,s2,s3],5,24,8,10,1,2,2933785324711526,34461284296,3077173715136506,62,603⟩,
 ⟨[s9,s10,s1,s2,s3],5,34,8,10,1,2,3817149419258705,39890725336,3972155589298425,62,676⟩,
 ⟨[s9,s10,s1,s2,s8,s3],5,42,6,10,1,2,4532867444254939,44234278168,4697167837986451,62,735⟩,
 ⟨[s9,s10,s1,s2,s3],6,24,8,10,1,2,3452669452445443,38747409456,3619261260649092,69,603⟩,
 ⟨[s9,s10,s1,s2,s3],7,3,10,10,1,2,1835287479526188,31631708432,2000506388977096,76,449⟩,
 ⟨[s9,s10,s1,s2,s3,s4],2,30,8,10,1,2,1698792189164509,24860573440,1779464288590702,40,647⟩,
 ⟨[s9,s10,s1,s2,s3,s4],2,35,8,10,1,2,1982236918233662,27575293960,2068653986274205,40,683⟩,
 ⟨[s9,s10,s1,s2,s3,s4],2,48,6,10,1,2,2784693337516039,34633567312,2886047323953892,40,779⟩,
 ⟨[s9,s10,s1,s2,s3,s4],2,54,6,10,1,2,3186968861191210,37891231936,3295216809966283,40,823⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,23,8,10,1,2,1833163960183242,25346089872,1928992259915146,47,595⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,25,8,10,1,2,1959429232721394,26431978080,2057564042724774,47,610⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,26,8,10,1,2,2023401676947627,26974922184,2122689742086745,47,617⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,27,8,10,1,2,2087933852723463,27517866288,2188375172998319,47,625⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,28,8,10,1,2,2153025971321795,28060810392,2254620546732389,47,632⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,34,8,10,1,2,2555334828790298,31318475016,2663848935015320,47,676⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,52,6,10,1,2,3883184982392910,41091468888,4012457681061216,47,808⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,19,8,10,1,2,2050224649193189,27460438616,2164622039096470,54,566⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,25,8,10,1,2,2489516157477742,30718103240,2610858646672659,54,610⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,33,8,10,1,2,3106589185496067,35061656072,3237191807079832,54,669⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,36,8,10,1,2,3347228816671365,36690488384,3481303987900948,54,691⟩,
 ⟨[s9,s10,s1,s2,s5,s3,s4],4,37,8,10,1,2,3413013239548909,37233432488,3548245927327098,54,698⟩,
 ⟨[s9,s10,s1,s2,s6,s3,s4],4,38,8,10,1,2,3491726167045966,37776376592,3628116371372761,54,705⟩,
 ⟨[s9,s10,s1,s2,s6,s3,s4],4,43,6,10,1,2,3911282647337223,40491097112,4053460434407048,54,742⟩,
 ⟨[s9,s10,s1,s2,s7,s3,s4],4,50,6,10,1,2,4385318936855003,44291705840,4535599339765070,54,793⟩,
 ⟨[s9,s10,s1,s2,s3,s4],5,12,8,10,1,2,1955567079232241,27945955048,2085014134119533,62,515⟩
]
theorem nBatch_43_ok : nBatch_43.all NormalEntry.ok = true := by decide +kernel
def nBatch_44 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s3,s4],5,24,8,10,1,2,2933785324711526,34461284296,3077173715136506,62,603⟩,
 ⟨[s9,s10,s1,s2,s3,s4],5,34,8,10,1,2,3817149419258705,39890725336,3972155589298425,62,676⟩,
 ⟨[s9,s10,s1,s2,s8,s3,s4],5,42,6,10,1,2,4532867444254939,44234278168,4697167837986451,62,735⟩,
 ⟨[s9,s10,s1,s2,s3,s4],6,24,8,10,1,2,3452669452445443,38747409456,3619261260649092,69,603⟩,
 ⟨[s9,s10,s1,s2,s3,s4],7,3,10,10,1,2,1835287479526188,31631708432,2000506388977096,76,449⟩,
 ⟨[s0,s10,s1,s2],2,15,8,10,1,2,465736698215007,6279704550,518631373159054,57,1159⟩,
 ⟨[s0,s10,s1,s2],2,24,8,10,1,2,649702984004221,7567696080,711458424372884,57,1250⟩,
 ⟨[s0,s10,s1,s2],3,15,8,10,1,2,700761781072857,8346230550,772783743494588,67,1159⟩,
 ⟨[s0,s10,s1,s2],3,19,8,10,1,2,800464757323652,8918671230,876441883363351,67,1199⟩,
 ⟨[s0,s10,s1,s2],4,14,8,10,1,2,907377162698406,10269646380,997533360280461,77,1149⟩,
 ⟨[s0,s10,s1,s2],4,15,8,10,1,2,935787405693678,10412756550,1026936655593093,77,1159⟩,
 ⟨[s0,s10,s1,s2],5,9,8,10,1,2,974371476137460,11620621530,1078664131133191,87,1098⟩,
 ⟨[s0,s10,s1,s2],6,8,8,10,1,2,1144400700476781,13544037360,1266793499329892,98,1088⟩,
 ⟨[s0,s10,s1,s2],2,30,8,10,1,2,779605230888279,8426357100,847267848206686,57,1311⟩,
 ⟨[s0,s10,s1,s2],2,48,6,10,1,2,1204355394028953,11002340160,1289739542196592,57,1494⟩,
 ⟨[s0,s10,s1,s2],2,54,6,10,1,2,1357472363943881,11861001180,1448763689061264,57,1556⟩,
 ⟨[s0,s10,s1,s2],3,23,8,10,1,2,902773299818801,9491111910,982705589476468,67,1240⟩,
 ⟨[s0,s10,s1,s2],3,25,8,10,1,2,954893363439581,9777332250,1036803234906232,67,1261⟩,
 ⟨[s0,s10,s1,s2],3,26,8,10,1,2,981194859216887,9920442420,1064093521588030,67,1271⟩,
 ⟨[s0,s10,s1,s2],3,27,8,10,1,2,1007657275011852,10063552590,1091544728287487,67,1281⟩,
 ⟨[s0,s10,s1,s2],3,28,8,10,1,2,1034280694918944,10206662760,1119156939099071,67,1291⟩,
 ⟨[s0,s10,s1,s2],3,52,6,10,1,2,1721729146348569,13641306840,1830336372236504,67,1535⟩,
 ⟨[s0,s10,s1,s2],4,19,8,10,1,2,1055052453960582,10985197230,1150173913129437,77,1199⟩,
 ⟨[s0,s10,s1,s2],4,25,8,10,1,2,1238836348828083,11843858250,1339916121901098,77,1261⟩,
 ⟨[s0,s10,s1,s2,s7],4,50,6,10,1,2,2522410601421396,19967522400,2648321228338311,77,1429⟩,
 ⟨[s0,s10,s1,s2],5,12,8,10,1,2,1071966504436058,12049952040,1179251100622473,87,1128⟩,
 ⟨[s0,s10,s1,s2],5,24,8,10,1,2,1486853388932696,13767274080,1606105749881847,87,1250⟩,
 ⟨[s0,s10,s1,s2],7,3,10,10,1,2,1127447687599397,14895012510,1263908761260296,108,1037⟩,
 ⟨[s0,s10,s1,s2],6,24,8,10,1,2,1765903562631012,15833800080,1904321563773659,98,1250⟩,
 ⟨[s0,s10,s1,s2,s4],2,15,8,10,1,2,862365659487029,13894426863,915267949153389,40,537⟩,
 ⟨[s0,s10,s1,s2,s4],2,24,8,10,1,2,1286529838810677,17986395636,1348295697878896,40,603⟩,
 ⟨[s0,s10,s1,s2,s4],3,15,8,10,1,2,1250644598363964,17431666317,1322675646221462,47,537⟩
]
theorem nBatch_44_ok : nBatch_44.all NormalEntry.ok = true := by decide +kernel
def nBatch_45 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s4],3,19,8,10,1,2,1476975606509266,19250319105,1552963064196840,47,566⟩,
 ⟨[s0,s10,s1,s2,s4],4,14,8,10,1,2,1573888781551228,20514242574,1664055223729477,54,530⟩,
 ⟨[s0,s10,s1,s2,s4],4,15,8,10,1,2,1638924358318768,20968905771,1730084164367404,54,537⟩,
 ⟨[s0,s10,s1,s2,s4],5,9,8,10,1,2,1581199989497923,21778166043,1685502802038167,62,493⟩,
 ⟨[s0,s10,s1,s2,s4],6,8,8,10,1,2,1822805038258311,24860742300,1945209153816362,69,486⟩,
 ⟨[s0,s10,s1,s2,s4],2,30,8,10,1,2,1593618718299973,20714374818,1661293623636098,40,647⟩,
 ⟨[s0,s10,s1,s2,s4],2,48,6,10,1,2,2631791147219534,28898312364,2717193191359377,40,779⟩,
 ⟨[s0,s10,s1,s2,s4],2,54,6,10,1,2,3016669742881165,31626291546,3107980833288914,40,823⟩,
 ⟨[s0,s10,s1,s2,s4],3,23,8,10,1,2,1711976008989268,21068971893,1791919876506918,47,595⟩,
 ⟨[s0,s10,s1,s2,s4],3,25,8,10,1,2,1832715990263193,21978298287,1914638062695881,47,610⟩,
 ⟨[s0,s10,s1,s2,s4],3,26,8,10,1,2,1893895965511185,22432961484,1976807140401392,47,617⟩,
 ⟨[s0,s10,s1,s2,s4],3,27,8,10,1,2,1955615791682351,22887624681,2039516069030077,47,625⟩,
 ⟨[s0,s10,s1,s2,s4],3,28,8,10,1,2,2017875677643100,23342287878,2102765057448345,47,632⟩,
 ⟨[s0,s10,s1,s2,s4],3,52,6,10,1,2,3674296327779723,34254204606,3782924166565424,47,808⟩,
 ⟨[s0,s10,s1,s2,s4],4,19,8,10,1,2,1908480799953962,22787558559,2003614061484146,54,566⟩,
 ⟨[s0,s10,s1,s2,s4],4,25,8,10,1,2,2329071507082412,25515537741,2430164951834918,54,610⟩,
 ⟨[s0,s10,s1,s2,s5,s4],4,37,6,10,1,2,3213085432045784,30971496105,3326099243242934,54,698⟩,
 ⟨[s0,s10,s1,s2,s6,s4],4,38,6,10,1,2,3288375400633666,31426159302,3402382575701203,54,705⟩,
 ⟨[s0,s10,s1,s2,s6,s4],4,43,6,10,1,2,3686359482868239,33699475287,3805333477287711,54,742⟩,
 ⟨[s0,s10,s1,s2,s7,s4],4,50,6,10,1,2,4139344620774793,36882117666,4265272162286974,54,793⟩,
 ⟨[s0,s10,s1,s2,s4],5,12,8,10,1,2,1801870731976894,23142155634,1909166420366903,62,515⟩,
 ⟨[s0,s10,s1,s2,s4],5,24,8,10,1,2,2743169633098737,28598113998,2862436824887806,62,603⟩,
 ⟨[s0,s10,s1,s2,s8,s4],5,42,6,10,1,2,4269129384153835,36782051544,4406353831041494,62,735⟩,
 ⟨[s0,s10,s1,s2,s4],6,24,8,10,1,2,3228716154048779,32135353452,3367150456744798,69,603⟩,
 ⟨[s0,s10,s1,s2,s4],7,3,10,10,1,2,1662885650296356,26124665769,1799357953610514,76,449⟩,
 ⟨[s0,s10,s1,s2,s3],2,15,8,10,1,2,862365659487029,13894426863,915267949153389,40,537⟩,
 ⟨[s0,s10,s1,s2,s3],2,24,8,10,1,2,1286529838810677,17986395636,1348295697878896,40,603⟩,
 ⟨[s0,s10,s1,s2,s3],3,15,8,10,1,2,1250644598363964,17431666317,1322675646221462,47,537⟩,
 ⟨[s0,s10,s1,s2,s3],3,19,8,10,1,2,1476975606509266,19250319105,1552963064196840,47,566⟩,
 ⟨[s0,s10,s1,s2,s3],4,14,8,10,1,2,1573888781551228,20514242574,1664055223729477,54,530⟩,
 ⟨[s0,s10,s1,s2,s3],4,15,8,10,1,2,1638924358318768,20968905771,1730084164367404,54,537⟩,
 ⟨[s0,s10,s1,s2,s3],5,9,8,10,1,2,1581199989497923,21778166043,1685502802038167,62,493⟩
]
theorem nBatch_45_ok : nBatch_45.all NormalEntry.ok = true := by decide +kernel
def nBatch_46 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s3],6,8,8,10,1,2,1822805038258311,24860742300,1945209153816362,69,486⟩,
 ⟨[s0,s10,s1,s2,s3],2,30,8,10,1,2,1593618718299973,20714374818,1661293623636098,40,647⟩,
 ⟨[s0,s10,s1,s2,s3],2,48,6,10,1,2,2631791147219534,28898312364,2717193191359377,40,779⟩,
 ⟨[s0,s10,s1,s2,s3],2,54,6,10,1,2,3016669742881165,31626291546,3107980833288914,40,823⟩,
 ⟨[s0,s10,s1,s2,s3],3,23,8,10,1,2,1711976008989268,21068971893,1791919876506918,47,595⟩,
 ⟨[s0,s10,s1,s2,s3],3,25,8,10,1,2,1832715990263193,21978298287,1914638062695881,47,610⟩,
 ⟨[s0,s10,s1,s2,s3],3,26,8,10,1,2,1893895965511185,22432961484,1976807140401392,47,617⟩,
 ⟨[s0,s10,s1,s2,s3],3,27,8,10,1,2,1955615791682351,22887624681,2039516069030077,47,625⟩,
 ⟨[s0,s10,s1,s2,s3],3,28,8,10,1,2,2017875677643100,23342287878,2102765057448345,47,632⟩,
 ⟨[s0,s10,s1,s2,s3],3,52,6,10,1,2,3674296327779723,34254204606,3782924166565424,47,808⟩,
 ⟨[s0,s10,s1,s2,s3],4,19,8,10,1,2,1908480799953962,22787558559,2003614061484146,54,566⟩,
 ⟨[s0,s10,s1,s2,s3],4,25,8,10,1,2,2329071507082412,25515537741,2430164951834918,54,610⟩,
 ⟨[s0,s10,s1,s2,s5,s3],4,37,6,10,1,2,3213085432045784,30971496105,3326099243242934,54,698⟩,
 ⟨[s0,s10,s1,s2,s6,s3],4,38,6,10,1,2,3288375400633666,31426159302,3402382575701203,54,705⟩,
 ⟨[s0,s10,s1,s2,s6,s3],4,43,6,10,1,2,3686359482868239,33699475287,3805333477287711,54,742⟩,
 ⟨[s0,s10,s1,s2,s7,s3],4,50,6,10,1,2,4139344620774793,36882117666,4265272162286974,54,793⟩,
 ⟨[s0,s10,s1,s2,s3],5,12,8,10,1,2,1801870731976894,23142155634,1909166420366903,62,515⟩,
 ⟨[s0,s10,s1,s2,s3],5,24,8,10,1,2,2743169633098737,28598113998,2862436824887806,62,603⟩,
 ⟨[s0,s10,s1,s2,s8,s3],5,42,6,10,1,2,4269129384153835,36782051544,4406353831041494,62,735⟩,
 ⟨[s0,s10,s1,s2,s3],6,24,8,10,1,2,3228716154048779,32135353452,3367150456744798,69,603⟩,
 ⟨[s0,s10,s1,s2,s3],7,3,10,10,1,2,1662885650296356,26124665769,1799357953610514,76,449⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,15,8,10,1,2,862365659487029,13894426863,915267949153389,40,537⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,24,8,10,1,2,1286529838810677,17986395636,1348295697878896,40,603⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,15,8,10,1,2,1250644598363964,17431666317,1322675646221462,47,537⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,19,8,10,1,2,1476975606509266,19250319105,1552963064196840,47,566⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,14,8,10,1,2,1573888781551228,20514242574,1664055223729477,54,530⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,15,8,10,1,2,1638924358318768,20968905771,1730084164367404,54,537⟩,
 ⟨[s0,s10,s1,s2,s3,s4],5,9,8,10,1,2,1581199989497923,21778166043,1685502802038167,62,493⟩,
 ⟨[s0,s10,s1,s2,s3,s4],6,8,8,10,1,2,1822805038258311,24860742300,1945209153816362,69,486⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,30,8,10,1,2,1593618718299973,20714374818,1661293623636098,40,647⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,48,6,10,1,2,2631791147219534,28898312364,2717193191359377,40,779⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,54,6,10,1,2,3016669742881165,31626291546,3107980833288914,40,823⟩
]
theorem nBatch_46_ok : nBatch_46.all NormalEntry.ok = true := by decide +kernel
def nBatch_47 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s3,s4],3,23,8,10,1,2,1711976008989268,21068971893,1791919876506918,47,595⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,25,8,10,1,2,1832715990263193,21978298287,1914638062695881,47,610⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,26,8,10,1,2,1893895965511185,22432961484,1976807140401392,47,617⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,27,8,10,1,2,1955615791682351,22887624681,2039516069030077,47,625⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,28,8,10,1,2,2017875677643100,23342287878,2102765057448345,47,632⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,52,6,10,1,2,3674296327779723,34254204606,3782924166565424,47,808⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,19,8,10,1,2,1908480799953962,22787558559,2003614061484146,54,566⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,25,8,10,1,2,2329071507082412,25515537741,2430164951834918,54,610⟩,
 ⟨[s0,s10,s1,s2,s5,s3,s4],4,37,6,10,1,2,3213085432045784,30971496105,3326099243242934,54,698⟩,
 ⟨[s0,s10,s1,s2,s6,s3,s4],4,38,6,10,1,2,3288375400633666,31426159302,3402382575701203,54,705⟩,
 ⟨[s0,s10,s1,s2,s6,s3,s4],4,43,6,10,1,2,3686359482868239,33699475287,3805333477287711,54,742⟩,
 ⟨[s0,s10,s1,s2,s7,s3,s4],4,50,6,10,1,2,4139344620774793,36882117666,4265272162286974,54,793⟩,
 ⟨[s0,s10,s1,s2,s3,s4],5,12,8,10,1,2,1801870731976894,23142155634,1909166420366903,62,515⟩,
 ⟨[s0,s10,s1,s2,s3,s4],5,24,8,10,1,2,2743169633098737,28598113998,2862436824887806,62,603⟩,
 ⟨[s0,s10,s1,s2,s8,s3,s4],5,42,6,10,1,2,4269129384153835,36782051544,4406353831041494,62,735⟩,
 ⟨[s0,s10,s1,s2,s3,s4],6,24,8,10,1,2,3228716154048779,32135353452,3367150456744798,69,603⟩,
 ⟨[s0,s10,s1,s2,s3,s4],7,3,10,10,1,2,1662885650296356,26124665769,1799357953610514,76,449⟩,
 ⟨[s12,s13,s1,s2],2,15,8,10,1,1,729452187341113,10143486750,814626667217828,57,1159⟩,
 ⟨[s12,s13,s1,s2],2,24,8,10,1,1,982715644506741,12124246800,1081123792231936,57,1250⟩,
 ⟨[s12,s13,s1,s2],3,15,8,10,1,1,1078339967690718,13564596750,1195137552158141,67,1159⟩,
 ⟨[s12,s13,s1,s2],3,19,8,10,1,1,1213337318046568,14444934550,1336033578320343,67,1199⟩,
 ⟨[s12,s13,s1,s2],4,14,8,10,1,1,1387870246039164,16765622300,1534812004732839,77,1149⟩,
 ⟨[s12,s13,s1,s2],4,15,8,10,1,1,1427228517751682,16985706750,1575649206809813,77,1159⟩,
 ⟨[s12,s13,s1,s2],5,9,8,10,1,1,1506313619336654,19086310050,1677458262321549,87,1098⟩,
 ⟨[s12,s13,s1,s2],6,8,8,10,1,1,1768087223495454,22287335600,1969341949403657,98,1088⟩,
 ⟨[s12,s13,s1,s2],2,30,8,10,1,1,1161523254991652,13444753500,1268753847949167,57,1311⟩,
 ⟨[s12,s13,s1,s2],2,35,8,10,1,1,1316930635475447,14545175750,1431513266126562,57,1362⟩,
 ⟨[s12,s13,s1,s2],2,41,8,10,1,1,1510433050685079,15865682450,1633838126568514,57,1423⟩,
 ⟨[s12,s13,s1,s2],2,48,8,10,1,1,1745856125148663,17406273600,1879554053803138,57,1494⟩,
 ⟨[s12,s13,s1,s2],2,54,8,10,1,1,1955936118789169,18726780300,2098456492675964,57,1556⟩,
 ⟨[s12,s13,s1,s2],3,23,8,10,1,1,1351632339968862,15325272350,1480227276048989,67,1240⟩,
 ⟨[s12,s13,s1,s2],3,25,8,10,1,1,1422016514206032,15765441250,1553560788189335,67,1261⟩
]
theorem nBatch_47_ok : nBatch_47.all NormalEntry.ok = true := by decide +kernel
def nBatch_48 : List NormalEntry := [
 ⟨[s12,s13,s1,s2],3,26,8,10,1,1,1457517783055793,15985525700,1590536725990684,67,1271⟩,
 ⟨[s12,s13,s1,s2],3,27,8,10,1,1,1493225116804969,16205610150,1627718728691448,67,1281⟩,
 ⟨[s12,s13,s1,s2],3,28,8,10,1,1,1529415122768836,16425694600,1665383403606903,67,1291⟩,
 ⟨[s12,s13,s1,s2],3,34,8,10,1,1,1751156074515728,17746201300,1895972369063323,67,1352⟩,
 ⟨[s12,s13,s1,s2],3,39,8,10,1,1,1941784860550776,18846623550,2093974499856311,67,1403⟩,
 ⟨[s12,s13,s1,s2],3,42,8,10,1,1,2058712558746149,19506876900,2215326204906448,67,1433⟩,
 ⟨[s12,s13,s1,s2],3,44,8,10,1,1,2137727005530174,19947045800,2297289989593649,67,1454⟩,
 ⟨[s12,s13,s1,s2],3,52,8,10,1,1,2462286049462435,21707721400,2633646385138614,67,1535⟩,
 ⟨[s12,s13,s1,s2],4,19,8,10,1,1,1586722769080957,17866044550,1741059179596912,77,1199⟩,
 ⟨[s12,s13,s1,s2],4,25,8,10,1,1,1832147310862571,19186551250,1995357303565262,77,1261⟩,
 ⟨[s12,s13,s1,s2],4,33,8,10,1,1,2173206641628024,20947226850,2348248077246363,77,1342⟩,
 ⟨[s12,s13,s1,s2],4,36,8,10,1,1,2304891179151535,21607480200,2484369405863242,77,1372⟩,
 ⟨[s12,s13,s1,s2],4,37,8,10,1,1,2349211123706257,21827564650,2530168280782420,77,1383⟩,
 ⟨[s12,s13,s1,s2],4,43,8,10,1,1,2619593772852885,23148071350,2809424512115784,77,1444⟩,
 ⟨[s12,s13,s1,s2,s7],4,50,8,10,1,1,3400052958170409,32214364000,3600243735686000,77,1429⟩,
 ⟨[s12,s13,s1,s2],5,12,8,10,1,1,1640287903311527,19746563400,1815882121628394,87,1128⟩,
 ⟨[s12,s13,s1,s2],5,24,8,10,1,1,2194734519474622,22387576800,2388127039119377,87,1250⟩,
 ⟨[s12,s13,s1,s2],5,34,8,10,1,1,2682621693268200,24588421300,2890846130686195,87,1352⟩,
 ⟨[s12,s13,s1,s2],7,4,8,10,1,1,1859736252710514,24828107800,2086617394907109,108,1047⟩,
 ⟨[s12,s13,s1,s2],6,24,8,10,1,1,2598741470373117,25808686800,2823795447324392,98,1250⟩,
 ⟨[s12,s13,s1,s2,s4],2,30,8,10,1,1,1975536742403346,33428036570,2082787318643931,40,647⟩,
 ⟨[s12,s13,s1,s2,s4],2,35,8,10,1,1,2289021929425088,37047422935,2403627062323388,40,683⟩,
 ⟨[s12,s13,s1,s2,s4],2,41,8,10,1,1,2684724455131668,41390686573,2808155056019226,40,727⟩,
 ⟨[s12,s13,s1,s2,s4],2,48,8,10,1,1,3173291878339244,46457827484,3307018858547603,40,779⟩,
 ⟨[s12,s13,s1,s2,s4],2,54,8,10,1,1,3615133497726453,50801091122,3757685945924070,40,823⟩,
 ⟨[s12,s13,s1,s2,s4],3,23,8,10,1,1,2160835049139329,34216754849,2289448876701955,47,595⟩,
 ⟨[s12,s13,s1,s2,s4],3,25,8,10,1,1,2299839141029645,35664509395,2431403314081093,47,610⟩,
 ⟨[s12,s13,s1,s2,s4],3,26,8,10,1,1,2370218889350092,36388386668,2503258235145951,47,617⟩,
 ⟨[s12,s13,s1,s2,s4],3,27,8,10,1,1,2441183633475467,37112263941,2575698152015737,47,625⟩,
 ⟨[s12,s13,s1,s2,s4],3,28,8,10,1,1,2513010105492993,37836141214,2648999796777674,47,632⟩,
 ⟨[s12,s13,s1,s2,s4],3,34,8,10,1,1,2956528453660174,42179404852,3101369181411321,47,676⟩,
 ⟨[s12,s13,s1,s2,s4],3,39,8,10,1,1,3342394063908919,45798791217,3494610655382121,47,713⟩
]
theorem nBatch_48_ok : nBatch_48.all NormalEntry.ok = true := by decide +kernel
def nBatch_49 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s4],3,42,8,10,1,1,3581011827983521,47970423036,3737653937689956,47,735⟩,
 ⟨[s12,s13,s1,s2,s4],3,44,8,10,1,1,3743047927775130,49418177582,3902640382970387,47,749⟩,
 ⟨[s12,s13,s1,s2,s4],3,52,8,10,1,1,4414853230893589,55209195766,4586247068044134,47,808⟩,
 ⟨[s12,s13,s1,s2,s4],4,19,8,10,1,1,2440151115074337,37177104947,2594506836650689,54,566⟩,
 ⟨[s12,s13,s1,s2,s4],4,25,8,10,1,1,2922382469116900,41520368585,3085614795636926,54,610⟩,
 ⟨[s12,s13,s1,s2,s4],4,33,8,10,1,1,3600407915379909,47311386769,3775475715158167,54,669⟩,
 ⟨[s12,s13,s1,s2,s4],4,36,8,10,1,1,3864708094218358,49483018588,4044214196468453,54,691⟩,
 ⟨[s12,s13,s1,s2,s5,s4],4,37,8,10,1,1,3938442743629546,50206895861,4119428280036920,54,698⟩,
 ⟨[s12,s13,s1,s2,s6,s4],4,38,8,10,1,1,4025137586751849,50930773134,4207602557316502,54,705⟩,
 ⟨[s12,s13,s1,s2,s6,s4],4,43,8,10,1,1,4480919442042664,54550159499,4670781583393712,54,742⟩,
 ⟨[s12,s13,s1,s2,s7,s4],4,50,8,10,1,1,5016986977523806,59617300410,5217205157975807,54,793⟩,
 ⟨[s12,s13,s1,s2,s4],5,12,8,10,1,1,2370192130852363,37965823226,2545804568429056,62,515⟩,
 ⟨[s12,s13,s1,s2,s4],5,24,8,10,1,1,3451050763640662,46652350502,3644467548059119,62,603⟩,
 ⟨[s12,s13,s1,s2,s11,s4],5,34,8,10,1,1,4419303830836741,53891123232,4627557570956668,62,676⟩,
 ⟨[s12,s13,s1,s2,s8,s4],5,42,8,10,1,1,5200278814112974,59682141416,5420402118794077,62,735⟩,
 ⟨[s12,s13,s1,s2,s4],6,24,8,10,1,1,4061554061790884,52508209692,4286634738265051,69,603⟩,
 ⟨[s12,s13,s1,s2,s4],7,4,8,10,1,1,2438153053569384,43886523422,2665053254181601,76,456⟩,
 ⟨[s12,s13,s1,s2,s3],2,30,8,10,1,1,1975536742403346,33428036570,2082787318643931,40,647⟩,
 ⟨[s12,s13,s1,s2,s3],2,35,8,10,1,1,2289021929425088,37047422935,2403627062323388,40,683⟩,
 ⟨[s12,s13,s1,s2,s3],2,41,8,10,1,1,2684724455131668,41390686573,2808155056019226,40,727⟩,
 ⟨[s12,s13,s1,s2,s3],2,48,8,10,1,1,3173291878339244,46457827484,3307018858547603,40,779⟩,
 ⟨[s12,s13,s1,s2,s3],2,54,8,10,1,1,3615133497726453,50801091122,3757685945924070,40,823⟩,
 ⟨[s12,s13,s1,s2,s3],3,23,8,10,1,1,2160835049139329,34216754849,2289448876701955,47,595⟩,
 ⟨[s12,s13,s1,s2,s3],3,25,8,10,1,1,2299839141029645,35664509395,2431403314081093,47,610⟩,
 ⟨[s12,s13,s1,s2,s3],3,26,8,10,1,1,2370218889350092,36388386668,2503258235145951,47,617⟩,
 ⟨[s12,s13,s1,s2,s3],3,27,8,10,1,1,2441183633475467,37112263941,2575698152015737,47,625⟩,
 ⟨[s12,s13,s1,s2,s3],3,28,8,10,1,1,2513010105492993,37836141214,2648999796777674,47,632⟩,
 ⟨[s12,s13,s1,s2,s3],3,34,8,10,1,1,2956528453660174,42179404852,3101369181411321,47,676⟩,
 ⟨[s12,s13,s1,s2,s3],3,39,8,10,1,1,3342394063908919,45798791217,3494610655382121,47,713⟩,
 ⟨[s12,s13,s1,s2,s3],3,42,8,10,1,1,3581011827983521,47970423036,3737653937689956,47,735⟩,
 ⟨[s12,s13,s1,s2,s3],3,44,8,10,1,1,3743047927775130,49418177582,3902640382970387,47,749⟩,
 ⟨[s12,s13,s1,s2,s3],3,52,8,10,1,1,4414853230893589,55209195766,4586247068044134,47,808⟩
]
theorem nBatch_49_ok : nBatch_49.all NormalEntry.ok = true := by decide +kernel
def nBatch_50 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s3],4,19,8,10,1,1,2440151115074337,37177104947,2594506836650689,54,566⟩,
 ⟨[s12,s13,s1,s2,s3],4,25,8,10,1,1,2922382469116900,41520368585,3085614795636926,54,610⟩,
 ⟨[s12,s13,s1,s2,s3],4,33,8,10,1,1,3600407915379909,47311386769,3775475715158167,54,669⟩,
 ⟨[s12,s13,s1,s2,s3],4,36,8,10,1,1,3864708094218358,49483018588,4044214196468453,54,691⟩,
 ⟨[s12,s13,s1,s2,s5,s3],4,37,8,10,1,1,3938442743629546,50206895861,4119428280036920,54,698⟩,
 ⟨[s12,s13,s1,s2,s6,s3],4,38,8,10,1,1,4025137586751849,50930773134,4207602557316502,54,705⟩,
 ⟨[s12,s13,s1,s2,s6,s3],4,43,8,10,1,1,4480919442042664,54550159499,4670781583393712,54,742⟩,
 ⟨[s12,s13,s1,s2,s7,s3],4,50,8,10,1,1,5016986977523806,59617300410,5217205157975807,54,793⟩,
 ⟨[s12,s13,s1,s2,s3],5,12,8,10,1,1,2370192130852363,37965823226,2545804568429056,62,515⟩,
 ⟨[s12,s13,s1,s2,s3],5,24,8,10,1,1,3451050763640662,46652350502,3644467548059119,62,603⟩,
 ⟨[s12,s13,s1,s2,s3],5,34,8,10,1,1,4419303830836741,53891123232,4627557570956668,62,676⟩,
 ⟨[s12,s13,s1,s2,s8,s3],5,42,8,10,1,1,5200278814112974,59682141416,5420402118794077,62,735⟩,
 ⟨[s12,s13,s1,s2,s3],6,24,8,10,1,1,4061554061790884,52508209692,4286634738265051,69,603⟩,
 ⟨[s12,s13,s1,s2,s3],7,4,8,10,1,1,2438153053569384,43886523422,2665053254181601,76,456⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,30,8,10,1,1,1975536742403346,33428036570,2082787318643931,40,647⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,35,8,10,1,1,2289021929425088,37047422935,2403627062323388,40,683⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,41,8,10,1,1,2684724455131668,41390686573,2808155056019226,40,727⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,48,8,10,1,1,3173291878339244,46457827484,3307018858547603,40,779⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,54,8,10,1,1,3615133497726453,50801091122,3757685945924070,40,823⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,23,8,10,1,1,2160835049139329,34216754849,2289448876701955,47,595⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,25,8,10,1,1,2299839141029645,35664509395,2431403314081093,47,610⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,26,8,10,1,1,2370218889350092,36388386668,2503258235145951,47,617⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,27,8,10,1,1,2441183633475467,37112263941,2575698152015737,47,625⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,28,8,10,1,1,2513010105492993,37836141214,2648999796777674,47,632⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,34,8,10,1,1,2956528453660174,42179404852,3101369181411321,47,676⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,39,8,10,1,1,3342394063908919,45798791217,3494610655382121,47,713⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,42,8,10,1,1,3581011827983521,47970423036,3737653937689956,47,735⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,44,8,10,1,1,3743047927775130,49418177582,3902640382970387,47,749⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,52,8,10,1,1,4414853230893589,55209195766,4586247068044134,47,808⟩,
 ⟨[s12,s13,s1,s2,s3,s4],4,19,8,10,1,1,2440151115074337,37177104947,2594506836650689,54,566⟩,
 ⟨[s12,s13,s1,s2,s3,s4],4,25,8,10,1,1,2922382469116900,41520368585,3085614795636926,54,610⟩,
 ⟨[s12,s13,s1,s2,s3,s4],4,33,8,10,1,1,3600407915379909,47311386769,3775475715158167,54,669⟩
]
theorem nBatch_50_ok : nBatch_50.all NormalEntry.ok = true := by decide +kernel
def nBatch_51 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s3,s4],4,36,8,10,1,1,3864708094218358,49483018588,4044214196468453,54,691⟩,
 ⟨[s12,s13,s1,s2,s5,s3,s4],4,37,8,10,1,1,3938442743629546,50206895861,4119428280036920,54,698⟩,
 ⟨[s12,s13,s1,s2,s6,s3,s4],4,38,8,10,1,1,4025137586751849,50930773134,4207602557316502,54,705⟩,
 ⟨[s12,s13,s1,s2,s6,s3,s4],4,43,8,10,1,1,4480919442042664,54550159499,4670781583393712,54,742⟩,
 ⟨[s12,s13,s1,s2,s7,s3,s4],4,50,8,10,1,1,5016986977523806,59617300410,5217205157975807,54,793⟩,
 ⟨[s12,s13,s1,s2,s3,s4],5,12,8,10,1,1,2370192130852363,37965823226,2545804568429056,62,515⟩,
 ⟨[s12,s13,s1,s2,s3,s4],5,24,8,10,1,1,3451050763640662,46652350502,3644467548059119,62,603⟩,
 ⟨[s12,s13,s1,s2,s3,s4],5,34,8,10,1,1,4419303830836741,53891123232,4627557570956668,62,676⟩,
 ⟨[s12,s13,s1,s2,s8,s3,s4],5,42,8,10,1,1,5200278814112974,59682141416,5420402118794077,62,735⟩,
 ⟨[s12,s13,s1,s2,s3,s4],6,24,8,10,1,1,4061554061790884,52508209692,4286634738265051,69,603⟩,
 ⟨[s12,s13,s1,s2,s3,s4],7,4,8,10,1,1,2438153053569384,43886523422,2665053254181601,76,456⟩,
 ⟨[s0,s13,s1,s2],2,15,8,10,1,2,457480651248046,6279704550,510375326192093,57,1159⟩,
 ⟨[s0,s13,s1,s2],2,24,8,10,1,2,634495238113107,7567696080,696250678481770,57,1250⟩,
 ⟨[s0,s13,s1,s2],3,15,8,10,1,2,683577920701800,8346230550,755599883123531,67,1159⟩,
 ⟨[s0,s13,s1,s2],3,19,8,10,1,2,779475282197322,8918671230,855452408237021,67,1199⟩,
 ⟨[s0,s13,s1,s2],4,14,8,10,1,2,881743990611577,10269646380,971900188193632,77,1149⟩,
 ⟨[s0,s13,s1,s2],4,15,8,10,1,2,909675683435720,10412756550,1000824933335135,77,1159⟩,
 ⟨[s0,s13,s1,s2],5,9,8,10,1,2,942687581574963,11620621530,1046980236570694,87,1098⟩,
 ⟨[s0,s13,s1,s2],6,8,8,10,1,2,1104983024825408,13544037360,1227375823678519,98,1088⟩,
 ⟨[s0,s13,s1,s2],2,30,8,10,1,2,758856916648256,8426357100,826519533966663,57,1311⟩,
 ⟨[s0,s13,s1,s2],2,35,8,10,1,2,868431464566900,9141907950,941016729343427,57,1362⟩,
 ⟨[s0,s13,s1,s2],2,41,8,10,1,2,1009459695662498,10000568970,1087952137388769,57,1423⟩,
 ⟨[s0,s13,s1,s2],3,23,8,10,1,2,877639743804417,9491111910,957572033462084,67,1240⟩,
 ⟨[s0,s13,s1,s2],3,25,8,10,1,2,927568242235952,9777332250,1009478113702603,67,1261⟩,
 ⟨[s0,s13,s1,s2],3,26,8,10,1,2,952744072839154,9920442420,1035642735210297,67,1271⟩,
 ⟨[s0,s13,s1,s2],3,27,8,10,1,2,978060906569122,10063552590,1061948359844757,67,1281⟩,
 ⟨[s0,s13,s1,s2],3,28,8,10,1,2,1003518820237082,10206662760,1088395064417209,67,1291⟩,
 ⟨[s0,s13,s1,s2],3,34,8,10,1,2,1160416888335594,11065323780,1251225877942673,67,1352⟩,
 ⟨[s0,s13,s1,s2],3,39,8,10,1,2,1301394659282911,11780874630,1397147603412450,67,1403⟩,
 ⟨[s0,s13,s1,s2],3,42,8,10,1,2,1388038475352995,12210205140,1486757792196010,67,1433⟩,
 ⟨[s0,s13,s1,s2],3,44,8,10,1,2,1446658136728507,12496425480,1547355035380506,67,1454⟩,
 ⟨[s0,s13,s1,s2],4,19,8,10,1,2,1024211901125025,10985197230,1119333360293880,77,1199⟩
]
theorem nBatch_51_ok : nBatch_51.all NormalEntry.ok = true := by decide +kernel
def nBatch_52 : List NormalEntry := [
 ⟨[s0,s13,s1,s2],4,25,8,10,1,2,1200267450655543,11843858250,1301347223728558,77,1261⟩,
 ⟨[s0,s13,s1,s2],4,33,8,10,1,2,1442906563193948,12988739610,1551930754805843,77,1342⟩,
 ⟨[s0,s13,s1,s2],4,36,8,10,1,2,1541080327155283,13418070120,1653083675719258,77,1372⟩,
 ⟨[s0,s13,s1,s2],4,37,8,10,1,2,1574223903318192,13561180290,1687220304199527,77,1383⟩,
 ⟨[s0,s13,s1,s2],4,43,8,10,1,2,1776685111591634,14419841310,1895639826377129,77,1444⟩,
 ⟨[s0,s13,s1,s2,s7],4,50,6,10,0,1,2487199926722517,19967522400,2613110553639432,77,1429⟩,
 ⟨[s0,s13,s1,s2],5,12,8,10,1,2,1038627192638220,12049952040,1145911788824635,87,1128⟩,
 ⟨[s0,s13,s1,s2],5,24,8,10,1,2,1438610767610183,13767274080,1557863128559334,87,1250⟩,
 ⟨[s0,s13,s1,s2],5,34,8,10,1,2,1790197666883353,15198375780,1919423165134784,87,1352⟩,
 ⟨[s0,s13,s1,s2],7,4,8,10,1,2,1137559847095415,15038122680,1275026757312278,108,1047⟩,
 ⟨[s0,s13,s1,s2],6,25,8,10,1,2,1745665417350250,15976910250,1885084993635993,98,1261⟩,
 ⟨[s0,s13,s1,s2,s4],2,15,8,10,1,2,854109612520069,13894426863,907011902186429,40,537⟩,
 ⟨[s0,s13,s1,s2,s4],2,24,8,10,1,2,1271322092919563,17986395636,1333087951987782,40,603⟩,
 ⟨[s0,s13,s1,s2,s4],3,15,8,10,1,2,1233460737992907,17431666317,1305491785850405,47,537⟩,
 ⟨[s0,s13,s1,s2,s4],3,19,8,10,1,2,1455986131382936,19250319105,1531973589070510,47,566⟩,
 ⟨[s0,s13,s1,s2,s4],4,14,8,10,1,2,1548255609464399,20514242574,1638422051642648,54,530⟩,
 ⟨[s0,s13,s1,s2,s4],4,15,8,10,1,2,1612812636060810,20968905771,1703972442109446,54,537⟩,
 ⟨[s0,s13,s1,s2,s4],5,9,8,10,1,2,1549516094935426,21778166043,1653818907475670,62,493⟩,
 ⟨[s0,s13,s1,s2,s4],6,8,8,10,1,2,1783387362606938,24860742300,1905791478164989,69,486⟩,
 ⟨[s0,s13,s1,s2,s4],2,30,8,10,1,2,1572870404059950,20714374818,1640545309396075,40,647⟩,
 ⟨[s0,s13,s1,s2,s4],2,35,8,10,1,2,1840522758516541,22987690803,1913121869075921,40,683⟩,
 ⟨[s0,s13,s1,s2,s4],2,41,8,10,1,2,2183751100109087,25715669985,2262259256936373,40,727⟩,
 ⟨[s0,s13,s1,s2,s4],3,23,8,10,1,2,1686842452974885,21068971893,1766786320492535,47,595⟩,
 ⟨[s0,s13,s1,s2,s4],3,25,8,10,1,2,1805390869059564,21978298287,1887312941492252,47,610⟩,
 ⟨[s0,s13,s1,s2,s4],3,26,8,10,1,2,1865445179133452,22432961484,1948356354023659,47,617⟩,
 ⟨[s0,s13,s1,s2,s4],3,27,8,10,1,2,1926019423239621,22887624681,2009919700587347,47,625⟩,
 ⟨[s0,s13,s1,s2,s4],3,28,8,10,1,2,1987113802961239,23342287878,2072003182766484,47,632⟩,
 ⟨[s0,s13,s1,s2,s4],3,34,8,10,1,2,2365789267480041,26070267060,2456613262030400,47,676⟩,
 ⟨[s0,s13,s1,s2,s4],3,39,8,10,1,2,2702003862641055,28343583045,2797773369479009,47,713⟩,
 ⟨[s0,s13,s1,s2,s4],3,42,8,10,1,2,2910337744590367,29707572636,3009074558800878,47,735⟩,
 ⟨[s0,s13,s1,s2,s4],3,44,8,10,1,2,3051979058973463,30616899030,3152694078099012,47,749⟩,
 ⟨[s0,s13,s1,s2,s4],4,19,8,10,1,2,1877640247118404,22787558559,1972773508648588,54,566⟩
]
theorem nBatch_52_ok : nBatch_52.all NormalEntry.ok = true := by decide +kernel
def nBatch_53 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s4],4,25,8,10,1,2,2290502608909872,25515537741,2391596053662378,54,610⟩,
 ⟨[s0,s13,s1,s2,s4],4,33,8,10,1,2,2870107836945834,29152843317,2979148192661436,54,669⟩,
 ⟨[s0,s13,s1,s2,s4],4,36,8,10,1,2,3100897242222106,30516832908,3212917689548869,54,691⟩,
 ⟨[s0,s13,s1,s2,s5,s4],4,37,8,10,1,2,3163455523241481,30971496105,3276469334438631,54,698⟩,
 ⟨[s0,s13,s1,s2,s6,s4],4,38,8,10,1,2,3238932891351183,31426159302,3352940066418720,54,705⟩,
 ⟨[s0,s13,s1,s2,s6,s4],4,43,8,10,1,2,3638010780781413,33699475287,3756984775200885,54,742⟩,
 ⟨[s0,s13,s1,s2,s7,s4],4,50,6,10,0,1,4104133946075914,36882117666,4230061487588095,54,793⟩,
 ⟨[s0,s13,s1,s2,s4],5,12,8,10,1,2,1768531420179057,23142155634,1875827108569066,62,515⟩,
 ⟨[s0,s13,s1,s2,s4],5,24,8,10,1,2,2694927011776224,28598113998,2814194203565293,62,603⟩,
 ⟨[s0,s13,s1,s2,s11,s4],5,34,8,10,1,2,3526879804451894,33144745968,3656123249073513,62,676⟩,
 ⟨[s0,s13,s1,s2,s8,s4],5,42,8,10,1,2,4207981246880406,36782051544,4345205693768065,62,735⟩,
 ⟨[s0,s13,s1,s2,s4],6,25,8,10,1,2,3260724928081753,32590016649,3400161117473895,69,610⟩,
 ⟨[s0,s13,s1,s2,s4],7,4,8,10,1,2,1722809768378877,26579328966,1860288219802026,76,456⟩,
 ⟨[s0,s13,s1,s2,s3],2,15,8,10,1,2,854109612520069,13894426863,907011902186429,40,537⟩,
 ⟨[s0,s13,s1,s2,s3],2,24,8,10,1,2,1271322092919563,17986395636,1333087951987782,40,603⟩,
 ⟨[s0,s13,s1,s2,s3],3,15,8,10,1,2,1233460737992907,17431666317,1305491785850405,47,537⟩,
 ⟨[s0,s13,s1,s2,s3],3,19,8,10,1,2,1455986131382936,19250319105,1531973589070510,47,566⟩,
 ⟨[s0,s13,s1,s2,s3],4,14,8,10,1,2,1548255609464399,20514242574,1638422051642648,54,530⟩,
 ⟨[s0,s13,s1,s2,s3],4,15,8,10,1,2,1612812636060810,20968905771,1703972442109446,54,537⟩,
 ⟨[s0,s13,s1,s2,s3],5,9,8,10,1,2,1549516094935426,21778166043,1653818907475670,62,493⟩,
 ⟨[s0,s13,s1,s2,s3],6,8,8,10,1,2,1783387362606938,24860742300,1905791478164989,69,486⟩,
 ⟨[s0,s13,s1,s2,s3],2,30,8,10,1,2,1572870404059950,20714374818,1640545309396075,40,647⟩,
 ⟨[s0,s13,s1,s2,s3],2,35,8,10,1,2,1840522758516541,22987690803,1913121869075921,40,683⟩,
 ⟨[s0,s13,s1,s2,s3],2,41,8,10,1,2,2183751100109087,25715669985,2262259256936373,40,727⟩,
 ⟨[s0,s13,s1,s2,s3],3,23,8,10,1,2,1686842452974885,21068971893,1766786320492535,47,595⟩,
 ⟨[s0,s13,s1,s2,s3],3,25,8,10,1,2,1805390869059564,21978298287,1887312941492252,47,610⟩,
 ⟨[s0,s13,s1,s2,s3],3,26,8,10,1,2,1865445179133452,22432961484,1948356354023659,47,617⟩,
 ⟨[s0,s13,s1,s2,s3],3,27,8,10,1,2,1926019423239621,22887624681,2009919700587347,47,625⟩,
 ⟨[s0,s13,s1,s2,s3],3,28,8,10,1,2,1987113802961239,23342287878,2072003182766484,47,632⟩,
 ⟨[s0,s13,s1,s2,s3],3,34,8,10,1,2,2365789267480041,26070267060,2456613262030400,47,676⟩,
 ⟨[s0,s13,s1,s2,s3],3,39,8,10,1,2,2702003862641055,28343583045,2797773369479009,47,713⟩,
 ⟨[s0,s13,s1,s2,s3],3,42,8,10,1,2,2910337744590367,29707572636,3009074558800878,47,735⟩
]
theorem nBatch_53_ok : nBatch_53.all NormalEntry.ok = true := by decide +kernel
def nBatch_54 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s3],3,44,8,10,1,2,3051979058973463,30616899030,3152694078099012,47,749⟩,
 ⟨[s0,s13,s1,s2,s3],4,19,8,10,1,2,1877640247118404,22787558559,1972773508648588,54,566⟩,
 ⟨[s0,s13,s1,s2,s3],4,25,8,10,1,2,2290502608909872,25515537741,2391596053662378,54,610⟩,
 ⟨[s0,s13,s1,s2,s3],4,33,8,10,1,2,2870107836945834,29152843317,2979148192661436,54,669⟩,
 ⟨[s0,s13,s1,s2,s3],4,36,8,10,1,2,3100897242222106,30516832908,3212917689548869,54,691⟩,
 ⟨[s0,s13,s1,s2,s5,s3],4,37,8,10,1,2,3163455523241481,30971496105,3276469334438631,54,698⟩,
 ⟨[s0,s13,s1,s2,s6,s3],4,38,8,10,1,2,3238932891351183,31426159302,3352940066418720,54,705⟩,
 ⟨[s0,s13,s1,s2,s6,s3],4,43,8,10,1,2,3638010780781413,33699475287,3756984775200885,54,742⟩,
 ⟨[s0,s13,s1,s2,s7,s3],4,50,6,10,0,1,4104133946075914,36882117666,4230061487588095,54,793⟩,
 ⟨[s0,s13,s1,s2,s3],5,12,8,10,1,2,1768531420179057,23142155634,1875827108569066,62,515⟩,
 ⟨[s0,s13,s1,s2,s3],5,24,8,10,1,2,2694927011776224,28598113998,2814194203565293,62,603⟩,
 ⟨[s0,s13,s1,s2,s3],5,34,8,10,1,2,3526879804451894,33144745968,3656123249073513,62,676⟩,
 ⟨[s0,s13,s1,s2,s8,s3],5,42,8,10,1,2,4207981246880406,36782051544,4345205693768065,62,735⟩,
 ⟨[s0,s13,s1,s2,s3],6,25,8,10,1,2,3260724928081753,32590016649,3400161117473895,69,610⟩,
 ⟨[s0,s13,s1,s2,s3],7,4,8,10,1,2,1722809768378877,26579328966,1860288219802026,76,456⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,15,8,10,1,2,854109612520069,13894426863,907011902186429,40,537⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,24,8,10,1,2,1271322092919563,17986395636,1333087951987782,40,603⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,15,8,10,1,2,1233460737992907,17431666317,1305491785850405,47,537⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,19,8,10,1,2,1455986131382936,19250319105,1531973589070510,47,566⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,14,8,10,1,2,1548255609464399,20514242574,1638422051642648,54,530⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,15,8,10,1,2,1612812636060810,20968905771,1703972442109446,54,537⟩,
 ⟨[s0,s13,s1,s2,s3,s4],5,9,8,10,1,2,1549516094935426,21778166043,1653818907475670,62,493⟩,
 ⟨[s0,s13,s1,s2,s3,s4],6,8,8,10,1,2,1783387362606938,24860742300,1905791478164989,69,486⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,30,8,10,1,2,1572870404059950,20714374818,1640545309396075,40,647⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,35,8,10,1,2,1840522758516541,22987690803,1913121869075921,40,683⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,41,8,10,1,2,2183751100109087,25715669985,2262259256936373,40,727⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,23,8,10,1,2,1686842452974885,21068971893,1766786320492535,47,595⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,25,8,10,1,2,1805390869059564,21978298287,1887312941492252,47,610⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,26,8,10,1,2,1865445179133452,22432961484,1948356354023659,47,617⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,27,8,10,1,2,1926019423239621,22887624681,2009919700587347,47,625⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,28,8,10,1,2,1987113802961239,23342287878,2072003182766484,47,632⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,34,8,10,1,2,2365789267480041,26070267060,2456613262030400,47,676⟩
]
theorem nBatch_54_ok : nBatch_54.all NormalEntry.ok = true := by decide +kernel
def nBatch_55 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s3,s4],3,39,8,10,1,2,2702003862641055,28343583045,2797773369479009,47,713⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,42,8,10,1,2,2910337744590367,29707572636,3009074558800878,47,735⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,44,8,10,1,2,3051979058973463,30616899030,3152694078099012,47,749⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,19,8,10,1,2,1877640247118404,22787558559,1972773508648588,54,566⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,25,8,10,1,2,2290502608909872,25515537741,2391596053662378,54,610⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,33,8,10,1,2,2870107836945834,29152843317,2979148192661436,54,669⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,36,8,10,1,2,3100897242222106,30516832908,3212917689548869,54,691⟩,
 ⟨[s0,s13,s1,s2,s5,s3,s4],4,37,8,10,1,2,3163455523241481,30971496105,3276469334438631,54,698⟩,
 ⟨[s0,s13,s1,s2,s6,s3,s4],4,38,8,10,1,2,3238932891351183,31426159302,3352940066418720,54,705⟩,
 ⟨[s0,s13,s1,s2,s6,s3,s4],4,43,8,10,1,2,3638010780781413,33699475287,3756984775200885,54,742⟩,
 ⟨[s0,s13,s1,s2,s7,s3,s4],4,50,6,10,0,1,4104133946075914,36882117666,4230061487588095,54,793⟩,
 ⟨[s0,s13,s1,s2,s3,s4],5,12,8,10,1,2,1768531420179057,23142155634,1875827108569066,62,515⟩,
 ⟨[s0,s13,s1,s2,s3,s4],5,24,8,10,1,2,2694927011776224,28598113998,2814194203565293,62,603⟩,
 ⟨[s0,s13,s1,s2,s3,s4],5,34,8,10,1,2,3526879804451894,33144745968,3656123249073513,62,676⟩,
 ⟨[s0,s13,s1,s2,s8,s3,s4],5,42,8,10,1,2,4207981246880406,36782051544,4345205693768065,62,735⟩,
 ⟨[s0,s13,s1,s2,s3,s4],6,25,8,10,1,2,3260724928081753,32590016649,3400161117473895,69,610⟩,
 ⟨[s0,s13,s1,s2,s3,s4],7,4,8,10,1,2,1722809768378877,26579328966,1860288219802026,76,456⟩,
 ⟨[s9,s10,s13,s1,s2],2,15,8,10,1,1,521641172547869,7539297000,585069189016132,57,1159⟩,
 ⟨[s9,s10,s13,s1,s2],2,24,8,10,1,1,713486527055240,9058027200,787252119262597,57,1250⟩,
 ⟨[s9,s10,s13,s1,s2],3,15,8,10,1,1,777643914524747,10043337000,864235213970707,67,1159⟩,
 ⟨[s9,s10,s13,s1,s2],3,19,8,10,1,1,880440326068735,10718328200,971643149272431,67,1199⟩,
 ⟨[s9,s10,s13,s1,s2],4,14,8,10,1,1,1003873341781423,12378629200,1112470781852778,77,1149⟩,
 ⟨[s9,s10,s13,s1,s2],4,15,8,10,1,1,1034013425914014,12547377000,1143768008337671,77,1159⟩,
 ⟨[s9,s10,s13,s1,s2],5,9,8,10,1,1,1082791655685044,14038930200,1208741098495378,87,1098⟩,
 ⟨[s9,s10,s13,s1,s2],6,8,8,10,1,1,1271179610981446,16374222400,1419101103114231,98,1088⟩,
 ⟨[s9,s10,s13,s1,s2],2,30,8,10,1,1,849419229000916,10070514000,930076538367669,57,1311⟩,
 ⟨[s9,s10,s13,s1,s2],2,35,8,10,1,1,967153918487153,10914253000,1053554325486736,57,1362⟩,
 ⟨[s9,s10,s13,s1,s2],2,41,8,10,1,1,1113784477019575,11926739800,1207076601178554,57,1423⟩,
 ⟨[s9,s10,s13,s1,s2],2,48,8,10,1,1,1293622110129446,13107974400,1394954570974387,57,1494⟩,
 ⟨[s9,s10,s13,s1,s2],3,23,8,10,1,1,986854197221226,11393319400,1082668544182658,67,1240⟩,
 ⟨[s9,s10,s13,s1,s2],3,25,8,10,1,1,1041033686948276,11730815000,1139153795788576,67,1261⟩,
 ⟨[s9,s10,s13,s1,s2],3,26,8,10,1,1,1068366584682181,11899562800,1167639574461915,67,1271⟩
]
theorem nBatch_55_ok : nBatch_55.all NormalEntry.ok = true := by decide +kernel
def nBatch_56 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2],3,27,8,10,1,1,1095861533723515,12068310600,1196287404442683,67,1281⟩,
 ⟨[s9,s10,s13,s1,s2],3,28,8,10,1,1,1123518610095456,12237058400,1225097361754058,67,1291⟩,
 ⟨[s9,s10,s13,s1,s2],3,34,8,10,1,1,1292864789758280,13249545200,1401360827053486,67,1352⟩,
 ⟨[s9,s10,s13,s1,s2],3,39,8,10,1,1,1438444072951101,14093284200,1552704514943477,67,1403⟩,
 ⟨[s9,s10,s13,s1,s2],3,42,8,10,1,1,1527736745560033,14599527600,1645455830370711,67,1433⟩,
 ⟨[s9,s10,s13,s1,s2],3,44,8,10,1,1,1588439820491644,14937023200,1708464667181190,67,1454⟩,
 ⟨[s9,s10,s13,s1,s2],3,52,8,10,1,1,1839047523074086,16287005600,1968295417279104,67,1535⟩,
 ⟨[s9,s10,s13,s1,s2],4,19,8,10,1,1,1156214473474466,13222368200,1270597625307331,77,1199⟩,
 ⟨[s9,s10,s13,s1,s2],4,25,8,10,1,1,1346331234877008,14234855000,1467657240823685,77,1261⟩,
 ⟨[s9,s10,s13,s1,s2],4,33,8,10,1,1,1608897305360641,15584837400,1739480450125734,77,1342⟩,
 ⟨[s9,s10,s13,s1,s2],4,36,8,10,1,1,1710034032420202,16091080800,1844088604242201,77,1372⟩,
 ⟨[s9,s10,s13,s1,s2],4,37,8,10,1,1,1744070482891596,16259828600,1879282197065897,77,1383⟩,
 ⟨[s9,s10,s13,s1,s2,s7],4,50,8,10,1,1,2659461411413636,23961896000,2809721484513863,77,1429⟩,
 ⟨[s9,s10,s13,s1,s2],5,12,8,10,1,1,1185888395902674,14545173600,1315322050008518,87,1128⟩,
 ⟨[s9,s10,s13,s1,s2],5,24,8,10,1,1,1614616666804598,16570147200,1757987166092482,87,1250⟩,
 ⟨[s9,s10,s13,s1,s2],5,34,8,10,1,1,1992029829841978,18257625200,2147014366781562,87,1352⟩,
 ⟨[s9,s10,s13,s1,s2],7,5,8,10,1,1,1363877491930497,18372019000,1531422657378185,108,1057⟩,
 ⟨[s9,s10,s13,s1,s2],7,7,8,10,1,1,1450030060239323,18709514600,1619915078868823,108,1077⟩,
 ⟨[s9,s10,s13,s1,s2],6,24,8,10,1,1,1914993623493997,19074187200,2081565758475390,98,1250⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,15,8,10,1,1,918270133819891,16716411880,981707327403034,40,537⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,24,8,10,1,1,1350313381861695,21602908816,1424091518950668,40,603⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,15,8,10,1,1,1327526731815854,21002537040,1414128990461854,47,537⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,19,8,10,1,1,1556951175254349,23174313456,1648166454443301,47,566⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,14,8,10,1,1,1670384960634245,24745718096,1778994767794496,54,530⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,15,8,10,1,1,1737150378539104,25288662200,1846917702247961,54,537⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,9,8,10,1,1,1689620169045506,26317122736,1815581890048376,62,493⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,8,8,10,1,1,1949583948762976,30060303792,2097519126977153,69,486⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,30,8,10,1,1,1663432716412609,24860573440,1744104815838802,40,647⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,35,8,10,1,1,1939245212436794,27575293960,2025662280477337,40,683⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,41,8,10,1,1,2288075881466164,30832958584,2381386911843927,40,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,48,8,10,1,1,2721057863320027,34633567312,2822411849757880,40,779⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,23,8,10,1,1,1796056906391693,25346089872,1891885206123597,47,595⟩
]
theorem nBatch_56_ok : nBatch_56.all NormalEntry.ok = true := by decide +kernel
def nBatch_57 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s4],3,25,8,10,1,1,1918856313771888,26431978080,2016991123775268,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,26,8,10,1,1,1981067690976480,26974922184,2080355756115598,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,27,8,10,1,1,2043820050394014,27517866288,2144261370668870,47,625⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,28,8,10,1,1,2107113592819612,28060810392,2208708168230206,47,632⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,34,8,10,1,1,2498237168902726,31318475016,2606751275127748,47,676⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,39,8,10,1,1,2839053276309244,34033195536,2953333658212956,47,713⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,42,8,10,1,1,3050036014797405,35662027848,3167776162108331,47,735⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,44,8,10,1,1,3193760742736600,36747916056,3313807400319002,47,749⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,52,8,10,1,1,3791614704505240,41091468888,3920887403173546,47,808⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,19,8,10,1,1,2009642819467846,27460438616,2124040209371127,54,566⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,25,8,10,1,1,2436566393131337,30718103240,2557908882326254,54,610⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,33,8,10,1,1,3036098579112526,35061656072,3166701200696291,54,669⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,36,8,10,1,1,3269850947487025,36690488384,3403926118716608,54,691⟩,
 ⟨[s9,s10,s13,s1,s2,s5,s4],4,37,8,10,1,1,3333302102814885,37233432488,3468534790593074,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s4],4,38,8,10,1,1,3409663014504498,37776376592,3546053218831293,54,705⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s4],4,43,8,10,1,1,3813073942224395,40491097112,3955251729294220,54,742⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s4],4,50,8,10,1,1,4276395430767032,44291705840,4426675833677099,54,793⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,12,8,10,1,1,1915792623443511,27945955048,2045239678330803,62,515⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,24,8,10,1,1,2870932910970638,34461284296,3014321301395618,62,603⟩,
 ⟨[s9,s10,s13,s1,s2,s11,s4],5,34,8,10,1,1,3728711967410519,39890725336,3883718137450239,62,676⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s4],5,42,8,10,1,1,4416624988510464,44234278168,4580925382241976,62,735⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,24,8,10,1,1,3377806214911764,38747409456,3544398023115413,69,603⟩,
 ⟨[s9,s10,s13,s1,s2,s4],7,5,8,10,1,1,1999901932840515,32717596640,2167461443865843,76,464⟩,
 ⟨[s9,s10,s13,s1,s2,s4],7,7,8,10,1,1,2188557775643647,33803484848,2358457888243395,76,478⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,15,8,10,1,1,918270133819891,16716411880,981707327403034,40,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,24,8,10,1,1,1350313381861695,21602908816,1424091518950668,40,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,15,8,10,1,1,1327526731815854,21002537040,1414128990461854,47,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,19,8,10,1,1,1556951175254349,23174313456,1648166454443301,47,566⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,14,8,10,1,1,1670384960634245,24745718096,1778994767794496,54,530⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,15,8,10,1,1,1737150378539104,25288662200,1846917702247961,54,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,9,8,10,1,1,1689620169045506,26317122736,1815581890048376,62,493⟩,
 ⟨[s9,s10,s13,s1,s2,s3],6,8,8,10,1,1,1949583948762976,30060303792,2097519126977153,69,486⟩
]
theorem nBatch_57_ok : nBatch_57.all NormalEntry.ok = true := by decide +kernel
def nBatch_58 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s3],2,30,8,10,1,1,1663432716412609,24860573440,1744104815838802,40,647⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,35,8,10,1,1,1939245212436794,27575293960,2025662280477337,40,683⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,41,8,10,1,1,2288075881466164,30832958584,2381386911843927,40,727⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,48,8,10,1,1,2721057863320027,34633567312,2822411849757880,40,779⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,23,8,10,1,1,1796056906391693,25346089872,1891885206123597,47,595⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,25,8,10,1,1,1918856313771888,26431978080,2016991123775268,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,26,8,10,1,1,1981067690976480,26974922184,2080355756115598,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,27,8,10,1,1,2043820050394014,27517866288,2144261370668870,47,625⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,28,8,10,1,1,2107113592819612,28060810392,2208708168230206,47,632⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,34,8,10,1,1,2498237168902726,31318475016,2606751275127748,47,676⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,39,8,10,1,1,2839053276309244,34033195536,2953333658212956,47,713⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,42,8,10,1,1,3050036014797405,35662027848,3167776162108331,47,735⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,44,8,10,1,1,3193760742736600,36747916056,3313807400319002,47,749⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,52,8,10,1,1,3791614704505240,41091468888,3920887403173546,47,808⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,19,8,10,1,1,2009642819467846,27460438616,2124040209371127,54,566⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,25,8,10,1,1,2436566393131337,30718103240,2557908882326254,54,610⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,33,8,10,1,1,3036098579112526,35061656072,3166701200696291,54,669⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,36,8,10,1,1,3269850947487025,36690488384,3403926118716608,54,691⟩,
 ⟨[s9,s10,s13,s1,s2,s5,s3],4,37,8,10,1,1,3333302102814885,37233432488,3468534790593074,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s3],4,38,8,10,1,1,3409663014504498,37776376592,3546053218831293,54,705⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s3],4,43,8,10,1,1,3813073942224395,40491097112,3955251729294220,54,742⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s3],4,50,8,10,1,1,4276395430767032,44291705840,4426675833677099,54,793⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,12,8,10,1,1,1915792623443511,27945955048,2045239678330803,62,515⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,24,8,10,1,1,2870932910970638,34461284296,3014321301395618,62,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,34,8,10,1,1,3728711967410519,39890725336,3883718137450239,62,676⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s3],5,42,8,10,1,1,4416624988510464,44234278168,4580925382241976,62,735⟩,
 ⟨[s9,s10,s13,s1,s2,s3],6,24,8,10,1,1,3377806214911764,38747409456,3544398023115413,69,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3],7,5,8,10,1,1,1999901932840515,32717596640,2167461443865843,76,464⟩,
 ⟨[s9,s10,s13,s1,s2,s3],7,7,8,10,1,1,2188557775643647,33803484848,2358457888243395,76,478⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,15,8,10,1,1,918270133819891,16716411880,981707327403034,40,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,24,8,10,1,1,1350313381861695,21602908816,1424091518950668,40,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,15,8,10,1,1,1327526731815854,21002537040,1414128990461854,47,537⟩
]
theorem nBatch_58_ok : nBatch_58.all NormalEntry.ok = true := by decide +kernel
def nBatch_59 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,19,8,10,1,1,1556951175254349,23174313456,1648166454443301,47,566⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,14,8,10,1,1,1670384960634245,24745718096,1778994767794496,54,530⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,15,8,10,1,1,1737150378539104,25288662200,1846917702247961,54,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],5,9,8,10,1,1,1689620169045506,26317122736,1815581890048376,62,493⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],6,8,8,10,1,1,1949583948762976,30060303792,2097519126977153,69,486⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,30,8,10,1,1,1663432716412609,24860573440,1744104815838802,40,647⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,35,8,10,1,1,1939245212436794,27575293960,2025662280477337,40,683⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,41,8,10,1,1,2288075881466164,30832958584,2381386911843927,40,727⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,48,8,10,1,1,2721057863320027,34633567312,2822411849757880,40,779⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,23,8,10,1,1,1796056906391693,25346089872,1891885206123597,47,595⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,25,8,10,1,1,1918856313771888,26431978080,2016991123775268,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,26,8,10,1,1,1981067690976480,26974922184,2080355756115598,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,27,8,10,1,1,2043820050394014,27517866288,2144261370668870,47,625⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,28,8,10,1,1,2107113592819612,28060810392,2208708168230206,47,632⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,34,8,10,1,1,2498237168902726,31318475016,2606751275127748,47,676⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,39,8,10,1,1,2839053276309244,34033195536,2953333658212956,47,713⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,42,8,10,1,1,3050036014797405,35662027848,3167776162108331,47,735⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,44,8,10,1,1,3193760742736600,36747916056,3313807400319002,47,749⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,52,8,10,1,1,3791614704505240,41091468888,3920887403173546,47,808⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,19,8,10,1,1,2009642819467846,27460438616,2124040209371127,54,566⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,25,8,10,1,1,2436566393131337,30718103240,2557908882326254,54,610⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,33,8,10,1,1,3036098579112526,35061656072,3166701200696291,54,669⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,36,8,10,1,1,3269850947487025,36690488384,3403926118716608,54,691⟩,
 ⟨[s9,s10,s13,s1,s2,s5,s3,s4],4,37,8,10,1,1,3333302102814885,37233432488,3468534790593074,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s3,s4],4,38,8,10,1,1,3409663014504498,37776376592,3546053218831293,54,705⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s3,s4],4,43,8,10,1,1,3813073942224395,40491097112,3955251729294220,54,742⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s3,s4],4,50,8,10,1,1,4276395430767032,44291705840,4426675833677099,54,793⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],5,12,8,10,1,1,1915792623443511,27945955048,2045239678330803,62,515⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],5,24,8,10,1,1,2870932910970638,34461284296,3014321301395618,62,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],5,34,8,10,1,1,3728711967410519,39890725336,3883718137450239,62,676⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s3,s4],5,42,8,10,1,1,4416624988510464,44234278168,4580925382241976,62,735⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],6,24,8,10,1,1,3377806214911764,38747409456,3544398023115413,69,603⟩
]
theorem nBatch_59_ok : nBatch_59.all NormalEntry.ok = true := by decide +kernel
def nBatch_60 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s3,s4],7,5,8,10,1,1,1999901932840515,32717596640,2167461443865843,76,464⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],7,7,8,10,1,1,2188557775643647,33803484848,2358457888243395,76,478⟩,
 ⟨[s0,s14],6,6,8,10,0,1,4032410502370580,13327917876,4152800221038355,226,3084⟩,
 ⟨[s9,s10],2,14,6,10,1,2,982553347446687,7370549200,1044832744388384,217,4159⟩,
 ⟨[s9,s10],3,10,8,10,1,2,1313796254342613,9199598000,1394623149091403,256,4003⟩,
 ⟨[s9,s10],4,9,8,10,1,2,1746998289055712,11534890200,1849810017365557,295,3964⟩,
 ⟨[s9,s10],5,7,8,10,1,2,2086376135254474,13701434600,2210002770534468,334,3886⟩,
 ⟨[s9,s10,s14],6,6,8,10,1,2,2349542525162266,16121669040,2495132771881215,226,3084⟩,
 ⟨[s0,s10],2,14,8,10,1,2,914643515214305,6136594380,966553660666728,217,4159⟩,
 ⟨[s0,s10],3,10,8,10,1,2,1226584216168336,7630679700,1293662224067607,256,4003⟩,
 ⟨[s0,s10],4,9,8,10,1,2,1634831897682177,9554095530,1720022833677432,295,3964⟩,
 ⟨[s0,s10],5,7,8,10,1,2,1953245716214919,11334401190,2055543743750194,334,3886⟩,
 ⟨[s0,s10,s14],6,6,8,10,1,2,2193367578366275,13327917876,2313757297034050,226,3084⟩,
 ⟨[s12,s13],2,14,8,10,1,1,879667979774912,9923402300,963372052112907,119,2411⟩,
 ⟨[s12,s13],3,10,8,10,1,1,1163498854852457,12464174500,1272923094561940,140,2327⟩,
 ⟨[s12,s13],4,9,8,10,1,1,1533127043141829,15665200050,1672674150013224,161,2306⟩,
 ⟨[s12,s13],5,7,8,10,1,1,1829294440726563,18646141150,1997472700156810,182,2263⟩,
 ⟨[s12,s13],6,6,8,10,1,1,2162935502359303,21847166700,2361215321887122,203,2242⟩,
 ⟨[s0,s13],2,14,8,10,1,2,618252018931170,6136594380,670162164383593,119,2411⟩,
 ⟨[s0,s13],3,10,8,10,1,2,820255745125628,7630679700,887333753024899,140,2327⟩,
 ⟨[s0,s13],4,9,8,10,1,2,1086605532923459,9554095530,1171796468918714,161,2306⟩,
 ⟨[s0,s13],5,7,8,10,1,2,1294711701362149,11334401190,1397009728897424,182,2263⟩,
 ⟨[s0,s13],6,6,8,10,1,2,1528143354218069,13257817020,1648533002784988,203,2242⟩,
 ⟨[s9,s10,s13],2,14,8,10,1,1,680062228799986,7370549200,742341625741683,119,2411⟩,
 ⟨[s9,s10,s13],3,10,8,10,1,1,903890913727787,9199598000,984717808476577,140,2327⟩,
 ⟨[s9,s10,s13],4,9,8,10,1,1,1196856575837117,11534890200,1299668304146962,161,2306⟩,
 ⟨[s9,s10,s13],5,7,8,10,1,1,1428780984391135,13701434600,1552407619671129,182,2263⟩,
 ⟨[s9,s10,s13],6,6,8,10,1,1,1687591112725053,16036726800,1833181274501762,203,2242⟩,
 ⟨[s0,s10,s13],2,14,8,10,1,2,609954206052305,6136594380,661864351504728,119,2411⟩,
 ⟨[s0,s10,s13],3,10,8,10,1,2,812740245521640,7630679700,879818253420911,140,2327⟩,
 ⟨[s0,s10,s13],4,9,8,10,1,2,1078411942289451,9554095530,1163602878284706,161,2306⟩,
 ⟨[s0,s10,s13],5,7,8,10,1,2,1287226962410704,11334401190,1389524989945979,182,2263⟩
]
theorem nBatch_60_ok : nBatch_60.all NormalEntry.ok = true := by decide +kernel
def nBatch_61 : List NormalEntry := [
 ⟨[s0,s10,s13],6,6,8,10,1,2,1520774769418560,13257817020,1641164417985479,203,2242⟩,
 ⟨[s15,s1],2,14,8,10,1,1,1860530877220316,18258236360,2014484152869956,73,1481⟩,
 ⟨[s15,s1],3,10,8,10,1,1,2408049327185148,22919553400,2609181104492018,86,1428⟩,
 ⟨[s15,s1],4,9,8,10,1,1,3128005840645932,28799361660,3384445983228598,100,1414⟩,
 ⟨[s15,s1],5,7,8,10,1,1,3713708994484713,34273006180,4022723399797401,113,1388⟩,
 ⟨[s15,s1],6,6,8,10,1,1,4364546258469055,40152814440,4728847721993199,126,1375⟩,
 ⟨[s0,s1],2,14,8,10,0,1,535216639872190,6136594380,587126785324613,73,1481⟩,
 ⟨[s0,s1],3,10,1,1,0,1,698578175537451,7630679700,765656183436722,86,1428⟩,
 ⟨[s0,s1],4,9,1,1,0,1,926239263064358,9554095530,1011430199059613,100,1414⟩,
 ⟨[s0,s1],5,7,1,1,0,1,1096099420936653,11334401190,1198397448471928,113,1388⟩,
 ⟨[s0,s1],6,6,1,1,0,1,1290486423222197,13257817020,1410876071789116,126,1375⟩,
 ⟨[s9,s10,s1],2,14,8,10,1,2,550230344509310,7370549200,612509741451007,73,1481⟩,
 ⟨[s9,s10,s1],3,10,8,10,1,2,722654804325732,9199598000,803481699074522,86,1428⟩,
 ⟨[s9,s10,s1],4,9,8,10,1,2,950855476039018,11534890200,1053667204348863,100,1414⟩,
 ⟨[s9,s10,s1],5,7,1,1,1,2,1129768551594684,13701434600,1253395186874678,113,1388⟩,
 ⟨[s9,s10,s1],6,6,1,1,1,2,1327662082207024,16036726800,1473252243983733,126,1375⟩,
 ⟨[s0,s10,s1],2,14,8,10,1,2,480229268151406,6136594380,532139413603829,73,1481⟩,
 ⟨[s0,s10,s1],3,10,8,10,1,2,632824687977535,7630679700,699902695876806,86,1428⟩,
 ⟨[s0,s10,s1],4,9,8,10,1,2,835390526366762,9554095530,920581462362017,100,1414⟩,
 ⟨[s0,s10,s1],5,7,1,1,1,2,993445368828948,11334401190,1095743396364223,113,1388⟩,
 ⟨[s0,s10,s1],6,6,1,1,1,2,1168265371951096,13257817020,1288655020518015,126,1375⟩,
 ⟨[s12,s13,s1],2,14,8,10,1,1,735890112599907,9923402300,819594184937902,73,1481⟩,
 ⟨[s12,s13,s1],3,10,8,10,1,1,963566948410062,12464174500,1072991188119545,86,1428⟩,
 ⟨[s12,s13,s1],4,9,8,10,1,1,1262149598503958,15665200050,1401696705375353,100,1414⟩,
 ⟨[s12,s13,s1],5,7,8,10,1,1,1501691238417370,18646141150,1669869497847617,113,1388⟩,
 ⟨[s12,s13,s1],6,6,8,10,1,1,1771090251979551,21847166700,1969370071507370,126,1375⟩,
 ⟨[s0,s13,s1],2,14,8,10,1,2,472265432280336,6136594380,524175577732759,73,1481⟩,
 ⟨[s0,s13,s1],3,10,8,10,1,2,617517945866003,7630679700,684595953765274,86,1428⟩,
 ⟨[s0,s13,s1],4,9,8,10,1,2,812075429590681,9554095530,897266365585936,100,1414⟩,
 ⟨[s0,s13,s1],5,7,8,10,1,2,962956451500214,11334401190,1065254479035489,113,1388⟩,
 ⟨[s0,s13,s1],6,6,8,10,1,2,1133126740417405,13257817020,1253516388984324,126,1375⟩,
 ⟨[s9,s10,s13,s1],2,14,8,10,1,1,534796111841787,7370549200,597075508783484,73,1481⟩
]
theorem nBatch_61_ok : nBatch_61.all NormalEntry.ok = true := by decide +kernel
def nBatch_62 : List NormalEntry := [
 ⟨[s9,s10,s13,s1],3,10,8,10,1,1,702066002635817,9199598000,782892897384607,86,1428⟩,
 ⟨[s9,s10,s13,s1],4,9,8,10,1,1,923481537909981,11534890200,1026293266219826,100,1414⟩,
 ⟨[s9,s10,s13,s1],5,7,8,10,1,1,1098395342939627,13701434600,1222021978219621,113,1388⟩,
 ⟨[s9,s10,s13,s1],6,6,8,10,1,1,1294176022036997,16036726800,1439766183813706,126,1375⟩,
 ⟨[s0,s10,s13,s1],2,14,8,10,1,2,463967619401472,6136594380,515877764853895,73,1481⟩,
 ⟨[s0,s10,s13,s1],3,10,8,10,1,2,610002446262015,7630679700,677080454161286,86,1428⟩,
 ⟨[s0,s10,s13,s1],4,9,8,10,1,2,803881838956673,9554095530,889072774951928,100,1414⟩,
 ⟨[s0,s10,s13,s1],5,7,8,10,1,2,955471712548769,11334401190,1057769740084044,113,1388⟩,
 ⟨[s0,s10,s13,s1],6,6,8,10,1,2,1125758155617897,13257817020,1246147804184816,126,1375⟩,
 ⟨[s0,s10,s13,s1,s4],2,14,8,10,1,2,942682285247398,13439763666,994599733869107,40,530⟩,
 ⟨[s0,s10,s13,s1,s4],3,10,8,10,1,2,1125271057368351,15158350332,1192356592938254,47,500⟩,
 ⟨[s0,s10,s13,s1,s4],4,9,8,10,1,2,1433778004384997,18240926589,1518977627211311,54,493⟩,
 ⟨[s0,s10,s13,s1,s4],5,7,8,10,1,2,1633811411327755,20868839649,1736118973301489,62,478⟩,
 ⟨[s0,s10,s13,s1,s4],6,6,8,10,1,2,1882025228591020,23951415906,2002425570756825,69,471⟩,
 ⟨[s0,s10,s13,s1,s3],2,14,8,10,1,2,942682285247398,13439763666,994599733869107,40,530⟩,
 ⟨[s0,s10,s13,s1,s3],3,10,8,10,1,2,1125271057368351,15158350332,1192356592938254,47,500⟩,
 ⟨[s0,s10,s13,s1,s3],4,9,8,10,1,2,1433778004384997,18240926589,1518977627211311,54,493⟩,
 ⟨[s0,s10,s13,s1,s3],5,7,8,10,1,2,1633811411327755,20868839649,1736118973301489,62,478⟩,
 ⟨[s0,s10,s13,s1,s3],6,6,8,10,1,2,1882025228591020,23951415906,2002425570756825,69,471⟩,
 ⟨[s16,s2],2,14,8,10,1,1,14877281529009954,54771102260,15338979418661758,57,1149⟩,
 ⟨[s16,s2],3,10,8,10,1,1,19057373404861078,68721961900,19660253069125414,67,1108⟩,
 ⟨[s16,s2],4,9,8,10,1,1,24612892800504008,86336828310,25381412021375290,77,1098⟩,
 ⟨[s16,s2],5,7,8,10,1,1,29138162666209231,102730359130,30064144701683069,87,1077⟩,
 ⟨[s16,s2],6,6,8,10,1,1,34177864077251576,120345225540,35269464362268020,98,1067⟩,
 ⟨[s0,s2],2,14,6,10,0,1,1013473099024185,6136594380,1065383244476608,57,1149⟩,
 ⟨[s0,s2],3,10,6,10,0,1,1287777397790370,7630679700,1354855405689641,67,1108⟩,
 ⟨[s0,s2],4,9,8,10,0,1,1688385983992078,9554095530,1773576919987333,77,1098⟩,
 ⟨[s0,s2],5,7,8,10,0,1,1974621898712923,11334401190,2076919926248198,87,1077⟩,
 ⟨[s0,s2],6,6,8,10,0,1,2310079180548189,13257817020,2430468829115108,98,1067⟩,
 ⟨[s9,s10,s2],2,14,6,10,1,2,668391885368003,7370549200,730671282309700,57,1149⟩,
 ⟨[s9,s10,s2],3,10,8,10,1,2,859261798700734,9199598000,940088693449524,67,1108⟩,
 ⟨[s9,s10,s2],4,9,8,10,1,2,1124109052373312,11534890200,1226920780683157,77,1098⟩
]
theorem nBatch_62_ok : nBatch_62.all NormalEntry.ok = true := by decide +kernel
def nBatch_63 : List NormalEntry := [
 ⟨[s9,s10,s2],5,7,8,10,1,2,1324285671346500,13701434600,1447912306626494,87,1077⟩,
 ⟨[s9,s10,s2],6,6,8,10,1,2,1553125863209945,16036726800,1698716024986654,98,1067⟩,
 ⟨[s0,s10,s2],2,14,8,10,1,2,600482053135621,6136594380,652392198588044,57,1149⟩,
 ⟨[s0,s10,s2],3,10,8,10,1,2,772049760526457,7630679700,839127768425728,67,1108⟩,
 ⟨[s0,s10,s2],4,9,8,10,1,2,1011942660999777,9554095530,1097133596995032,77,1098⟩,
 ⟨[s0,s10,s2],5,7,8,10,1,2,1191155252306945,11334401190,1293453279842220,87,1077⟩,
 ⟨[s0,s10,s2],6,6,8,10,1,2,1396950916413953,13257817020,1517340564980872,98,1067⟩,
 ⟨[s12,s13,s2],2,14,8,10,1,1,752245998451529,9923402300,835950070789524,57,1149⟩,
 ⟨[s12,s13,s2],3,10,8,10,1,1,976068414146912,12464174500,1085492653856395,67,1108⟩,
 ⟨[s12,s13,s2],4,9,8,10,1,1,1274828171481048,15665200050,1414375278352443,77,1098⟩,
 ⟨[s12,s13,s2],5,7,8,10,1,1,1512554837998770,18646141150,1680733097429017,87,1077⟩,
 ⟨[s12,s13,s2],6,6,8,10,1,1,1782045595278116,21847166700,1980325414805935,98,1067⟩,
 ⟨[s0,s13,s2],2,14,8,10,1,2,490830037607787,6136594380,542740183060210,57,1149⟩,
 ⟨[s0,s13,s2],3,10,8,10,1,2,632825304420084,7630679700,699903312319355,67,1108⟩,
 ⟨[s0,s13,s2],4,9,8,10,1,2,828306661262678,9554095530,913497597257933,77,1098⟩,
 ⟨[s0,s13,s2],5,7,8,10,1,2,976748158521762,11334401190,1079046186057037,87,1077⟩,
 ⟨[s0,s13,s2],6,6,8,10,1,2,1146016266774252,13257817020,1266405915341171,98,1067⟩,
 ⟨[s9,s10,s13,s2],2,14,8,10,1,1,552640247476603,7370549200,614919644418300,57,1149⟩,
 ⟨[s9,s10,s13,s2],3,10,8,10,1,1,716460473022243,9199598000,797287367771033,67,1108⟩,
 ⟨[s9,s10,s13,s2],4,9,8,10,1,1,938557704176337,11534890200,1041369432486182,77,1098⟩,
 ⟨[s9,s10,s13,s2],5,7,8,10,1,1,1110817441550748,13701434600,1234444076830742,87,1077⟩,
 ⟨[s9,s10,s13,s2],6,6,8,10,1,1,1305464025281237,16036726800,1451054187057946,98,1067⟩,
 ⟨[s0,s10,s13,s2],2,14,8,10,1,2,482532224728922,6136594380,534442370181345,57,1149⟩,
 ⟨[s0,s10,s13,s2],3,10,8,10,1,2,625309804816096,7630679700,692387812715367,67,1108⟩,
 ⟨[s0,s10,s13,s2],4,9,8,10,1,2,820113070628670,9554095530,905304006623925,77,1098⟩,
 ⟨[s0,s10,s13,s2],5,7,8,10,1,2,969263419570316,11334401190,1071561447105591,87,1077⟩,
 ⟨[s0,s10,s13,s2],6,6,8,10,1,2,1138647681974744,13257817020,1259037330541663,98,1067⟩,
 ⟨[s0,s10,s13,s2,s3],2,14,8,10,1,2,854367517790121,13439763666,906284966411830,40,530⟩,
 ⟨[s0,s10,s13,s2,s3],3,10,8,10,1,2,1025434953011514,15158350332,1092520488581417,47,500⟩,
 ⟨[s0,s10,s13,s2,s3],4,9,8,10,1,2,1309182724654384,18240926589,1394382347480698,54,493⟩,
 ⟨[s0,s10,s13,s2,s3],5,7,8,10,1,2,1495936513639471,20868839649,1598244075613205,62,478⟩,
 ⟨[s0,s10,s13,s2,s3],6,6,8,10,1,2,1725822852431843,23951415906,1846223194597648,69,471⟩
]
theorem nBatch_63_ok : nBatch_63.all NormalEntry.ok = true := by decide +kernel
def nBatch_64 : List NormalEntry := [
 ⟨[s15,s1,s2],2,14,8,10,1,1,1827252992133464,18258236360,1981206267783104,57,1149⟩,
 ⟨[s15,s1,s2],3,10,8,10,1,1,2359009364272925,22919553400,2560141141579795,67,1108⟩,
 ⟨[s15,s1,s2],4,9,8,10,1,1,3060366798102683,28799361660,3316806940685349,77,1098⟩,
 ⟨[s15,s1,s2],5,7,8,10,1,1,3630469765192575,34273006180,3939484170505263,87,1077⟩,
 ⟨[s15,s1,s2],6,6,8,10,1,1,4264534982782416,40152814440,4628836446306560,98,1067⟩,
 ⟨[s0,s1,s2],2,14,8,10,0,1,501668881483682,6136594380,553579026936105,57,1149⟩,
 ⟨[s0,s1,s2],3,10,1,1,0,1,649241936675995,7630679700,716319944575266,67,1108⟩,
 ⟨[s0,s1,s2],4,9,1,1,0,1,858260018031417,9554095530,943450954026672,77,1098⟩,
 ⟨[s0,s1,s2],5,7,1,1,0,1,1012541132016576,11334401190,1114839159551851,87,1077⟩,
 ⟨[s0,s1,s2],6,6,1,1,0,1,1190152631707502,13257817020,1310542280274421,98,1067⟩,
 ⟨[s9,s10,s1,s2],2,14,8,10,1,2,516682586120802,7370549200,578961983062499,57,1149⟩,
 ⟨[s9,s10,s1,s2],3,10,8,10,1,2,673318565464276,9199598000,754145460213066,67,1108⟩,
 ⟨[s9,s10,s1,s2],4,9,8,10,1,2,882876231006076,11534890200,985687959315921,77,1098⟩,
 ⟨[s9,s10,s1,s2],5,7,1,1,1,2,1046210262674606,13701434600,1169836897954600,87,1077⟩,
 ⟨[s9,s10,s1,s2],6,6,1,1,1,2,1227328290692329,16036726800,1372918452469038,98,1067⟩,
 ⟨[s0,s10,s1,s2],2,14,8,10,1,2,446681509762898,6136594380,498591655215321,57,1149⟩,
 ⟨[s0,s10,s1,s2],3,10,8,10,1,2,583488449116079,7630679700,650566457015350,67,1108⟩,
 ⟨[s0,s10,s1,s2],4,9,8,10,1,2,767411281333820,9554095530,852602217329075,77,1098⟩,
 ⟨[s0,s10,s1,s2],5,7,1,1,1,2,909887079908870,11334401190,1012185107444145,87,1077⟩,
 ⟨[s0,s10,s1,s2],6,6,1,1,1,2,1067931580436401,13257817020,1188321229003320,98,1067⟩,
 ⟨[s0,s10,s1,s2,s3],2,14,8,10,1,2,818516802824097,13439763666,870434251445806,40,530⟩,
 ⟨[s0,s10,s1,s2,s3],3,10,8,10,1,2,983613597311497,15158350332,1050699132881400,47,500⟩,
 ⟨[s0,s10,s1,s2,s3],4,9,8,10,1,2,1256480935359534,18240926589,1341680558185848,54,493⟩,
 ⟨[s0,s10,s1,s2,s3],5,7,1,1,1,2,1436560173978025,20868839649,1538867735951759,62,478⟩,
 ⟨[s0,s10,s1,s2,s3],6,6,1,1,1,2,1655106750893499,23951415906,1775507093059304,69,471⟩,
 ⟨[s12,s13,s1,s2],2,14,8,10,1,1,702342354211398,9923402300,786046426549393,57,1149⟩,
 ⟨[s12,s13,s1,s2],3,10,8,10,1,1,914230709548606,12464174500,1023654949258089,67,1108⟩,
 ⟨[s12,s13,s1,s2],4,9,8,10,1,1,1194170353471017,15665200050,1333717460342412,77,1098⟩,
 ⟨[s12,s13,s1,s2],5,7,8,10,1,1,1418452009125231,18646141150,1586630268555478,87,1077⟩,
 ⟨[s12,s13,s1,s2],6,6,8,10,1,1,1671078976292912,21847166700,1869358795820731,98,1067⟩,
 ⟨[s0,s13,s1,s2],2,14,8,10,1,2,438717673891828,6136594380,490627819344251,57,1149⟩,
 ⟨[s0,s13,s1,s2],3,10,8,10,1,2,568181707004547,7630679700,635259714903818,67,1108⟩
]
theorem nBatch_64_ok : nBatch_64.all NormalEntry.ok = true := by decide +kernel
def nBatch_65 : List NormalEntry := [
 ⟨[s0,s13,s1,s2],4,9,8,10,1,2,744096184557740,9554095530,829287120552995,77,1098⟩,
 ⟨[s0,s13,s1,s2],5,7,8,10,1,2,879398162580137,11334401190,981696190115412,87,1077⟩,
 ⟨[s0,s13,s1,s2],6,6,8,10,1,2,1032792948902710,13257817020,1153182597469629,98,1067⟩,
 ⟨[s0,s13,s1,s2,s3],2,14,8,10,1,2,810552966953027,13439763666,862470415574736,40,530⟩,
 ⟨[s0,s13,s1,s2,s3],3,10,8,10,1,2,968306855199966,15158350332,1035392390769869,47,500⟩,
 ⟨[s0,s13,s1,s2,s3],4,9,8,10,1,2,1233165838583453,18240926589,1318365461409767,54,493⟩,
 ⟨[s0,s13,s1,s2,s3],5,7,8,10,1,2,1406071256649292,20868839649,1508378818623026,62,478⟩,
 ⟨[s0,s13,s1,s2,s3],6,6,8,10,1,2,1619968119359809,23951415906,1740368461525614,69,471⟩,
 ⟨[s9,s10,s13,s1,s2],2,14,8,10,1,1,501248353453279,7370549200,563527750394976,57,1149⟩,
 ⟨[s9,s10,s13,s1,s2],3,10,8,10,1,1,652729763774360,9199598000,733556658523150,67,1108⟩,
 ⟨[s9,s10,s13,s1,s2],4,9,8,10,1,1,855502292877039,11534890200,958314021186884,77,1098⟩,
 ⟨[s9,s10,s13,s1,s2],5,7,8,10,1,1,1014837054019550,13701434600,1138463689299544,87,1077⟩,
 ⟨[s9,s10,s13,s1,s2],6,6,8,10,1,1,1193842230522301,16036726800,1339432392299010,98,1067⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,14,8,10,1,1,873083646514478,16173467776,935371846374751,40,530⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,10,8,10,1,1,1052854911969779,18287816520,1133690894937089,47,500⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,9,8,10,1,1,1344571946902753,22030997576,1447394171319974,54,493⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,7,8,10,1,1,1541510148088704,25231234528,1665148313168626,62,478⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,6,8,10,1,1,1781017400979400,28974415584,1926620500444893,69,471⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,14,8,10,1,1,873083646514478,16173467776,935371846374751,40,530⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,10,8,10,1,1,1052854911969779,18287816520,1133690894937089,47,500⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,9,8,10,1,1,1344571946902753,22030997576,1447394171319974,54,493⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,7,8,10,1,1,1541510148088704,25231234528,1665148313168626,62,478⟩,
 ⟨[s9,s10,s13,s1,s2,s3],6,6,8,10,1,1,1781017400979400,28974415584,1926620500444893,69,471⟩,
 ⟨[s0,s17,s18,s19,s20,s21,s22],4,14,6,10,0,1,14380947882406651,45412972164,14471139223314490,267,6706⟩,
 ⟨[s0,s23,s24,s25,s26,s27,s28],4,15,6,10,0,1,10352910274427425,36574836480,10444085686406770,267,5356⟩,
 ⟨[s0,s29,s30,s31,s32,s33,s34,s35],5,9,1,1,0,1,4482121614393966,32537780505,4586435186548672,196,2405⟩,
 ⟨[s36,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,4113485362579491,54746928296,4283962533024821,207,1477⟩,
 ⟨[s0,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,0,1,3757549669727835,39341875644,3879968266419230,207,1477⟩,
 ⟨[s45,s46,s47,s48,s49,s50],2,41,6,10,1,4,14279878563329754,63648955156,14644904526186137,345,4861⟩,
 ⟨[s0,s46,s47,s48,s49,s50,s51],2,41,6,10,0,1,10382248629949099,28361219022,10460759432325422,316,4561⟩,
 ⟨[s0,s14],2,44,6,10,0,1,4409020297282653,10943972424,4490466841556740,130,3990⟩,
 ⟨[s52,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,3113344905565741,21042234867,3254691444487275,131,1885⟩
]
theorem nBatch_65_ok : nBatch_65.all NormalEntry.ok = true := by decide +kernel
def nBatch_66 : List NormalEntry := [
 ⟨[s0,s53,s54,s55,s56,s57,s58],2,51,6,10,0,1,2714427250337526,17473280202,2802771028589569,131,1885⟩,
 ⟨[s52,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,5246526119059673,35583266104,5387887199012444,120,1736⟩,
 ⟨[s0,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,0,1,4847608463831458,34014503250,4935968783306549,120,1736⟩,
 ⟨[s61,s62,s63,s64,s65,s66,s67],2,54,6,10,1,4,2993893178298432,17177504100,3105499713459214,131,1910⟩,
 ⟨[s0,s62,s63,s64,s65,s66,s67],2,54,6,10,0,1,2886864888878811,18257999508,2978162610994522,131,1910⟩,
 ⟨[s61,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,4,5208072237675061,28433056410,5319690028388153,120,1753⟩,
 ⟨[s0,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,0,1,5101043948255440,34711501374,5192358123873017,120,1753⟩,
 ⟨[s0,s70],3,27,6,10,0,1,4930866988273443,10588906440,5014754966902928,659,11646⟩,
 ⟨[s0,s71,s72,s73],3,28,6,10,0,1,11097429095889287,20288964402,11182315422371056,632,11064⟩,
 ⟨[s0,s74,s75,s76,s77],3,30,6,10,0,1,26031035285352219,45031735080,26117923650193310,544,7798⟩,
 ⟨[s0,s78,s79,s80,s81,s82,s83],3,31,6,10,0,1,12195412162366617,33378651774,12283277521918724,373,5077⟩,
 ⟨[s0,s84,s85,s86,s87,s88],3,32,6,10,0,1,6746697230876890,16677324864,6835534536896409,363,4461⟩,
 ⟨[s89,s84,s85,s86,s87,s88,s90],3,32,6,10,1,4,14943756520024640,95762955882,15267135848198808,363,4376⟩,
 ⟨[s91,s92,s93,s94,s95,s96],3,34,6,10,1,4,9641695660311519,47146252440,9948172483796573,308,3924⟩,
 ⟨[s91,s92,s93,s94,s95,s96,s97],3,34,6,10,1,4,11988818535135621,74560714182,12295322773082417,308,3771⟩,
 ⟨[s0,s92,s93,s94,s95,s96,s97],3,34,6,10,0,1,7779918449713710,25240304448,7870741614301457,308,3771⟩,
 ⟨[s98,s99,s100,s101,s102,s103,s104],3,39,6,10,1,4,8589946498080526,47551922802,8840066541945347,261,3148⟩,
 ⟨[s0,s99,s100,s101,s102,s103,s104],3,39,6,10,0,1,6186259943603778,21582763119,6282022689621806,261,3148⟩,
 ⟨[s0,s99,s100,s101,s102,s103,s104,s105],3,39,6,10,0,1,8957931755843538,36135913590,9053709055012037,242,3015⟩,
 ⟨[s106,s107,s108,s109,s110,s111],3,42,6,10,1,2,3574777096183519,24377087280,3761221241000374,165,2095⟩,
 ⟨[s0,s107,s108,s109,s110,s111],3,42,6,10,0,1,2615770708102284,14572432224,2714492387172383,165,2095⟩,
 ⟨[s106,s107,s108,s109,s110,s111,s112],3,42,6,10,1,2,4060903579087164,27187185480,4247350534002219,155,2029⟩,
 ⟨[s0,s107,s108,s109,s110,s111,s112],3,42,6,10,0,1,3101897191005929,17185648284,3200621483292088,155,2029⟩,
 ⟨[s113,s114,s115,s116,s117,s118,s119],3,44,6,10,1,2,3221104370683411,21514391580,3367222033465914,155,1818⟩,
 ⟨[s0,s114,s115,s116,s117,s118,s119],3,44,6,10,0,1,2800646373464285,17708794488,2901348484485292,155,1818⟩,
 ⟨[s113,s114,s115,s116,s117,s118,s119,s120,s121],3,44,6,10,1,2,5518266552161300,39683911617,5664402384463840,141,1691⟩,
 ⟨[s0,s114,s115,s116,s117,s118,s119,s120,s121],3,44,6,10,0,1,5097808554942174,35206403310,5198528163572003,141,1691⟩,
 ⟨[s122,s123,s124,s125,s126,s127],3,48,6,10,1,2,2986012356737281,19764556584,3137122645566456,165,1958⟩,
 ⟨[s122,s123,s124,s125,s126,s127,s128],3,48,6,10,1,2,3427749011237258,22057703544,3578861593213393,155,1852⟩,
 ⟨[s0,s123,s124,s125,s126,s127,s128],3,48,6,10,0,1,3021231491025809,18755086896,3125889239516512,155,1852⟩,
 ⟨[s122,s123,s124,s125,s126,s127,s128,s129,s130],3,48,6,10,1,2,5810896280673475,38186847357,5962024991793423,141,1709⟩,
 ⟨[s0,s123,s124,s125,s126,s127,s128,s129,s130],3,48,6,10,0,1,5404378760462026,35932112082,5509053685977915,141,1709⟩
]
theorem nBatch_66_ok : nBatch_66.all NormalEntry.ok = true := by decide +kernel
def nBatch_67 : List NormalEntry := [
 ⟨[s131,s132,s133,s134,s135,s136],3,52,6,10,0,1,2831204195514877,16052182520,2952041956327330,165,1986⟩,
 ⟨[s131,s132,s133,s134,s135,s136,s137],3,52,6,10,0,1,3310702740450935,18061203820,3431542510284688,155,1876⟩,
 ⟨[s0,s132,s133,s134,s135,s136,s137],3,52,6,10,0,1,3235350125629026,19801379304,3343963511589425,155,1876⟩,
 ⟨[s131,s132,s133,s134,s135,s136,s137,s138,s139],3,52,6,10,0,1,5745285086667220,29690708830,5866136486005983,141,1722⟩,
 ⟨[s0,s132,s133,s134,s135,s136,s137,s138,s139],3,52,6,10,0,1,5669932471845312,36400381740,5778562456808147,141,1722⟩,
 ⟨[s0,s140,s141,s142,s143,s144,s145,s146],4,19,6,10,0,1,16678789395864854,62925654231,16773962795490710,237,5096⟩,
 ⟨[s147,s148,s149,s150,s151,s152],4,25,8,10,1,2,11646901490006311,74159645172,12033328125420132,267,4576⟩,
 ⟨[s0,s148,s149,s150,s151,s152,s153],4,25,6,10,0,1,9099923788471566,33176103678,9201024893790009,237,4474⟩,
 ⟨[s154,s155,s156,s157,s158,s159],4,30,8,10,1,2,6994756049891606,39109745250,7268548322928541,264,3307⟩,
 ⟨[s0,s155,s156,s157,s158,s159],4,30,6,10,0,1,4440132258469934,15366663900,4546180100384549,264,3307⟩,
 ⟨[s0,s155,s156,s157,s158,s159,s160],4,30,6,10,0,1,6086990819164792,23641299054,6193046935714561,237,3138⟩,
 ⟨[s161,s162,s163,s164,s165,s166],4,33,6,10,1,4,4368899302901333,28634776104,4581755681083894,190,2470⟩,
 ⟨[s0,s162,s163,s164,s165,s166],4,33,6,10,0,1,3069146758887199,14844775176,3178172806534660,190,2470⟩,
 ⟨[s0,s162,s163,s164,s165,s166,s167],4,33,6,10,0,1,3850623156007073,18355661586,3959652714540944,179,2401⟩,
 ⟨[s161,s162,s163,s164,s165,s166],4,36,6,10,1,4,4696502157753933,29867981568,4916071494457985,190,2546⟩,
 ⟨[s0,s162,s163,s164,s165,s166],4,36,6,10,0,1,3316999838754696,15442836192,3429005212084743,190,2546⟩,
 ⟨[s161,s162,s163,s164,s165,s166],4,37,6,10,1,4,4807116055610000,30279050056,5028923045154549,190,2572⟩,
 ⟨[s168,s169,s170,s171,s172,s173,s174],4,43,6,10,1,2,3845654158149713,24101008020,4011937282557949,179,1868⟩,
 ⟨[s0,s169,s170,s171,s172,s173,s174],4,43,6,10,0,1,3324879344725340,19513747386,3443839153416911,179,1868⟩,
 ⟨[s168,s169,s170,s171,s172,s173,s174,s175],4,43,6,10,1,2,4803311670295939,28280319060,4969598974015215,173,1808⟩,
 ⟨[s0,s169,s170,s171,s172,s173,s174,s175],4,43,6,10,0,1,4282536856871565,24062180058,4401501213995808,173,1808⟩,
 ⟨[s176,s177,s178,s179,s180,s181,s182],4,50,6,10,0,1,3699682703943610,19714211100,3833647147726258,179,1869⟩,
 ⟨[s0,s177,s178,s179,s180,s181,s182],4,50,6,10,0,1,3621251435655772,21344759100,3747163439809387,179,1869⟩,
 ⟨[s176,s177,s178,s179,s180,s181,s182,s183,s184],4,50,6,10,0,1,6462236380331618,33298702542,6596214408605708,163,1718⟩,
 ⟨[s0,s177,s178,s179,s180,s181,s182,s183,s184],4,50,6,10,0,1,6383805112043780,38962931202,6509734734369497,163,1718⟩,
 ⟨[s0,s29,s30,s31,s32,s33,s34,s35],5,12,1,1,0,1,5074181685033069,34172443530,5181488403710974,196,2474⟩,
 ⟨[s185,s186,s187,s188,s189,s190],5,16,8,10,1,2,3921292765821297,30266367384,4168845068253580,216,2408⟩,
 ⟨[s0,s186,s187,s188,s189,s190,s191,s192],5,16,8,10,0,1,4752142151420353,31520568510,4863434900703470,196,2236⟩,
 ⟨[s185,s186,s187,s188,s189,s190],5,24,8,10,1,2,4829247260317095,33412383576,5089996043170954,216,2611⟩,
 ⟨[s0,s186,s187,s188,s189,s190],5,24,8,10,0,1,3242687450999336,15117118128,3361941161792535,216,2611⟩,
 ⟨[s0,s186,s187,s188,s189,s190,s191],5,24,8,10,0,1,4265592053276683,20929974750,4384851576926504,203,2489⟩,
 ⟨[s193,s194,s195,s196,s197,s198,s199],5,29,6,10,1,4,3761824627727039,25792016688,3942376653433476,203,1890⟩
]
theorem nBatch_67_ok : nBatch_67.all NormalEntry.ok = true := by decide +kernel
def nBatch_68 : List NormalEntry := [
 ⟨[s0,s194,s195,s196,s197,s198,s199],5,29,8,10,0,1,3182405564209795,17918249958,3306647929235114,203,1890⟩,
 ⟨[s0,s194,s195,s196,s197,s198,s199,s200],5,29,8,10,0,1,4410033333139397,26585419131,4534284365333889,196,1832⟩,
 ⟨[s201,s202,s203,s204,s205,s206,s207],5,34,6,10,1,4,3540811663275979,22830796172,3699542293844072,203,1782⟩,
 ⟨[s0,s202,s203,s204,s205,s206,s207],5,34,6,10,0,1,3223299258048215,19226115468,3352528784039334,203,1782⟩,
 ⟨[s201,s202,s203,s204,s205,s206,s207,s208],5,34,6,10,1,4,4581760302126195,29210212156,4740497312110272,196,1724⟩,
 ⟨[s0,s202,s203,s204,s205,s206,s207,s208],5,34,6,10,0,1,4264247896898432,24861183372,4393483057957455,196,1724⟩,
 ⟨[s209,s210,s211,s212,s213,s214,s215],5,42,6,10,0,1,3778419282078078,21529385682,3927426197764069,203,1806⟩,
 ⟨[s0,s210,s211,s212,s213,s214,s215],5,42,6,10,0,1,3629925600594675,21318700284,3767134584131074,203,1806⟩,
 ⟨[s0,s216,s217,s8],5,42,6,10,0,1,6150022620892466,19516689612,6287229802418193,119,1461⟩,
 ⟨[s218,s219,s220,s221,s222,s223,s224],6,24,8,10,1,2,3912525974267055,25456843320,4102640275197221,227,1903⟩,
 ⟨[s0,s219,s220,s221,s222,s223,s224],6,24,8,10,0,1,3416943621816364,18676910448,3555364466069379,227,1903⟩,
 ⟨[s225,s226,s227,s228,s229,s230],2,68,6,10,0,1,3408787152581807,17787989552,3541074934917181,140,2346⟩,
 ⟨[s0,s226,s227,s228,s229,s230],2,68,6,10,0,1,3249696467289822,17689101696,3354775029848077,140,2346⟩,
 ⟨[s225,s226,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,0,1,7285811989233635,32110629704,7418114094209161,120,2026⟩,
 ⟨[s0,s226,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,0,1,7126721303941649,41678723952,7231823856122160,120,2026⟩,
 ⟨[s0,s234,s235,s236,s237,s238],3,66,6,10,0,1,3636221338916782,19356920352,3758675349538737,165,2297⟩,
 ⟨[s0,s234,s235,s236,s237,s238,s239,s240,s241],3,66,6,10,0,1,7733302713628347,42975619848,7855780342949798,141,1984⟩,
 ⟨[s242,s243,s244,s245,s246,s247],4,62,6,10,0,1,4011913159938794,18596623376,4155370914001890,190,2196⟩,
 ⟨[s242,s243,s244,s245,s246,s247,s248],4,62,6,10,0,1,4599414104958848,20694028816,4742873956427384,179,2072⟩,
 ⟨[s0,s243,s244,s245,s246,s247,s248],4,62,6,10,0,1,4567353165210806,24483636324,4705183218727925,179,2072⟩,
 ⟨[s242,s243,s244,s245,s246,s247,s248,s249,s250],4,62,6,10,0,1,7959089075912023,31882002200,8102560115353943,163,1897⟩,
 ⟨[s0,s243,s244,s245,s246,s247,s248,s249,s250],4,62,6,10,0,1,7927028136163981,43154853264,8064876860898040,163,1897⟩,
 ⟨[s0,s251,s252,s253,s254,s255,s256],5,52,6,10,0,1,4243939693664189,23934431304,4391122999132188,203,1892⟩,
 ⟨[s0,s216,s217,s8],5,52,6,10,0,1,7524919927644686,21703370472,7672101002051853,119,1601⟩,
 ⟨[s0,s257,s258,s259,s260,s261,s262],6,33,6,10,0,1,3487603843065725,21031068366,3635039929772992,227,1694⟩,
 ⟨[s0,s257,s258,s259,s260,s261,s262,s263,s264],6,33,6,10,0,1,6403362343516705,42017942511,6550819417098117,207,1565⟩,
 ⟨[s265,s266,s267,s268,s269,s270,s271,s272,s273],7,8,8,10,1,2,3402839991844278,39835075797,3556147932913872,228,1224⟩,
 ⟨[s0,s266,s267,s268,s269,s270,s271,s272,s273],7,8,8,10,1,2,3289726555581484,36872289270,3431238073748113,228,1224⟩,
 ⟨[s0,s14,s4],2,44,6,10,0,1,7727476337292481,27079659576,7808939017253720,40,749⟩,
 ⟨[s0,s14,s4],2,48,6,10,0,1,8509633604381717,28898312364,8595035648521560,40,779⟩,
 ⟨[s0,s14,s4],2,51,6,10,0,1,9112964148907494,30262301955,9201320716181290,40,801⟩,
 ⟨[s0,s4],3,25,6,10,0,1,12430065747276811,21978298287,12511987819709499,47,610⟩
]
theorem nBatch_68_ok : nBatch_68.all NormalEntry.ok = true := by decide +kernel
def nBatch_69 : List NormalEntry := [
 ⟨[s0,s4],3,30,6,10,0,1,14685303608411541,24251614272,14772171193131824,47,647⟩,
 ⟨[s0,s4],3,31,6,10,0,1,15149182747093430,24706277469,15237039434271232,47,654⟩,
 ⟨[s0,s4],3,32,6,10,0,1,15617339233020390,25160940666,15706185022655711,47,661⟩,
 ⟨[s0,s4],3,34,6,10,0,1,16566485088118973,26070267060,16657309082669332,47,676⟩,
 ⟨[s0,s4],3,39,6,10,0,1,19014202964192226,28343583045,19109972471030180,47,713⟩,
 ⟨[s0,s14,s4],3,44,6,10,0,1,10181419951280697,30616899030,10282134970406246,47,749⟩,
 ⟨[s0,s14,s4],3,48,6,10,0,1,11113528450537827,32435551818,11218199879493452,47,779⟩,
 ⟨[s0,s14,s4],5,29,6,10,0,1,10696075503915210,30871429983,10820330822120554,62,639⟩,
 ⟨[s0,s14,s4],2,68,6,10,0,1,12802413145009225,37991576304,12907512010042088,40,925⟩,
 ⟨[s0,s14,s4],3,66,6,10,0,1,15623161326372361,40619489364,15745636599563328,47,910⟩,
 ⟨[s0,s14,s4],4,62,6,10,0,1,17705184205769297,42338076030,17843032113726122,54,881⟩,
 ⟨[s0,s14,s4],5,52,6,10,0,1,17578800292300758,41328683514,17726000992020967,62,808⟩,
 ⟨[s0,s14,s4],6,33,6,10,0,1,13874166831188337,36227322225,14021618114149463,69,669⟩,
 ⟨[s0,s14,s4],7,8,6,10,0,1,7355949556636471,28397981754,7497452600495584,76,486⟩,
 ⟨[s0,s14,s3],2,44,6,10,0,1,7727476337292481,27079659576,7808939017253720,40,749⟩,
 ⟨[s0,s14,s3],2,48,6,10,0,1,8509633604381717,28898312364,8595035648521560,40,779⟩,
 ⟨[s0,s14,s3],2,51,6,10,0,1,9112964148907494,30262301955,9201320716181290,40,801⟩,
 ⟨[s0,s3],3,30,6,10,0,1,14685303608411541,24251614272,14772171193131824,47,647⟩,
 ⟨[s0,s3],3,31,6,10,0,1,15149182747093430,24706277469,15237039434271232,47,654⟩,
 ⟨[s0,s3],3,32,6,10,0,1,15617339233020390,25160940666,15706185022655711,47,661⟩,
 ⟨[s0,s14,s3],3,44,6,10,0,1,10181419951280697,30616899030,10282134970406246,47,749⟩,
 ⟨[s0,s14,s3],3,48,6,10,0,1,11113528450537827,32435551818,11218199879493452,47,779⟩,
 ⟨[s0,s14,s3],5,29,6,10,0,1,10696075503915210,30871429983,10820330822120554,62,639⟩,
 ⟨[s0,s14,s3],2,68,6,10,0,1,12802413145009225,37991576304,12907512010042088,40,925⟩,
 ⟨[s0,s14,s3],3,66,6,10,0,1,15623161326372361,40619489364,15745636599563328,47,910⟩,
 ⟨[s0,s14,s3],4,62,6,10,0,1,17705184205769297,42338076030,17843032113726122,54,881⟩,
 ⟨[s0,s14,s3],5,52,6,10,0,1,17578800292300758,41328683514,17726000992020967,62,808⟩,
 ⟨[s0,s14,s3],6,33,6,10,0,1,13874166831188337,36227322225,14021618114149463,69,669⟩,
 ⟨[s0,s14,s3],7,8,6,10,0,1,7355949556636471,28397981754,7497452600495584,76,486⟩,
 ⟨[s9,s10,s29,s30,s31,s32,s33,s34,s35],5,9,8,10,1,2,4351802493770820,39314321144,4477777211972098,196,2405⟩,
 ⟨[s9,s10,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3868111063053732,47569922352,4016063750886469,207,1477⟩,
 ⟨[s9,s10,s46,s47,s48,s49,s50,s51],2,41,6,10,1,2,7535257427297452,34071515232,7628571696231863,217,4561⟩
]
theorem nBatch_69_ok : nBatch_69.all NormalEntry.ok = true := by decide +kernel
def nBatch_70 : List NormalEntry := [
 ⟨[s9,s10,s14],2,44,6,10,1,2,2318841214362571,13055892960,2415579820011008,130,3990⟩,
 ⟨[s9,s10,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,2781204318353465,20934925080,2885989958485384,131,1885⟩,
 ⟨[s9,s10,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,4914385531847397,40906006976,5019191143061212,120,1736⟩,
 ⟨[s9,s10,s62,s63,s64,s65,s66,s67],2,54,6,10,1,2,2957674273089338,21871798320,3065906202430795,131,1910⟩,
 ⟨[s9,s10,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,2,5171853332465967,41757538464,5280105147547568,120,1753⟩,
 ⟨[s9,s10],3,30,6,10,1,2,2396930620376929,12574554000,2500815133914399,256,4783⟩,
 ⟨[s9,s10],3,31,6,10,1,2,2454077566389651,12743301800,2559114960866555,256,4822⟩,
 ⟨[s9,s10,s84,s85,s86,s87,s88],3,32,6,10,1,2,4694136511153601,20051010304,4800333925530643,256,4461⟩,
 ⟨[s9,s10,s92,s93,s94,s95,s96,s97],3,34,6,10,1,2,6473152884191634,30347051448,6581666018993088,256,3771⟩,
 ⟨[s9,s10,s99,s100,s101,s102,s103,s104],3,39,6,10,1,2,5468124580720420,25951794120,5582396881222716,256,3148⟩,
 ⟨[s9,s10,s99,s100,s101,s102,s103,s104,s105],3,39,6,10,1,2,8225463891765773,43441057104,8339753681531053,242,3015⟩,
 ⟨[s9,s10,s107,s108,s109,s110,s111],3,42,6,10,1,2,2504413524303574,17461872960,2622135471459612,165,2095⟩,
 ⟨[s9,s10,s107,s108,s109,s110,s111,s112],3,42,6,10,1,2,2990540007207218,20628345360,3108265120835656,155,2029⟩,
 ⟨[s9,s10,s114,s115,s116,s117,s118,s119],3,44,6,10,1,2,2879823408667042,21252927520,2999854571260908,155,1818⟩,
 ⟨[s9,s10,s114,s115,s116,s117,s118,s119,s120,s121],3,44,6,10,1,2,5176985590144931,42346966264,5297037846777541,141,1691⟩,
 ⟨[s9,s10,s123,s124,s125,s126,s127,s128],3,48,6,10,1,2,3113426970094884,22502091840,3238070230619606,155,1852⟩,
 ⟨[s9,s10,s14,s274],3,48,6,10,1,2,8668641251218016,39491013984,8793301500664882,116,1593⟩,
 ⟨[s9,s10],4,19,6,10,1,2,2380256031306569,13222368200,2494639183139434,295,4354⟩,
 ⟨[s9,s10],4,25,6,10,1,2,2773880975954208,14234855000,2895206981900885,295,4588⟩,
 ⟨[s9,s10,s155,s156,s157,s158,s159],4,30,6,10,1,2,3873251691282159,18480186000,4000366810582346,264,3307⟩,
 ⟨[s9,s10,s155,s156,s157,s158,s159,s160],4,30,6,10,1,2,5520110251977018,28432967840,5647235324059045,237,3138⟩,
 ⟨[s9,s10,s162,s163,s164,s165,s166],4,33,6,10,1,2,2884826871515570,17833823040,3015412265266303,190,2470⟩,
 ⟨[s9,s10,s162,s163,s164,s165,s166,s167],4,33,6,10,1,2,3666303268635444,22068959400,3796892897522537,179,2401⟩,
 ⟨[s9,s10,s162,s163,s164,s165,s166],4,36,6,10,1,2,3100567908244556,18544519680,3234624933505435,190,2546⟩,
 ⟨[s9,s10,s14,s275],4,36,6,10,1,2,8784349345008541,43291446368,8918431117196108,163,1992⟩,
 ⟨[s9,s10,s169,s170,s171,s172,s173,s174],4,43,6,10,1,2,3412936672735169,23444676440,3555097413384322,179,1868⟩,
 ⟨[s9,s10,s169,s170,s171,s172,s173,s174,s175],4,43,6,10,1,2,4370594184881395,28956079320,4512760436933428,173,1808⟩,
 ⟨[s9,s10,s29,s30,s31,s32,s33,s34,s35],5,12,8,10,1,2,4910175592444757,41257670792,5039635959047793,196,2474⟩,
 ⟨[s9,s10,s186,s187,s188,s189,s190,s191,s192],5,16,8,10,1,2,4664425312573597,38024446376,4798527386021697,196,2236⟩,
 ⟨[s9,s10,s186,s187,s188,s189,s190],5,24,6,10,1,2,3084528490101131,18205773120,3227900625014935,216,2611⟩,
 ⟨[s9,s10,s194,s195,s196,s197,s198,s199],5,29,6,10,1,2,3241884356912900,21576641320,3391066037781754,203,1890⟩,
 ⟨[s9,s10,s194,s195,s196,s197,s198,s199,s200],5,29,6,10,1,2,4469512125842501,32022325848,4618704252395883,196,1832⟩
]
theorem nBatch_70_ok : nBatch_70.all NormalEntry.ok = true := by decide +kernel
def nBatch_71 : List NormalEntry := [
 ⟨[s9,s10,s202,s203,s204,s205,s206,s207],5,34,6,10,1,2,3325106369298261,23138096720,3480095786709365,203,1782⟩,
 ⟨[s9,s10,s202,s203,s204,s205,s206,s207,s208],5,34,6,10,1,2,4366055008148478,29943012272,4521051230475134,196,1724⟩,
 ⟨[s9,s10,s216,s217,s8],5,42,6,10,1,2,4993673149657837,23452902480,5157952762013661,119,1461⟩,
 ⟨[s9,s10,s219,s220,s221,s222,s223,s224],6,24,6,10,1,2,3486577755499945,22519225920,3653153335520058,227,1903⟩,
 ⟨[s9,s10,s226,s227,s228,s229,s230],2,68,6,10,1,2,3298264856468739,21117203840,3422574342118440,140,2346⟩,
 ⟨[s9,s10,s226,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,1,2,7175289693120567,50142041920,7299628203608348,120,2026⟩,
 ⟨[s276,s234,s235,s236,s237,s238],3,64,6,10,0,1,3585541512816651,17982377792,3721907661633930,165,2246⟩,
 ⟨[s276,s234,s235,s236,s237,s238,s239,s240,s241],3,64,6,10,0,1,7474892043057688,31618021408,7611271827518583,141,1941⟩,
 ⟨[s277,s251,s252,s253,s254,s255,s256],5,50,6,10,0,1,4054801788437656,19993967200,4196002390998737,203,1844⟩,
 ⟨[s277,s251,s252,s253,s254,s255,s256,s278,s279],5,50,6,10,0,1,7040501108488829,32180329700,7181713897412410,185,1693⟩,
 ⟨[s9,s10,s216,s217,s8],5,50,6,10,1,2,5849932338679332,25535322000,6023503913593636,119,1573⟩,
 ⟨[s280,s257,s258,s259,s260,s261,s262],6,32,6,10,0,1,3539968751637385,20978347376,3693754290754863,227,1670⟩,
 ⟨[s280,s257,s258,s259,s260,s261,s262,s263,s264],6,32,6,10,0,1,6357974107916482,41214468254,6511779883154838,207,1544⟩,
 ⟨[s9,s10,s14,s4],2,44,6,10,1,2,5637297254372399,32461790896,5734055265918772,40,749⟩,
 ⟨[s9,s10,s14,s4],2,48,6,10,1,2,6209397648052912,34633567312,6310751634490765,40,779⟩,
 ⟨[s9,s10,s14,s4],2,51,6,10,1,2,6650917757180595,36262399624,6755718724787058,40,801⟩,
 ⟨[s9,s10,s4],3,30,6,10,1,2,6261000932425669,29146698600,6364902018107739,47,647⟩,
 ⟨[s9,s10,s4],3,31,6,10,1,2,6453867834873250,29689642704,6558922175691058,47,654⟩,
 ⟨[s9,s10,s4],3,32,6,10,1,2,6648461834288940,30232586808,6754669430242486,47,661⟩,
 ⟨[s9,s10,s14,s4],3,44,6,10,1,2,7362165872099840,36747916056,7482212529682242,47,749⟩,
 ⟨[s9,s10,s14,s4],3,48,6,10,1,2,8040732925846846,38919692472,8165392603972200,47,779⟩,
 ⟨[s9,s10,s4],4,30,6,10,1,2,7851949681646720,33432823760,7979079753584667,54,647⟩,
 ⟨[s9,s10,s6,s4],4,43,6,10,1,2,7110231863620822,40491097112,7252409650690647,54,742⟩,
 ⟨[s9,s10,s7,s4],4,50,6,10,1,2,7564336174153608,44291705840,7714616577063675,54,793⟩,
 ⟨[s9,s10,s4],5,16,6,10,1,2,6016052559318136,30117731464,6150146726051324,62,544⟩,
 ⟨[s9,s10,s11,s4],5,29,6,10,1,2,6531953683307885,37176004816,6681150963540235,62,639⟩,
 ⟨[s9,s10,s11,s4],5,34,6,10,1,2,7424647595850836,39890725336,7579653765890556,62,676⟩,
 ⟨[s9,s10,s8,s4],5,42,6,10,1,2,7775838372845212,44234278168,7940138766576724,62,735⟩,
 ⟨[s9,s10,s14,s4],7,2,8,10,1,2,3813760800525476,31088764328,3977809409189174,76,442⟩,
 ⟨[s9,s10,s14,s4],2,68,6,10,1,2,9354346282538274,45492449392,9478680143433527,40,925⟩,
 ⟨[s9,s10,s14,s4],3,64,6,10,1,2,10944632428044344,47606798136,11087744188341506,47,896⟩,
 ⟨[s9,s10,s7,s4],4,62,6,10,1,2,9608473167625912,50807035088,9772643769119251,54,881⟩
]
theorem nBatch_71_ok : nBatch_71.all NormalEntry.ok = true := by decide +kernel
def nBatch_72 : List NormalEntry := [
 ⟨[s9,s10,s8,s4],5,50,6,10,1,2,9178292551278585,48577831000,9351887168701889,62,793⟩,
 ⟨[s9,s10,s14,s4],6,32,6,10,1,2,9656651019293203,43090962288,9832571142491588,69,661⟩,
 ⟨[s9,s10,s14,s4],7,8,6,10,1,2,5175075809454606,34346428952,5346146222841564,76,486⟩,
 ⟨[s9,s10,s14,s3],2,44,6,10,1,2,5637297254372399,32461790896,5734055265918772,40,749⟩,
 ⟨[s9,s10,s14,s3],2,48,6,10,1,2,6209397648052912,34633567312,6310751634490765,40,779⟩,
 ⟨[s9,s10,s14,s3],2,51,6,10,1,2,6650917757180595,36262399624,6755718724787058,40,801⟩,
 ⟨[s9,s10,s3],3,30,6,10,1,2,6261000932425669,29146698600,6364902018107739,47,647⟩,
 ⟨[s9,s10,s3],3,31,6,10,1,2,6453867834873250,29689642704,6558922175691058,47,654⟩,
 ⟨[s9,s10,s3],3,32,6,10,1,2,6648461834288940,30232586808,6754669430242486,47,661⟩,
 ⟨[s9,s10,s14,s3],3,44,6,10,1,2,7362165872099840,36747916056,7482212529682242,47,749⟩,
 ⟨[s9,s10,s14,s3],3,48,6,10,1,2,8040732925846846,38919692472,8165392603972200,47,779⟩,
 ⟨[s9,s10,s3],4,30,6,10,1,2,7851949681646720,33432823760,7979079753584667,54,647⟩,
 ⟨[s9,s10,s6,s3],4,43,6,10,1,2,7110231863620822,40491097112,7252409650690647,54,742⟩,
 ⟨[s9,s10,s7,s3],4,50,6,10,1,2,7564336174153608,44291705840,7714616577063675,54,793⟩,
 ⟨[s9,s10,s3],5,16,6,10,1,2,6016052559318136,30117731464,6150146726051324,62,544⟩,
 ⟨[s9,s10,s11,s3],5,29,6,10,1,2,6531953683307885,37176004816,6681150963540235,62,639⟩,
 ⟨[s9,s10,s11,s3],5,34,6,10,1,2,7424647595850836,39890725336,7579653765890556,62,676⟩,
 ⟨[s9,s10,s8,s3],5,42,6,10,1,2,7775838372845212,44234278168,7940138766576724,62,735⟩,
 ⟨[s9,s10,s14,s3],7,2,8,10,1,2,3813760800525476,31088764328,3977809409189174,76,442⟩,
 ⟨[s9,s10,s14,s3],2,68,6,10,1,2,9354346282538274,45492449392,9478680143433527,40,925⟩,
 ⟨[s9,s10,s14,s3],3,64,6,10,1,2,10944632428044344,47606798136,11087744188341506,47,896⟩,
 ⟨[s9,s10,s7,s3],4,62,6,10,1,2,9608473167625912,50807035088,9772643769119251,54,881⟩,
 ⟨[s9,s10,s8,s3],5,50,6,10,1,2,9178292551278585,48577831000,9351887168701889,62,793⟩,
 ⟨[s9,s10,s14,s3],6,32,6,10,1,2,9656651019293203,43090962288,9832571142491588,69,661⟩,
 ⟨[s9,s10,s14,s3],7,8,6,10,1,2,5175075809454606,34346428952,5346146222841564,76,486⟩,
 ⟨[s0,s10],2,15,8,10,1,2,954176253569802,6279704550,1007070928513849,217,4198⟩,
 ⟨[s0,s10],2,24,8,10,1,2,1321891812154183,7567696080,1383647252522846,217,4549⟩,
 ⟨[s0,s10],3,15,8,10,1,2,1474018612140521,8346230550,1546040574562252,256,4198⟩,
 ⟨[s0,s10],3,19,8,10,1,2,1676734408076124,8918671230,1752711534115823,256,4354⟩,
 ⟨[s0,s10],4,14,8,10,1,2,1933361522945281,10269646380,2023517720527336,295,4159⟩,
 ⟨[s0,s10],4,15,8,10,1,2,1993862094077142,10412756550,2085011343976557,295,4198⟩,
 ⟨[s0,s10,s29,s30,s31,s32,s33,s34,s35],5,9,8,10,1,2,4212207330226843,32537780505,4316520902381549,196,2405⟩
]
theorem nBatch_72_ok : nBatch_72.all NormalEntry.ok = true := by decide +kernel
def nBatch_73 : List NormalEntry := [
 ⟨[s0,s10,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3702516152221138,39341875644,3824934748912533,207,1477⟩,
 ⟨[s0,s10],2,30,8,10,1,2,1578956153272513,8426357100,1646618770590920,217,4783⟩,
 ⟨[s0,s10],2,35,8,10,1,2,1800461213558016,9141907950,1873046478334543,217,4978⟩,
 ⟨[s0,s10,s46,s47,s48,s49,s50,s51],2,41,8,10,1,2,7401513548662375,28361219022,7480024351038698,217,4561⟩,
 ⟨[s0,s10,s14],2,44,8,10,1,2,2176887758555031,10943972424,2258334302829118,130,3990⟩,
 ⟨[s0,s10,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,2619693083591312,17473280202,2708036861843355,131,1885⟩,
 ⟨[s0,s10,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,4752874297085244,34014503250,4841234616560335,120,1736⟩,
 ⟨[s0,s10,s62,s63,s64,s65,s66,s67],2,54,6,10,1,2,2787375154779294,18257999508,2878672876895005,131,1910⟩,
 ⟨[s0,s10,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,2,5001554214155923,34711501374,5092868389773500,120,1753⟩,
 ⟨[s0,s10],3,23,8,10,1,2,1883688551341479,9491111910,1963620840999146,256,4510⟩,
 ⟨[s0,s10],3,25,8,10,1,2,1988755082922113,9777332250,2070664954388764,256,4588⟩,
 ⟨[s0,s10],3,26,8,10,1,2,2041685748677275,9920442420,2124584411048418,256,4627⟩,
 ⟨[s0,s10],3,27,8,10,1,2,2094881224270615,10063552590,2178768677546250,256,4666⟩,
 ⟨[s0,s10],3,28,8,10,1,2,2148341695197067,10206662760,2233217939377194,256,4705⟩,
 ⟨[s0,s10],3,30,8,10,1,2,2256057251484729,10492883100,2342911077473840,256,4783⟩,
 ⟨[s0,s10],3,31,8,10,1,2,2310312336271228,10635993270,2398154953164831,256,4822⟩,
 ⟨[s0,s10,s84,s85,s86,s87,s88],3,32,8,10,1,2,4547459537979284,16677324864,4636296843998803,256,4461⟩,
 ⟨[s0,s10,s92,s93,s94,s95,s96,s97],3,34,8,10,1,2,6320592778213275,25240304448,6411415942801022,256,3771⟩,
 ⟨[s0,s10,s99,s100,s101,s102,s103,s104],3,39,8,10,1,2,5300508711314335,21582763119,5396271457332363,256,3148⟩,
 ⟨[s0,s10,s99,s100,s101,s102,s103,s104,s105],3,39,8,10,1,2,8057848022359689,36135913590,8153625321528188,242,3015⟩,
 ⟨[s0,s10,s107,s108,s109,s110,s111],3,42,8,10,1,2,2327525613922210,14572432224,2426247292992309,165,2095⟩,
 ⟨[s0,s10,s107,s108,s109,s110,s111,s112],3,42,8,10,1,2,2813652096825855,17185648284,2912376389112014,155,2029⟩,
 ⟨[s0,s10,s114,s115,s116,s117,s118,s119],3,44,8,10,1,2,2696366013218040,17708794488,2797068124239047,155,1818⟩,
 ⟨[s0,s10,s114,s115,s116,s117,s118,s119,s120,s121],3,44,8,10,1,2,4993528194695929,35206403310,5094247803325758,141,1691⟩,
 ⟨[s0,s10,s123,s124,s125,s126,s127,s128],3,48,6,10,1,2,2917640214668805,18755086896,3022297963159508,155,1852⟩,
 ⟨[s0,s10,s14,s274],3,48,6,10,1,2,8472854495791936,32866246152,8577526355441895,116,1593⟩,
 ⟨[s0,s10,s132,s133,s134,s135,s136,s137],3,52,6,10,1,2,3130169033907394,19801379304,3238782419867793,155,1876⟩,
 ⟨[s0,s10,s132,s133,s134,s135,s136,s137,s138,s139],3,52,6,10,1,2,5564751380123680,36400381740,5673381365086515,141,1722⟩,
 ⟨[s0,s10],4,19,8,10,1,2,2238513607179798,10985197230,2333635066348653,295,4354⟩,
 ⟨[s0,s10],4,25,8,10,1,2,2613437844854124,11843858250,2714517617927139,295,4588⟩,
 ⟨[s0,s10,s155,s156,s157,s158,s159],4,30,8,10,1,2,3696677885538338,15366663900,3802725727452953,264,3307⟩,
 ⟨[s0,s10,s155,s156,s157,s158,s159,s160],4,30,8,10,1,2,5343536446233197,23641299054,5449592562782966,237,3138⟩
]
theorem nBatch_73_ok : nBatch_73.all NormalEntry.ok = true := by decide +kernel
def nBatch_74 : List NormalEntry := [
 ⟨[s0,s10,s162,s163,s164,s165,s166],4,33,8,10,1,2,2698336080139469,14844775176,2807362127786930,190,2470⟩,
 ⟨[s0,s10,s162,s163,s164,s165,s166,s167],4,33,8,10,1,2,3479812477259344,18355661586,3588842035793215,179,2401⟩,
 ⟨[s0,s10,s162,s163,s164,s165,s166],4,36,8,10,1,2,2903981194769137,15442836192,3015986568099184,190,2546⟩,
 ⟨[s0,s10,s14,s275],4,36,8,10,1,2,8587762631533123,36002167488,8699788564194466,163,1992⟩,
 ⟨[s0,s10,s14,s5],4,37,8,10,1,2,3993191959507043,16925153616,4106191724361704,158,1690⟩,
 ⟨[s0,s10,s169,s170,s171,s172,s173,s174],4,43,8,10,1,2,3191456358583305,19513747386,3310416167274876,179,1868⟩,
 ⟨[s0,s10,s169,s170,s171,s172,s173,s174,s175],4,43,8,10,1,2,4149113870729531,24062180058,4268078227853774,173,1808⟩,
 ⟨[s0,s10,s177,s178,s179,s180,s181,s182],4,50,6,10,1,2,3502976509229217,21344759100,3628888513382832,179,1869⟩,
 ⟨[s0,s10,s177,s178,s179,s180,s181,s182,s183,s184],4,50,6,10,1,2,6265530185617225,38962931202,6391459807942942,163,1718⟩,
 ⟨[s0,s10,s29,s30,s31,s32,s33,s34,s35],5,12,6,10,1,2,4760729291535599,34172443530,4868036010213504,196,2474⟩,
 ⟨[s0,s10,s186,s187,s188,s189,s190,s191,s192],5,16,8,10,1,2,4501577260914109,31520568510,4612870010197226,196,2236⟩,
 ⟨[s0,s10,s186,s187,s188,s189,s190],5,24,6,10,1,2,2893908290188904,15117118128,3013162000982103,216,2611⟩,
 ⟨[s0,s10,s194,s195,s196,s197,s198,s199],5,29,6,10,1,2,3033263060402750,17918249958,3157505425428069,203,1890⟩,
 ⟨[s0,s10,s194,s195,s196,s197,s198,s199,s200],5,29,6,10,1,2,4260890829332351,26585419131,4385141861526843,196,1832⟩,
 ⟨[s0,s10,s202,s203,s204,s205,s206,s207],5,34,8,10,1,2,3095287416113930,19226115468,3224516942105049,203,1782⟩,
 ⟨[s0,s10,s202,s203,s204,s205,s206,s207,s208],5,34,8,10,1,2,4136236054964147,24861183372,4265471216023170,196,1724⟩,
 ⟨[s0,s10,s216,s217,s8],5,42,6,10,1,2,4735924079420009,19516689612,4873131260945736,119,1461⟩,
 ⟨[s0,s10,s219,s220,s221,s222,s223,s224],6,24,6,10,1,2,3262573396308431,18676910448,3400994240561446,227,1903⟩,
 ⟨[s0,s10,s226,s227,s228,s229,s230],2,68,6,10,1,2,3084590950016242,17689101696,3189669512574497,140,2346⟩,
 ⟨[s0,s10,s226,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,1,2,6961615786668070,41678723952,7066718338848581,120,2026⟩,
 ⟨[s0,s10,s234,s235,s236,s237,s238],3,66,6,10,1,2,3466086512629511,19356920352,3588540523251466,165,2297⟩,
 ⟨[s0,s10,s234,s235,s236,s237,s238,s239,s240,s241],3,66,6,10,1,2,7563167887341075,42975619848,7685645516662526,141,1984⟩,
 ⟨[s0,s10,s243,s244,s245,s246,s247,s248],4,64,6,10,1,2,4589376415434041,25006782528,4729192810511744,179,2120⟩,
 ⟨[s0,s10,s243,s244,s245,s246,s247,s248,s249,s250],4,64,6,10,1,2,8115785975826996,44242864416,8255621606986587,163,1941⟩,
 ⟨[s0,s10,s216,s217,s8],5,56,6,10,1,2,6202233311214364,22578042816,6353403942774107,119,1658⟩,
 ⟨[s0,s10,s257,s258,s259,s260,s261,s262],6,35,6,10,1,2,3553163285623793,21554214570,3702602759543116,227,1742⟩,
 ⟨[s0,s10,s257,s258,s259,s260,s261,s262,s263],6,35,6,10,1,2,4608661929263465,26342503803,4758106191472021,219,1683⟩,
 ⟨[s0,s10,s266,s267,s268,s269,s270,s271,s272,s273],7,8,8,10,1,2,3262178969595058,36872289270,3403690487761687,228,1224⟩,
 ⟨[s0,s10,s4],2,15,8,10,1,2,2400666270604638,13894426863,2453568560270998,40,537⟩,
 ⟨[s0,s10,s4],2,24,8,10,1,2,3653100785150709,17986395636,3714866644218928,40,603⟩,
 ⟨[s0,s10,s4],3,15,8,10,1,2,3475365681348999,17431666317,3547396729206497,47,537⟩,
 ⟨[s0,s10,s4],3,19,8,10,1,2,4143076780434970,19250319105,4219064238122544,47,566⟩
]
theorem nBatch_74_ok : nBatch_74.all NormalEntry.ok = true := by decide +kernel
def nBatch_75 : List NormalEntry := [
 ⟨[s0,s10,s4],4,14,8,10,1,2,4355371207720387,20514242574,4445537649898636,54,530⟩,
 ⟨[s0,s10,s4],4,15,8,10,1,2,4550067224140264,20968905771,4641227030188900,54,537⟩,
 ⟨[s0,s10,s4],2,30,8,10,1,2,4564881991137388,20714374818,4632556896473513,40,647⟩,
 ⟨[s0,s10,s4],2,35,8,10,1,2,5371647988179895,22987690803,5444247098739275,40,683⟩,
 ⟨[s0,s10,s4],2,41,8,10,1,2,6396105215737849,25715669985,6474613372565135,40,727⟩,
 ⟨[s0,s10,s14,s4],2,44,8,10,1,2,5495343798564859,27079659576,5576806478526098,40,749⟩,
 ⟨[s0,s10,s14,s4],2,48,6,10,1,2,6056495457756407,28898312364,6141897501896250,40,779⟩,
 ⟨[s0,s10,s14,s4],2,51,6,10,1,2,6489406522418442,30262301955,6577763089692238,40,801⟩,
 ⟨[s0,s10,s4],3,23,8,10,1,2,4838103041623279,21068971893,4918046909140929,47,595⟩,
 ⟨[s0,s10,s4],3,25,8,10,1,2,5195859628751824,21978298287,5277781701184512,47,610⟩,
 ⟨[s0,s10,s4],3,26,8,10,1,2,5377298908590230,22432961484,5460210083480437,47,617⟩,
 ⟨[s0,s10,s4],3,27,8,10,1,2,5560445084983264,22887624681,5644345362330990,47,625⟩,
 ⟨[s0,s10,s4],3,28,8,10,1,2,5745298801510402,23342287878,5830188181315647,47,632⟩,
 ⟨[s0,s10,s4],3,30,8,10,1,2,6120127563533469,24251614272,6206995148253752,47,647⟩,
 ⟨[s0,s10,s4],3,31,8,10,1,2,6310102604754826,24706277469,6397959291932628,47,654⟩,
 ⟨[s0,s10,s4],3,32,8,10,1,2,6501784861114623,25160940666,6590630650749944,47,661⟩,
 ⟨[s0,s10,s4],3,34,8,10,1,2,6890271357068907,26070267060,6981095351619266,47,676⟩,
 ⟨[s0,s10,s4],3,39,8,10,1,2,7891363725026880,28343583045,7987133231864834,47,713⟩,
 ⟨[s0,s10,s14,s4],3,42,8,10,1,2,6853105434553642,29707572636,6951842248764153,47,735⟩,
 ⟨[s0,s10,s14,s4],3,44,8,10,1,2,7178997192321016,30616899030,7279712211446565,47,749⟩,
 ⟨[s0,s10,s14,s4],3,48,6,10,1,2,7844946170420766,32435551818,7949617599376391,47,779⟩,
 ⟨[s0,s10,s4],4,19,8,10,1,2,5345924133855845,22787558559,5441057395386029,54,566⟩,
 ⟨[s0,s10,s4],4,25,8,10,1,2,6590925657551367,25515537741,6692019102303873,54,610⟩,
 ⟨[s0,s10,s4],4,30,8,10,1,2,7675375875902898,27788853726,7781436140007339,54,647⟩,
 ⟨[s0,s10,s4],4,33,8,10,1,2,8346532318353713,29152843317,8455572674069315,54,669⟩,
 ⟨[s0,s10,s14,s4],4,36,8,10,1,2,7377271471187446,30516832908,7489291918514209,54,691⟩,
 ⟨[s0,s10,s6,s4],4,43,8,10,1,2,6889392133616832,33699475287,7008366128036304,54,742⟩,
 ⟨[s0,s10,s7,s4],4,50,6,10,1,2,7318361858073398,36882117666,7444289399585579,54,793⟩,
 ⟨[s0,s10,s4],5,16,6,10,1,2,5853200816857521,24960808422,5964487006380550,62,544⟩,
 ⟨[s0,s10,s11,s4],5,29,6,10,1,2,6323332386797734,30871429983,6447587705003078,62,639⟩,
 ⟨[s0,s10,s11,s4],5,34,6,10,1,2,7197528424683866,33144745968,7326771869305485,62,676⟩,
 ⟨[s0,s10,s8,s4],5,42,6,10,1,2,7518089302607385,36782051544,7655313749495044,62,735⟩
]
theorem nBatch_75_ok : nBatch_75.all NormalEntry.ok = true := by decide +kernel
def nBatch_76 : List NormalEntry := [
 ⟨[s0,s10,s14,s4],2,68,6,10,1,2,9140672376085778,37991576304,9245771241118641,40,925⟩,
 ⟨[s0,s10,s14,s4],3,66,6,10,1,2,11071704268024733,40619489364,11194179541215700,47,910⟩,
 ⟨[s0,s10,s7,s4],4,64,6,10,1,2,9666795482718792,43247402424,9806630118416391,54,896⟩,
 ⟨[s0,s10,s8,s4],5,56,6,10,1,2,9961853788936943,43147336302,10113044989790172,62,837⟩,
 ⟨[s0,s10,s14,s4],6,35,6,10,1,2,10092065268639040,37136648619,10241520324992412,69,683⟩,
 ⟨[s0,s10,s14,s4],7,8,6,10,1,2,4984619842421091,28397981754,5126122886280204,76,486⟩,
 ⟨[s0,s10,s3],2,15,8,10,1,2,2400666270604638,13894426863,2453568560270998,40,537⟩,
 ⟨[s0,s10,s3],2,24,8,10,1,2,3653100785150709,17986395636,3714866644218928,40,603⟩,
 ⟨[s0,s10,s3],3,15,8,10,1,2,3475365681348999,17431666317,3547396729206497,47,537⟩,
 ⟨[s0,s10,s3],3,19,8,10,1,2,4143076780434970,19250319105,4219064238122544,47,566⟩,
 ⟨[s0,s10,s3],4,14,8,10,1,2,4355371207720387,20514242574,4445537649898636,54,530⟩,
 ⟨[s0,s10,s3],4,15,8,10,1,2,4550067224140264,20968905771,4641227030188900,54,537⟩,
 ⟨[s0,s10,s3],2,30,8,10,1,2,4564881991137388,20714374818,4632556896473513,40,647⟩,
 ⟨[s0,s10,s3],2,35,8,10,1,2,5371647988179895,22987690803,5444247098739275,40,683⟩,
 ⟨[s0,s10,s3],2,41,8,10,1,2,6396105215737849,25715669985,6474613372565135,40,727⟩,
 ⟨[s0,s10,s14,s3],2,44,8,10,1,2,5495343798564859,27079659576,5576806478526098,40,749⟩,
 ⟨[s0,s10,s14,s3],2,48,6,10,1,2,6056495457756407,28898312364,6141897501896250,40,779⟩,
 ⟨[s0,s10,s14,s3],2,51,6,10,1,2,6489406522418442,30262301955,6577763089692238,40,801⟩,
 ⟨[s0,s10,s3],3,23,8,10,1,2,4838103041623279,21068971893,4918046909140929,47,595⟩,
 ⟨[s0,s10,s3],3,25,8,10,1,2,5195859628751824,21978298287,5277781701184512,47,610⟩,
 ⟨[s0,s10,s3],3,26,8,10,1,2,5377298908590230,22432961484,5460210083480437,47,617⟩,
 ⟨[s0,s10,s3],3,27,8,10,1,2,5560445084983264,22887624681,5644345362330990,47,625⟩,
 ⟨[s0,s10,s3],3,28,8,10,1,2,5745298801510402,23342287878,5830188181315647,47,632⟩,
 ⟨[s0,s10,s3],3,30,8,10,1,2,6120127563533469,24251614272,6206995148253752,47,647⟩,
 ⟨[s0,s10,s3],3,31,8,10,1,2,6310102604754826,24706277469,6397959291932628,47,654⟩,
 ⟨[s0,s10,s3],3,32,8,10,1,2,6501784861114623,25160940666,6590630650749944,47,661⟩,
 ⟨[s0,s10,s3],3,34,8,10,1,2,6890271357068907,26070267060,6981095351619266,47,676⟩,
 ⟨[s0,s10,s3],3,39,8,10,1,2,7891363725026880,28343583045,7987133231864834,47,713⟩,
 ⟨[s0,s10,s14,s3],3,42,8,10,1,2,6853105434553642,29707572636,6951842248764153,47,735⟩,
 ⟨[s0,s10,s14,s3],3,44,8,10,1,2,7178997192321016,30616899030,7279712211446565,47,749⟩,
 ⟨[s0,s10,s14,s3],3,48,6,10,1,2,7844946170420766,32435551818,7949617599376391,47,779⟩,
 ⟨[s0,s10,s3],4,19,8,10,1,2,5345924133855845,22787558559,5441057395386029,54,566⟩
]
theorem nBatch_76_ok : nBatch_76.all NormalEntry.ok = true := by decide +kernel
def nBatch_77 : List NormalEntry := [
 ⟨[s0,s10,s3],4,25,8,10,1,2,6590925657551367,25515537741,6692019102303873,54,610⟩,
 ⟨[s0,s10,s3],4,30,8,10,1,2,7675375875902898,27788853726,7781436140007339,54,647⟩,
 ⟨[s0,s10,s3],4,33,8,10,1,2,8346532318353713,29152843317,8455572674069315,54,669⟩,
 ⟨[s0,s10,s14,s3],4,36,8,10,1,2,7377271471187446,30516832908,7489291918514209,54,691⟩,
 ⟨[s0,s10,s6,s3],4,43,8,10,1,2,6889392133616832,33699475287,7008366128036304,54,742⟩,
 ⟨[s0,s10,s7,s3],4,50,6,10,1,2,7318361858073398,36882117666,7444289399585579,54,793⟩,
 ⟨[s0,s10,s3],5,16,6,10,1,2,5853200816857521,24960808422,5964487006380550,62,544⟩,
 ⟨[s0,s10,s11,s3],5,29,6,10,1,2,6323332386797734,30871429983,6447587705003078,62,639⟩,
 ⟨[s0,s10,s11,s3],5,34,6,10,1,2,7197528424683866,33144745968,7326771869305485,62,676⟩,
 ⟨[s0,s10,s8,s3],5,42,6,10,1,2,7518089302607385,36782051544,7655313749495044,62,735⟩,
 ⟨[s0,s10,s14,s3],2,68,6,10,1,2,9140672376085778,37991576304,9245771241118641,40,925⟩,
 ⟨[s0,s10,s14,s3],3,66,6,10,1,2,11071704268024733,40619489364,11194179541215700,47,910⟩,
 ⟨[s0,s10,s7,s3],4,64,6,10,1,2,9666795482718792,43247402424,9806630118416391,54,896⟩,
 ⟨[s0,s10,s8,s3],5,56,6,10,1,2,9961853788936943,43147336302,10113044989790172,62,837⟩,
 ⟨[s0,s10,s14,s3],6,35,6,10,1,2,10092065268639040,37136648619,10241520324992412,69,683⟩,
 ⟨[s0,s10,s14,s3],7,8,6,10,1,2,4984619842421091,28397981754,5126122886280204,76,486⟩,
 ⟨[s12,s13],2,44,8,10,1,1,2021409482897123,16525935800,2149225781396718,119,3046⟩,
 ⟨[s12,s13],2,48,8,10,1,1,2190373436475225,17406273600,2324071365129700,119,3130⟩,
 ⟨[s12,s13,s54,s55,s56,s57,s58],2,51,8,10,1,1,3059996302254783,28068341970,3198115455340438,119,1885⟩,
 ⟨[s12,s13,s54,s55,s56,s57,s58,s59,s60],2,51,8,10,1,1,5187314514985995,55191534922,5325460791264602,119,1736⟩,
 ⟨[s12,s13],3,30,8,10,1,1,2044810319177871,16865863500,2183727937919114,140,2750⟩,
 ⟨[s12,s13],3,31,8,10,1,1,2091459450301312,17085947950,2231851737994143,140,2771⟩,
 ⟨[s12,s13],3,32,8,10,1,1,2138354637090117,17306032400,2280221593734536,140,2792⟩,
 ⟨[s12,s13,s108,s109,s110,s111],3,42,8,10,1,1,2776198738195222,23417516640,2932816294995261,140,2095⟩,
 ⟨[s12,s13,s108,s109,s110,s111,s112],3,42,8,10,1,1,3272684229875244,27743665740,3429306112824383,140,2029⟩,
 ⟨[s12,s13,s115,s116,s117,s118,s119],3,44,8,10,1,1,3234994780837200,28576062680,3394566393917555,140,1818⟩,
 ⟨[s12,s13,s115,s116,s117,s118,s119,s120],3,44,8,10,1,1,4029827552110689,36281054040,4189406870182404,140,1758⟩,
 ⟨[s12,s13,s124,s125,s126,s127,s128],3,48,8,10,1,1,3502409523591380,30240856560,3667880596934167,140,1852⟩,
 ⟨[s12,s13,s274],3,48,8,10,1,1,7100729180991785,53205258408,7266223218736420,116,1593⟩,
 ⟨[s12,s13,s274],3,52,8,10,1,1,7741603924850200,56364081472,7912998916886451,116,1663⟩,
 ⟨[s12,s13],4,30,8,10,1,1,2628583227842310,20286973500,2799187872367281,161,2750⟩,
 ⟨[s12,s13,s163,s164,s165,s166],4,33,8,10,1,1,3069723371746310,24019872360,3244767880010159,161,2470⟩
]
theorem nBatch_77_ok : nBatch_77.all NormalEntry.ok = true := by decide +kernel
def nBatch_78 : List NormalEntry := [
 ⟨[s12,s13,s163,s164,s165,s166,s167],4,33,8,10,1,1,3840441674898727,29763282330,4015491926572546,161,2401⟩,
 ⟨[s12,s13,s163,s164,s165,s166],4,36,8,10,1,1,3276469815585688,24959457120,3455951394274315,161,2546⟩,
 ⟨[s12,s13,s275],4,36,8,10,1,1,7165048235609454,58398871936,7344563253712897,161,1992⟩,
 ⟨[s12,s13,s5],4,37,8,10,1,1,3635239578522622,27396583760,3816202304617895,158,1690⟩,
 ⟨[s12,s13,s170,s171,s172,s173,s174],4,43,8,10,1,1,3849144727862686,31580974210,4038983900028445,161,1868⟩,
 ⟨[s12,s13,s170,s171,s172,s173,s174,s175],4,43,8,10,1,1,4806893786840203,39110852130,4996740488883882,161,1808⟩,
 ⟨[s12,s13,s187,s188,s189,s190,s191],5,16,8,10,1,1,3258611377587621,30354374974,3440148090487558,182,2298⟩,
 ⟨[s12,s13],5,24,8,10,1,1,2838963611329515,22387576800,3032356130974270,182,2623⟩,
 ⟨[s12,s13,s187,s188,s189,s190,s191],5,24,8,10,1,1,4119510220777869,34109831286,4312914462677110,182,2489⟩,
 ⟨[s12,s13,s195,s196,s197,s198,s199],5,29,8,10,1,1,3622094760719530,29175305630,3822908926557485,182,1890⟩,
 ⟨[s12,s13,s195,s196,s197,s198,s199,s200],5,29,8,10,1,1,4826892806313902,43319828511,5027721116674738,182,1832⟩,
 ⟨[s12,s13,s203,s204,s205,s206,s207,s208],5,34,8,10,1,1,4823220385379927,40501376444,5031460735753066,182,1724⟩,
 ⟨[s12,s13,s216,s217,s8],5,42,8,10,1,1,4703426630709569,31602677820,4923521855927076,119,1461⟩,
 ⟨[s12,s13,s220,s221,s222,s223,s224],6,24,6,10,1,1,3885384043393793,30515423280,4110442727081548,203,1903⟩,
 ⟨[s12,s13],7,2,1,1,1,1,2263139321102063,24387938900,2487037034092538,225,2158⟩,
 ⟨[s12,s13,s216,s217,s8],5,50,8,10,1,1,5462169162568422,34364035500,5694130922686601,119,1573⟩,
 ⟨[s0,s13,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3571792215198039,39341875644,3694210811889434,203,1477⟩,
 ⟨[s0,s13],2,44,8,10,1,2,1493644103369203,10429899480,1575090133570346,119,3046⟩,
 ⟨[s0,s13],2,48,6,10,1,4,1621879141727433,11002340160,1707263289895072,119,3130⟩,
 ⟨[s0,s13,s54,s55,s56,s57,s58],2,51,6,10,1,4,2459796067633500,17473280202,2548139845885543,119,1885⟩,
 ⟨[s0,s13,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,4,4587114280364713,34014503250,4675474599839804,119,1736⟩,
 ⟨[s0,s13,s63,s64,s65,s66],2,54,6,10,1,4,2095227576309065,14898150288,2186521938575556,119,2023⟩,
 ⟨[s0,s13,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,4,4834971209593189,34711501374,4926285385210766,119,1753⟩,
 ⟨[s0,s13],3,30,8,10,1,2,1497189394967752,10492883100,1584043220956863,140,2750⟩,
 ⟨[s0,s13],3,31,8,10,1,2,1532868981005382,10635993270,1620711597898985,140,2771⟩,
 ⟨[s0,s13],3,32,8,10,1,2,1568723131611143,10779103440,1657554539409238,140,2792⟩,
 ⟨[s0,s13,s108,s109,s110,s111],3,42,8,10,1,2,2105524654802069,14572432224,2204246333872168,140,2095⟩,
 ⟨[s0,s13,s108,s109,s110,s111,s112],3,42,8,10,1,2,2602010146482090,17185648284,2700734438768249,140,2029⟩,
 ⟨[s0,s13,s115,s116,s117,s118,s119],3,44,8,10,1,2,2543925912035533,17708794488,2644628023056540,140,1818⟩,
 ⟨[s0,s13,s115,s116,s117,s118,s119,s120],3,44,8,10,1,2,3338758683309022,22363004664,3439465448540205,140,1758⟩,
 ⟨[s0,s13,s124,s125,s126,s127,s128],3,48,8,10,1,2,2770057809848642,18755086896,2874715558339345,140,1852⟩,
 ⟨[s0,s13,s274],3,48,8,10,1,2,6368377467249047,32866246152,6473049326899006,116,1593⟩
]
theorem nBatch_78_ok : nBatch_78.all NormalEntry.ok = true := by decide +kernel
def nBatch_79 : List NormalEntry := [
 ⟨[s0,s13,s133,s134,s135,s136],3,52,8,10,1,2,2485508294918004,16565968944,2594118445468043,140,1986⟩,
 ⟨[s0,s13,s274],3,52,8,10,1,2,6967311668982086,34834965696,7075940088528877,116,1663⟩,
 ⟨[s0,s13],4,30,8,10,1,2,1936007437932037,12559409100,2042052472591852,161,2750⟩,
 ⟨[s0,s13,s163,s164,s165,s166],4,33,8,10,1,2,2339423293312234,14844775176,2448449340959695,161,2470⟩,
 ⟨[s0,s13,s163,s164,s165,s166,s167],4,33,8,10,1,2,3110141596464651,18355661586,3219171154998522,161,2401⟩,
 ⟨[s0,s13,s163,s164,s165,s166],4,36,8,10,1,2,2512658963589435,15442836192,2624664336919482,161,2546⟩,
 ⟨[s0,s13,s5],4,37,8,10,1,2,2860252358134558,16925153616,2973252122989219,158,1690⟩,
 ⟨[s0,s13,s170,s171,s172,s173,s174],4,43,8,10,1,2,3006236066601434,19513747386,3125195875293005,161,1868⟩,
 ⟨[s0,s13,s170,s171,s172,s173,s174,s175],4,43,8,10,1,2,3963985125578951,24062180058,4082949482703194,161,1808⟩,
 ⟨[s0,s13,s178,s179,s180,s181,s182],4,50,8,10,1,2,3352807863879470,21344759100,3478719868033085,161,1869⟩,
 ⟨[s0,s13,s187,s188,s189,s190,s191],5,16,8,10,1,2,2610091886609123,18552857670,2721371668181400,182,2298⟩,
 ⟨[s0,s13],5,24,8,10,1,2,2084153396745727,13767274080,2203405757694878,182,2623⟩,
 ⟨[s0,s13,s187,s188,s189,s190,s191],5,24,8,10,1,2,3364700006194081,20929974750,3483959529843902,182,2489⟩,
 ⟨[s0,s13,s195,s196,s197,s198,s199],5,29,8,10,1,2,2798529386332467,17918249958,2922771751357786,182,1890⟩,
 ⟨[s0,s13,s195,s196,s197,s198,s199,s200],5,29,8,10,1,2,4003327431926839,26585419131,4127578464121331,182,1832⟩,
 ⟨[s0,s13,s203,s204,s205,s206,s207],5,34,8,10,1,2,2899221618210362,19226115468,3028451144201481,182,1782⟩,
 ⟨[s0,s13,s203,s204,s205,s206,s207,s208],5,34,8,10,1,2,3930796358995080,24861183372,4060031520054103,182,1724⟩,
 ⟨[s0,s13,s216,s217,s8],5,42,8,10,1,2,3711129063477001,19516689612,3848336245002728,119,1461⟩,
 ⟨[s0,s13,s220,s221,s222,s223,s224],6,24,8,10,1,2,2994822356073582,18676910448,3133243200326597,203,1903⟩,
 ⟨[s0,s13],7,2,1,1,1,1,1580374686332399,14751902340,1715829923437334,225,2158⟩,
 ⟨[s0,s13,s227,s228,s229,s230],2,68,6,10,1,4,2801355221803058,17689101696,2906433784361313,119,2346⟩,
 ⟨[s0,s13,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,1,4,6710514655763627,41678723952,6815617207944138,119,2026⟩,
 ⟨[s0,s13,s235,s236,s237,s238],3,66,6,10,1,4,3219980321414401,19356920352,3342434332036356,140,2297⟩,
 ⟨[s0,s13,s274],3,66,6,10,1,4,9191899439062918,41725484100,9314375818248621,116,1911⟩,
 ⟨[s0,s13,s244,s245,s246,s247],4,62,6,10,0,1,3603071017709406,20626031664,3740897213621865,161,2196⟩,
 ⟨[s0,s13,s244,s245,s246,s247,s248,s249,s250],4,62,6,10,0,1,7589116247232884,43154853264,7726964971966943,161,1897⟩,
 ⟨[s0,s13,s216,s217,s8],5,52,8,10,1,2,4536020044563007,21703370472,4683201118970174,119,1601⟩,
 ⟨[s0,s13,s258,s259,s260,s261,s262],6,33,8,10,1,2,3191836451677195,21031068366,3339272538384462,203,1694⟩,
 ⟨[s0,s13,s258,s259,s260,s261,s262,s263],6,33,8,10,1,2,4164572477607636,25593506577,4312013126753114,203,1637⟩,
 ⟨[s0,s13,s267,s268,s269,s270,s271,s272,s273],7,8,8,10,1,2,3184476854582740,36872289270,3325988372749369,225,1224⟩,
 ⟨[s9,s10,s13,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,1,3736336151002918,47569922352,3884288838835655,203,1477⟩,
 ⟨[s9,s10,s13],2,44,8,10,1,1,1600940382769337,12432983200,1697678365508014,119,3046⟩
]
theorem nBatch_79_ok : nBatch_79.all NormalEntry.ok = true := by decide +kernel

end Koala6978.Band78A1.RescuePlansN1
