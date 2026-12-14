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
 ⟨[s0,s1,s2],5,12,10,10,0,1,1224979016233267,12049952040,1332263612419682,87,1128⟩,
 ⟨[s0,s1,s2],5,24,8,10,0,1,1759037203658752,13767274080,1878289564607903,87,1250⟩,
 ⟨[s0,s1,s2],7,3,10,10,0,1,1246330211084987,14895012510,1382791284745886,108,1037⟩,
 ⟨[s0,s1,s2],6,24,8,10,0,1,2093939912899475,15833800080,2232357914042122,98,1250⟩,
 ⟨[s0,s1,s2,s3,s4],2,30,8,10,0,1,1731881041014286,20714374818,1799555946350411,40,647⟩,
 ⟨[s0,s1,s2,s3,s4],2,41,6,10,0,1,2413741001592568,25715669985,2492249158419854,40,727⟩,
 ⟨[s0,s1,s2,s3,s4],2,48,6,10,0,1,2885880444841474,28898312364,2971282488981317,40,779⟩,
 ⟨[s0,s1,s2,s3,s4],2,54,6,10,0,1,3314236255043870,31626291546,3405547345451619,40,823⟩,
 ⟨[s0,s1,s2,s3,s4],3,23,8,10,0,1,1865186501374191,21068971893,1945130368891841,47,595⟩,
 ⟨[s0,s1,s2,s3,s4],3,25,8,10,0,1,1999863108990499,21978298287,2081785181423187,47,610⟩,
 ⟨[s0,s1,s2,s3,s4],3,26,8,10,0,1,2068111598629289,22432961484,2151022773519496,47,617⟩,
 ⟨[s0,s1,s2,s3,s4],3,27,8,10,0,1,2136966878821837,22887624681,2220867156169563,47,625⟩,
 ⟨[s0,s1,s2,s3,s4],3,28,8,10,0,1,2206428949568141,23342287878,2291318329373386,47,632⟩,
 ⟨[s0,s1,s2,s3,s4],3,39,6,10,0,1,3010557203786091,28343583045,3106326710624045,47,713⟩,
 ⟨[s0,s1,s2,s3,s4],3,42,6,10,0,1,3242608131182014,29707572636,3341344945392525,47,735⟩,
 ⟨[s0,s1,s2,s3,s4],3,44,6,10,0,1,3400342702214749,30616899030,3501057721340298,47,749⟩,
 ⟨[s0,s1,s2,s3,s4],3,52,6,10,0,1,4055552752776342,34254204606,4164180591562043,47,808⟩,
 ⟨[s0,s1,s2,s3,s4],4,19,8,10,0,1,2082787158748613,22787558559,2177920420278797,54,566⟩,
 ⟨[s0,s1,s2,s3,s4],4,25,8,10,0,1,2553509518607288,25515537741,2654602963359794,54,610⟩,
 ⟨[s0,s1,s2,s5,s3,s4],4,37,6,10,0,1,3544940826091600,30971496105,3657954637288750,54,698⟩,
 ⟨[s0,s1,s2,s6,s3,s4],4,38,6,10,0,1,3629621252073439,31426159302,3743628427140976,54,705⟩,
 ⟨[s0,s1,s2,s6,s3,s4],4,43,6,10,0,1,4075554580775598,33699475287,4194528575195070,54,742⟩,
 ⟨[s0,s1,s2,s7,s3,s4],4,50,6,10,0,1,4598525458772241,36882117666,4724453000284422,54,793⟩,
 ⟨[s0,s1,s2,s3,s4],5,12,10,10,0,1,1954594361368507,23142155634,2061890049758516,62,515⟩,
 ⟨[s0,s1,s2,s3,s4],5,24,8,10,0,1,3014856266056305,28598113998,3134123457845374,62,603⟩,
 ⟨[s0,s1,s2,s8,s3,s4],5,42,6,10,0,1,4731830093840384,36782051544,4869054540728043,62,735⟩,
 ⟨[s0,s1,s2,s3,s4],6,24,8,10,0,1,3556173694131725,32135353452,3694607996827744,69,603⟩,
 ⟨[s0,s1,s2,s3,s4],7,3,10,10,0,1,1781556194818916,26124665769,1918028498133074,76,449⟩,
 ⟨[s9,s10,s1,s2],2,15,8,10,1,2,537760663202748,7539297000,601188679671011,57,1159⟩,
 ⟨[s9,s10,s1,s2],2,24,8,10,1,2,740012877990156,9058027200,813778470197513,57,1250⟩,
 ⟨[s9,s10,s1,s2],3,15,8,10,1,2,803249930988357,10043337000,889841230434317,67,1159⟩,
 ⟨[s9,s10,s1,s2],3,19,8,10,1,2,910480431548296,10718328200,1001683254751992,67,1199⟩
]
theorem nBatch_40_ok : nBatch_40.all NormalEntry.ok = true := by decide +kernel
def nBatch_41 : List NormalEntry := [
 ⟨[s9,s10,s1,s2],4,14,8,10,1,2,1037304935872356,12378629200,1145902375943711,77,1149⟩,
 ⟨[s9,s10,s1,s2],4,15,8,10,1,2,1068738997482283,12547377000,1178493579905940,77,1159⟩,
 ⟨[s9,s10,s1,s2],5,9,8,10,1,2,1117562562703335,14038930200,1243512005513669,87,1098⟩,
 ⟨[s9,s10,s1,s2],6,8,8,10,1,2,1311970198442118,16374222400,1459891690574903,98,1088⟩,
 ⟨[s9,s10,s1,s2],2,30,8,10,1,2,884428107686219,10070514000,965085417052972,57,1311⟩,
 ⟨[s9,s10,s1,s2],2,35,8,10,1,2,1009745405870646,10914253000,1096145812870229,57,1362⟩,
 ⟨[s9,s10,s1,s2],2,48,6,10,1,2,1356719955295183,13107974400,1458052416140124,57,1494⟩,
 ⟨[s9,s10,s1,s2],2,54,6,10,1,2,1527166328371892,14120461200,1635390506376229,57,1556⟩,
 ⟨[s9,s10,s1,s2],3,23,8,10,1,2,1023556263914671,11393319400,1119370610876103,67,1240⟩,
 ⟨[s9,s10,s1,s2],3,25,8,10,1,2,1081178792100347,11730815000,1179298900940647,67,1261⟩,
 ⟨[s9,s10,s1,s2],3,26,8,10,1,2,1110261214455704,11899562800,1209534204235438,67,1271⟩,
 ⟨[s9,s10,s1,s2],3,27,8,10,1,2,1139524408986074,12068310600,1239950279705242,67,1281⟩,
 ⟨[s9,s10,s1,s2],3,28,8,10,1,2,1168968375691456,12237058400,1270547127350058,67,1291⟩,
 ⟨[s9,s10,s1,s2],3,34,8,10,1,2,1349428436004789,13249545200,1457924473299995,67,1352⟩,
 ⟨[s9,s10,s1,s2],3,52,6,10,1,2,1929853991521685,16287005600,2059101885726703,67,1535⟩,
 ⟨[s9,s10,s1,s2],4,19,8,10,1,2,1196322535925116,13222368200,1310705687757981,77,1199⟩,
 ⟨[s9,s10,s1,s2],4,25,8,10,1,2,1398727120813595,14234855000,1520053126760272,77,1261⟩,
 ⟨[s9,s10,s1,s2],4,33,8,10,1,2,1678723128612125,15584837400,1809306273377218,77,1342⟩,
 ⟨[s9,s10,s1,s2],4,36,8,10,1,2,1786704354066396,16091080800,1920758925888395,77,1372⟩,
 ⟨[s9,s10,s1,s2],4,37,8,10,1,2,1823059640234511,16259828600,1958271354408812,77,1383⟩,
 ⟨[s9,s10,s1,s2,s7],4,50,6,10,1,2,2767289093662807,23961896000,2917549166763034,77,1429⟩,
 ⟨[s9,s10,s1,s2],5,12,8,10,1,2,1225177774496814,14545173600,1354611428602658,87,1128⟩,
 ⟨[s9,s10,s1,s2],5,24,8,10,1,2,1676805216553473,16570147200,1820175715841357,87,1250⟩,
 ⟨[s9,s10,s1,s2],5,34,8,10,1,2,2079643917179749,18257625200,2234628454119333,87,1352⟩,
 ⟨[s9,s10,s1,s2],7,3,10,10,1,2,1299334941025349,18034523400,1464540253291225,108,1037⟩,
 ⟨[s9,s10,s1,s2],6,24,8,10,1,2,1989069488881409,19074187200,2155641623862802,98,1250⟩,
 ⟨[s9,s10,s1,s2,s4],2,30,8,10,1,2,1698119066673896,24860573440,1778791166100089,40,647⟩,
 ⟨[s9,s10,s1,s2,s4],2,35,8,10,1,2,1981451602559021,27575293960,2067868670599564,40,683⟩,
 ⟨[s9,s10,s1,s2,s4],2,48,6,10,1,2,2783590366261386,34633567312,2884944352699239,40,779⟩,
 ⟨[s9,s10,s1,s2,s4],2,54,6,10,1,2,3185706586375495,37891231936,3293954535150568,40,823⟩,
 ⟨[s9,s10,s1,s2,s4],3,23,8,10,1,2,1832438938921764,25346089872,1928267238653668,47,595⟩,
 ⟨[s9,s10,s1,s2,s4],3,25,8,10,1,2,1958654209392787,26431978080,2056789019396167,47,610⟩
]
theorem nBatch_41_ok : nBatch_41.all NormalEntry.ok = true := by decide +kernel
def nBatch_42 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s4],3,26,8,10,1,2,2022601267155640,26974922184,2121889332294758,47,617⟩,
 ⟨[s9,s10,s1,s2,s4],3,27,8,10,1,2,2087107939936720,27517866288,2187549260211576,47,625⟩,
 ⟨[s9,s10,s1,s2,s4],3,28,8,10,1,2,2152174227736028,28060810392,2253768803146622,47,632⟩,
 ⟨[s9,s10,s1,s2,s4],3,34,8,10,1,2,2554323980352153,31318475016,2662838086577175,47,676⟩,
 ⟨[s9,s10,s1,s2,s4],3,52,6,10,1,2,3881648627129552,41091468888,4010921325797858,47,808⟩,
 ⟨[s9,s10,s1,s2,s4],4,19,8,10,1,2,2049413033146062,27460438616,2163810423049343,54,566⟩,
 ⟨[s9,s10,s1,s2,s4],4,25,8,10,1,2,2488530748908890,30718103240,2609873238103807,54,610⟩,
 ⟨[s9,s10,s1,s2,s4],4,33,8,10,1,2,3105359448456016,35061656072,3235962070039781,54,669⟩,
 ⟨[s9,s10,s1,s2,s4],4,36,8,10,1,2,3345903814262351,36690488384,3479978985491934,54,691⟩,
 ⟨[s9,s10,s1,s2,s5,s4],4,37,8,10,1,2,3411662110450540,37233432488,3546894798228729,54,698⟩,
 ⟨[s9,s10,s1,s2,s6,s4],4,38,8,10,1,2,3490343918522353,37776376592,3626734122849148,54,705⟩,
 ⟨[s9,s10,s1,s2,s6,s4],4,43,6,10,1,2,3909734388911046,40491097112,4051912175980871,54,742⟩,
 ⟨[s9,s10,s1,s2,s7,s4],4,50,6,10,1,2,4383583058882016,44291705840,4533863461792083,54,793⟩,
 ⟨[s9,s10,s1,s2,s4],5,12,8,10,1,2,1954793119632054,27945955048,2084240174519346,62,515⟩,
 ⟨[s9,s10,s1,s2,s4],5,24,8,10,1,2,2932624278951026,34461284296,3076012669376006,62,603⟩,
 ⟨[s9,s10,s1,s2,s11,s4],5,34,8,10,1,2,3815638753735113,39890725336,3970644923774833,62,676⟩,
 ⟨[s9,s10,s1,s2,s8,s4],5,42,6,10,1,2,4531073421484018,44234278168,4695373815215530,62,735⟩,
 ⟨[s9,s10,s1,s2,s4],6,24,8,10,1,2,3451303270113659,38747409456,3617895078317308,69,603⟩,
 ⟨[s9,s10,s1,s2,s4],7,3,10,10,1,2,1834560924759277,31631708432,1999779834210185,76,449⟩,
 ⟨[s9,s10,s1,s2,s3],2,30,8,10,1,2,1698119066673896,24860573440,1778791166100089,40,647⟩,
 ⟨[s9,s10,s1,s2,s3],2,35,8,10,1,2,1981451602559021,27575293960,2067868670599564,40,683⟩,
 ⟨[s9,s10,s1,s2,s3],2,48,6,10,1,2,2783590366261386,34633567312,2884944352699239,40,779⟩,
 ⟨[s9,s10,s1,s2,s3],2,54,6,10,1,2,3185706586375495,37891231936,3293954535150568,40,823⟩,
 ⟨[s9,s10,s1,s2,s3],3,23,8,10,1,2,1832438938921764,25346089872,1928267238653668,47,595⟩,
 ⟨[s9,s10,s1,s2,s3],3,25,8,10,1,2,1958654209392787,26431978080,2056789019396167,47,610⟩,
 ⟨[s9,s10,s1,s2,s3],3,26,8,10,1,2,2022601267155640,26974922184,2121889332294758,47,617⟩,
 ⟨[s9,s10,s1,s2,s3],3,27,8,10,1,2,2087107939936720,27517866288,2187549260211576,47,625⟩,
 ⟨[s9,s10,s1,s2,s3],3,28,8,10,1,2,2152174227736028,28060810392,2253768803146622,47,632⟩,
 ⟨[s9,s10,s1,s2,s3],3,34,8,10,1,2,2554323980352153,31318475016,2662838086577175,47,676⟩,
 ⟨[s9,s10,s1,s2,s3],3,52,6,10,1,2,3881648627129552,41091468888,4010921325797858,47,808⟩,
 ⟨[s9,s10,s1,s2,s3],4,19,8,10,1,2,2049413033146062,27460438616,2163810423049343,54,566⟩,
 ⟨[s9,s10,s1,s2,s3],4,25,8,10,1,2,2488530748908890,30718103240,2609873238103807,54,610⟩
]
theorem nBatch_42_ok : nBatch_42.all NormalEntry.ok = true := by decide +kernel
def nBatch_43 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s3],4,33,8,10,1,2,3105359448456016,35061656072,3235962070039781,54,669⟩,
 ⟨[s9,s10,s1,s2,s3],4,36,8,10,1,2,3345903814262351,36690488384,3479978985491934,54,691⟩,
 ⟨[s9,s10,s1,s2,s5,s3],4,37,8,10,1,2,3411662110450540,37233432488,3546894798228729,54,698⟩,
 ⟨[s9,s10,s1,s2,s6,s3],4,38,8,10,1,2,3490343918522353,37776376592,3626734122849148,54,705⟩,
 ⟨[s9,s10,s1,s2,s6,s3],4,43,6,10,1,2,3909734388911046,40491097112,4051912175980871,54,742⟩,
 ⟨[s9,s10,s1,s2,s7,s3],4,50,6,10,1,2,4383583058882016,44291705840,4533863461792083,54,793⟩,
 ⟨[s9,s10,s1,s2,s3],5,12,8,10,1,2,1954793119632054,27945955048,2084240174519346,62,515⟩,
 ⟨[s9,s10,s1,s2,s3],5,24,8,10,1,2,2932624278951026,34461284296,3076012669376006,62,603⟩,
 ⟨[s9,s10,s1,s2,s3],5,34,8,10,1,2,3815638753735113,39890725336,3970644923774833,62,676⟩,
 ⟨[s9,s10,s1,s2,s8,s3],5,42,6,10,1,2,4531073421484018,44234278168,4695373815215530,62,735⟩,
 ⟨[s9,s10,s1,s2,s3],6,24,8,10,1,2,3451303270113659,38747409456,3617895078317308,69,603⟩,
 ⟨[s9,s10,s1,s2,s3],7,3,10,10,1,2,1834560924759277,31631708432,1999779834210185,76,449⟩,
 ⟨[s9,s10,s1,s2,s3,s4],2,30,8,10,1,2,1698119066673896,24860573440,1778791166100089,40,647⟩,
 ⟨[s9,s10,s1,s2,s3,s4],2,35,8,10,1,2,1981451602559021,27575293960,2067868670599564,40,683⟩,
 ⟨[s9,s10,s1,s2,s3,s4],2,48,6,10,1,2,2783590366261386,34633567312,2884944352699239,40,779⟩,
 ⟨[s9,s10,s1,s2,s3,s4],2,54,6,10,1,2,3185706586375495,37891231936,3293954535150568,40,823⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,23,8,10,1,2,1832438938921764,25346089872,1928267238653668,47,595⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,25,8,10,1,2,1958654209392787,26431978080,2056789019396167,47,610⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,26,8,10,1,2,2022601267155640,26974922184,2121889332294758,47,617⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,27,8,10,1,2,2087107939936720,27517866288,2187549260211576,47,625⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,28,8,10,1,2,2152174227736028,28060810392,2253768803146622,47,632⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,34,8,10,1,2,2554323980352153,31318475016,2662838086577175,47,676⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,52,6,10,1,2,3881648627129552,41091468888,4010921325797858,47,808⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,19,8,10,1,2,2049413033146062,27460438616,2163810423049343,54,566⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,25,8,10,1,2,2488530748908890,30718103240,2609873238103807,54,610⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,33,8,10,1,2,3105359448456016,35061656072,3235962070039781,54,669⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,36,8,10,1,2,3345903814262351,36690488384,3479978985491934,54,691⟩,
 ⟨[s9,s10,s1,s2,s5,s3,s4],4,37,8,10,1,2,3411662110450540,37233432488,3546894798228729,54,698⟩,
 ⟨[s9,s10,s1,s2,s6,s3,s4],4,38,8,10,1,2,3490343918522353,37776376592,3626734122849148,54,705⟩,
 ⟨[s9,s10,s1,s2,s6,s3,s4],4,43,6,10,1,2,3909734388911046,40491097112,4051912175980871,54,742⟩,
 ⟨[s9,s10,s1,s2,s7,s3,s4],4,50,6,10,1,2,4383583058882016,44291705840,4533863461792083,54,793⟩,
 ⟨[s9,s10,s1,s2,s3,s4],5,12,8,10,1,2,1954793119632054,27945955048,2084240174519346,62,515⟩
]
theorem nBatch_43_ok : nBatch_43.all NormalEntry.ok = true := by decide +kernel
def nBatch_44 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s3,s4],5,24,8,10,1,2,2932624278951026,34461284296,3076012669376006,62,603⟩,
 ⟨[s9,s10,s1,s2,s3,s4],5,34,8,10,1,2,3815638753735113,39890725336,3970644923774833,62,676⟩,
 ⟨[s9,s10,s1,s2,s8,s3,s4],5,42,6,10,1,2,4531073421484018,44234278168,4695373815215530,62,735⟩,
 ⟨[s9,s10,s1,s2,s3,s4],6,24,8,10,1,2,3451303270113659,38747409456,3617895078317308,69,603⟩,
 ⟨[s9,s10,s1,s2,s3,s4],7,3,10,10,1,2,1834560924759277,31631708432,1999779834210185,76,449⟩,
 ⟨[s0,s10,s1,s2],2,15,8,10,1,2,465552053722744,6279704550,518446728666791,57,1159⟩,
 ⟨[s0,s10,s1,s2],2,24,8,10,1,2,649445510596671,7567696080,711200950965334,57,1250⟩,
 ⟨[s0,s10,s1,s2],3,15,8,10,1,2,700484633831139,8346230550,772506596252870,67,1159⟩,
 ⟨[s0,s10,s1,s2],3,19,8,10,1,2,800148166589782,8918671230,876125292629481,67,1199⟩,
 ⟨[s0,s10,s1,s2],4,14,8,10,1,2,907017935907245,10269646380,997174133489300,77,1149⟩,
 ⟨[s0,s10,s1,s2],4,15,8,10,1,2,935416945930979,10412756550,1026566195830394,77,1159⟩,
 ⟨[s0,s10,s1,s2],5,9,8,10,1,2,973985913332625,11620621530,1078278568328356,87,1098⟩,
 ⟨[s0,s10,s1,s2],6,8,8,10,1,2,1143947933716282,13544037360,1266340732569393,98,1088⟩,
 ⟨[s0,s10,s1,s2],2,30,8,10,1,2,779296272280163,8426357100,846958889598570,57,1311⟩,
 ⟨[s0,s10,s1,s2],2,48,6,10,1,2,1203878293782331,11002340160,1289262441949970,57,1494⟩,
 ⟨[s0,s10,s1,s2],2,54,6,10,1,2,1356934626025214,11861001180,1448225951142597,57,1556⟩,
 ⟨[s0,s10,s1,s2],3,23,8,10,1,2,902416277206558,9491111910,982348566864225,67,1240⟩,
 ⟨[s0,s10,s1,s2],3,25,8,10,1,2,954515701358838,9777332250,1036425572825489,67,1261⟩,
 ⟨[s0,s10,s1,s2],3,26,8,10,1,2,980806760757442,9920442420,1063705423128585,67,1271⟩,
 ⟨[s0,s10,s1,s2],3,27,8,10,1,2,1007258718371023,10063552590,1091146171646658,67,1281⟩,
 ⟨[s0,s10,s1,s2],3,28,8,10,1,2,1033871574199581,10206662760,1118747818379708,67,1291⟩,
 ⟨[s0,s10,s1,s2],3,52,6,10,1,2,1721048012721477,13641306840,1829655238609412,67,1535⟩,
 ⟨[s0,s10,s1,s2],4,19,8,10,1,2,1054634792554765,10985197230,1149756251723620,77,1199⟩,
 ⟨[s0,s10,s1,s2],4,25,8,10,1,2,1238345977437288,11843858250,1339425750510303,77,1261⟩,
 ⟨[s0,s10,s1,s2,s7],4,50,6,10,1,2,2521412140103769,19967522400,2647322767020684,77,1429⟩,
 ⟨[s0,s10,s1,s2],5,12,8,10,1,2,1071542263340834,12049952040,1178826859527249,87,1128⟩,
 ⟨[s0,s10,s1,s2],5,24,8,10,1,2,1486264972956584,13767274080,1605517333905735,87,1250⟩,
 ⟨[s0,s10,s1,s2],7,3,10,10,1,2,1127001352821787,14895012510,1263462426482686,108,1037⟩,
 ⟨[s0,s10,s1,s2],6,24,8,10,1,2,1765204832465380,15833800080,1903622833608027,98,1250⟩,
 ⟨[s0,s10,s1,s2,s4],2,15,8,10,1,2,862023804464695,13894426863,914926094131055,40,537⟩,
 ⟨[s0,s10,s1,s2,s4],2,24,8,10,1,2,1286020068885727,17986395636,1347785927953946,40,603⟩,
 ⟨[s0,s10,s1,s2,s4],3,15,8,10,1,2,1250149939833817,17431666317,1322180987691315,47,537⟩
]
theorem nBatch_44_ok : nBatch_44.all NormalEntry.ok = true := by decide +kernel
def nBatch_45 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s4],3,19,8,10,1,2,1476391412404544,19250319105,1552378870092118,47,566⟩,
 ⟨[s0,s10,s1,s2,s4],4,14,8,10,1,2,1573265662727664,20514242574,1663432104905913,54,530⟩,
 ⟨[s0,s10,s1,s2,s4],4,15,8,10,1,2,1638275527879486,20968905771,1729435333928122,54,537⟩,
 ⟨[s0,s10,s1,s2,s4],5,9,8,10,1,2,1580574331297703,21778166043,1684877143837947,62,493⟩,
 ⟨[s0,s10,s1,s2,s4],6,8,8,10,1,2,1822083893813125,24860742300,1944488009371176,69,486⟩,
 ⟨[s0,s10,s1,s2,s4],2,30,8,10,1,2,1592987231267840,20714374818,1660662136603965,40,647⟩,
 ⟨[s0,s10,s1,s2,s4],2,48,6,10,1,2,2630748704748533,28898312364,2716150748888376,40,779⟩,
 ⟨[s0,s10,s1,s2,s4],2,54,6,10,1,2,3015474884028816,31626291546,3106785974436565,40,823⟩,
 ⟨[s0,s10,s1,s2,s4],3,23,8,10,1,2,1711298952213651,21068971893,1791242819731301,47,595⟩,
 ⟨[s0,s10,s1,s2,s4],3,25,8,10,1,2,1831991118651277,21978298287,1913913191083965,47,610⟩,
 ⟨[s0,s10,s1,s2,s4],3,26,8,10,1,2,1893146813457378,22432961484,1976057988347585,47,617⟩,
 ⟨[s0,s10,s1,s2,s4],3,27,8,10,1,2,1954842249321669,22887624681,2038742526669395,47,625⟩,
 ⟨[s0,s10,s1,s2,s4],3,28,8,10,1,2,2017077426244152,23342287878,2101966806049397,47,632⟩,
 ⟨[s0,s10,s1,s2,s4],3,52,6,10,1,2,3672842648329345,34254204606,3781470487115046,47,808⟩,
 ⟨[s0,s10,s1,s2,s4],4,19,8,10,1,2,1907725289775712,22787558559,2002858551305896,54,566⟩,
 ⟨[s0,s10,s1,s2,s4],4,25,8,10,1,2,2328149605532583,25515537741,2429243050285089,54,610⟩,
 ⟨[s0,s10,s1,s2,s5,s4],4,37,6,10,1,2,3211813440349992,30971496105,3324827251547142,54,698⟩,
 ⟨[s0,s10,s1,s2,s6,s4],4,38,6,10,1,2,3287073643990460,31426159302,3401080819057997,54,705⟩,
 ⟨[s0,s10,s1,s2,s6,s4],4,43,6,10,1,2,3684900254339693,33699475287,3803874248759165,54,742⟩,
 ⟨[s0,s10,s1,s2,s7,s4],4,50,6,10,1,2,4137706105322978,36882117666,4263633646835159,54,793⟩,
 ⟨[s0,s10,s1,s2,s4],5,12,8,10,1,2,1801157608476074,23142155634,1908453296866083,62,515⟩,
 ⟨[s0,s10,s1,s2,s4],5,24,8,10,1,2,2742084035354137,28598113998,2861351227143206,62,603⟩,
 ⟨[s0,s10,s1,s2,s8,s4],5,42,6,10,1,2,4267439751093485,36782051544,4404664197981144,62,735⟩,
 ⟨[s0,s10,s1,s2,s4],6,24,8,10,1,2,3227438613697630,32135353452,3365872916393649,69,603⟩,
 ⟨[s0,s10,s1,s2,s4],7,3,10,10,1,2,1662227336555715,26124665769,1798699639869873,76,449⟩,
 ⟨[s0,s10,s1,s2,s3],2,15,8,10,1,2,862023804464695,13894426863,914926094131055,40,537⟩,
 ⟨[s0,s10,s1,s2,s3],2,24,8,10,1,2,1286020068885727,17986395636,1347785927953946,40,603⟩,
 ⟨[s0,s10,s1,s2,s3],3,15,8,10,1,2,1250149939833817,17431666317,1322180987691315,47,537⟩,
 ⟨[s0,s10,s1,s2,s3],3,19,8,10,1,2,1476391412404544,19250319105,1552378870092118,47,566⟩,
 ⟨[s0,s10,s1,s2,s3],4,14,8,10,1,2,1573265662727664,20514242574,1663432104905913,54,530⟩,
 ⟨[s0,s10,s1,s2,s3],4,15,8,10,1,2,1638275527879486,20968905771,1729435333928122,54,537⟩,
 ⟨[s0,s10,s1,s2,s3],5,9,8,10,1,2,1580574331297703,21778166043,1684877143837947,62,493⟩
]
theorem nBatch_45_ok : nBatch_45.all NormalEntry.ok = true := by decide +kernel
def nBatch_46 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s3],6,8,8,10,1,2,1822083893813125,24860742300,1944488009371176,69,486⟩,
 ⟨[s0,s10,s1,s2,s3],2,30,8,10,1,2,1592987231267840,20714374818,1660662136603965,40,647⟩,
 ⟨[s0,s10,s1,s2,s3],2,48,6,10,1,2,2630748704748533,28898312364,2716150748888376,40,779⟩,
 ⟨[s0,s10,s1,s2,s3],2,54,6,10,1,2,3015474884028816,31626291546,3106785974436565,40,823⟩,
 ⟨[s0,s10,s1,s2,s3],3,23,8,10,1,2,1711298952213651,21068971893,1791242819731301,47,595⟩,
 ⟨[s0,s10,s1,s2,s3],3,25,8,10,1,2,1831991118651277,21978298287,1913913191083965,47,610⟩,
 ⟨[s0,s10,s1,s2,s3],3,26,8,10,1,2,1893146813457378,22432961484,1976057988347585,47,617⟩,
 ⟨[s0,s10,s1,s2,s3],3,27,8,10,1,2,1954842249321669,22887624681,2038742526669395,47,625⟩,
 ⟨[s0,s10,s1,s2,s3],3,28,8,10,1,2,2017077426244152,23342287878,2101966806049397,47,632⟩,
 ⟨[s0,s10,s1,s2,s3],3,52,6,10,1,2,3672842648329345,34254204606,3781470487115046,47,808⟩,
 ⟨[s0,s10,s1,s2,s3],4,19,8,10,1,2,1907725289775712,22787558559,2002858551305896,54,566⟩,
 ⟨[s0,s10,s1,s2,s3],4,25,8,10,1,2,2328149605532583,25515537741,2429243050285089,54,610⟩,
 ⟨[s0,s10,s1,s2,s5,s3],4,37,6,10,1,2,3211813440349992,30971496105,3324827251547142,54,698⟩,
 ⟨[s0,s10,s1,s2,s6,s3],4,38,6,10,1,2,3287073643990460,31426159302,3401080819057997,54,705⟩,
 ⟨[s0,s10,s1,s2,s6,s3],4,43,6,10,1,2,3684900254339693,33699475287,3803874248759165,54,742⟩,
 ⟨[s0,s10,s1,s2,s7,s3],4,50,6,10,1,2,4137706105322978,36882117666,4263633646835159,54,793⟩,
 ⟨[s0,s10,s1,s2,s3],5,12,8,10,1,2,1801157608476074,23142155634,1908453296866083,62,515⟩,
 ⟨[s0,s10,s1,s2,s3],5,24,8,10,1,2,2742084035354137,28598113998,2861351227143206,62,603⟩,
 ⟨[s0,s10,s1,s2,s8,s3],5,42,6,10,1,2,4267439751093485,36782051544,4404664197981144,62,735⟩,
 ⟨[s0,s10,s1,s2,s3],6,24,8,10,1,2,3227438613697630,32135353452,3365872916393649,69,603⟩,
 ⟨[s0,s10,s1,s2,s3],7,3,10,10,1,2,1662227336555715,26124665769,1798699639869873,76,449⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,15,8,10,1,2,862023804464695,13894426863,914926094131055,40,537⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,24,8,10,1,2,1286020068885727,17986395636,1347785927953946,40,603⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,15,8,10,1,2,1250149939833817,17431666317,1322180987691315,47,537⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,19,8,10,1,2,1476391412404544,19250319105,1552378870092118,47,566⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,14,8,10,1,2,1573265662727664,20514242574,1663432104905913,54,530⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,15,8,10,1,2,1638275527879486,20968905771,1729435333928122,54,537⟩,
 ⟨[s0,s10,s1,s2,s3,s4],5,9,8,10,1,2,1580574331297703,21778166043,1684877143837947,62,493⟩,
 ⟨[s0,s10,s1,s2,s3,s4],6,8,8,10,1,2,1822083893813125,24860742300,1944488009371176,69,486⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,30,8,10,1,2,1592987231267840,20714374818,1660662136603965,40,647⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,48,6,10,1,2,2630748704748533,28898312364,2716150748888376,40,779⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,54,6,10,1,2,3015474884028816,31626291546,3106785974436565,40,823⟩
]
theorem nBatch_46_ok : nBatch_46.all NormalEntry.ok = true := by decide +kernel
def nBatch_47 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s3,s4],3,23,8,10,1,2,1711298952213651,21068971893,1791242819731301,47,595⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,25,8,10,1,2,1831991118651277,21978298287,1913913191083965,47,610⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,26,8,10,1,2,1893146813457378,22432961484,1976057988347585,47,617⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,27,8,10,1,2,1954842249321669,22887624681,2038742526669395,47,625⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,28,8,10,1,2,2017077426244152,23342287878,2101966806049397,47,632⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,52,6,10,1,2,3672842648329345,34254204606,3781470487115046,47,808⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,19,8,10,1,2,1907725289775712,22787558559,2002858551305896,54,566⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,25,8,10,1,2,2328149605532583,25515537741,2429243050285089,54,610⟩,
 ⟨[s0,s10,s1,s2,s5,s3,s4],4,37,6,10,1,2,3211813440349992,30971496105,3324827251547142,54,698⟩,
 ⟨[s0,s10,s1,s2,s6,s3,s4],4,38,6,10,1,2,3287073643990460,31426159302,3401080819057997,54,705⟩,
 ⟨[s0,s10,s1,s2,s6,s3,s4],4,43,6,10,1,2,3684900254339693,33699475287,3803874248759165,54,742⟩,
 ⟨[s0,s10,s1,s2,s7,s3,s4],4,50,6,10,1,2,4137706105322978,36882117666,4263633646835159,54,793⟩,
 ⟨[s0,s10,s1,s2,s3,s4],5,12,8,10,1,2,1801157608476074,23142155634,1908453296866083,62,515⟩,
 ⟨[s0,s10,s1,s2,s3,s4],5,24,8,10,1,2,2742084035354137,28598113998,2861351227143206,62,603⟩,
 ⟨[s0,s10,s1,s2,s8,s3,s4],5,42,6,10,1,2,4267439751093485,36782051544,4404664197981144,62,735⟩,
 ⟨[s0,s10,s1,s2,s3,s4],6,24,8,10,1,2,3227438613697630,32135353452,3365872916393649,69,603⟩,
 ⟨[s0,s10,s1,s2,s3,s4],7,3,10,10,1,2,1662227336555715,26124665769,1798699639869873,76,449⟩,
 ⟨[s12,s13,s1,s2],2,15,8,10,1,1,729163182068676,10143486750,814337661945391,57,1159⟩,
 ⟨[s12,s13,s1,s2],2,24,8,10,1,1,982326380079418,12124246800,1080734527804613,57,1250⟩,
 ⟨[s12,s13,s1,s2],3,15,8,10,1,1,1077913343982040,13564596750,1194710928449463,67,1159⟩,
 ⟨[s12,s13,s1,s2],3,19,8,10,1,1,1212857282876206,14444934550,1335553543149981,67,1199⟩,
 ⟨[s12,s13,s1,s2],4,14,8,10,1,1,1387320830307850,16765622300,1534262589001525,77,1149⟩,
 ⟨[s12,s13,s1,s2],4,15,8,10,1,1,1426663536764689,16985706750,1575084225822820,77,1159⟩,
 ⟨[s12,s13,s1,s2],5,9,8,10,1,1,1505717498496712,19086310050,1676862141481607,87,1098⟩,
 ⟨[s12,s13,s1,s2],6,8,8,10,1,1,1767387572048566,22287335600,1968642297956769,98,1088⟩,
 ⟨[s12,s13,s1,s2],2,30,8,10,1,1,1161063145385191,13444753500,1268293738342706,57,1311⟩,
 ⟨[s12,s13,s1,s2],2,35,8,10,1,1,1316409010342447,14545175750,1430991640993562,57,1362⟩,
 ⟨[s12,s13,s1,s2],2,41,8,10,1,1,1509834839332964,15865682450,1633239915216399,57,1423⟩,
 ⟨[s12,s13,s1,s2],2,48,8,10,1,1,1745164703950848,17406273600,1878862632605323,57,1494⟩,
 ⟨[s12,s13,s1,s2],2,54,8,10,1,1,1955161511216431,18726780300,2097681885103226,57,1556⟩,
 ⟨[s12,s13,s1,s2],3,23,8,10,1,1,1351097630089226,15325272350,1479692566169353,67,1240⟩,
 ⟨[s12,s13,s1,s2],3,25,8,10,1,1,1421453935771527,15765441250,1552998209754830,67,1261⟩
]
theorem nBatch_47_ok : nBatch_47.all NormalEntry.ok = true := by decide +kernel
def nBatch_48 : List NormalEntry := [
 ⟨[s12,s13,s1,s2],3,26,8,10,1,1,1456941126814969,15985525700,1589960069749860,67,1271⟩,
 ⟨[s12,s13,s1,s2],3,27,8,10,1,1,1492634343326605,16205610150,1627127955213084,67,1281⟩,
 ⟨[s12,s13,s1,s2],3,28,8,10,1,1,1528809998103291,16425694600,1664778278941358,67,1291⟩,
 ⟨[s12,s13,s1,s2],3,34,8,10,1,1,1750463237868433,17746201300,1895279532416028,67,1352⟩,
 ⟨[s12,s13,s1,s2],3,39,8,10,1,1,1941016610568430,18846623550,2093206249873965,67,1403⟩,
 ⟨[s12,s13,s1,s2],3,42,8,10,1,1,2057897988588125,19506876900,2214511634748424,67,1433⟩,
 ⟨[s12,s13,s1,s2],3,44,8,10,1,1,2136881149282445,19947045800,2296444133345920,67,1454⟩,
 ⟨[s12,s13,s1,s2],3,52,8,10,1,1,2461311774285433,21707721400,2632672109961612,67,1535⟩,
 ⟨[s12,s13,s1,s2],4,19,8,10,1,1,1586094664578725,17866044550,1740431075094680,77,1199⟩,
 ⟨[s12,s13,s1,s2],4,25,8,10,1,1,1831422097934856,19186551250,1994632090637547,77,1261⟩,
 ⟨[s12,s13,s1,s2],4,33,8,10,1,1,2172346398157148,20947226850,2347387833775487,77,1342⟩,
 ⟨[s12,s13,s1,s2],4,36,8,10,1,1,2303978805940936,21607480200,2483457032652643,77,1372⟩,
 ⟨[s12,s13,s1,s2],4,37,8,10,1,1,2348281172008008,21827564650,2529238329084171,77,1383⟩,
 ⟨[s12,s13,s1,s2],4,43,8,10,1,1,2618556836021420,23148071350,2808387575284319,77,1444⟩,
 ⟨[s12,s13,s1,s2,s7],4,50,8,10,1,1,3398707110112150,32214364000,3598897887627741,77,1429⟩,
 ⟨[s12,s13,s1,s2],5,12,8,10,1,1,1639638699560312,19746563400,1815232917877179,87,1128⟩,
 ⟨[s12,s13,s1,s2],5,24,8,10,1,1,2193865903272319,22387576800,2387258422917074,87,1250⟩,
 ⟨[s12,s13,s1,s2],5,34,8,10,1,1,2681559976167322,24588421300,2889784413585317,87,1352⟩,
 ⟨[s12,s13,s1,s2],7,4,8,10,1,1,1859000089377387,24828107800,2085881231573982,108,1047⟩,
 ⟨[s12,s13,s1,s2],6,24,8,10,1,1,2597713070245821,25808686800,2822767047197096,98,1250⟩,
 ⟨[s12,s13,s1,s2,s4],2,30,8,10,1,1,1974754104372868,33428036570,2082004680613453,40,647⟩,
 ⟨[s12,s13,s1,s2,s4],2,35,8,10,1,1,2288115207030822,37047422935,2402720339929122,40,683⟩,
 ⟨[s12,s13,s1,s2,s4],2,41,8,10,1,1,2683661129135459,41390686573,2807091730023017,40,727⟩,
 ⟨[s12,s13,s1,s2,s4],2,48,8,10,1,1,3172035114917050,46457827484,3305762095125409,40,779⟩,
 ⟨[s12,s13,s1,s2,s4],2,54,8,10,1,1,3613701769220033,50801091122,3756254217417650,40,823⟩,
 ⟨[s12,s13,s1,s2,s4],3,23,8,10,1,1,2159980305096319,34216754849,2288594132658945,47,595⟩,
 ⟨[s12,s13,s1,s2,s4],3,25,8,10,1,1,2298929353063967,35664509395,2430493526115415,47,610⟩,
 ⟨[s12,s13,s1,s2,s4],3,26,8,10,1,1,2369281179514904,36388386668,2502320525310763,47,617⟩,
 ⟨[s12,s13,s1,s2,s4],3,27,8,10,1,1,2440217874277251,37112263941,2574732392817521,47,625⟩,
 ⟨[s12,s13,s1,s2,s4],3,28,8,10,1,1,2512015850147862,37836141214,2648005541432543,47,632⟩,
 ⟨[s12,s13,s1,s2,s4],3,34,8,10,1,1,2955358782215797,42179404852,3100199509966944,47,676⟩,
 ⟨[s12,s13,s1,s2,s4],3,39,8,10,1,1,3341071759222827,45798791217,3493288350696029,47,713⟩
]
theorem nBatch_48_ok : nBatch_48.all NormalEntry.ok = true := by decide +kernel
def nBatch_49 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s4],3,42,8,10,1,1,3579594974326282,47970423036,3736237084032717,47,735⟩,
 ⟨[s12,s13,s1,s2,s4],3,44,8,10,1,1,3741566907292516,49418177582,3901159362487773,47,749⟩,
 ⟨[s12,s13,s1,s2,s4],3,52,8,10,1,1,4413106409893300,55209195766,4584500247043845,47,808⟩,
 ⟨[s12,s13,s1,s2,s4],4,19,8,10,1,1,2439185161799671,37177104947,2593540883376023,54,566⟩,
 ⟨[s12,s13,s1,s2,s4],4,25,8,10,1,1,2921225726030151,41520368585,3084458052550177,54,610⟩,
 ⟨[s12,s13,s1,s2,s4],4,33,8,10,1,1,3598982718001039,47311386769,3774050517779297,54,669⟩,
 ⟨[s12,s13,s1,s2,s4],4,36,8,10,1,1,3863178266136891,49483018588,4042684368386986,54,691⟩,
 ⟨[s12,s13,s1,s2,s5,s4],4,37,8,10,1,1,3936883642224037,50206895861,4117869178631411,54,698⟩,
 ⟨[s12,s13,s1,s2,s6,s4],4,38,8,10,1,1,4023544206422698,50930773134,4206009176987351,54,705⟩,
 ⟨[s12,s13,s1,s2,s6,s4],4,43,8,10,1,1,4479145712646079,54550159499,4669007853997127,54,742⟩,
 ⟨[s12,s13,s1,s2,s7,s4],4,50,8,10,1,1,5015001075331359,59617300410,5215219255783360,54,793⟩,
 ⟨[s12,s13,s1,s2,s4],5,12,8,10,1,1,2369254044695552,37965823226,2544866482272245,62,515⟩,
 ⟨[s12,s13,s1,s2,s4],5,24,8,10,1,1,3449684965669872,46652350502,3643101750088329,62,603⟩,
 ⟨[s12,s13,s1,s2,s11,s4],5,34,8,10,1,1,4417554812722687,53891123232,4625808552842614,62,676⟩,
 ⟨[s12,s13,s1,s2,s8,s4],5,42,8,10,1,1,5198220607441641,59682141416,5418343912122744,62,735⟩,
 ⟨[s12,s13,s1,s2,s4],6,24,8,10,1,1,4059946851478071,52508209692,4285027527952238,69,603⟩,
 ⟨[s12,s13,s1,s2,s4],7,4,8,10,1,1,2437187923786517,43886523422,2664088124398734,76,456⟩,
 ⟨[s12,s13,s1,s2,s3],2,30,8,10,1,1,1974754104372868,33428036570,2082004680613453,40,647⟩,
 ⟨[s12,s13,s1,s2,s3],2,35,8,10,1,1,2288115207030822,37047422935,2402720339929122,40,683⟩,
 ⟨[s12,s13,s1,s2,s3],2,41,8,10,1,1,2683661129135459,41390686573,2807091730023017,40,727⟩,
 ⟨[s12,s13,s1,s2,s3],2,48,8,10,1,1,3172035114917050,46457827484,3305762095125409,40,779⟩,
 ⟨[s12,s13,s1,s2,s3],2,54,8,10,1,1,3613701769220033,50801091122,3756254217417650,40,823⟩,
 ⟨[s12,s13,s1,s2,s3],3,23,8,10,1,1,2159980305096319,34216754849,2288594132658945,47,595⟩,
 ⟨[s12,s13,s1,s2,s3],3,25,8,10,1,1,2298929353063967,35664509395,2430493526115415,47,610⟩,
 ⟨[s12,s13,s1,s2,s3],3,26,8,10,1,1,2369281179514904,36388386668,2502320525310763,47,617⟩,
 ⟨[s12,s13,s1,s2,s3],3,27,8,10,1,1,2440217874277251,37112263941,2574732392817521,47,625⟩,
 ⟨[s12,s13,s1,s2,s3],3,28,8,10,1,1,2512015850147862,37836141214,2648005541432543,47,632⟩,
 ⟨[s12,s13,s1,s2,s3],3,34,8,10,1,1,2955358782215797,42179404852,3100199509966944,47,676⟩,
 ⟨[s12,s13,s1,s2,s3],3,39,8,10,1,1,3341071759222827,45798791217,3493288350696029,47,713⟩,
 ⟨[s12,s13,s1,s2,s3],3,42,8,10,1,1,3579594974326282,47970423036,3736237084032717,47,735⟩,
 ⟨[s12,s13,s1,s2,s3],3,44,8,10,1,1,3741566907292516,49418177582,3901159362487773,47,749⟩,
 ⟨[s12,s13,s1,s2,s3],3,52,8,10,1,1,4413106409893300,55209195766,4584500247043845,47,808⟩
]
theorem nBatch_49_ok : nBatch_49.all NormalEntry.ok = true := by decide +kernel
def nBatch_50 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s3],4,19,8,10,1,1,2439185161799671,37177104947,2593540883376023,54,566⟩,
 ⟨[s12,s13,s1,s2,s3],4,25,8,10,1,1,2921225726030151,41520368585,3084458052550177,54,610⟩,
 ⟨[s12,s13,s1,s2,s3],4,33,8,10,1,1,3598982718001039,47311386769,3774050517779297,54,669⟩,
 ⟨[s12,s13,s1,s2,s3],4,36,8,10,1,1,3863178266136891,49483018588,4042684368386986,54,691⟩,
 ⟨[s12,s13,s1,s2,s5,s3],4,37,8,10,1,1,3936883642224037,50206895861,4117869178631411,54,698⟩,
 ⟨[s12,s13,s1,s2,s6,s3],4,38,8,10,1,1,4023544206422698,50930773134,4206009176987351,54,705⟩,
 ⟨[s12,s13,s1,s2,s6,s3],4,43,8,10,1,1,4479145712646079,54550159499,4669007853997127,54,742⟩,
 ⟨[s12,s13,s1,s2,s7,s3],4,50,8,10,1,1,5015001075331359,59617300410,5215219255783360,54,793⟩,
 ⟨[s12,s13,s1,s2,s3],5,12,8,10,1,1,2369254044695552,37965823226,2544866482272245,62,515⟩,
 ⟨[s12,s13,s1,s2,s3],5,24,8,10,1,1,3449684965669872,46652350502,3643101750088329,62,603⟩,
 ⟨[s12,s13,s1,s2,s3],5,34,8,10,1,1,4417554812722687,53891123232,4625808552842614,62,676⟩,
 ⟨[s12,s13,s1,s2,s8,s3],5,42,8,10,1,1,5198220607441641,59682141416,5418343912122744,62,735⟩,
 ⟨[s12,s13,s1,s2,s3],6,24,8,10,1,1,4059946851478071,52508209692,4285027527952238,69,603⟩,
 ⟨[s12,s13,s1,s2,s3],7,4,8,10,1,1,2437187923786517,43886523422,2664088124398734,76,456⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,30,8,10,1,1,1974754104372868,33428036570,2082004680613453,40,647⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,35,8,10,1,1,2288115207030822,37047422935,2402720339929122,40,683⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,41,8,10,1,1,2683661129135459,41390686573,2807091730023017,40,727⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,48,8,10,1,1,3172035114917050,46457827484,3305762095125409,40,779⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,54,8,10,1,1,3613701769220033,50801091122,3756254217417650,40,823⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,23,8,10,1,1,2159980305096319,34216754849,2288594132658945,47,595⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,25,8,10,1,1,2298929353063967,35664509395,2430493526115415,47,610⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,26,8,10,1,1,2369281179514904,36388386668,2502320525310763,47,617⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,27,8,10,1,1,2440217874277251,37112263941,2574732392817521,47,625⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,28,8,10,1,1,2512015850147862,37836141214,2648005541432543,47,632⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,34,8,10,1,1,2955358782215797,42179404852,3100199509966944,47,676⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,39,8,10,1,1,3341071759222827,45798791217,3493288350696029,47,713⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,42,8,10,1,1,3579594974326282,47970423036,3736237084032717,47,735⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,44,8,10,1,1,3741566907292516,49418177582,3901159362487773,47,749⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,52,8,10,1,1,4413106409893300,55209195766,4584500247043845,47,808⟩,
 ⟨[s12,s13,s1,s2,s3,s4],4,19,8,10,1,1,2439185161799671,37177104947,2593540883376023,54,566⟩,
 ⟨[s12,s13,s1,s2,s3,s4],4,25,8,10,1,1,2921225726030151,41520368585,3084458052550177,54,610⟩,
 ⟨[s12,s13,s1,s2,s3,s4],4,33,8,10,1,1,3598982718001039,47311386769,3774050517779297,54,669⟩
]
theorem nBatch_50_ok : nBatch_50.all NormalEntry.ok = true := by decide +kernel
def nBatch_51 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s3,s4],4,36,8,10,1,1,3863178266136891,49483018588,4042684368386986,54,691⟩,
 ⟨[s12,s13,s1,s2,s5,s3,s4],4,37,8,10,1,1,3936883642224037,50206895861,4117869178631411,54,698⟩,
 ⟨[s12,s13,s1,s2,s6,s3,s4],4,38,8,10,1,1,4023544206422698,50930773134,4206009176987351,54,705⟩,
 ⟨[s12,s13,s1,s2,s6,s3,s4],4,43,8,10,1,1,4479145712646079,54550159499,4669007853997127,54,742⟩,
 ⟨[s12,s13,s1,s2,s7,s3,s4],4,50,8,10,1,1,5015001075331359,59617300410,5215219255783360,54,793⟩,
 ⟨[s12,s13,s1,s2,s3,s4],5,12,8,10,1,1,2369254044695552,37965823226,2544866482272245,62,515⟩,
 ⟨[s12,s13,s1,s2,s3,s4],5,24,8,10,1,1,3449684965669872,46652350502,3643101750088329,62,603⟩,
 ⟨[s12,s13,s1,s2,s3,s4],5,34,8,10,1,1,4417554812722687,53891123232,4625808552842614,62,676⟩,
 ⟨[s12,s13,s1,s2,s8,s3,s4],5,42,8,10,1,1,5198220607441641,59682141416,5418343912122744,62,735⟩,
 ⟨[s12,s13,s1,s2,s3,s4],6,24,8,10,1,1,4059946851478071,52508209692,4285027527952238,69,603⟩,
 ⟨[s12,s13,s1,s2,s3,s4],7,4,8,10,1,1,2437187923786517,43886523422,2664088124398734,76,456⟩,
 ⟨[s0,s13,s1,s2],2,15,8,10,1,2,457299309036672,6279704550,510193983980719,57,1159⟩,
 ⟨[s0,s13,s1,s2],2,24,8,10,1,2,634243820285010,7567696080,695999260653673,57,1250⟩,
 ⟨[s0,s13,s1,s2],3,15,8,10,1,2,683307546379165,8346230550,755329508800896,67,1159⟩,
 ⟨[s0,s13,s1,s2],3,19,8,10,1,2,779166969625251,8918671230,855144095664950,67,1199⟩,
 ⟨[s0,s13,s1,s2],4,14,8,10,1,2,881394915341869,10269646380,971551112923924,77,1149⟩,
 ⟨[s0,s13,s1,s2],4,15,8,10,1,2,909315564195909,10412756550,1000464814095324,77,1159⟩,
 ⟨[s0,s13,s1,s2],5,9,8,10,1,2,942314549089090,11620621530,1046607204084821,87,1098⟩,
 ⟨[s0,s13,s1,s2],6,8,8,10,1,2,1104545836549896,13544037360,1226938635403007,98,1088⟩,
 ⟨[s0,s13,s1,s2],2,30,8,10,1,2,758556212784341,8426357100,826218830102748,57,1311⟩,
 ⟨[s0,s13,s1,s2],2,35,8,10,1,2,868087385861706,9141907950,940672650638233,57,1362⟩,
 ⟨[s0,s13,s1,s2],2,41,8,10,1,2,1009059804661009,10000568970,1087552246387280,57,1423⟩,
 ⟨[s0,s13,s1,s2],3,23,8,10,1,2,877292634217400,9491111910,957224923875067,67,1240⟩,
 ⟨[s0,s13,s1,s2],3,25,8,10,1,2,927201361357743,9777332250,1009111232824394,67,1261⟩,
 ⟨[s0,s13,s1,s2],3,26,8,10,1,2,952367203332865,9920442420,1035265865704008,67,1271⟩,
 ⟨[s0,s13,s1,s2],3,27,8,10,1,2,977674030911288,10063552590,1061561484186923,67,1281⟩,
 ⟨[s0,s13,s1,s2],3,28,8,10,1,2,1003121844093010,10206662760,1087998088273137,67,1291⟩,
 ⟨[s0,s13,s1,s2],3,34,8,10,1,2,1159957860280279,11065323780,1250766849887358,67,1352⟩,
 ⟨[s0,s13,s1,s2],3,39,8,10,1,2,1300879868345318,11780874630,1396632812474857,67,1403⟩,
 ⟨[s0,s13,s1,s2],3,42,8,10,1,2,1387489349220856,12210205140,1486208666063871,67,1433⟩,
 ⟨[s0,s13,s1,s2],3,44,8,10,1,2,1446085795846922,12496425480,1546782694498921,67,1454⟩,
 ⟨[s0,s13,s1,s2],4,19,8,10,1,2,1023806452499188,10985197230,1118927911668043,77,1199⟩
]
theorem nBatch_51_ok : nBatch_51.all NormalEntry.ok = true := by decide +kernel
def nBatch_52 : List NormalEntry := [
 ⟨[s0,s13,s1,s2],4,25,8,10,1,2,1199792348179532,11843858250,1300872121252547,77,1261⟩,
 ⟨[s0,s13,s1,s2],4,33,8,10,1,2,1442335390164589,12988739610,1551359581776484,77,1342⟩,
 ⟨[s0,s13,s1,s2],4,36,8,10,1,2,1540470288088746,13418070120,1652473636652721,77,1372⟩,
 ⟨[s0,s13,s1,s2],4,37,8,10,1,2,1573600709303750,13561180290,1686597110185085,77,1383⟩,
 ⟨[s0,s13,s1,s2],4,43,8,10,1,2,1775981817952426,14419841310,1894936532737921,77,1444⟩,
 ⟨[s0,s13,s1,s2,s7],4,50,6,10,0,1,2486215394914807,19967522400,2612126021831722,77,1429⟩,
 ⟨[s0,s13,s1,s2],5,12,8,10,1,2,1038216138375604,12049952040,1145500734562019,87,1128⟩,
 ⟨[s0,s13,s1,s2],5,24,8,10,1,2,1438041434639367,13767274080,1557293795588518,87,1250⟩,
 ⟨[s0,s13,s1,s2],5,34,8,10,1,2,1789489182288051,15198375780,1918714680539482,87,1352⟩,
 ⟨[s0,s13,s1,s2],7,4,8,10,1,2,1137109533883218,15038122680,1274576444100081,108,1047⟩,
 ⟨[s0,s13,s1,s2],6,25,8,10,1,2,1744974688445525,15976910250,1884394264731268,98,1261⟩,
 ⟨[s0,s13,s1,s2,s4],2,15,8,10,1,2,853771059778623,13894426863,906673349444983,40,537⟩,
 ⟨[s0,s13,s1,s2,s4],2,24,8,10,1,2,1270818378574066,17986395636,1332584237642285,40,603⟩,
 ⟨[s0,s13,s1,s2,s4],3,15,8,10,1,2,1232972852381843,17431666317,1305003900239341,47,537⟩,
 ⟨[s0,s13,s1,s2,s4],3,19,8,10,1,2,1455410215440014,19250319105,1531397673127588,47,566⟩,
 ⟨[s0,s13,s1,s2,s4],4,14,8,10,1,2,1547642642162288,20514242574,1637809084340537,54,530⟩,
 ⟨[s0,s13,s1,s2,s4],4,15,8,10,1,2,1612174146144415,20968905771,1703333952193051,54,537⟩,
 ⟨[s0,s13,s1,s2,s4],5,9,8,10,1,2,1548902967054168,21778166043,1653205779594412,62,493⟩,
 ⟨[s0,s13,s1,s2,s4],6,8,8,10,1,2,1782681796646739,24860742300,1905085912204790,69,486⟩,
 ⟨[s0,s13,s1,s2,s4],2,30,8,10,1,2,1572247171772018,20714374818,1639922077108143,40,647⟩,
 ⟨[s0,s13,s1,s2,s4],2,35,8,10,1,2,1839793582550081,22987690803,1912392693109461,40,683⟩,
 ⟨[s0,s13,s1,s2,s4],2,41,8,10,1,2,2182886094463503,25715669985,2261394251290789,40,727⟩,
 ⟨[s0,s13,s1,s2,s4],3,23,8,10,1,2,1686175309224493,21068971893,1766119176742143,47,595⟩,
 ⟨[s0,s13,s1,s2,s4],3,25,8,10,1,2,1804676778650183,21978298287,1886598851082871,47,610⟩,
 ⟨[s0,s13,s1,s2,s4],3,26,8,10,1,2,1864707256032801,22432961484,1947618430923008,47,617⟩,
 ⟨[s0,s13,s1,s2,s4],3,27,8,10,1,2,1925257561861934,22887624681,2009157839209660,47,625⟩,
 ⟨[s0,s13,s1,s2,s4],3,28,8,10,1,2,1986327696137581,23342287878,2071217075942826,47,632⟩,
 ⟨[s0,s13,s1,s2,s4],3,34,8,10,1,2,2364853404627642,26070267060,2455677399178001,47,676⟩,
 ⟨[s0,s13,s1,s2,s4],3,39,8,10,1,2,2700935016999715,28343583045,2796704523837669,47,713⟩,
 ⟨[s0,s13,s1,s2,s4],3,42,8,10,1,2,2909186334959013,29707572636,3007923149169524,47,735⟩,
 ⟨[s0,s13,s1,s2,s4],3,44,8,10,1,2,3050771553856993,30616899030,3151486572982542,47,749⟩,
 ⟨[s0,s13,s1,s2,s4],4,19,8,10,1,2,1876896949720135,22787558559,1972030211250319,54,566⟩
]
theorem nBatch_52_ok : nBatch_52.all NormalEntry.ok = true := by decide +kernel
def nBatch_53 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s4],4,25,8,10,1,2,2289595976274827,25515537741,2390689421027333,54,610⟩,
 ⟨[s0,s13,s1,s2,s4],4,33,8,10,1,2,2868971710008480,29152843317,2978012065724082,54,669⟩,
 ⟨[s0,s13,s1,s2,s4],4,36,8,10,1,2,3099669748284701,30516832908,3211690195611464,54,691⟩,
 ⟨[s0,s13,s1,s2,s5,s4],4,37,8,10,1,2,3162203179519778,30971496105,3275216990716928,54,698⟩,
 ⟨[s0,s13,s1,s2,s6,s4],4,38,8,10,1,2,3237650709005274,31426159302,3351657884072811,54,705⟩,
 ⟨[s0,s13,s1,s2,s6,s4],4,43,8,10,1,2,3636570694577084,33699475287,3755544688996556,54,742⟩,
 ⟨[s0,s13,s1,s2,s7,s4],4,50,6,10,0,1,4102509360134016,36882117666,4228436901646197,54,793⟩,
 ⟨[s0,s13,s1,s2,s4],5,12,8,10,1,2,1767831483510843,23142155634,1875127171900852,62,515⟩,
 ⟨[s0,s13,s1,s2,s4],5,24,8,10,1,2,2693860497036920,28598113998,2813127688825989,62,603⟩,
 ⟨[s0,s13,s1,s2,s11,s4],5,34,8,10,1,2,3525484018843415,33144745968,3654727463465034,62,676⟩,
 ⟨[s0,s13,s1,s2,s8,s4],5,42,8,10,1,2,4206315802596660,36782051544,4343540249484319,62,735⟩,
 ⟨[s0,s13,s1,s2,s4],6,25,8,10,1,2,3259434738146530,32590016649,3398870927538672,69,610⟩,
 ⟨[s0,s13,s1,s2,s4],7,4,8,10,1,2,1722127784131190,26579328966,1859606235554339,76,456⟩,
 ⟨[s0,s13,s1,s2,s3],2,15,8,10,1,2,853771059778623,13894426863,906673349444983,40,537⟩,
 ⟨[s0,s13,s1,s2,s3],2,24,8,10,1,2,1270818378574066,17986395636,1332584237642285,40,603⟩,
 ⟨[s0,s13,s1,s2,s3],3,15,8,10,1,2,1232972852381843,17431666317,1305003900239341,47,537⟩,
 ⟨[s0,s13,s1,s2,s3],3,19,8,10,1,2,1455410215440014,19250319105,1531397673127588,47,566⟩,
 ⟨[s0,s13,s1,s2,s3],4,14,8,10,1,2,1547642642162288,20514242574,1637809084340537,54,530⟩,
 ⟨[s0,s13,s1,s2,s3],4,15,8,10,1,2,1612174146144415,20968905771,1703333952193051,54,537⟩,
 ⟨[s0,s13,s1,s2,s3],5,9,8,10,1,2,1548902967054168,21778166043,1653205779594412,62,493⟩,
 ⟨[s0,s13,s1,s2,s3],6,8,8,10,1,2,1782681796646739,24860742300,1905085912204790,69,486⟩,
 ⟨[s0,s13,s1,s2,s3],2,30,8,10,1,2,1572247171772018,20714374818,1639922077108143,40,647⟩,
 ⟨[s0,s13,s1,s2,s3],2,35,8,10,1,2,1839793582550081,22987690803,1912392693109461,40,683⟩,
 ⟨[s0,s13,s1,s2,s3],2,41,8,10,1,2,2182886094463503,25715669985,2261394251290789,40,727⟩,
 ⟨[s0,s13,s1,s2,s3],3,23,8,10,1,2,1686175309224493,21068971893,1766119176742143,47,595⟩,
 ⟨[s0,s13,s1,s2,s3],3,25,8,10,1,2,1804676778650183,21978298287,1886598851082871,47,610⟩,
 ⟨[s0,s13,s1,s2,s3],3,26,8,10,1,2,1864707256032801,22432961484,1947618430923008,47,617⟩,
 ⟨[s0,s13,s1,s2,s3],3,27,8,10,1,2,1925257561861934,22887624681,2009157839209660,47,625⟩,
 ⟨[s0,s13,s1,s2,s3],3,28,8,10,1,2,1986327696137581,23342287878,2071217075942826,47,632⟩,
 ⟨[s0,s13,s1,s2,s3],3,34,8,10,1,2,2364853404627642,26070267060,2455677399178001,47,676⟩,
 ⟨[s0,s13,s1,s2,s3],3,39,8,10,1,2,2700935016999715,28343583045,2796704523837669,47,713⟩,
 ⟨[s0,s13,s1,s2,s3],3,42,8,10,1,2,2909186334959013,29707572636,3007923149169524,47,735⟩
]
theorem nBatch_53_ok : nBatch_53.all NormalEntry.ok = true := by decide +kernel
def nBatch_54 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s3],3,44,8,10,1,2,3050771553856993,30616899030,3151486572982542,47,749⟩,
 ⟨[s0,s13,s1,s2,s3],4,19,8,10,1,2,1876896949720135,22787558559,1972030211250319,54,566⟩,
 ⟨[s0,s13,s1,s2,s3],4,25,8,10,1,2,2289595976274827,25515537741,2390689421027333,54,610⟩,
 ⟨[s0,s13,s1,s2,s3],4,33,8,10,1,2,2868971710008480,29152843317,2978012065724082,54,669⟩,
 ⟨[s0,s13,s1,s2,s3],4,36,8,10,1,2,3099669748284701,30516832908,3211690195611464,54,691⟩,
 ⟨[s0,s13,s1,s2,s5,s3],4,37,8,10,1,2,3162203179519778,30971496105,3275216990716928,54,698⟩,
 ⟨[s0,s13,s1,s2,s6,s3],4,38,8,10,1,2,3237650709005274,31426159302,3351657884072811,54,705⟩,
 ⟨[s0,s13,s1,s2,s6,s3],4,43,8,10,1,2,3636570694577084,33699475287,3755544688996556,54,742⟩,
 ⟨[s0,s13,s1,s2,s7,s3],4,50,6,10,0,1,4102509360134016,36882117666,4228436901646197,54,793⟩,
 ⟨[s0,s13,s1,s2,s3],5,12,8,10,1,2,1767831483510843,23142155634,1875127171900852,62,515⟩,
 ⟨[s0,s13,s1,s2,s3],5,24,8,10,1,2,2693860497036920,28598113998,2813127688825989,62,603⟩,
 ⟨[s0,s13,s1,s2,s3],5,34,8,10,1,2,3525484018843415,33144745968,3654727463465034,62,676⟩,
 ⟨[s0,s13,s1,s2,s8,s3],5,42,8,10,1,2,4206315802596660,36782051544,4343540249484319,62,735⟩,
 ⟨[s0,s13,s1,s2,s3],6,25,8,10,1,2,3259434738146530,32590016649,3398870927538672,69,610⟩,
 ⟨[s0,s13,s1,s2,s3],7,4,8,10,1,2,1722127784131190,26579328966,1859606235554339,76,456⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,15,8,10,1,2,853771059778623,13894426863,906673349444983,40,537⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,24,8,10,1,2,1270818378574066,17986395636,1332584237642285,40,603⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,15,8,10,1,2,1232972852381843,17431666317,1305003900239341,47,537⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,19,8,10,1,2,1455410215440014,19250319105,1531397673127588,47,566⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,14,8,10,1,2,1547642642162288,20514242574,1637809084340537,54,530⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,15,8,10,1,2,1612174146144415,20968905771,1703333952193051,54,537⟩,
 ⟨[s0,s13,s1,s2,s3,s4],5,9,8,10,1,2,1548902967054168,21778166043,1653205779594412,62,493⟩,
 ⟨[s0,s13,s1,s2,s3,s4],6,8,8,10,1,2,1782681796646739,24860742300,1905085912204790,69,486⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,30,8,10,1,2,1572247171772018,20714374818,1639922077108143,40,647⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,35,8,10,1,2,1839793582550081,22987690803,1912392693109461,40,683⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,41,8,10,1,2,2182886094463503,25715669985,2261394251290789,40,727⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,23,8,10,1,2,1686175309224493,21068971893,1766119176742143,47,595⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,25,8,10,1,2,1804676778650183,21978298287,1886598851082871,47,610⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,26,8,10,1,2,1864707256032801,22432961484,1947618430923008,47,617⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,27,8,10,1,2,1925257561861934,22887624681,2009157839209660,47,625⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,28,8,10,1,2,1986327696137581,23342287878,2071217075942826,47,632⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,34,8,10,1,2,2364853404627642,26070267060,2455677399178001,47,676⟩
]
theorem nBatch_54_ok : nBatch_54.all NormalEntry.ok = true := by decide +kernel
def nBatch_55 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s3,s4],3,39,8,10,1,2,2700935016999715,28343583045,2796704523837669,47,713⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,42,8,10,1,2,2909186334959013,29707572636,3007923149169524,47,735⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,44,8,10,1,2,3050771553856993,30616899030,3151486572982542,47,749⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,19,8,10,1,2,1876896949720135,22787558559,1972030211250319,54,566⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,25,8,10,1,2,2289595976274827,25515537741,2390689421027333,54,610⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,33,8,10,1,2,2868971710008480,29152843317,2978012065724082,54,669⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,36,8,10,1,2,3099669748284701,30516832908,3211690195611464,54,691⟩,
 ⟨[s0,s13,s1,s2,s5,s3,s4],4,37,8,10,1,2,3162203179519778,30971496105,3275216990716928,54,698⟩,
 ⟨[s0,s13,s1,s2,s6,s3,s4],4,38,8,10,1,2,3237650709005274,31426159302,3351657884072811,54,705⟩,
 ⟨[s0,s13,s1,s2,s6,s3,s4],4,43,8,10,1,2,3636570694577084,33699475287,3755544688996556,54,742⟩,
 ⟨[s0,s13,s1,s2,s7,s3,s4],4,50,6,10,0,1,4102509360134016,36882117666,4228436901646197,54,793⟩,
 ⟨[s0,s13,s1,s2,s3,s4],5,12,8,10,1,2,1767831483510843,23142155634,1875127171900852,62,515⟩,
 ⟨[s0,s13,s1,s2,s3,s4],5,24,8,10,1,2,2693860497036920,28598113998,2813127688825989,62,603⟩,
 ⟨[s0,s13,s1,s2,s3,s4],5,34,8,10,1,2,3525484018843415,33144745968,3654727463465034,62,676⟩,
 ⟨[s0,s13,s1,s2,s8,s3,s4],5,42,8,10,1,2,4206315802596660,36782051544,4343540249484319,62,735⟩,
 ⟨[s0,s13,s1,s2,s3,s4],6,25,8,10,1,2,3259434738146530,32590016649,3398870927538672,69,610⟩,
 ⟨[s0,s13,s1,s2,s3,s4],7,4,8,10,1,2,1722127784131190,26579328966,1859606235554339,76,456⟩,
 ⟨[s9,s10,s13,s1,s2],2,15,8,10,1,1,521434415234128,7539297000,584862431702391,57,1159⟩,
 ⟨[s9,s10,s13,s1,s2],2,24,8,10,1,1,713203841756002,9058027200,786969433963359,57,1250⟩,
 ⟨[s9,s10,s13,s1,s2],3,15,8,10,1,1,777336307601145,10043337000,863927607047105,67,1159⟩,
 ⟨[s9,s10,s13,s1,s2],3,19,8,10,1,1,880092050156379,10718328200,971294873360075,67,1199⟩,
 ⟨[s9,s10,s13,s1,s2],4,14,8,10,1,1,1003475925479679,12378629200,1112073365551034,77,1149⟩,
 ⟨[s9,s10,s13,s1,s2],4,15,8,10,1,1,1033604091374147,12547377000,1143358673797804,77,1159⟩,
 ⟨[s9,s10,s13,s1,s2],5,9,8,10,1,1,1082363166932390,14038930200,1208312609742724,87,1098⟩,
 ⟨[s9,s10,s13,s1,s2],6,8,8,10,1,1,1270676638833811,16374222400,1418598130966596,98,1088⟩,
 ⟨[s9,s10,s13,s1,s2],2,30,8,10,1,1,849082677774703,10070514000,929739987141456,57,1311⟩,
 ⟨[s9,s10,s13,s1,s2],2,35,8,10,1,1,966770763923438,10914253000,1053171170923021,57,1362⟩,
 ⟨[s9,s10,s13,s1,s2],2,41,8,10,1,1,1113343288872883,11926739800,1206635413031862,57,1423⟩,
 ⟨[s9,s10,s13,s1,s2],2,48,8,10,1,1,1293109717882375,13107974400,1394442178727316,57,1494⟩,
 ⟨[s9,s10,s13,s1,s2],3,23,8,10,1,1,986463858666509,11393319400,1082278205627941,67,1240⟩,
 ⟨[s9,s10,s13,s1,s2],3,25,8,10,1,1,1040621894695831,11730815000,1138742003536131,67,1261⟩,
 ⟨[s9,s10,s13,s1,s2],3,26,8,10,1,1,1067943950298686,11899562800,1167216940078420,67,1271⟩
]
theorem nBatch_55_ok : nBatch_55.all NormalEntry.ok = true := by decide +kernel
def nBatch_56 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2],3,27,8,10,1,1,1095428030960337,12068310600,1195853901679505,67,1281⟩,
 ⟨[s9,s10,s13,s1,s2],3,28,8,10,1,1,1123074136680784,12237058400,1224652888339386,67,1291⟩,
 ⟨[s9,s10,s13,s1,s2],3,34,8,10,1,1,1292353336104321,13249545200,1400849373399527,67,1352⟩,
 ⟨[s9,s10,s13,s1,s2],3,39,8,10,1,1,1437875032357914,14093284200,1552135474350290,67,1403⟩,
 ⟨[s9,s10,s13,s1,s2],3,42,8,10,1,1,1527132327495941,14599527600,1644851412306619,67,1433⟩,
 ⟨[s9,s10,s13,s1,s2],3,44,8,10,1,1,1587811364472232,14937023200,1707836211161778,67,1454⟩,
 ⟨[s9,s10,s13,s1,s2],3,52,8,10,1,1,1838319913916733,16287005600,1967567808121751,67,1535⟩,
 ⟨[s9,s10,s13,s1,s2],4,19,8,10,1,1,1155756775526610,13222368200,1270139927359475,77,1199⟩,
 ⟨[s9,s10,s13,s1,s2],4,25,8,10,1,1,1345798316964802,14234855000,1467124322911479,77,1261⟩,
 ⟨[s9,s10,s13,s1,s2],4,33,8,10,1,1,1608260429618731,15584837400,1738843574383824,77,1342⟩,
 ⟨[s9,s10,s13,s1,s2],4,36,8,10,1,1,1709357119157403,16091080800,1843411690979402,77,1372⟩,
 ⟨[s9,s10,s13,s1,s2],4,37,8,10,1,1,1743380065787886,16259828600,1878591779962187,77,1383⟩,
 ⟨[s9,s10,s13,s1,s2,s7],4,50,8,10,1,1,2658408707549718,23961896000,2808668780649945,77,1429⟩,
 ⟨[s9,s10,s13,s1,s2],5,12,8,10,1,1,1185419053029977,14545173600,1314852707135821,87,1128⟩,
 ⟨[s9,s10,s13,s1,s2],5,24,8,10,1,1,1613977667298365,16570147200,1757348166586249,87,1250⟩,
 ⟨[s9,s10,s13,s1,s2],5,34,8,10,1,1,1991241455183845,18257625200,2146225992123429,87,1352⟩,
 ⟨[s9,s10,s13,s1,s2],7,5,8,10,1,1,1363337564100227,18372019000,1530882729547915,108,1057⟩,
 ⟨[s9,s10,s13,s1,s2],7,7,8,10,1,1,1449456003338356,18709514600,1619341021967856,108,1077⟩,
 ⟨[s9,s10,s13,s1,s2],6,24,8,10,1,1,1914235852585433,19074187200,2080807987566826,98,1250⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,15,8,10,1,1,917906165976078,16716411880,981343359559221,40,537⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,24,8,10,1,1,1349778400045058,21602908816,1423556537134031,40,603⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,15,8,10,1,1,1327001613603823,21002537040,1413603872249823,47,537⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,19,8,10,1,1,1556335295971141,23174313456,1647550575160093,47,566⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,14,8,10,1,1,1669723652300097,24745718096,1778333459460348,54,530⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,15,8,10,1,1,1736462673322653,25288662200,1846229997031510,54,537⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,9,8,10,1,1,1688951584897468,26317122736,1814913305900338,62,493⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,8,8,10,1,1,1948812598930654,30060303792,2096747777144831,69,486⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,30,8,10,1,1,1662773636762379,24860573440,1743445736188572,40,647⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,35,8,10,1,1,1938476960611814,27575293960,2024894028652357,40,683⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,41,8,10,1,1,2287169578675377,30832958584,2380480609053140,40,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,48,8,10,1,1,2719980128848577,34633567312,2821334115286430,40,779⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,23,8,10,1,1,1795346533673602,25346089872,1891174833405506,47,595⟩
]
theorem nBatch_56_ok : nBatch_56.all NormalEntry.ok = true := by decide +kernel
def nBatch_57 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s4],3,25,8,10,1,1,1918097311988271,26431978080,2016232121991651,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,26,8,10,1,1,1980284002998621,26974922184,2079572068137739,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,27,8,10,1,1,2043011561910983,27517866288,2143452882185839,47,625⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,28,8,10,1,1,2106279988725355,28060810392,2207874564135949,47,632⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,34,8,10,1,1,2497248880451684,31318475016,2605762986676706,47,676⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,39,8,10,1,1,2837930181012311,34033195536,2952210562916023,47,713⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,42,8,10,1,1,3048829313234097,35662027848,3166569460545023,47,735⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,44,8,10,1,1,3192497122482303,36747916056,3312543780064705,47,749⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,52,8,10,1,1,3790114549524600,41091468888,3919387248192906,47,808⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,19,8,10,1,1,2008847272747557,27460438616,2123244662650838,54,566⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,25,8,10,1,1,2435601945060097,30718103240,2556944434255014,54,610⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,33,8,10,1,1,3034896749462622,35061656072,3165499371046387,54,669⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,36,8,10,1,1,3268556579353358,36690488384,3402631750582941,54,691⟩,
 ⟨[s9,s10,s13,s1,s2,s5,s4],4,37,8,10,1,1,3331982536003915,37233432488,3467215223782104,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s4],4,38,8,10,1,1,3408313257421878,37776376592,3544703461748673,54,705⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s4],4,43,8,10,1,1,3811564562688612,40491097112,3953742349758437,54,742⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s4],4,50,8,10,1,1,4274702672768928,44291705840,4424983075678995,54,793⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,12,8,10,1,1,1915034398165217,27945955048,2044481453052509,62,515⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,24,8,10,1,1,2869796729695918,34461284296,3013185120120898,62,603⟩,
 ⟨[s9,s10,s13,s1,s2,s11,s4],5,34,8,10,1,1,3727236291739209,39890725336,3882242461778929,62,676⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s4],5,42,8,10,1,1,4414876962619732,44234278168,4579177356351244,62,735⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,24,8,10,1,1,3376469633817683,38747409456,3543061442021332,69,603⟩,
 ⟨[s9,s10,s13,s1,s2,s4],7,5,8,10,1,1,1999110173124964,32717596640,2166669684150292,76,464⟩,
 ⟨[s9,s10,s13,s1,s2,s4],7,7,8,10,1,1,2187691281215969,33803484848,2357591393815717,76,478⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,15,8,10,1,1,917906165976078,16716411880,981343359559221,40,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,24,8,10,1,1,1349778400045058,21602908816,1423556537134031,40,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,15,8,10,1,1,1327001613603823,21002537040,1413603872249823,47,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,19,8,10,1,1,1556335295971141,23174313456,1647550575160093,47,566⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,14,8,10,1,1,1669723652300097,24745718096,1778333459460348,54,530⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,15,8,10,1,1,1736462673322653,25288662200,1846229997031510,54,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,9,8,10,1,1,1688951584897468,26317122736,1814913305900338,62,493⟩,
 ⟨[s9,s10,s13,s1,s2,s3],6,8,8,10,1,1,1948812598930654,30060303792,2096747777144831,69,486⟩
]
theorem nBatch_57_ok : nBatch_57.all NormalEntry.ok = true := by decide +kernel
def nBatch_58 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s3],2,30,8,10,1,1,1662773636762379,24860573440,1743445736188572,40,647⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,35,8,10,1,1,1938476960611814,27575293960,2024894028652357,40,683⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,41,8,10,1,1,2287169578675377,30832958584,2380480609053140,40,727⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,48,8,10,1,1,2719980128848577,34633567312,2821334115286430,40,779⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,23,8,10,1,1,1795346533673602,25346089872,1891174833405506,47,595⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,25,8,10,1,1,1918097311988271,26431978080,2016232121991651,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,26,8,10,1,1,1980284002998621,26974922184,2079572068137739,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,27,8,10,1,1,2043011561910983,27517866288,2143452882185839,47,625⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,28,8,10,1,1,2106279988725355,28060810392,2207874564135949,47,632⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,34,8,10,1,1,2497248880451684,31318475016,2605762986676706,47,676⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,39,8,10,1,1,2837930181012311,34033195536,2952210562916023,47,713⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,42,8,10,1,1,3048829313234097,35662027848,3166569460545023,47,735⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,44,8,10,1,1,3192497122482303,36747916056,3312543780064705,47,749⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,52,8,10,1,1,3790114549524600,41091468888,3919387248192906,47,808⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,19,8,10,1,1,2008847272747557,27460438616,2123244662650838,54,566⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,25,8,10,1,1,2435601945060097,30718103240,2556944434255014,54,610⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,33,8,10,1,1,3034896749462622,35061656072,3165499371046387,54,669⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,36,8,10,1,1,3268556579353358,36690488384,3402631750582941,54,691⟩,
 ⟨[s9,s10,s13,s1,s2,s5,s3],4,37,8,10,1,1,3331982536003915,37233432488,3467215223782104,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s3],4,38,8,10,1,1,3408313257421878,37776376592,3544703461748673,54,705⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s3],4,43,8,10,1,1,3811564562688612,40491097112,3953742349758437,54,742⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s3],4,50,8,10,1,1,4274702672768928,44291705840,4424983075678995,54,793⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,12,8,10,1,1,1915034398165217,27945955048,2044481453052509,62,515⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,24,8,10,1,1,2869796729695918,34461284296,3013185120120898,62,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,34,8,10,1,1,3727236291739209,39890725336,3882242461778929,62,676⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s3],5,42,8,10,1,1,4414876962619732,44234278168,4579177356351244,62,735⟩,
 ⟨[s9,s10,s13,s1,s2,s3],6,24,8,10,1,1,3376469633817683,38747409456,3543061442021332,69,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3],7,5,8,10,1,1,1999110173124964,32717596640,2166669684150292,76,464⟩,
 ⟨[s9,s10,s13,s1,s2,s3],7,7,8,10,1,1,2187691281215969,33803484848,2357591393815717,76,478⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,15,8,10,1,1,917906165976078,16716411880,981343359559221,40,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,24,8,10,1,1,1349778400045058,21602908816,1423556537134031,40,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,15,8,10,1,1,1327001613603823,21002537040,1413603872249823,47,537⟩
]
theorem nBatch_58_ok : nBatch_58.all NormalEntry.ok = true := by decide +kernel
def nBatch_59 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,19,8,10,1,1,1556335295971141,23174313456,1647550575160093,47,566⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,14,8,10,1,1,1669723652300097,24745718096,1778333459460348,54,530⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,15,8,10,1,1,1736462673322653,25288662200,1846229997031510,54,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],5,9,8,10,1,1,1688951584897468,26317122736,1814913305900338,62,493⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],6,8,8,10,1,1,1948812598930654,30060303792,2096747777144831,69,486⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,30,8,10,1,1,1662773636762379,24860573440,1743445736188572,40,647⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,35,8,10,1,1,1938476960611814,27575293960,2024894028652357,40,683⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,41,8,10,1,1,2287169578675377,30832958584,2380480609053140,40,727⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,48,8,10,1,1,2719980128848577,34633567312,2821334115286430,40,779⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,23,8,10,1,1,1795346533673602,25346089872,1891174833405506,47,595⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,25,8,10,1,1,1918097311988271,26431978080,2016232121991651,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,26,8,10,1,1,1980284002998621,26974922184,2079572068137739,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,27,8,10,1,1,2043011561910983,27517866288,2143452882185839,47,625⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,28,8,10,1,1,2106279988725355,28060810392,2207874564135949,47,632⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,34,8,10,1,1,2497248880451684,31318475016,2605762986676706,47,676⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,39,8,10,1,1,2837930181012311,34033195536,2952210562916023,47,713⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,42,8,10,1,1,3048829313234097,35662027848,3166569460545023,47,735⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,44,8,10,1,1,3192497122482303,36747916056,3312543780064705,47,749⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,52,8,10,1,1,3790114549524600,41091468888,3919387248192906,47,808⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,19,8,10,1,1,2008847272747557,27460438616,2123244662650838,54,566⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,25,8,10,1,1,2435601945060097,30718103240,2556944434255014,54,610⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,33,8,10,1,1,3034896749462622,35061656072,3165499371046387,54,669⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,36,8,10,1,1,3268556579353358,36690488384,3402631750582941,54,691⟩,
 ⟨[s9,s10,s13,s1,s2,s5,s3,s4],4,37,8,10,1,1,3331982536003915,37233432488,3467215223782104,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s3,s4],4,38,8,10,1,1,3408313257421878,37776376592,3544703461748673,54,705⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s3,s4],4,43,8,10,1,1,3811564562688612,40491097112,3953742349758437,54,742⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s3,s4],4,50,8,10,1,1,4274702672768928,44291705840,4424983075678995,54,793⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],5,12,8,10,1,1,1915034398165217,27945955048,2044481453052509,62,515⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],5,24,8,10,1,1,2869796729695918,34461284296,3013185120120898,62,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],5,34,8,10,1,1,3727236291739209,39890725336,3882242461778929,62,676⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s3,s4],5,42,8,10,1,1,4414876962619732,44234278168,4579177356351244,62,735⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],6,24,8,10,1,1,3376469633817683,38747409456,3543061442021332,69,603⟩
]
theorem nBatch_59_ok : nBatch_59.all NormalEntry.ok = true := by decide +kernel
def nBatch_60 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s3,s4],7,5,8,10,1,1,1999110173124964,32717596640,2166669684150292,76,464⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],7,7,8,10,1,1,2187691281215969,33803484848,2357591393815717,76,478⟩,
 ⟨[s0,s14],6,6,8,10,0,1,4030815242459534,13327917876,4151204961127309,226,3084⟩,
 ⟨[s9,s10],2,14,6,10,1,2,982163666432648,7370549200,1044443063374345,217,4159⟩,
 ⟨[s9,s10],3,10,8,10,1,2,1313276816090108,9199598000,1394103710838898,256,4003⟩,
 ⟨[s9,s10],4,9,8,10,1,2,1746306779894724,11534890200,1849118508204569,295,3964⟩,
 ⟨[s9,s10],5,7,8,10,1,2,2085550401190805,13701434600,2209177036470799,334,3886⟩,
 ⟨[s9,s10,s14],6,6,8,10,1,2,2348612947922646,16121669040,2494203194641595,226,3084⟩,
 ⟨[s0,s10],2,14,8,10,1,2,914280717301335,6136594380,966190862753758,217,4159⟩,
 ⟨[s0,s10],3,10,8,10,1,2,1226099296902026,7630679700,1293177304801297,256,4003⟩,
 ⟨[s0,s10],4,9,8,10,1,2,1634184785473061,9554095530,1719375721468316,295,3964⟩,
 ⟨[s0,s10],5,7,8,10,1,2,1952472678920487,11334401190,2054770706455762,334,3886⟩,
 ⟨[s0,s10,s14],6,6,8,10,1,2,2192499817897698,13327917876,2312889536565473,226,3084⟩,
 ⟨[s12,s13],2,14,8,10,1,1,879319326156418,9923402300,963023398494413,119,2411⟩,
 ⟨[s12,s13],3,10,8,10,1,1,1163038669179581,12464174500,1272462908889064,140,2327⟩,
 ⟨[s12,s13],4,9,8,10,1,1,1532520198152566,15665200050,1672067305023961,161,2306⟩,
 ⟨[s12,s13],5,7,8,10,1,1,1828570428011747,18646141150,1996748687441994,182,2263⟩,
 ⟨[s12,s13],6,6,8,10,1,1,2162079634548525,21847166700,2360359454076344,203,2242⟩,
 ⟨[s0,s13],2,14,8,10,1,2,618006850897192,6136594380,669916996349615,119,2411⟩,
 ⟨[s0,s13],3,10,8,10,1,2,819931416892303,7630679700,887009424791574,140,2327⟩,
 ⟨[s0,s13],4,9,8,10,1,2,1086175427064825,9554095530,1171366363060080,161,2306⟩,
 ⟨[s0,s13],5,7,8,10,1,2,1294199282255417,11334401190,1396497309790692,182,2263⟩,
 ⟨[s0,s13],6,6,8,10,1,2,1527538745647638,13257817020,1647928394214557,203,2242⟩,
 ⟨[s9,s10,s13],2,14,8,10,1,1,679792576006362,7370549200,742071972948059,119,2411⟩,
 ⟨[s9,s10,s13],3,10,8,10,1,1,903533481261952,9199598000,984360376010742,140,2327⟩,
 ⟨[s9,s10,s13],4,9,8,10,1,1,1196382829967562,11534890200,1299194558277407,161,2306⟩,
 ⟨[s9,s10,s13],5,7,8,10,1,1,1428215498490258,13701434600,1551842133770252,182,2263⟩,
 ⟨[s9,s10,s13],6,6,8,10,1,1,1686923391869381,16036726800,1832513553646090,203,2242⟩,
 ⟨[s0,s10,s13],2,14,8,10,1,2,609712325103507,6136594380,661622470555930,119,2411⟩,
 ⟨[s0,s10,s13],3,10,8,10,1,2,812418891028652,7630679700,879496898927923,140,2327⟩,
 ⟨[s0,s10,s13],4,9,8,10,1,2,1077985078422166,9554095530,1163176014417421,161,2306⟩,
 ⟨[s0,s10,s13],5,7,8,10,1,2,1286717507502582,11334401190,1389015535037857,182,2263⟩
]
theorem nBatch_60_ok : nBatch_60.all NormalEntry.ok = true := by decide +kernel
def nBatch_61 : List NormalEntry := [
 ⟨[s0,s10,s13],6,6,8,10,1,2,1520173077398632,13257817020,1640562725965551,203,2242⟩,
 ⟨[s15,s1],2,14,8,10,1,1,1859794071039105,18258236360,2013747346688745,73,1481⟩,
 ⟨[s15,s1],3,10,8,10,1,1,2407096424351567,22919553400,2608228201658437,86,1428⟩,
 ⟨[s15,s1],4,9,8,10,1,1,3126767735331358,28799361660,3383207877914024,100,1414⟩,
 ⟨[s15,s1],5,7,8,10,1,1,3712239032980645,34273006180,4021253438293333,113,1388⟩,
 ⟨[s15,s1],6,6,8,10,1,1,4362818855537454,40152814440,4727120319061598,126,1375⟩,
 ⟨[s0,s1],2,14,8,10,0,1,535004317286248,6136594380,586914462738671,73,1481⟩,
 ⟨[s0,s1],3,10,1,1,0,1,698302027012058,7630679700,765380034911329,86,1428⟩,
 ⟨[s0,s1],4,9,1,1,0,1,925872635883903,9554095530,1011063571879158,100,1414⟩,
 ⟨[s0,s1],5,7,1,1,0,1,1095665615679009,11334401190,1197963643214284,113,1388⟩,
 ⟨[s0,s1],6,6,1,1,0,1,1289975894995570,13257817020,1410365543562489,126,1375⟩,
 ⟨[s9,s10,s1],2,14,8,10,1,2,550012210223978,7370549200,612291607165675,73,1481⟩,
 ⟨[s9,s10,s1],3,10,8,10,1,2,722369023055132,9199598000,803195917803922,86,1428⟩,
 ⟨[s9,s10,s1],4,9,8,10,1,2,950479104587182,11534890200,1053290832897027,100,1414⟩,
 ⟨[s9,s10,s1],5,7,1,1,1,2,1129321398524790,13701434600,1252948033804784,113,1388⟩,
 ⟨[s9,s10,s1],6,6,1,1,1,2,1327136759498621,16036726800,1472726921275330,126,1375⟩,
 ⟨[s0,s10,s1],2,14,8,10,1,2,480038844717460,6136594380,531948990169883,73,1481⟩,
 ⟨[s0,s10,s1],3,10,8,10,1,2,632574461967797,7630679700,699652469867068,86,1428⟩,
 ⟨[s0,s10,s1],4,9,8,10,1,2,835059857478072,9554095530,920250793473327,100,1414⟩,
 ⟨[s0,s10,s1],5,7,1,1,1,2,993052177663936,11334401190,1095350205199211,113,1388⟩,
 ⟨[s0,s10,s1],6,6,1,1,1,2,1167803141984606,13257817020,1288192790551525,126,1375⟩,
 ⟨[s12,s13,s1],2,14,8,10,1,1,735598516068912,9923402300,819302588406907,73,1481⟩,
 ⟨[s12,s13,s1],3,10,8,10,1,1,963185785062500,12464174500,1072610024771983,86,1428⟩,
 ⟨[s12,s13,s1],4,9,8,10,1,1,1261650015804417,15665200050,1401197122675812,100,1414⟩,
 ⟨[s12,s13,s1],5,7,8,10,1,1,1501096873214158,18646141150,1669275132644405,113,1388⟩,
 ⟨[s12,s13,s1],6,6,8,10,1,1,1770389395163158,21847166700,1968669214690977,126,1375⟩,
 ⟨[s0,s13,s1],2,14,8,10,1,2,472078195582931,6136594380,523988341035354,73,1481⟩,
 ⟨[s0,s13,s1],3,10,8,10,1,2,617273750572471,7630679700,684351758471742,86,1428⟩,
 ⟨[s0,s13,s1],4,9,8,10,1,2,811753992209099,9554095530,896944928204354,100,1414⟩,
 ⟨[s0,s13,s1],5,7,8,10,1,2,962575326895567,11334401190,1064873354430842,113,1388⟩,
 ⟨[s0,s13,s1],6,6,8,10,1,2,1132678399077305,13257817020,1253068047644224,126,1375⟩,
 ⟨[s9,s10,s13,s1],2,14,8,10,1,1,534584105210466,7370549200,596863502152163,73,1481⟩
]
theorem nBatch_61_ok : nBatch_61.all NormalEntry.ok = true := by decide +kernel
def nBatch_62 : List NormalEntry := [
 ⟨[s9,s10,s13,s1],3,10,8,10,1,1,701788341774925,9199598000,782615236523715,86,1428⟩,
 ⟨[s9,s10,s13,s1],4,9,8,10,1,1,923116003327918,11534890200,1025927731637763,100,1414⟩,
 ⟨[s9,s10,s13,s1],5,7,8,10,1,1,1097960609435671,13701434600,1221587244715665,113,1388⟩,
 ⟨[s9,s10,s13,s1],6,6,8,10,1,1,1293663934516129,16036726800,1439254096292838,126,1375⟩,
 ⟨[s0,s10,s13,s1],2,14,8,10,1,2,463783669789247,6136594380,515693815241670,73,1481⟩,
 ⟨[s0,s10,s13,s1],3,10,8,10,1,2,609761224708820,7630679700,676839232608091,86,1428⟩,
 ⟨[s0,s10,s13,s1],4,9,8,10,1,2,803563643566440,9554095530,888754579561695,100,1414⟩,
 ⟨[s0,s10,s13,s1],5,7,8,10,1,2,955093552142732,11334401190,1057391579678007,113,1388⟩,
 ⟨[s0,s10,s13,s1],6,6,8,10,1,2,1125312730828299,13257817020,1245702379395218,126,1375⟩,
 ⟨[s0,s10,s13,s1,s4],2,14,8,10,1,2,942308559565678,13439763666,994226008187387,40,530⟩,
 ⟨[s0,s10,s13,s1,s4],3,10,8,10,1,2,1124826072811308,15158350332,1191911608381211,47,500⟩,
 ⟨[s0,s10,s13,s1,s4],4,9,8,10,1,2,1433210513559721,18240926589,1518410136386035,54,493⟩,
 ⟨[s0,s10,s13,s1,s4],5,7,8,10,1,2,1633164732888667,20868839649,1735472294862401,62,478⟩,
 ⟨[s0,s10,s13,s1,s4],6,6,8,10,1,2,1881280580061696,23951415906,2001680922227501,69,471⟩,
 ⟨[s0,s10,s13,s1,s3],2,14,8,10,1,2,942308559565678,13439763666,994226008187387,40,530⟩,
 ⟨[s0,s10,s13,s1,s3],3,10,8,10,1,2,1124826072811308,15158350332,1191911608381211,47,500⟩,
 ⟨[s0,s10,s13,s1,s3],4,9,8,10,1,2,1433210513559721,18240926589,1518410136386035,54,493⟩,
 ⟨[s0,s10,s13,s1,s3],5,7,8,10,1,2,1633164732888667,20868839649,1735472294862401,62,478⟩,
 ⟨[s0,s10,s13,s1,s3],6,6,8,10,1,2,1881280580061696,23951415906,2001680922227501,69,471⟩,
 ⟨[s16,s2],2,14,8,10,1,1,14871391647655263,54771102260,15333089537307067,57,1149⟩,
 ⟨[s16,s2],3,10,8,10,1,1,19049830673938133,68721961900,19652710338202469,67,1108⟩,
 ⟨[s16,s2],4,9,8,10,1,1,24603150817199894,86336828310,25371670038071176,77,1098⟩,
 ⟨[s16,s2],5,7,8,10,1,1,29126628821729967,102730359130,30052610857203805,87,1077⟩,
 ⟨[s16,s2],6,6,8,10,1,1,34164336018216834,120345225540,35255936303233278,98,1067⟩,
 ⟨[s0,s2],2,14,6,10,0,1,1013071087317545,6136594380,1064981232769968,57,1149⟩,
 ⟨[s0,s2],3,10,6,10,0,1,1287268311226017,7630679700,1354346319125288,67,1108⟩,
 ⟨[s0,s2],4,9,8,10,0,1,1687717692557356,9554095530,1772908628552611,77,1098⟩,
 ⟨[s0,s2],5,7,8,10,0,1,1973840381579995,11334401190,2076138409115270,87,1077⟩,
 ⟨[s0,s2],6,6,8,10,0,1,2309165279160725,13257817020,2429554927727644,98,1067⟩,
 ⟨[s9,s10,s2],2,14,6,10,1,2,668126889542478,7370549200,730406286484175,57,1149⟩,
 ⟨[s9,s10,s2],3,10,8,10,1,2,858922009527484,9199598000,939748904276274,67,1108⟩,
 ⟨[s9,s10,s2],4,9,8,10,1,2,1123664109301140,11534890200,1226475837610985,77,1098⟩
]
theorem nBatch_62_ok : nBatch_62.all NormalEntry.ok = true := by decide +kernel
def nBatch_63 : List NormalEntry := [
 ⟨[s9,s10,s2],5,7,8,10,1,2,1323761532698941,13701434600,1447388167978935,87,1077⟩,
 ⟨[s9,s10,s2],6,6,8,10,1,2,1552511344870413,16036726800,1698101506647122,98,1067⟩,
 ⟨[s0,s10,s2],2,14,8,10,1,2,600243940411165,6136594380,652154085863588,57,1149⟩,
 ⟨[s0,s10,s2],3,10,8,10,1,2,771744490339402,7630679700,838822498238673,67,1108⟩,
 ⟨[s0,s10,s2],4,9,8,10,1,2,1011542114879477,9554095530,1096733050874732,77,1098⟩,
 ⟨[s0,s10,s2],5,7,8,10,1,2,1190683810428623,11334401190,1292981837963898,87,1077⟩,
 ⟨[s0,s10,s2],6,6,8,10,1,2,1396398214845465,13257817020,1516787863412384,98,1067⟩,
 ⟨[s12,s13,s2],2,14,8,10,1,1,751947920410185,9923402300,835651992748180,57,1149⟩,
 ⟨[s12,s13,s2],3,10,8,10,1,1,975682305754932,12464174500,1085106545464415,67,1108⟩,
 ⟨[s12,s13,s2],4,9,8,10,1,1,1274323573144639,15665200050,1413870680016034,77,1098⟩,
 ⟨[s12,s13,s2],5,7,8,10,1,1,1511956172201218,18646141150,1680134431631465,87,1077⟩,
 ⟨[s12,s13,s2],6,6,8,10,1,1,1781340403737468,21847166700,1979620223265287,98,1067⟩,
 ⟨[s0,s13,s2],2,14,8,10,1,2,490635445150959,6136594380,542545590603382,57,1149⟩,
 ⟨[s0,s13,s2],3,10,8,10,1,2,632575053467654,7630679700,699653061366925,67,1108⟩,
 ⟨[s0,s13,s2],4,9,8,10,1,2,827978802056898,9554095530,913169738052153,77,1098⟩,
 ⟨[s0,s13,s2],5,7,8,10,1,2,976361571187882,11334401190,1078659598723157,87,1077⟩,
 ⟨[s0,s13,s2],6,6,8,10,1,2,1145562824272294,13257817020,1265952472839213,98,1067⟩,
 ⟨[s9,s10,s13,s2],2,14,8,10,1,1,552421170260128,7370549200,614700567201825,57,1149⟩,
 ⟨[s9,s10,s13,s2],3,10,8,10,1,1,716177117837303,9199598000,797004012586093,67,1108⟩,
 ⟨[s9,s10,s13,s2],4,9,8,10,1,1,938186204959635,11534890200,1040997933269480,77,1098⟩,
 ⟨[s9,s10,s13,s2],5,7,8,10,1,1,1110377787422723,13701434600,1234004422702717,87,1077⟩,
 ⟨[s9,s10,s13,s2],6,6,8,10,1,1,1304947470494037,16036726800,1450537632270746,98,1067⟩,
 ⟨[s0,s10,s13,s2],2,14,8,10,1,2,482340919357274,6136594380,534251064809697,57,1149⟩,
 ⟨[s0,s10,s13,s2],3,10,8,10,1,2,625062527604003,7630679700,692140535503274,67,1108⟩,
 ⟨[s0,s10,s13,s2],4,9,8,10,1,2,819788453414239,9554095530,904979389409494,77,1098⟩,
 ⟨[s0,s10,s13,s2],5,7,8,10,1,2,968879796435047,11334401190,1071177823970322,87,1077⟩,
 ⟨[s0,s10,s13,s2],6,6,8,10,1,2,1138197156023288,13257817020,1258586804590207,98,1067⟩,
 ⟨[s0,s10,s13,s2,s3],2,14,8,10,1,2,854028806495175,13439763666,905946255116884,40,530⟩,
 ⟨[s0,s10,s13,s2,s3],3,10,8,10,1,2,1025029446239176,15158350332,1092114981809079,47,500⟩,
 ⟨[s0,s10,s13,s2,s3],4,9,8,10,1,2,1308664547242436,18240926589,1393864170068750,54,493⟩,
 ⟨[s0,s10,s13,s2,s3],5,7,8,10,1,2,1495344409086976,20868839649,1597651971060710,62,478⟩,
 ⟨[s0,s10,s13,s2,s3],6,6,8,10,1,2,1725140005455474,23951415906,1845540347621279,69,471⟩
]
theorem nBatch_63_ok : nBatch_63.all NormalEntry.ok = true := by decide +kernel
def nBatch_64 : List NormalEntry := [
 ⟨[s15,s1,s2],2,14,8,10,1,1,1826529395162406,18258236360,1980482670812046,57,1149⟩,
 ⟨[s15,s1,s2],3,10,8,10,1,1,2358075843200368,22919553400,2559207620507238,67,1108⟩,
 ⟨[s15,s1,s2],4,9,8,10,1,1,3059155467474276,28799361660,3315595610056942,77,1098⟩,
 ⟨[s15,s1,s2],5,7,8,10,1,1,3629032744996744,34273006180,3938047150309432,87,1077⟩,
 ⟨[s15,s1,s2],6,6,8,10,1,1,4262847143417324,40152814440,4627148606941468,98,1067⟩,
 ⟨[s0,s1,s2],2,14,8,10,0,1,501469874436034,6136594380,553380019888457,57,1149⟩,
 ⟨[s0,s1,s2],3,10,1,1,0,1,648985287181695,7630679700,716063295080966,67,1108⟩,
 ⟨[s0,s1,s2],4,9,1,1,0,1,857920300126050,9554095530,943111236121305,77,1098⟩,
 ⟨[s0,s1,s2],5,7,1,1,0,1,1012140394460480,11334401190,1114438421995755,87,1077⟩,
 ⟨[s0,s1,s2],6,6,1,1,0,1,1189681794731044,13257817020,1310071443297963,98,1067⟩,
 ⟨[s9,s10,s1,s2],2,14,8,10,1,2,516477767373764,7370549200,578757164315461,57,1149⟩,
 ⟨[s9,s10,s1,s2],3,10,8,10,1,2,673052283224768,9199598000,753879177973558,67,1108⟩,
 ⟨[s9,s10,s1,s2],4,9,8,10,1,2,882526768829329,11534890200,985338497139174,77,1098⟩,
 ⟨[s9,s10,s1,s2],5,7,1,1,1,2,1045796177306261,13701434600,1169422812586255,87,1077⟩,
 ⟨[s9,s10,s1,s2],6,6,1,1,1,2,1226842659234095,16036726800,1372432821010804,98,1067⟩,
 ⟨[s0,s10,s1,s2],2,14,8,10,1,2,446504401867246,6136594380,498414547319669,57,1149⟩,
 ⟨[s0,s10,s1,s2],3,10,8,10,1,2,583257722137433,7630679700,650335730036704,67,1108⟩,
 ⟨[s0,s10,s1,s2],4,9,8,10,1,2,767107521720219,9554095530,852298457715474,77,1098⟩,
 ⟨[s0,s10,s1,s2],5,7,1,1,1,2,909526956445408,11334401190,1011824983980683,87,1077⟩,
 ⟨[s0,s10,s1,s2],6,6,1,1,1,2,1067509041720080,13257817020,1187898690286999,98,1067⟩,
 ⟨[s0,s10,s1,s2,s3],2,14,8,10,1,2,818192289005147,13439763666,870109737626856,40,530⟩,
 ⟨[s0,s10,s1,s2,s3],3,10,8,10,1,2,983224640772607,15158350332,1050310176342510,47,500⟩,
 ⟨[s0,s10,s1,s2,s3],4,9,8,10,1,2,1255983615548416,18240926589,1341183238374730,54,493⟩,
 ⟨[s0,s10,s1,s2,s3],5,7,1,1,1,2,1435991569097337,20868839649,1538299131071071,62,478⟩,
 ⟨[s0,s10,s1,s2,s3],6,6,1,1,1,2,1654451891152266,23951415906,1774852233318071,69,471⟩,
 ⟨[s12,s13,s1,s2],2,14,8,10,1,1,702064073218698,9923402300,785768145556693,57,1149⟩,
 ⟨[s12,s13,s1,s2],3,10,8,10,1,1,913869045232136,12464174500,1023293284941619,67,1108⟩,
 ⟨[s12,s13,s1,s2],4,9,8,10,1,1,1193697680046564,15665200050,1333244786917959,77,1098⟩,
 ⟨[s12,s13,s1,s2],5,7,8,10,1,1,1417890585230256,18646141150,1586068844660503,87,1077⟩,
 ⟨[s12,s13,s1,s2],6,6,8,10,1,1,1670417683043028,21847166700,1868697502570847,98,1067⟩,
 ⟨[s0,s13,s1,s2],2,14,8,10,1,2,438543752732718,6136594380,490453898185141,57,1149⟩,
 ⟨[s0,s13,s1,s2],3,10,8,10,1,2,567957010742107,7630679700,635035018641378,67,1108⟩
]
theorem nBatch_64_ok : nBatch_64.all NormalEntry.ok = true := by decide +kernel
def nBatch_65 : List NormalEntry := [
 ⟨[s0,s13,s1,s2],4,9,8,10,1,2,743801656451246,9554095530,828992592446501,77,1098⟩,
 ⟨[s0,s13,s1,s2],5,7,8,10,1,2,879050105677038,11334401190,981348133212313,87,1077⟩,
 ⟨[s0,s13,s1,s2],6,6,8,10,1,2,1032384298812779,13257817020,1152773947379698,98,1067⟩,
 ⟨[s0,s13,s1,s2,s3],2,14,8,10,1,2,810231639870619,13439763666,862149088492328,40,530⟩,
 ⟨[s0,s13,s1,s2,s3],3,10,8,10,1,2,967923929377280,15158350332,1035009464947183,47,500⟩,
 ⟨[s0,s13,s1,s2,s3],4,9,8,10,1,2,1232677750279443,18240926589,1317877373105757,54,493⟩,
 ⟨[s0,s13,s1,s2,s3],5,7,8,10,1,2,1405514718328967,20868839649,1507822280302701,62,478⟩,
 ⟨[s0,s13,s1,s2,s3],6,6,8,10,1,2,1619327148244965,23951415906,1739727490410770,69,471⟩,
 ⟨[s9,s10,s13,s1,s2],2,14,8,10,1,1,501049662360252,7370549200,563329059301949,57,1149⟩,
 ⟨[s9,s10,s13,s1,s2],3,10,8,10,1,1,652471601944561,9199598000,733298496693351,67,1108⟩,
 ⟨[s9,s10,s13,s1,s2],4,9,8,10,1,1,855163667570065,11534890200,957975395879910,77,1098⟩,
 ⟨[s9,s10,s13,s1,s2],5,7,8,10,1,1,1014435388217143,13701434600,1138062023497137,87,1077⟩,
 ⟨[s9,s10,s13,s1,s2],6,6,8,10,1,1,1193369834251603,16036726800,1338959996028312,98,1067⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,14,8,10,1,1,872737549498153,16173467776,935025749358426,40,530⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,10,8,10,1,1,1052438520579734,18287816520,1133274503547044,47,500⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,9,8,10,1,1,1344039761398262,22030997576,1446861985815483,54,493⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,7,8,10,1,1,1540900000869072,25231234528,1664538165948994,62,478⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,6,8,10,1,1,1780312683683788,28974415584,1925915783149281,69,471⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,14,8,10,1,1,872737549498153,16173467776,935025749358426,40,530⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,10,8,10,1,1,1052438520579734,18287816520,1133274503547044,47,500⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,9,8,10,1,1,1344039761398262,22030997576,1446861985815483,54,493⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,7,8,10,1,1,1540900000869072,25231234528,1664538165948994,62,478⟩,
 ⟨[s9,s10,s13,s1,s2,s3],6,6,8,10,1,1,1780312683683788,28974415584,1925915783149281,69,471⟩,
 ⟨[s0,s17,s18,s19,s20,s21,s22],4,14,6,10,0,1,14375254247345991,45412972164,14465445588253830,267,6706⟩,
 ⟨[s0,s23,s24,s25,s26,s27,s28],4,15,6,10,0,1,10348811580015574,36574836480,10439986991994919,267,5356⟩,
 ⟨[s0,s29,s30,s31,s32,s33,s34,s35],5,9,1,1,0,1,4480348192963878,32537780505,4584661765118584,196,2405⟩,
 ⟨[s36,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,4111857954298028,54746928296,4282335124743358,207,1477⟩,
 ⟨[s0,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,0,1,3756063194478642,39341875644,3878481791170037,207,1477⟩,
 ⟨[s45,s46,s47,s48,s49,s50],2,41,6,10,1,4,14274224293436698,63648955156,14639250256293081,345,4861⟩,
 ⟨[s0,s46,s47,s48,s49,s50,s51],2,41,6,10,0,1,10378136844928314,28361219022,10456647647304637,316,4561⟩,
 ⟨[s0,s14],2,44,6,10,0,1,4407273036289289,10943972424,4488719580563376,130,3990⟩,
 ⟨[s52,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,3112112153571181,21042234867,3253458692492715,131,1885⟩
]
theorem nBatch_65_ok : nBatch_65.all NormalEntry.ok = true := by decide +kernel
def nBatch_66 : List NormalEntry := [
 ⟨[s0,s53,s54,s55,s56,s57,s58],2,51,6,10,0,1,2713352311935064,17473280202,2801696090187107,131,1885⟩,
 ⟨[s52,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,5244448553548194,35583266104,5385809633500965,120,1736⟩,
 ⟨[s0,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,0,1,4845688711912077,34014503250,4934049031387168,120,1736⟩,
 ⟨[s61,s62,s63,s64,s65,s66,s67],2,54,6,10,1,4,2992707782936134,17177504100,3104314318096916,131,1910⟩,
 ⟨[s0,s62,s63,s64,s65,s66,s67],2,54,6,10,0,1,2885721820499569,18257999508,2977019542615280,131,1910⟩,
 ⟨[s61,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,4,5206010074467328,28433056410,5317627865180420,120,1753⟩,
 ⟨[s0,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,0,1,5099024112030763,34711501374,5190338287648340,120,1753⟩,
 ⟨[s0,s70],3,27,6,10,0,1,4928917129923751,10588906440,5012805108553236,659,11646⟩,
 ⟨[s0,s71,s72,s73],3,28,6,10,0,1,11093039601852607,20288964402,11177925928334376,632,11064⟩,
 ⟨[s0,s74,s75,s76,s77],3,30,6,10,0,1,26020737407460556,45031735080,26107625772301647,544,7798⟩,
 ⟨[s0,s78,s79,s80,s81,s82,s83],3,31,6,10,0,1,12190588121927538,33378651774,12278453481479645,373,5077⟩,
 ⟨[s0,s84,s85,s86,s87,s88],3,32,6,10,0,1,6744028526592943,16677324864,6832865832612462,363,4461⟩,
 ⟨[s89,s84,s85,s86,s87,s88,s90],3,32,6,10,1,4,14937844340925696,95762955882,15261223669099864,363,4376⟩,
 ⟨[s91,s92,s93,s94,s95,s96],3,34,6,10,1,4,9637880697188137,47146252440,9944357520673191,308,3924⟩,
 ⟨[s91,s92,s93,s94,s95,s96,s97],3,34,6,10,1,4,11984075053840016,74560714182,12290579291786812,308,3771⟩,
 ⟨[s0,s92,s93,s94,s95,s96,s97],3,34,6,10,0,1,7776840756599004,25240304448,7867663921186751,308,3771⟩,
 ⟨[s98,s99,s100,s101,s102,s103,s104],3,39,6,10,1,4,8586547881870160,47551922802,8836667925734981,261,3148⟩,
 ⟨[s0,s99,s100,s101,s102,s103,s104],3,39,6,10,0,1,6183812703118134,21582763119,6279575449136162,261,3148⟩,
 ⟨[s0,s99,s100,s101,s102,s103,s104,s105],3,39,6,10,0,1,8954388045268994,36135913590,9050165344437493,242,3015⟩,
 ⟨[s106,s107,s108,s109,s110,s111],3,42,6,10,1,2,3573362741734536,24377087280,3759806886551391,165,2095⟩,
 ⟨[s0,s107,s108,s109,s110,s111],3,42,6,10,0,1,2614735872032115,14572432224,2713457551102214,165,2095⟩,
 ⟨[s106,s107,s108,s109,s110,s111,s112],3,42,6,10,1,2,4059296752500503,27187185480,4245743707415558,155,2029⟩,
 ⟨[s0,s107,s108,s109,s110,s111,s112],3,42,6,10,0,1,3100669882798083,17185648284,3199394175084242,155,2029⟩,
 ⟨[s113,s114,s115,s116,s117,s118,s119],3,44,6,10,1,2,3219829716707888,21514391580,3365947379490391,155,1818⟩,
 ⟨[s0,s114,s115,s116,s117,s118,s119],3,44,6,10,0,1,2799538130930685,17708794488,2900240241951692,155,1818⟩,
 ⟨[s113,s114,s115,s116,s117,s118,s119,s120,s121],3,44,6,10,1,2,5516082943620884,39683911617,5662218775923424,141,1691⟩,
 ⟨[s0,s114,s115,s116,s117,s118,s119,s120,s121],3,44,6,10,0,1,5095791357843681,35206403310,5196510966473510,141,1691⟩,
 ⟨[s122,s123,s124,s125,s126,s127],3,48,6,10,1,2,2984830909046225,19764556584,3135941197875400,165,1958⟩,
 ⟨[s122,s123,s124,s125,s126,s127,s128],3,48,6,10,1,2,3426392624514091,22057703544,3577505206490226,155,1852⟩,
 ⟨[s0,s123,s124,s125,s126,s127,s128],3,48,6,10,0,1,3020036086066613,18755086896,3124693834557316,155,1852⟩,
 ⟨[s122,s123,s124,s125,s126,s127,s128,s129,s130],3,48,6,10,1,2,5808597009887059,38186847357,5959725721007007,141,1709⟩,
 ⟨[s0,s123,s124,s125,s126,s127,s128,s129,s130],3,48,6,10,0,1,5402240471439582,35932112082,5506915396955471,141,1709⟩
]
theorem nBatch_66_ok : nBatch_66.all NormalEntry.ok = true := by decide +kernel
def nBatch_67 : List NormalEntry := [
 ⟨[s131,s132,s133,s134,s135,s136],3,52,6,10,0,1,2830083939292818,16052182520,2950921700105271,165,1986⟩,
 ⟨[s131,s132,s133,s134,s135,s136,s137],3,52,6,10,0,1,3309392556922280,18061203820,3430232326756033,155,1876⟩,
 ⟨[s0,s132,s133,s134,s135,s136,s137],3,52,6,10,0,1,3234069844014107,19801379304,3342683229974506,155,1876⟩,
 ⟨[s131,s132,s133,s134,s135,s136,s137,s138,s139],3,52,6,10,0,1,5743011551945479,29690708830,5863862951284242,141,1722⟩,
 ⟨[s0,s132,s133,s134,s135,s136,s137,s138,s139],3,52,6,10,0,1,5667688839037306,36400381740,5776318824000141,141,1722⟩,
 ⟨[s0,s140,s141,s142,s143,s144,s145,s146],4,19,6,10,0,1,16672186588926096,62925654231,16767359988551952,237,5096⟩,
 ⟨[s147,s148,s149,s150,s151,s152],4,25,8,10,1,2,11642291349091782,74159645172,12028717984505603,267,4576⟩,
 ⟨[s0,s148,s149,s150,s151,s152,s153],4,25,6,10,0,1,9096321738338044,33176103678,9197422843656487,237,4474⟩,
 ⟨[s154,s155,s156,s157,s158,s159],4,30,8,10,1,2,6991986996032110,39109745250,7265779269069045,264,3307⟩,
 ⟨[s0,s155,s156,s157,s158,s159],4,30,6,10,0,1,4438374416971697,15366663900,4544422258886312,264,3307⟩,
 ⟨[s0,s155,s156,s157,s158,s159,s160],4,30,6,10,0,1,6084580989018396,23641299054,6190637105568165,237,3138⟩,
 ⟨[s161,s162,s163,s164,s165,s166],4,33,6,10,1,4,4367169902455476,28634776104,4580026280638037,190,2470⟩,
 ⟨[s0,s162,s163,s164,s165,s166],4,33,6,10,0,1,3067931825986345,14844775176,3176957873633806,190,2470⟩,
 ⟨[s0,s162,s163,s164,s165,s166,s167],4,33,6,10,0,1,3849098884223550,18355661586,3958128442757421,179,2401⟩,
 ⟨[s161,s162,s163,s164,s165,s166],4,36,6,10,1,4,4694643067759167,29867981568,4914212404463219,190,2546⟩,
 ⟨[s0,s162,s163,s164,s165,s166],4,36,6,10,0,1,3315686783204643,15442836192,3427692156534690,190,2546⟩,
 ⟨[s161,s162,s163,s164,s165,s166],4,37,6,10,1,4,4805213085634808,30279050056,5027020075179357,190,2572⟩,
 ⟨[s168,s169,s170,s171,s172,s173,s174],4,43,6,10,1,2,3844131903473304,24101008020,4010415027881540,179,1868⟩,
 ⟨[s0,s169,s170,s171,s172,s173,s174],4,43,6,10,0,1,3323563226766125,19513747386,3442523035457696,179,1868⟩,
 ⟨[s168,s169,s170,s171,s172,s173,s174,s175],4,43,6,10,1,2,4801410331144893,28280319060,4967697634864169,173,1808⟩,
 ⟨[s0,s169,s170,s171,s172,s173,s174,s175],4,43,6,10,0,1,4280841654437715,24062180058,4399806011561958,173,1808⟩,
 ⟨[s176,s177,s178,s179,s180,s181,s182],4,50,6,10,0,1,3698218265396626,19714211100,3832182709179274,179,1869⟩,
 ⟨[s0,s177,s178,s179,s180,s181,s182],4,50,6,10,0,1,3619818032219924,21344759100,3745730036373539,179,1869⟩,
 ⟨[s176,s177,s178,s179,s180,s181,s182,s183,s184],4,50,6,10,0,1,6459678428465598,33298702542,6593656456739688,163,1718⟩,
 ⟨[s0,s177,s178,s179,s180,s181,s182,s183,s184],4,50,6,10,0,1,6381278195288896,38962931202,6507207817614613,163,1718⟩,
 ⟨[s0,s29,s30,s31,s32,s33,s34,s35],5,12,1,1,0,1,5072173569344609,34172443530,5179480288022514,196,2474⟩,
 ⟨[s185,s186,s187,s188,s189,s190],5,16,8,10,1,2,3919740967415393,30266367384,4167293269847676,216,2408⟩,
 ⟨[s0,s186,s187,s188,s189,s190,s191,s192],5,16,8,10,0,1,4750261801788744,31520568510,4861554551071861,196,2236⟩,
 ⟨[s185,s186,s187,s188,s189,s190],5,24,8,10,1,2,4827336024218503,33412383576,5088084807072362,216,2611⟩,
 ⟨[s0,s186,s187,s188,s189,s190],5,24,8,10,0,1,3241404216249367,15117118128,3360657927042566,216,2611⟩,
 ⟨[s0,s186,s187,s188,s189,s190,s191],5,24,8,10,0,1,4263904007277347,20929974750,4383163530927168,203,2489⟩,
 ⟨[s193,s194,s195,s196,s197,s198,s199],5,29,6,10,1,4,3760335745528152,25792016688,3940887771234589,203,1890⟩
]
theorem nBatch_67_ok : nBatch_67.all NormalEntry.ok = true := by decide +kernel
def nBatch_68 : List NormalEntry := [
 ⟨[s0,s194,s195,s196,s197,s198,s199],5,29,8,10,0,1,3181146020247055,17918249958,3305388385272374,203,1890⟩,
 ⟨[s0,s194,s195,s196,s197,s198,s199,s200],5,29,8,10,0,1,4408287928736851,26585419131,4532538960931343,196,1832⟩,
 ⟨[s201,s202,s203,s204,s205,s206,s207],5,34,6,10,1,4,3539410344815757,22830796172,3698140975383850,203,1782⟩,
 ⟨[s0,s202,s203,s204,s205,s206,s207],5,34,6,10,0,1,3222023604540965,19226115468,3351253130532084,203,1782⟩,
 ⟨[s201,s202,s203,s204,s205,s206,s207,s208],5,34,6,10,1,4,4579947027517558,29210212156,4738684037501635,196,1724⟩,
 ⟨[s0,s202,s203,s204,s205,s206,s207,s208],5,34,6,10,0,1,4262560287242765,24861183372,4391795448301788,196,1724⟩,
 ⟨[s209,s210,s211,s212,s213,s214,s215],5,42,6,10,0,1,3776923782270112,21529385682,3925930697956103,203,1806⟩,
 ⟨[s0,s210,s211,s212,s213,s214,s215],5,42,6,10,0,1,3628488896252598,21318700284,3765697879788997,203,1806⟩,
 ⟨[s0,s216,s217,s8],5,42,6,10,0,1,6147588597279027,19516689612,6284795778804754,119,1461⟩,
 ⟨[s218,s219,s220,s221,s222,s223,s224],6,24,8,10,1,2,3910977765401092,25456843320,4101092066331258,227,1903⟩,
 ⟨[s0,s219,s220,s221,s222,s223,s224],6,24,8,10,0,1,3415591621181243,18676910448,3554012465434258,227,1903⟩,
 ⟨[s225,s226,s227,s228,s229,s230],2,68,6,10,0,1,3407437556484381,17787989552,3539725338819755,140,2346⟩,
 ⟨[s0,s226,s227,s228,s229,s230],2,68,6,10,0,1,3248409735903234,17689101696,3353488298461489,140,2346⟩,
 ⟨[s225,s226,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,0,1,7282927188737024,32110629704,7415229293712550,120,2026⟩,
 ⟨[s0,s226,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,0,1,7123899368155876,41678723952,7229001920336387,120,2026⟩,
 ⟨[s0,s234,s235,s236,s237,s238],3,66,6,10,0,1,3634782617859268,19356920352,3757236628481223,165,2297⟩,
 ⟨[s0,s234,s235,s236,s237,s238,s239,s240,s241],3,66,6,10,0,1,7730242497819388,42975619848,7852720127140839,141,1984⟩,
 ⟨[s242,s243,s244,s245,s246,s247],4,62,6,10,0,1,4010325183134035,18596623376,4153782937197131,190,2196⟩,
 ⟨[s242,s243,s244,s245,s246,s247,s248],4,62,6,10,0,1,4597593631774267,20694028816,4741053483242803,179,2072⟩,
 ⟨[s0,s243,s244,s245,s246,s247,s248],4,62,6,10,0,1,4565545372741359,24483636324,4703375426258478,179,2072⟩,
 ⟨[s242,s243,s244,s245,s246,s247,s248,s249,s250],4,62,6,10,0,1,7955938806590355,31882002200,8099409846032275,163,1897⟩,
 ⟨[s0,s243,s244,s245,s246,s247,s248,s249,s250],4,62,6,10,0,1,7923890547557448,43154853264,8061739272291507,163,1897⟩,
 ⟨[s0,s251,s252,s253,s254,s255,s256],5,52,6,10,0,1,4242259945623780,23934431304,4389443251091779,203,1892⟩,
 ⟨[s0,s216,s217,s8],5,52,6,10,0,1,7521941737290460,21703370472,7669122811697627,119,1601⟩,
 ⟨[s0,s257,s258,s259,s260,s261,s262],6,33,6,10,0,1,3486223783050889,21031068366,3633659869758156,227,1694⟩,
 ⟨[s0,s257,s258,s259,s260,s261,s262,s263,s264],6,33,6,10,0,1,6400828413517804,42017942511,6548285487099216,207,1565⟩,
 ⟨[s265,s266,s267,s268,s269,s270,s271,s272,s273],7,8,8,10,1,2,3401493053002762,39835075797,3554800994072356,228,1224⟩,
 ⟨[s0,s266,s267,s268,s269,s270,s271,s272,s273],7,8,8,10,1,2,3288424385208292,36872289270,3429935903374921,228,1224⟩,
 ⟨[s0,s14,s4],2,44,6,10,0,1,7724414496358020,27079659576,7805877176319259,40,749⟩,
 ⟨[s0,s14,s4],2,48,6,10,0,1,8506262470305087,28898312364,8591664514444930,40,779⟩,
 ⟨[s0,s14,s4],2,51,6,10,0,1,9109353703296108,30262301955,9197710270569904,40,801⟩,
 ⟨[s0,s4],3,25,6,10,0,1,12425149791010944,21978298287,12507071863443632,47,610⟩
]
theorem nBatch_68_ok : nBatch_68.all NormalEntry.ok = true := by decide +kernel
def nBatch_69 : List NormalEntry := [
 ⟨[s0,s4],3,30,6,10,0,1,14679494083704943,24251614272,14766361668425226,47,647⟩,
 ⟨[s0,s4],3,31,6,10,0,1,15143190739795835,24706277469,15231047426973637,47,654⟩,
 ⟨[s0,s4],3,32,6,10,0,1,15611162233822419,25160940666,15700008023457740,47,661⟩,
 ⟨[s0,s4],3,34,6,10,0,1,16559932194376787,26070267060,16650756188927146,47,676⟩,
 ⟨[s0,s4],3,39,6,10,0,1,19006681970960071,28343583045,19102451477798025,47,713⟩,
 ⟨[s0,s14,s4],3,44,6,10,0,1,10177392198778444,30616899030,10278107217903993,47,749⟩,
 ⟨[s0,s14,s4],3,48,6,10,0,1,11109132359756287,32435551818,11213803788711912,47,779⟩,
 ⟨[s0,s14,s4],5,29,6,10,0,1,10691842407859092,30871429983,10816097726064436,62,639⟩,
 ⟨[s0,s14,s4],2,68,6,10,0,1,12797341809783848,37991576304,12902440674816711,40,925⟩,
 ⟨[s0,s14,s4],3,66,6,10,0,1,15616980526583156,40619489364,15739455799774123,47,910⟩,
 ⟨[s0,s14,s4],4,62,6,10,0,1,17698176048550139,42338076030,17836023956506964,54,881⟩,
 ⟨[s0,s14,s4],5,52,6,10,0,1,17571843075255918,41328683514,17719043774976127,62,808⟩,
 ⟨[s0,s14,s4],6,33,6,10,0,1,13868677023551452,36227322225,14016128306512578,69,669⟩,
 ⟨[s0,s14,s4],7,8,6,10,0,1,7353037695455194,28397981754,7494540739314307,76,486⟩,
 ⟨[s0,s14,s3],2,44,6,10,0,1,7724414496358020,27079659576,7805877176319259,40,749⟩,
 ⟨[s0,s14,s3],2,48,6,10,0,1,8506262470305087,28898312364,8591664514444930,40,779⟩,
 ⟨[s0,s14,s3],2,51,6,10,0,1,9109353703296108,30262301955,9197710270569904,40,801⟩,
 ⟨[s0,s3],3,30,6,10,0,1,14679494083704943,24251614272,14766361668425226,47,647⟩,
 ⟨[s0,s3],3,31,6,10,0,1,15143190739795835,24706277469,15231047426973637,47,654⟩,
 ⟨[s0,s3],3,32,6,10,0,1,15611162233822419,25160940666,15700008023457740,47,661⟩,
 ⟨[s0,s14,s3],3,44,6,10,0,1,10177392198778444,30616899030,10278107217903993,47,749⟩,
 ⟨[s0,s14,s3],3,48,6,10,0,1,11109132359756287,32435551818,11213803788711912,47,779⟩,
 ⟨[s0,s14,s3],5,29,6,10,0,1,10691842407859092,30871429983,10816097726064436,62,639⟩,
 ⟨[s0,s14,s3],2,68,6,10,0,1,12797341809783848,37991576304,12902440674816711,40,925⟩,
 ⟨[s0,s14,s3],3,66,6,10,0,1,15616980526583156,40619489364,15739455799774123,47,910⟩,
 ⟨[s0,s14,s3],4,62,6,10,0,1,17698176048550139,42338076030,17836023956506964,54,881⟩,
 ⟨[s0,s14,s3],5,52,6,10,0,1,17571843075255918,41328683514,17719043774976127,62,808⟩,
 ⟨[s0,s14,s3],6,33,6,10,0,1,13868677023551452,36227322225,14016128306512578,69,669⟩,
 ⟨[s0,s14,s3],7,8,6,10,0,1,7353037695455194,28397981754,7494540739314307,76,486⟩,
 ⟨[s9,s10,s29,s30,s31,s32,s33,s34,s35],5,9,8,10,1,2,4350080583558199,39314321144,4476055301759477,196,2405⟩,
 ⟨[s9,s10,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3866580765098979,47569922352,4014533452931716,207,1477⟩,
 ⟨[s9,s10,s46,s47,s48,s49,s50,s51],2,41,6,10,1,2,7532272973799518,34071515232,7625587242733929,217,4561⟩
]
theorem nBatch_69_ok : nBatch_69.all NormalEntry.ok = true := by decide +kernel
def nBatch_70 : List NormalEntry := [
 ⟨[s9,s10,s14],2,44,6,10,1,2,2317922370938838,13055892960,2414660976587275,130,3990⟩,
 ⟨[s9,s10,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,2780103028469487,20934925080,2884888668601406,131,1885⟩,
 ⟨[s9,s10,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,4912439428446500,40906006976,5017245039660315,120,1736⟩,
 ⟨[s9,s10,s62,s63,s64,s65,s66,s67],2,54,6,10,1,2,2956503242075522,21871798320,3064735171416979,131,1910⟩,
 ⟨[s9,s10,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,2,5169805533606717,41757538464,5278057348688318,120,1753⟩,
 ⟨[s9,s10],3,30,6,10,1,2,2395982524541266,12574554000,2499867038078736,256,4783⟩,
 ⟨[s9,s10],3,31,6,10,1,2,2453106982356890,12743301800,2558144376833794,256,4822⟩,
 ⟨[s9,s10,s84,s85,s86,s87,s88],3,32,6,10,1,2,4692279706462402,20051010304,4798477120839444,256,4461⟩,
 ⟨[s9,s10,s92,s93,s94,s95,s96,s97],3,34,6,10,1,2,6470592128971262,30347051448,6579105263772716,256,3771⟩,
 ⟨[s9,s10,s99,s100,s101,s102,s103,s104],3,39,6,10,1,2,5465961358381342,25951794120,5580233658883638,256,3148⟩,
 ⟨[s9,s10,s99,s100,s101,s102,s103,s104,s105],3,39,6,10,1,2,8222209871682553,43441057104,8336499661447833,242,3015⟩,
 ⟨[s9,s10,s107,s108,s109,s110,s111],3,42,6,10,1,2,2503422674463082,17461872960,2621144621619120,165,2095⟩,
 ⟨[s9,s10,s107,s108,s109,s110,s111,s112],3,42,6,10,1,2,2989356685229050,20628345360,3107081798857488,155,2029⟩,
 ⟨[s9,s10,s114,s115,s116,s117,s118,s119],3,44,6,10,1,2,2878683767194320,21252927520,2998714929788186,155,1818⟩,
 ⟨[s9,s10,s114,s115,s116,s117,s118,s119,s120,s121],3,44,6,10,1,2,5174936994107316,42346966264,5294989250739926,141,1691⟩,
 ⟨[s9,s10,s123,s124,s125,s126,s127,s128],3,48,6,10,1,2,3112194999699330,22502091840,3236838260224052,155,1852⟩,
 ⟨[s9,s10,s14,s274],3,48,6,10,1,2,8665211926032233,39491013984,8789872175479099,116,1593⟩,
 ⟨[s9,s10],4,19,6,10,1,2,2379313753822350,13222368200,2493696905655215,295,4354⟩,
 ⟨[s9,s10],4,25,6,10,1,2,2772782973036496,14234855000,2894108978983173,295,4588⟩,
 ⟨[s9,s10,s155,s156,s157,s158,s159],4,30,6,10,1,2,3871718308767367,18480186000,3998833428067554,264,3307⟩,
 ⟨[s9,s10,s155,s156,s157,s158,s159,s160],4,30,6,10,1,2,5517924880814066,28432967840,5645049952896093,237,3138⟩,
 ⟨[s9,s10,s162,s163,s164,s165,s166],4,33,6,10,1,2,2883684914588451,17833823040,3014270308339184,190,2470⟩,
 ⟨[s9,s10,s162,s163,s164,s165,s166,s167],4,33,6,10,1,2,3664851972825656,22068959400,3795441601712749,179,2401⟩,
 ⟨[s9,s10,s162,s163,s164,s165,s166],4,36,6,10,1,2,3099340542876548,18544519680,3233397568137427,190,2546⟩,
 ⟨[s9,s10,s14,s275],4,36,6,10,1,2,8780872025525866,43291446368,8914953797713433,163,1992⟩,
 ⟨[s9,s10,s169,s170,s171,s172,s173,s174],4,43,6,10,1,2,3411585710379594,23444676440,3553746451028747,179,1868⟩,
 ⟨[s9,s10,s169,s170,s171,s172,s173,s174,s175],4,43,6,10,1,2,4368864138051183,28956079320,4511030390103216,173,1808⟩,
 ⟨[s9,s10,s29,s30,s31,s32,s33,s34,s35],5,12,8,10,1,2,4908232352926376,41257670792,5037692719529412,196,2474⟩,
 ⟨[s9,s10,s186,s187,s188,s189,s190,s191,s192],5,16,8,10,1,2,4662579618405142,38024446376,4796681691853242,196,2236⟩,
 ⟨[s9,s10,s186,s187,s188,s189,s190],5,24,6,10,1,2,3083307803465208,18205773120,3226679938379012,216,2611⟩,
 ⟨[s9,s10,s194,s195,s196,s197,s198,s199],5,29,6,10,1,2,3240601269206921,21576641320,3389782950075775,203,1890⟩,
 ⟨[s9,s10,s194,s195,s196,s197,s198,s199,s200],5,29,6,10,1,2,4467743177696717,32022325848,4616935304250099,196,1832⟩
]
theorem nBatch_70_ok : nBatch_70.all NormalEntry.ok = true := by decide +kernel
def nBatch_71 : List NormalEntry := [
 ⟨[s9,s10,s202,s203,s204,s205,s206,s207],5,34,6,10,1,2,3323790391109327,23138096720,3478779808520431,203,1782⟩,
 ⟨[s9,s10,s202,s203,s204,s205,s206,s207,s208],5,34,6,10,1,2,4364327073811128,29943012272,4519323296137784,196,1724⟩,
 ⟨[s9,s10,s216,s217,s8],5,42,6,10,1,2,4991696750029373,23452902480,5155976362385197,119,1461⟩,
 ⟨[s9,s10,s219,s220,s221,s222,s223,s224],6,24,6,10,1,2,3485198119362221,22519225920,3651773699382334,227,1903⟩,
 ⟨[s9,s10,s226,s227,s228,s229,s230],2,68,6,10,1,2,3296958984837886,21117203840,3421268470487587,140,2346⟩,
 ⟨[s9,s10,s226,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,1,2,7172448617090529,50142041920,7296787127578310,120,2026⟩,
 ⟨[s276,s234,s235,s236,s237,s238],3,64,6,10,0,1,3584122842640098,17982377792,3720488991457377,165,2246⟩,
 ⟨[s276,s234,s235,s236,s237,s238,s239,s240,s241],3,64,6,10,0,1,7471934153220714,31618021408,7608313937681609,141,1941⟩,
 ⟨[s277,s251,s252,s253,s254,s255,s256],5,50,6,10,0,1,4053196954936161,19993967200,4194397557497242,203,1844⟩,
 ⟨[s277,s251,s252,s253,s254,s255,s256,s278,s279],5,50,6,10,0,1,7037714604242674,32180329700,7178927393166255,185,1693⟩,
 ⟨[s9,s10,s216,s217,s8],5,50,6,10,1,2,5847617106931151,25535322000,6021188681845455,119,1573⟩,
 ⟨[s280,s257,s258,s259,s260,s261,s262],6,32,6,10,0,1,3538568060684477,20978347376,3692353599801955,227,1670⟩,
 ⟨[s280,s257,s258,s259,s260,s261,s262,s263,s264],6,32,6,10,0,1,6355458340413674,41214468254,6509264115652030,207,1544⟩,
 ⟨[s9,s10,s14,s4],2,44,6,10,1,2,5635063831007569,32461790896,5731821842553942,40,749⟩,
 ⟨[s9,s10,s14,s4],2,48,6,10,1,2,6206937985061326,34633567312,6308291971499179,40,779⟩,
 ⟨[s9,s10,s14,s4],2,51,6,10,1,2,6648282983392906,36262399624,6753083950999369,40,801⟩,
 ⟨[s9,s10,s4],3,30,6,10,1,2,6258524006002606,29146698600,6362425091684676,47,647⟩,
 ⟨[s9,s10,s4],3,31,6,10,1,2,6451315023730863,29689642704,6556369364548671,47,654⟩,
 ⟨[s9,s10,s4],3,32,6,10,1,2,6645832125625614,30232586808,6752039721579160,47,661⟩,
 ⟨[s9,s10,s14,s4],3,44,6,10,1,2,7359253241096287,36747916056,7479299898678689,47,749⟩,
 ⟨[s9,s10,s14,s4],3,48,6,10,1,2,8037552127241546,38919692472,8162211805366900,47,779⟩,
 ⟨[s9,s10,s4],4,30,6,10,1,2,7848841138911533,33432823760,7975971210849480,54,647⟩,
 ⟨[s9,s10,s6,s4],4,43,6,10,1,2,7107417322160622,40491097112,7249595109230447,54,742⟩,
 ⟨[s9,s10,s7,s4],4,50,6,10,1,2,7561341926701548,44291705840,7711622329611615,54,793⟩,
 ⟨[s9,s10,s4],5,16,6,10,1,2,6013672046826917,30117731464,6147766213560105,62,544⟩,
 ⟨[s9,s10,s11,s4],5,29,6,10,1,2,6529368534973983,37176004816,6678565815206333,62,639⟩,
 ⟨[s9,s10,s11,s4],5,34,6,10,1,2,7421709275430256,39890725336,7576715445469976,62,676⟩,
 ⟨[s9,s10,s8,s4],5,42,6,10,1,2,7772760851917890,44234278168,7937061245649402,62,735⟩,
 ⟨[s9,s10,s14,s4],7,2,8,10,1,2,3812251204811327,31088764328,3976299813475025,76,442⟩,
 ⟨[s9,s10,s14,s4],2,68,6,10,1,2,9350641069186565,45492449392,9474974930081818,40,925⟩,
 ⟨[s9,s10,s14,s4],3,64,6,10,1,2,10940302492677982,47606798136,11083414252975144,47,896⟩,
 ⟨[s9,s10,s7,s4],4,62,6,10,1,2,9604669955397274,50807035088,9768840556890613,54,881⟩
]
theorem nBatch_71_ok : nBatch_71.all NormalEntry.ok = true := by decide +kernel
def nBatch_72 : List NormalEntry := [
 ⟨[s9,s10,s8,s4],5,50,6,10,1,2,9174660063599872,48577831000,9348254681023176,62,793⟩,
 ⟨[s9,s10,s14,s4],6,32,6,10,1,2,9652830166326455,43090962288,9828750289524840,69,661⟩,
 ⟨[s9,s10,s14,s4],7,8,6,10,1,2,5173027282790904,34346428952,5344097696177862,76,486⟩,
 ⟨[s9,s10,s14,s3],2,44,6,10,1,2,5635063831007569,32461790896,5731821842553942,40,749⟩,
 ⟨[s9,s10,s14,s3],2,48,6,10,1,2,6206937985061326,34633567312,6308291971499179,40,779⟩,
 ⟨[s9,s10,s14,s3],2,51,6,10,1,2,6648282983392906,36262399624,6753083950999369,40,801⟩,
 ⟨[s9,s10,s3],3,30,6,10,1,2,6258524006002606,29146698600,6362425091684676,47,647⟩,
 ⟨[s9,s10,s3],3,31,6,10,1,2,6451315023730863,29689642704,6556369364548671,47,654⟩,
 ⟨[s9,s10,s3],3,32,6,10,1,2,6645832125625614,30232586808,6752039721579160,47,661⟩,
 ⟨[s9,s10,s14,s3],3,44,6,10,1,2,7359253241096287,36747916056,7479299898678689,47,749⟩,
 ⟨[s9,s10,s14,s3],3,48,6,10,1,2,8037552127241546,38919692472,8162211805366900,47,779⟩,
 ⟨[s9,s10,s3],4,30,6,10,1,2,7848841138911533,33432823760,7975971210849480,54,647⟩,
 ⟨[s9,s10,s6,s3],4,43,6,10,1,2,7107417322160622,40491097112,7249595109230447,54,742⟩,
 ⟨[s9,s10,s7,s3],4,50,6,10,1,2,7561341926701548,44291705840,7711622329611615,54,793⟩,
 ⟨[s9,s10,s3],5,16,6,10,1,2,6013672046826917,30117731464,6147766213560105,62,544⟩,
 ⟨[s9,s10,s11,s3],5,29,6,10,1,2,6529368534973983,37176004816,6678565815206333,62,639⟩,
 ⟨[s9,s10,s11,s3],5,34,6,10,1,2,7421709275430256,39890725336,7576715445469976,62,676⟩,
 ⟨[s9,s10,s8,s3],5,42,6,10,1,2,7772760851917890,44234278168,7937061245649402,62,735⟩,
 ⟨[s9,s10,s14,s3],7,2,8,10,1,2,3812251204811327,31088764328,3976299813475025,76,442⟩,
 ⟨[s9,s10,s14,s3],2,68,6,10,1,2,9350641069186565,45492449392,9474974930081818,40,925⟩,
 ⟨[s9,s10,s14,s3],3,64,6,10,1,2,10940302492677982,47606798136,11083414252975144,47,896⟩,
 ⟨[s9,s10,s7,s3],4,62,6,10,1,2,9604669955397274,50807035088,9768840556890613,54,881⟩,
 ⟨[s9,s10,s8,s3],5,50,6,10,1,2,9174660063599872,48577831000,9348254681023176,62,793⟩,
 ⟨[s9,s10,s14,s3],6,32,6,10,1,2,9652830166326455,43090962288,9828750289524840,69,661⟩,
 ⟨[s9,s10,s14,s3],7,8,6,10,1,2,5173027282790904,34346428952,5344097696177862,76,486⟩,
 ⟨[s0,s10],2,15,8,10,1,2,953797821751172,6279704550,1006692496695219,217,4198⟩,
 ⟨[s0,s10],2,24,8,10,1,2,1321367806372677,7567696080,1383123246741340,217,4549⟩,
 ⟨[s0,s10],3,15,8,10,1,2,1473435748838917,8346230550,1545457711260648,256,4198⟩,
 ⟨[s0,s10],3,19,8,10,1,2,1676071355524452,8918671230,1752048481564151,256,4354⟩,
 ⟨[s0,s10],4,14,8,10,1,2,1932596090046303,10269646380,2022752287628358,295,4159⟩,
 ⟨[s0,s10],4,15,8,10,1,2,1993072743384905,10412756550,2084221993284320,295,4198⟩,
 ⟨[s0,s10,s29,s30,s31,s32,s33,s34,s35],5,9,8,10,1,2,4210540673044721,32537780505,4314854245199427,196,2405⟩
]
theorem nBatch_72_ok : nBatch_72.all NormalEntry.ok = true := by decide +kernel
def nBatch_73 : List NormalEntry := [
 ⟨[s0,s10,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3701051398332174,39341875644,3823469995023569,207,1477⟩,
 ⟨[s0,s10],2,30,8,10,1,2,1578330247118776,8426357100,1645992864437183,217,4783⟩,
 ⟨[s0,s10],2,35,8,10,1,2,1799747627227837,9141907950,1872332892004364,217,4978⟩,
 ⟨[s0,s10,s46,s47,s48,s49,s50,s51],2,41,8,10,1,2,7398582039730111,28361219022,7477092842106434,217,4561⟩,
 ⟨[s0,s10,s14],2,44,8,10,1,2,2176025110794220,10943972424,2257471655068307,130,3990⟩,
 ⟨[s0,s10,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,2618655731705518,17473280202,2706999509957561,131,1885⟩,
 ⟨[s0,s10,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,4750992131682531,34014503250,4839352451157622,120,1736⟩,
 ⟨[s0,s10,s62,s63,s64,s65,s66,s67],2,54,6,10,1,2,2786271539728844,18257999508,2877569261844555,131,1910⟩,
 ⟨[s0,s10,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,2,4999573831260039,34711501374,5090888006877616,120,1753⟩,
 ⟨[s0,s10],3,23,8,10,1,2,1882943724103240,9491111910,1962876013760907,256,4510⟩,
 ⟨[s0,s10],3,25,8,10,1,2,1987968647944387,9777332250,2069878519411038,256,4588⟩,
 ⟨[s0,s10],3,26,8,10,1,2,2040878306076937,9920442420,2123776968448080,256,4627⟩,
 ⟨[s0,s10],3,27,8,10,1,2,2094052761684138,10063552590,2177940214959773,256,4666⟩,
 ⟨[s0,s10],3,28,8,10,1,2,2147492014765990,10206662760,2232368258946117,256,4705⟩,
 ⟨[s0,s10],3,30,8,10,1,2,2255164913353646,10492883100,2342018739342757,256,4783⟩,
 ⟨[s0,s10],3,31,8,10,1,2,2309398652900015,10635993270,2397241269793618,256,4822⟩,
 ⟨[s0,s10,s84,s85,s86,s87,s88],3,32,8,10,1,2,4545660785979476,16677324864,4634498091998995,256,4461⟩,
 ⟨[s0,s10,s92,s93,s94,s95,s96,s97],3,34,8,10,1,2,6318092404556126,25240304448,6408915569143873,256,3771⟩,
 ⟨[s0,s10,s99,s100,s101,s102,s103,s104],3,39,8,10,1,2,5298411828631809,21582763119,5394174574649837,256,3148⟩,
 ⟨[s0,s10,s99,s100,s101,s102,s103,s104,s105],3,39,8,10,1,2,8054660341933020,36135913590,8150437641101519,242,3015⟩,
 ⟨[s0,s10,s107,s108,s109,s110,s111],3,42,8,10,1,2,2326604774714421,14572432224,2425326453784520,165,2095⟩,
 ⟨[s0,s10,s107,s108,s109,s110,s111,s112],3,42,8,10,1,2,2812538785480388,17185648284,2911263077766547,155,2029⟩,
 ⟨[s0,s10,s114,s115,s116,s117,s118,s119],3,44,8,10,1,2,2695298982675667,17708794488,2796001093696674,155,1818⟩,
 ⟨[s0,s10,s114,s115,s116,s117,s118,s119,s120,s121],3,44,8,10,1,2,4991552209588663,35206403310,5092271818218492,141,1691⟩,
 ⟨[s0,s10,s123,s124,s125,s126,s127,s128],3,48,6,10,1,2,2916485733671519,18755086896,3021143482162222,155,1852⟩,
 ⟨[s0,s10,s14,s274],3,48,6,10,1,2,8469502660004422,32866246152,8574174519654381,116,1593⟩,
 ⟨[s0,s10,s132,s133,s134,s135,s136,s137],3,52,6,10,1,2,3128930321375368,19801379304,3237543707335767,155,1876⟩,
 ⟨[s0,s10,s132,s133,s134,s135,s136,s137,s138,s139],3,52,6,10,1,2,5562549316398567,36400381740,5671179301361402,141,1722⟩,
 ⟨[s0,s10],4,19,8,10,1,2,2237627435000363,10985197230,2332748894169218,295,4354⟩,
 ⟨[s0,s10],4,25,8,10,1,2,2612403348354064,11843858250,2713483121427079,295,4588⟩,
 ⟨[s0,s10,s155,s156,s157,s158,s159],4,30,8,10,1,2,3695214396456504,15366663900,3801262238371119,264,3307⟩,
 ⟨[s0,s10,s155,s156,s157,s158,s159,s160],4,30,8,10,1,2,5341420968503203,23641299054,5447477085052972,237,3138⟩
]
theorem nBatch_73_ok : nBatch_73.all NormalEntry.ok = true := by decide +kernel
def nBatch_74 : List NormalEntry := [
 ⟨[s0,s10,s162,s163,s164,s165,s166],4,33,8,10,1,2,2697267940792575,14844775176,2806293988440036,190,2470⟩,
 ⟨[s0,s10,s162,s163,s164,s165,s166,s167],4,33,8,10,1,2,3478434999029780,18355661586,3587464557563651,179,2401⟩,
 ⟨[s0,s10,s162,s163,s164,s165,s166],4,36,8,10,1,2,2902831643342854,15442836192,3014837016672901,190,2546⟩,
 ⟨[s0,s10,s14,s275],4,36,8,10,1,2,8584363125992172,36002167488,8696389058653515,163,1992⟩,
 ⟨[s0,s10,s14,s5],4,37,8,10,1,2,3991611138531294,16925153616,4104610903385955,158,1690⟩,
 ⟨[s0,s10,s169,s170,s171,s172,s173,s174],4,43,8,10,1,2,3190193063519364,19513747386,3309152872210935,179,1868⟩,
 ⟨[s0,s10,s169,s170,s171,s172,s173,s174,s175],4,43,8,10,1,2,4147471491190954,24062180058,4266435848315197,173,1808⟩,
 ⟨[s0,s10,s177,s178,s179,s180,s181,s182],4,50,6,10,1,2,3501589929372977,21344759100,3627501933526592,179,1869⟩,
 ⟨[s0,s10,s177,s178,s179,s180,s181,s182,s183,s184],4,50,6,10,1,2,6263050092441949,38962931202,6388979714767666,163,1718⟩,
 ⟨[s0,s10,s29,s30,s31,s32,s33,s34,s35],5,12,6,10,1,2,4758845205904185,34172443530,4866151924582090,196,2474⟩,
 ⟨[s0,s10,s186,s187,s188,s189,s190,s191,s192],5,16,8,10,1,2,4499796023228964,31520568510,4611088772512081,196,2236⟩,
 ⟨[s0,s10,s186,s187,s188,s189,s190],5,24,6,10,1,2,2892763053353369,15117118128,3012016764146568,216,2611⟩,
 ⟨[s0,s10,s194,s195,s196,s197,s198,s199],5,29,6,10,1,2,3032062548229133,17918249958,3156304913254452,203,1890⟩,
 ⟨[s0,s10,s194,s195,s196,s197,s198,s199,s200],5,29,6,10,1,2,4259204456718929,26585419131,4383455488913421,196,1832⟩,
 ⟨[s0,s10,s202,s203,s204,s205,s206,s207],5,34,8,10,1,2,3094062403057878,19226115468,3223291929048997,203,1782⟩,
 ⟨[s0,s10,s202,s203,s204,s205,s206,s207,s208],5,34,8,10,1,2,4134599085759679,24861183372,4263834246818702,196,1724⟩,
 ⟨[s0,s10,s216,s217,s8],5,42,6,10,1,2,4734049700592286,19516689612,4871256882118013,119,1461⟩,
 ⟨[s0,s10,s219,s220,s221,s222,s223,s224],6,24,6,10,1,2,3261282422362376,18676910448,3399703266615391,227,1903⟩,
 ⟨[s0,s10,s226,s227,s228,s229,s230],2,68,6,10,1,2,3083369665929936,17689101696,3188448228488191,140,2346⟩,
 ⟨[s0,s10,s226,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,1,2,6958859298182578,41678723952,7063961850363089,120,2026⟩,
 ⟨[s0,s10,s234,s235,s236,s237,s238],3,66,6,10,1,2,3464715059251568,19356920352,3587169069873523,165,2297⟩,
 ⟨[s0,s10,s234,s235,s236,s237,s238,s239,s240,s241],3,66,6,10,1,2,7560174939211687,42975619848,7682652568533138,141,1984⟩,
 ⟨[s0,s10,s243,s244,s245,s246,s247,s248],4,64,6,10,1,2,4587559846994320,25006782528,4727376242072023,179,2120⟩,
 ⟨[s0,s10,s243,s244,s245,s246,s247,s248,s249,s250],4,64,6,10,1,2,8112573569946526,44242864416,8252409201106117,163,1941⟩,
 ⟨[s0,s10,s216,s217,s8],5,56,6,10,1,2,6199778617175699,22578042816,6350949248735442,119,1658⟩,
 ⟨[s0,s10,s257,s258,s259,s260,s261,s262],6,35,6,10,1,2,3551757178823736,21554214570,3701196652743059,227,1742⟩,
 ⟨[s0,s10,s257,s258,s259,s260,s261,s262,s263],6,35,6,10,1,2,4606838065843087,26342503803,4756282328051643,219,1683⟩,
 ⟨[s0,s10,s266,s267,s268,s269,s270,s271,s272,s273],7,8,8,10,1,2,3260887702793506,36872289270,3402399220960135,228,1224⟩,
 ⟨[s0,s10,s4],2,15,8,10,1,2,2399714504865090,13894426863,2452616794531450,40,537⟩,
 ⟨[s0,s10,s4],2,24,8,10,1,2,3651653217232038,17986395636,3713419076300257,40,603⟩,
 ⟨[s0,s10,s4],3,15,8,10,1,2,3473991161212974,17431666317,3546022209070472,47,537⟩,
 ⟨[s0,s10,s4],3,19,8,10,1,2,4141438125364263,19250319105,4217425583051837,47,566⟩
]
theorem nBatch_74_ok : nBatch_74.all NormalEntry.ok = true := by decide +kernel
def nBatch_75 : List NormalEntry := [
 ⟨[s0,s10,s4],4,14,8,10,1,2,4353646827738198,20514242574,4443813269916447,54,530⟩,
 ⟨[s0,s10,s4],4,15,8,10,1,2,4548265876338098,20968905771,4639425682386734,54,537⟩,
 ⟨[s0,s10,s4],2,30,8,10,1,2,4563073013880097,20714374818,4630747919216222,40,647⟩,
 ⟨[s0,s10,s4],2,35,8,10,1,2,5369519679175920,22987690803,5442118789735300,40,683⟩,
 ⟨[s0,s10,s4],2,41,8,10,1,2,6393571485737978,25715669985,6472079642565264,40,727⟩,
 ⟨[s0,s10,s14,s4],2,44,8,10,1,2,5493166570862951,27079659576,5574629250824190,40,749⟩,
 ⟨[s0,s10,s14,s4],2,48,6,10,1,2,6054096323548473,28898312364,6139498367688316,40,779⟩,
 ⟨[s0,s10,s14,s4],2,51,6,10,1,2,6486835686628937,30262301955,6575192253902733,40,801⟩,
 ⟨[s0,s10,s4],3,23,8,10,1,2,4836189757492782,21068971893,4916133625010432,47,595⟩,
 ⟨[s0,s10,s4],3,25,8,10,1,2,5193804664756597,21978298287,5275726737189285,47,610⟩,
 ⟨[s0,s10,s4],3,26,8,10,1,2,5375171929408407,22432961484,5458083104298614,47,617⟩,
 ⟨[s0,s10,s4],3,27,8,10,1,2,5558245734740150,22887624681,5642146012087876,47,625⟩,
 ⟨[s0,s10,s4],3,28,8,10,1,2,5743026080751828,23342287878,5827915460557073,47,632⟩,
 ⟨[s0,s10,s4],3,30,8,10,1,2,6117706394814986,24251614272,6204573979535269,47,647⟩,
 ⟨[s0,s10,s4],3,31,8,10,1,2,6307606694273988,24706277469,6395463381451790,47,654⟩,
 ⟨[s0,s10,s4],3,32,8,10,1,2,6499213205142688,25160940666,6588058994778009,47,661⟩,
 ⟨[s0,s10,s4],3,34,8,10,1,2,6887545848919891,26070267060,6978369843470250,47,676⟩,
 ⟨[s0,s10,s4],3,39,8,10,1,2,7888242268767550,28343583045,7984011775605504,47,713⟩,
 ⟨[s0,s10,s14,s4],3,42,8,10,1,2,6850394366021240,29707572636,6949131180231751,47,735⟩,
 ⟨[s0,s10,s14,s4],3,44,8,10,1,2,7176157058214693,30616899030,7276872077340242,47,749⟩,
 ⟨[s0,s10,s14,s4],3,48,6,10,1,2,7841842861213736,32435551818,7946514290169361,47,779⟩,
 ⟨[s0,s10,s4],4,19,8,10,1,2,5343807823862885,22787558559,5438941085393069,54,566⟩,
 ⟨[s0,s10,s4],4,25,8,10,1,2,6588316818032593,25515537741,6689410262785099,54,610⟩,
 ⟨[s0,s10,s4],4,30,8,10,1,2,7672337226600670,27788853726,7778397490705111,54,647⟩,
 ⟨[s0,s10,s4],4,33,8,10,1,2,8343228336148567,29152843317,8452268691864169,54,669⟩,
 ⟨[s0,s10,s14,s4],4,36,8,10,1,2,7374351143524530,30516832908,7486371590851293,54,691⟩,
 ⟨[s0,s10,s6,s4],4,43,8,10,1,2,6886665005916566,33699475287,7005639000336038,54,742⟩,
 ⟨[s0,s10,s7,s4],4,50,6,10,1,2,7315464973142510,36882117666,7441392514654691,54,793⟩,
 ⟨[s0,s10,s4],5,16,6,10,1,2,5850884762310518,24960808422,5962170951833547,62,544⟩,
 ⟨[s0,s10,s11,s4],5,29,6,10,1,2,6320829813996195,30871429983,6445085132201539,62,639⟩,
 ⟨[s0,s10,s11,s4],5,34,6,10,1,2,7194680000590738,33144745968,7323923445212357,62,676⟩,
 ⟨[s0,s10,s8,s4],5,42,6,10,1,2,7515113802480804,36782051544,7652338249368463,62,735⟩
]
theorem nBatch_75_ok : nBatch_75.all NormalEntry.ok = true := by decide +kernel
def nBatch_76 : List NormalEntry := [
 ⟨[s0,s10,s14,s4],2,68,6,10,1,2,9137051750278614,37991576304,9242150615311477,40,925⟩,
 ⟨[s0,s10,s14,s4],3,66,6,10,1,2,11067323944474013,40619489364,11189799217664980,47,910⟩,
 ⟨[s0,s10,s7,s4],4,64,6,10,1,2,9662969076390189,43247402424,9802803712087788,54,896⟩,
 ⟨[s0,s10,s8,s4],5,56,6,10,1,2,9957911129032402,43147336302,10109102329885631,62,837⟩,
 ⟨[s0,s10,s14,s4],6,35,6,10,1,2,10088071719562233,37136648619,10237526775915605,69,683⟩,
 ⟨[s0,s10,s14,s4],7,8,6,10,1,2,4982646701421719,28397981754,5124149745280832,76,486⟩,
 ⟨[s0,s10,s3],2,15,8,10,1,2,2399714504865090,13894426863,2452616794531450,40,537⟩,
 ⟨[s0,s10,s3],2,24,8,10,1,2,3651653217232038,17986395636,3713419076300257,40,603⟩,
 ⟨[s0,s10,s3],3,15,8,10,1,2,3473991161212974,17431666317,3546022209070472,47,537⟩,
 ⟨[s0,s10,s3],3,19,8,10,1,2,4141438125364263,19250319105,4217425583051837,47,566⟩,
 ⟨[s0,s10,s3],4,14,8,10,1,2,4353646827738198,20514242574,4443813269916447,54,530⟩,
 ⟨[s0,s10,s3],4,15,8,10,1,2,4548265876338098,20968905771,4639425682386734,54,537⟩,
 ⟨[s0,s10,s3],2,30,8,10,1,2,4563073013880097,20714374818,4630747919216222,40,647⟩,
 ⟨[s0,s10,s3],2,35,8,10,1,2,5369519679175920,22987690803,5442118789735300,40,683⟩,
 ⟨[s0,s10,s3],2,41,8,10,1,2,6393571485737978,25715669985,6472079642565264,40,727⟩,
 ⟨[s0,s10,s14,s3],2,44,8,10,1,2,5493166570862951,27079659576,5574629250824190,40,749⟩,
 ⟨[s0,s10,s14,s3],2,48,6,10,1,2,6054096323548473,28898312364,6139498367688316,40,779⟩,
 ⟨[s0,s10,s14,s3],2,51,6,10,1,2,6486835686628937,30262301955,6575192253902733,40,801⟩,
 ⟨[s0,s10,s3],3,23,8,10,1,2,4836189757492782,21068971893,4916133625010432,47,595⟩,
 ⟨[s0,s10,s3],3,25,8,10,1,2,5193804664756597,21978298287,5275726737189285,47,610⟩,
 ⟨[s0,s10,s3],3,26,8,10,1,2,5375171929408407,22432961484,5458083104298614,47,617⟩,
 ⟨[s0,s10,s3],3,27,8,10,1,2,5558245734740150,22887624681,5642146012087876,47,625⟩,
 ⟨[s0,s10,s3],3,28,8,10,1,2,5743026080751828,23342287878,5827915460557073,47,632⟩,
 ⟨[s0,s10,s3],3,30,8,10,1,2,6117706394814986,24251614272,6204573979535269,47,647⟩,
 ⟨[s0,s10,s3],3,31,8,10,1,2,6307606694273988,24706277469,6395463381451790,47,654⟩,
 ⟨[s0,s10,s3],3,32,8,10,1,2,6499213205142688,25160940666,6588058994778009,47,661⟩,
 ⟨[s0,s10,s3],3,34,8,10,1,2,6887545848919891,26070267060,6978369843470250,47,676⟩,
 ⟨[s0,s10,s3],3,39,8,10,1,2,7888242268767550,28343583045,7984011775605504,47,713⟩,
 ⟨[s0,s10,s14,s3],3,42,8,10,1,2,6850394366021240,29707572636,6949131180231751,47,735⟩,
 ⟨[s0,s10,s14,s3],3,44,8,10,1,2,7176157058214693,30616899030,7276872077340242,47,749⟩,
 ⟨[s0,s10,s14,s3],3,48,6,10,1,2,7841842861213736,32435551818,7946514290169361,47,779⟩,
 ⟨[s0,s10,s3],4,19,8,10,1,2,5343807823862885,22787558559,5438941085393069,54,566⟩
]
theorem nBatch_76_ok : nBatch_76.all NormalEntry.ok = true := by decide +kernel
def nBatch_77 : List NormalEntry := [
 ⟨[s0,s10,s3],4,25,8,10,1,2,6588316818032593,25515537741,6689410262785099,54,610⟩,
 ⟨[s0,s10,s3],4,30,8,10,1,2,7672337226600670,27788853726,7778397490705111,54,647⟩,
 ⟨[s0,s10,s3],4,33,8,10,1,2,8343228336148567,29152843317,8452268691864169,54,669⟩,
 ⟨[s0,s10,s14,s3],4,36,8,10,1,2,7374351143524530,30516832908,7486371590851293,54,691⟩,
 ⟨[s0,s10,s6,s3],4,43,8,10,1,2,6886665005916566,33699475287,7005639000336038,54,742⟩,
 ⟨[s0,s10,s7,s3],4,50,6,10,1,2,7315464973142510,36882117666,7441392514654691,54,793⟩,
 ⟨[s0,s10,s3],5,16,6,10,1,2,5850884762310518,24960808422,5962170951833547,62,544⟩,
 ⟨[s0,s10,s11,s3],5,29,6,10,1,2,6320829813996195,30871429983,6445085132201539,62,639⟩,
 ⟨[s0,s10,s11,s3],5,34,6,10,1,2,7194680000590738,33144745968,7323923445212357,62,676⟩,
 ⟨[s0,s10,s8,s3],5,42,6,10,1,2,7515113802480804,36782051544,7652338249368463,62,735⟩,
 ⟨[s0,s10,s14,s3],2,68,6,10,1,2,9137051750278614,37991576304,9242150615311477,40,925⟩,
 ⟨[s0,s10,s14,s3],3,66,6,10,1,2,11067323944474013,40619489364,11189799217664980,47,910⟩,
 ⟨[s0,s10,s7,s3],4,64,6,10,1,2,9662969076390189,43247402424,9802803712087788,54,896⟩,
 ⟨[s0,s10,s8,s3],5,56,6,10,1,2,9957911129032402,43147336302,10109102329885631,62,837⟩,
 ⟨[s0,s10,s14,s3],6,35,6,10,1,2,10088071719562233,37136648619,10237526775915605,69,683⟩,
 ⟨[s0,s10,s14,s3],7,8,6,10,1,2,4982646701421719,28397981754,5124149745280832,76,486⟩,
 ⟨[s12,s13],2,44,8,10,1,1,2020608724365195,16525935800,2148425022864790,119,3046⟩,
 ⟨[s12,s13],2,48,8,10,1,1,2189505842188774,17406273600,2323203770843249,119,3130⟩,
 ⟨[s12,s13,s54,s55,s56,s57,s58],2,51,8,10,1,1,3058784659711806,28068341970,3196903812797461,119,1885⟩,
 ⟨[s12,s13,s54,s55,s56,s57,s58,s59,s60],2,51,8,10,1,1,5185260379790417,55191534922,5323406656069024,119,1736⟩,
 ⟨[s12,s13],3,30,8,10,1,1,2044001338621438,16865863500,2182918957362681,140,2750⟩,
 ⟨[s12,s13],3,31,8,10,1,1,2090632091394614,17085947950,2231024379087445,140,2771⟩,
 ⟨[s12,s13],3,32,8,10,1,1,2137508740330663,17306032400,2279375696975082,140,2792⟩,
 ⟨[s12,s13,s108,s109,s110,s111],3,42,8,10,1,1,2775100294847660,23417516640,2931717851647699,140,2095⟩,
 ⟨[s12,s13,s108,s109,s110,s111,s112],3,42,8,10,1,1,3271389213896279,27743665740,3428011096845418,140,2029⟩,
 ⟨[s12,s13,s115,s116,s117,s118,s119],3,44,8,10,1,1,3233714557943015,28576062680,3393286171023370,140,1818⟩,
 ⟨[s12,s13,s115,s116,s117,s118,s119,s120],3,44,8,10,1,1,4028232842895269,36281054040,4187812160966984,140,1758⟩,
 ⟨[s12,s13,s124,s125,s126,s127,s128],3,48,8,10,1,1,3501023583481403,30240856560,3666494656824190,140,1852⟩,
 ⟨[s12,s13,s274],3,48,8,10,1,1,7097919908530748,53205258408,7263413946275383,116,1593⟩,
 ⟨[s12,s13,s274],3,52,8,10,1,1,7738540852166946,56364081472,7909935844203197,116,1663⟩,
 ⟨[s12,s13],4,30,8,10,1,1,2627542648170801,20286973500,2798147292695772,161,2750⟩,
 ⟨[s12,s13,s163,s164,s165,s166],4,33,8,10,1,1,3068508237261996,24019872360,3243552745525845,161,2470⟩
]
theorem nBatch_77_ok : nBatch_77.all NormalEntry.ok = true := by decide +kernel
def nBatch_78 : List NormalEntry := [
 ⟨[s12,s13,s163,s164,s165,s166,s167],4,33,8,10,1,1,3838921459819142,29763282330,4013971711492961,161,2401⟩,
 ⟨[s12,s13,s163,s164,s165,s166],4,36,8,10,1,1,3275172835076205,24959457120,3454654413764832,161,2546⟩,
 ⟨[s12,s13,s275],4,36,8,10,1,1,7162211953248829,58398871936,7341726971352272,161,1992⟩,
 ⟨[s12,s13,s5],4,37,8,10,1,1,3633800513381282,27396583760,3814763239476555,158,1690⟩,
 ⟨[s12,s13,s170,s171,s172,s173,s174],4,43,8,10,1,1,3847621106281421,31580974210,4037460278447180,161,1868⟩,
 ⟨[s12,s13,s170,s171,s172,s173,s174,s175],4,43,8,10,1,1,4804991044548238,39110852130,4994837746591917,161,1808⟩,
 ⟨[s12,s13,s187,s188,s189,s190,s191],5,16,8,10,1,1,3257321873900564,30354374974,3438858586800501,182,2298⟩,
 ⟨[s12,s13],5,24,8,10,1,1,2837840060463967,22387576800,3031232580108722,182,2623⟩,
 ⟨[s12,s13,s187,s188,s189,s190,s191],5,24,8,10,1,1,4117879897901903,34109831286,4311284139801144,182,2489⟩,
 ⟨[s12,s13,s195,s196,s197,s198,s199],5,29,8,10,1,1,3620661172718124,29175305630,3821475338556079,182,1890⟩,
 ⟨[s12,s13,s195,s196,s197,s198,s199,s200],5,29,8,10,1,1,4824982394801372,43319828511,5025810705162208,182,1832⟩,
 ⟨[s12,s13,s203,s204,s205,s206,s207,s208],5,34,8,10,1,1,4821311487923926,40501376444,5029551838297065,182,1724⟩,
 ⟨[s12,s13,s216,s217,s8],5,42,8,10,1,1,4701565062797199,31602677820,4921660288014706,119,1461⟩,
 ⟨[s12,s13,s220,s221,s222,s223,s224],6,24,6,10,1,1,3883846518886972,30515423280,4108905202574727,203,1903⟩,
 ⟨[s12,s13],7,2,1,1,1,1,2262243493743512,24387938900,2486141206733987,225,2158⟩,
 ⟨[s12,s13,s216,s217,s8],5,50,8,10,1,1,5460007341544080,34364035500,5691969101662259,119,1573⟩,
 ⟨[s0,s13,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3570379165500768,39341875644,3692797762192163,203,1477⟩,
 ⟨[s0,s13],2,44,8,10,1,2,1493052271571107,10429899480,1574498301772250,119,3046⟩,
 ⟨[s0,s13],2,48,6,10,1,4,1621236596264756,11002340160,1706620744432395,119,3130⟩,
 ⟨[s0,s13,s54,s55,s56,s57,s58],2,51,6,10,1,4,2458822030057473,17473280202,2547165808309516,119,1885⟩,
 ⟨[s0,s13,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,4,4585297750136084,34014503250,4673658069611175,119,1736⟩,
 ⟨[s0,s13,s63,s64,s65,s66],2,54,6,10,1,4,2094398024951438,14898150288,2185692387217929,119,2023⟩,
 ⟨[s0,s13,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,4,4833056774311702,34711501374,4924370949929279,119,1753⟩,
 ⟨[s0,s13],3,30,8,10,1,2,1496597162827275,10492883100,1583450988816386,140,2750⟩,
 ⟨[s0,s13],3,31,8,10,1,2,1532262705710663,10635993270,1620105322604266,140,2771⟩,
 ⟨[s0,s13],3,32,8,10,1,2,1568102686755759,10779103440,1656934094553854,140,2792⟩,
 ⟨[s0,s13,s108,s109,s110,s111],3,42,8,10,1,2,2104691655480391,14572432224,2203413334550490,140,2095⟩,
 ⟨[s0,s13,s108,s109,s110,s111,s112],3,42,8,10,1,2,2600980574529010,17185648284,2699704866815169,140,2029⟩,
 ⟨[s0,s13,s115,s116,s117,s118,s119],3,44,8,10,1,2,2542919204507492,17708794488,2643621315528499,140,1818⟩,
 ⟨[s0,s13,s115,s116,s117,s118,s119,s120],3,44,8,10,1,2,3337437489459747,22363004664,3438144254690930,140,1758⟩,
 ⟨[s0,s13,s124,s125,s126,s127,s128],3,48,8,10,1,2,2768961724373952,18755086896,2873619472864655,140,1852⟩,
 ⟨[s0,s13,s274],3,48,8,10,1,2,6365858049423297,32866246152,6470529909073256,116,1593⟩
]
theorem nBatch_78_ok : nBatch_78.all NormalEntry.ok = true := by decide +kernel
def nBatch_79 : List NormalEntry := [
 ⟨[s0,s13,s133,s134,s135,s136],3,52,8,10,1,2,2484524872525821,16565968944,2593135023075860,140,1986⟩,
 ⟨[s0,s13,s274],3,52,8,10,1,2,6964555049025913,34834965696,7073183468572704,116,1663⟩,
 ⟨[s0,s13],4,30,8,10,1,2,1935241001422213,12559409100,2041286036082028,161,2750⟩,
 ⟨[s0,s13,s163,s164,s165,s166],4,33,8,10,1,2,2338497229269437,14844775176,2447523276916898,161,2470⟩,
 ⟨[s0,s13,s163,s164,s165,s166,s167],4,33,8,10,1,2,3108910451826583,18355661586,3217940010360454,161,2401⟩,
 ⟨[s0,s13,s163,s164,s165,s166],4,36,8,10,1,2,2511664317224015,15442836192,2623669690554062,161,2546⟩,
 ⟨[s0,s13,s5],4,37,8,10,1,2,2859120050677023,16925153616,2972119815531684,158,1690⟩,
 ⟨[s0,s13,s170,s171,s172,s173,s174],4,43,8,10,1,2,3005046088212427,19513747386,3124005896903998,161,1868⟩,
 ⟨[s0,s13,s170,s171,s172,s173,s174,s175],4,43,8,10,1,2,3962416026479244,24062180058,4081380383603487,161,1808⟩,
 ⟨[s0,s13,s178,s179,s180,s181,s182],4,50,8,10,1,2,3351480724460996,21344759100,3477392728614611,161,1869⟩,
 ⟨[s0,s13,s187,s188,s189,s190,s191],5,16,8,10,1,2,2609059071850942,18552857670,2720338853423219,182,2298⟩,
 ⟨[s0,s13],5,24,8,10,1,2,2083328608967247,13767274080,2202580969916398,182,2623⟩,
 ⟨[s0,s13,s187,s188,s189,s190,s191],5,24,8,10,1,2,3363368446405184,20929974750,3482627970055005,182,2489⟩,
 ⟨[s0,s13,s195,s196,s197,s198,s199],5,29,8,10,1,2,2797421778217446,17918249958,2921664143242765,182,1890⟩,
 ⟨[s0,s13,s195,s196,s197,s198,s199,s200],5,29,8,10,1,2,4001743000300694,26585419131,4125994032495186,182,1832⟩,
 ⟨[s0,s13,s203,s204,s205,s206,s207],5,34,8,10,1,2,2898074199229921,19226115468,3027303725221040,182,1782⟩,
 ⟨[s0,s13,s203,s204,s205,s206,s207,s208],5,34,8,10,1,2,3929240694044655,24861183372,4058475855103678,182,1724⟩,
 ⟨[s0,s13,s216,s217,s8],5,42,8,10,1,2,3709660257952218,19516689612,3846867439477945,119,1461⟩,
 ⟨[s0,s13,s220,s221,s222,s223,s224],6,24,8,10,1,2,2993637321025794,18676910448,3132058165278809,203,1903⟩,
 ⟨[s0,s13],7,2,1,1,1,1,1579749104801324,14751902340,1715204341906259,225,2158⟩,
 ⟨[s0,s13,s227,s228,s229,s230],2,68,6,10,1,4,2800245942149357,17689101696,2905324504707612,119,2346⟩,
 ⟨[s0,s13,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,1,4,6707857451658209,41678723952,6812960003838720,119,2026⟩,
 ⟨[s0,s13,s235,s236,s237,s238],3,66,6,10,1,4,3218706377922170,19356920352,3341160388544125,140,2297⟩,
 ⟨[s0,s13,s274],3,66,6,10,1,4,9188262667064770,41725484100,9310739046250473,116,1911⟩,
 ⟨[s0,s13,s244,s245,s246,s247],4,62,6,10,0,1,3601644836622905,20626031664,3739471032535364,161,2196⟩,
 ⟨[s0,s13,s244,s245,s246,s247,s248,s249,s250],4,62,6,10,0,1,7586112389573937,43154853264,7723961114307996,161,1897⟩,
 ⟨[s0,s13,s216,s217,s8],5,52,8,10,1,2,4534224754476794,21703370472,4681405828883961,119,1601⟩,
 ⟨[s0,s13,s258,s259,s260,s261,s262],6,33,8,10,1,2,3190573386411327,21031068366,3338009473118594,203,1694⟩,
 ⟨[s0,s13,s258,s259,s260,s261,s262,s263],6,33,8,10,1,2,4162924436410301,25593506577,4310365085555779,203,1637⟩,
 ⟨[s0,s13,s267,s268,s269,s270,s271,s272,s273],7,8,8,10,1,2,3183216339600347,36872289270,3324727857766976,225,1224⟩,
 ⟨[s9,s10,s13,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,1,3734857971565714,47569922352,3882810659398451,203,1477⟩,
 ⟨[s9,s10,s13],2,44,8,10,1,1,1600306081882658,12432983200,1697044064621335,119,3046⟩
]
theorem nBatch_79_ok : nBatch_79.all NormalEntry.ok = true := by decide +kernel

end Koala6978.Band78A1.RescuePlansN1
