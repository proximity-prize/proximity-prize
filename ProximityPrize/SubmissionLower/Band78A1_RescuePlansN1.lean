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
 ⟨[s0,s1,s2],5,12,10,10,0,1,1224733891376665,12049952040,1332018487563080,87,1128⟩,
 ⟨[s0,s1,s2],5,24,8,10,0,1,1758685259557486,13767274080,1877937620506637,87,1250⟩,
 ⟨[s0,s1,s2],7,3,10,10,0,1,1246081227044459,14895012510,1382542300705358,108,1037⟩,
 ⟨[s0,s1,s2],6,24,8,10,0,1,2093520948872811,15833800080,2231938950015458,98,1250⟩,
 ⟨[s0,s1,s2,s3,s4],2,30,8,10,0,1,1731535927384997,20714374818,1799210832721122,40,647⟩,
 ⟨[s0,s1,s2,s3,s4],2,41,6,10,0,1,2413259610813857,25715669985,2491767767641143,40,727⟩,
 ⟨[s0,s1,s2,s3,s4],2,48,6,10,0,1,2885304805495220,28898312364,2970706849635063,40,779⟩,
 ⟨[s0,s1,s2,s3,s4],2,54,6,10,0,1,3313575121547065,31626291546,3404886211954814,40,823⟩,
 ⟨[s0,s1,s2,s3,s4],3,23,8,10,0,1,1864813398171105,21068971893,1944757265688755,47,595⟩,
 ⟨[s0,s1,s2,s3,s4],3,25,8,10,0,1,1999463174427623,21978298287,2081385246860311,47,610⟩,
 ⟨[s0,s1,s2,s3,s4],3,26,8,10,0,1,2067698005346833,22432961484,2150609180237040,47,617⟩,
 ⟨[s0,s1,s2,s3,s4],3,27,8,10,0,1,2136539505360472,22887624681,2220439782708198,47,625⟩,
 ⟨[s0,s1,s2,s3,s4],3,28,8,10,0,1,2205987674468542,23342287878,2290877054273787,47,632⟩,
 ⟨[s0,s1,s2,s3,s4],3,39,6,10,0,1,3009955129102517,28343583045,3105724635940471,47,713⟩,
 ⟨[s0,s1,s2,s3,s4],3,42,6,10,0,1,3241959753524468,29707572636,3340696567734979,47,735⟩,
 ⟨[s0,s1,s2,s3,s4],3,44,6,10,0,1,3399662759172082,30616899030,3500377778297631,47,749⟩,
 ⟨[s0,s1,s2,s3,s4],3,52,6,10,0,1,4054741834100485,34254204606,4163369672886186,47,808⟩,
 ⟨[s0,s1,s2,s3,s4],4,19,8,10,0,1,2082370524423375,22787558559,2177503785953559,54,566⟩,
 ⟨[s0,s1,s2,s3,s4],4,25,8,10,0,1,2552998809899934,25515537741,2654092254652440,54,610⟩,
 ⟨[s0,s1,s2,s5,s3,s4],4,37,6,10,0,1,3544231842525722,30971496105,3657245653722872,54,698⟩,
 ⟨[s0,s1,s2,s6,s3,s4],4,38,6,10,0,1,3628895470633889,31426159302,3742902645701426,54,705⟩,
 ⟨[s0,s1,s2,s6,s3,s4],4,43,6,10,0,1,4074739557912857,33699475287,4193713552332329,54,742⟩,
 ⟨[s0,s1,s2,s7,s3,s4],4,50,6,10,0,1,4597605927839287,36882117666,4723533469351468,54,793⟩,
 ⟨[s0,s1,s2,s3,s4],5,12,10,10,0,1,1954203262761479,23142155634,2061498951151488,62,515⟩,
 ⟨[s0,s1,s2,s3,s4],5,24,8,10,0,1,3014253102051317,28598113998,3133520293840386,62,603⟩,
 ⟨[s0,s1,s2,s8,s3,s4],5,42,6,10,0,1,4730883781104246,36782051544,4868108227991905,62,735⟩,
 ⟨[s0,s1,s2,s3,s4],6,24,8,10,0,1,3555462208015541,32135353452,3693896510711560,69,603⟩,
 ⟨[s0,s1,s2,s3,s4],7,3,10,10,0,1,1781200264964262,26124665769,1917672568278420,76,449⟩,
 ⟨[s9,s10,s1,s2],2,15,8,10,1,2,537653549751200,7539297000,601081566219463,57,1159⟩,
 ⟨[s9,s10,s1,s2],2,24,8,10,1,2,739865349760828,9058027200,813630941968185,57,1250⟩,
 ⟨[s9,s10,s1,s2],3,15,8,10,1,2,803089299588004,10043337000,889680599033964,67,1159⟩,
 ⟨[s9,s10,s1,s2],3,19,8,10,1,2,910298343774185,10718328200,1001501166977881,67,1199⟩
]
theorem nBatch_40_ok : nBatch_40.all NormalEntry.ok = true := by decide +kernel
def nBatch_41 : List NormalEntry := [
 ⟨[s9,s10,s1,s2],4,14,8,10,1,2,1037097484651877,12378629200,1145694924723232,77,1149⟩,
 ⟨[s9,s10,s1,s2],4,15,8,10,1,2,1068525256342858,12547377000,1178279838766515,77,1159⟩,
 ⟨[s9,s10,s1,s2],5,9,8,10,1,2,1117339018444155,14038930200,1243288461254489,87,1098⟩,
 ⟨[s9,s10,s1,s2],6,8,8,10,1,2,1311707709777430,16374222400,1459629201910215,98,1088⟩,
 ⟨[s9,s10,s1,s2],2,30,8,10,1,2,884251795122428,10070514000,964909104489181,57,1311⟩,
 ⟨[s9,s10,s1,s2],2,35,8,10,1,2,1009544050214320,10914253000,1095944457213903,57,1362⟩,
 ⟨[s9,s10,s1,s2],2,48,6,10,1,2,1356449296820395,13107974400,1457781757665336,57,1494⟩,
 ⟨[s9,s10,s1,s2],2,54,6,10,1,2,1526861646127802,14120461200,1635085824132139,57,1556⟩,
 ⟨[s9,s10,s1,s2],3,23,8,10,1,2,1023351550121521,11393319400,1119165897082953,67,1240⟩,
 ⟨[s9,s10,s1,s2],3,25,8,10,1,2,1080962591314230,11730815000,1179082700154530,67,1261⟩,
 ⟨[s9,s10,s1,s2],3,26,8,10,1,2,1110039194566721,11899562800,1209312184346455,67,1271⟩,
 ⟨[s9,s10,s1,s2],3,27,8,10,1,2,1139296533827081,12068310600,1239722404546249,67,1281⟩,
 ⟨[s9,s10,s1,s2],3,28,8,10,1,2,1168734609095311,12237058400,1270313360753913,67,1291⟩,
 ⟨[s9,s10,s1,s2],3,34,8,10,1,2,1349158605681484,13249545200,1457654642976690,67,1352⟩,
 ⟨[s9,s10,s1,s2],3,52,6,10,1,2,1929468122101937,16287005600,2058716016306955,67,1535⟩,
 ⟨[s9,s10,s1,s2],4,19,8,10,1,2,1196083265115728,13222368200,1310466416948593,77,1199⟩,
 ⟨[s9,s10,s1,s2],4,25,8,10,1,2,1398447397534930,14234855000,1519773403481607,77,1261⟩,
 ⟨[s9,s10,s1,s2],4,33,8,10,1,2,1678387379307548,15584837400,1808970524072641,77,1342⟩,
 ⟨[s9,s10,s1,s2],4,36,8,10,1,2,1786347048893038,16091080800,1920401620715037,77,1372⟩,
 ⟨[s9,s10,s1,s2],4,37,8,10,1,2,1822695060708378,16259828600,1957906774882679,77,1383⟩,
 ⟨[s9,s10,s1,s2,s7],4,50,6,10,1,2,2766735813625545,23961896000,2916995886725772,77,1429⟩,
 ⟨[s9,s10,s1,s2],5,12,8,10,1,2,1224932695674620,14545173600,1354366349780464,87,1128⟩,
 ⟨[s9,s10,s1,s2],5,24,8,10,1,2,1676469814113444,16570147200,1819840313401328,87,1250⟩,
 ⟨[s9,s10,s1,s2],5,34,8,10,1,2,2079228017564580,18257625200,2234212554504164,87,1352⟩,
 ⟨[s9,s10,s1,s2],7,3,10,10,1,2,1299075317993388,18034523400,1464280630259264,108,1037⟩,
 ⟨[s9,s10,s1,s2],6,24,8,10,1,2,1988671615579249,19074187200,2155243750560642,98,1250⟩,
 ⟨[s9,s10,s1,s2,s4],2,30,8,10,1,2,1697780499971820,24860573440,1778452599398013,40,647⟩,
 ⟨[s9,s10,s1,s2,s4],2,35,8,10,1,2,1981056411089002,27575293960,2067473479129545,40,683⟩,
 ⟨[s9,s10,s1,s2,s4],2,48,6,10,1,2,2783034952550133,34633567312,2884388938987986,40,779⟩,
 ⟨[s9,s10,s1,s2,s4],2,54,6,10,1,2,3185070904641525,37891231936,3293318853416598,40,823⟩,
 ⟨[s9,s10,s1,s2,s4],3,23,8,10,1,2,1832072435690434,25346089872,1927900735422338,47,595⟩,
 ⟨[s9,s10,s1,s2,s4],3,25,8,10,1,2,1958262552805652,26431978080,2056397362809032,47,610⟩
]
theorem nBatch_41_ok : nBatch_41.all NormalEntry.ok = true := by decide +kernel
def nBatch_42 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s4],3,26,8,10,1,2,2022196814194267,26974922184,2121484879333385,47,617⟩,
 ⟨[s9,s10,s1,s2,s4],3,27,8,10,1,2,2086690578602205,27517866288,2187131898877061,47,625⟩,
 ⟨[s9,s10,s1,s2,s4],3,28,8,10,1,2,2151743846029465,28060810392,2253338421440059,47,632⟩,
 ⟨[s9,s10,s1,s2,s4],3,34,8,10,1,2,2553813234873795,31318475016,2662327341098817,47,676⟩,
 ⟨[s9,s10,s1,s2,s4],3,52,6,10,1,2,3880872522978027,41091468888,4010145221646333,47,808⟩,
 ⟨[s9,s10,s1,s2,s4],4,19,8,10,1,2,2049003135194864,27460438616,2163400525098145,54,566⟩,
 ⟨[s9,s10,s1,s2,s4],4,25,8,10,1,2,2488033091546335,30718103240,2609375580741252,54,610⟩,
 ⟨[s9,s10,s1,s2,s4],4,33,8,10,1,2,3104738354128869,35061656072,3235340975712634,54,669⟩,
 ⟨[s9,s10,s1,s2,s4],4,36,8,10,1,2,3345234708332004,36690488384,3479309879561587,54,691⟩,
 ⟨[s9,s10,s1,s2,s5,s4],4,37,8,10,1,2,3410979846597062,37233432488,3546212534375251,54,698⟩,
 ⟨[s9,s10,s1,s2,s6,s4],4,38,8,10,1,2,3489646036442774,37776376592,3626036240769569,54,705⟩,
 ⟨[s9,s10,s1,s2,s6,s4],4,43,6,10,1,2,3908952586529695,40491097112,4051130373599520,54,742⟩,
 ⟨[s9,s10,s1,s2,s7,s4],4,50,6,10,1,2,4382706567521076,44291705840,4532986970431143,54,793⟩,
 ⟨[s9,s10,s1,s2,s4],5,12,8,10,1,2,1954402067059434,27945955048,2083849121946726,62,515⟩,
 ⟨[s9,s10,s1,s2,s4],5,24,8,10,1,2,2932037656607275,34461284296,3075426047032255,62,603⟩,
 ⟨[s9,s10,s1,s2,s11,s4],5,34,8,10,1,2,3814875691248237,39890725336,3969881861287957,62,676⟩,
 ⟨[s9,s10,s1,s2,s8,s4],5,42,6,10,1,2,4530167334844610,44234278168,4694467728576122,62,735⟩,
 ⟨[s9,s10,s1,s2,s4],6,24,8,10,1,2,3450612874721980,38747409456,3617204682925629,69,603⟩,
 ⟨[s9,s10,s1,s2,s4],7,3,10,10,1,2,1834194355913190,31631708432,1999413265364098,76,449⟩,
 ⟨[s9,s10,s1,s2,s3],2,30,8,10,1,2,1697780499971820,24860573440,1778452599398013,40,647⟩,
 ⟨[s9,s10,s1,s2,s3],2,35,8,10,1,2,1981056411089002,27575293960,2067473479129545,40,683⟩,
 ⟨[s9,s10,s1,s2,s3],2,48,6,10,1,2,2783034952550133,34633567312,2884388938987986,40,779⟩,
 ⟨[s9,s10,s1,s2,s3],2,54,6,10,1,2,3185070904641525,37891231936,3293318853416598,40,823⟩,
 ⟨[s9,s10,s1,s2,s3],3,23,8,10,1,2,1832072435690434,25346089872,1927900735422338,47,595⟩,
 ⟨[s9,s10,s1,s2,s3],3,25,8,10,1,2,1958262552805652,26431978080,2056397362809032,47,610⟩,
 ⟨[s9,s10,s1,s2,s3],3,26,8,10,1,2,2022196814194267,26974922184,2121484879333385,47,617⟩,
 ⟨[s9,s10,s1,s2,s3],3,27,8,10,1,2,2086690578602205,27517866288,2187131898877061,47,625⟩,
 ⟨[s9,s10,s1,s2,s3],3,28,8,10,1,2,2151743846029465,28060810392,2253338421440059,47,632⟩,
 ⟨[s9,s10,s1,s2,s3],3,34,8,10,1,2,2553813234873795,31318475016,2662327341098817,47,676⟩,
 ⟨[s9,s10,s1,s2,s3],3,52,6,10,1,2,3880872522978027,41091468888,4010145221646333,47,808⟩,
 ⟨[s9,s10,s1,s2,s3],4,19,8,10,1,2,2049003135194864,27460438616,2163400525098145,54,566⟩,
 ⟨[s9,s10,s1,s2,s3],4,25,8,10,1,2,2488033091546335,30718103240,2609375580741252,54,610⟩
]
theorem nBatch_42_ok : nBatch_42.all NormalEntry.ok = true := by decide +kernel
def nBatch_43 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s3],4,33,8,10,1,2,3104738354128869,35061656072,3235340975712634,54,669⟩,
 ⟨[s9,s10,s1,s2,s3],4,36,8,10,1,2,3345234708332004,36690488384,3479309879561587,54,691⟩,
 ⟨[s9,s10,s1,s2,s5,s3],4,37,8,10,1,2,3410979846597062,37233432488,3546212534375251,54,698⟩,
 ⟨[s9,s10,s1,s2,s6,s3],4,38,8,10,1,2,3489646036442774,37776376592,3626036240769569,54,705⟩,
 ⟨[s9,s10,s1,s2,s6,s3],4,43,6,10,1,2,3908952586529695,40491097112,4051130373599520,54,742⟩,
 ⟨[s9,s10,s1,s2,s7,s3],4,50,6,10,1,2,4382706567521076,44291705840,4532986970431143,54,793⟩,
 ⟨[s9,s10,s1,s2,s3],5,12,8,10,1,2,1954402067059434,27945955048,2083849121946726,62,515⟩,
 ⟨[s9,s10,s1,s2,s3],5,24,8,10,1,2,2932037656607275,34461284296,3075426047032255,62,603⟩,
 ⟨[s9,s10,s1,s2,s3],5,34,8,10,1,2,3814875691248237,39890725336,3969881861287957,62,676⟩,
 ⟨[s9,s10,s1,s2,s8,s3],5,42,6,10,1,2,4530167334844610,44234278168,4694467728576122,62,735⟩,
 ⟨[s9,s10,s1,s2,s3],6,24,8,10,1,2,3450612874721980,38747409456,3617204682925629,69,603⟩,
 ⟨[s9,s10,s1,s2,s3],7,3,10,10,1,2,1834194355913190,31631708432,1999413265364098,76,449⟩,
 ⟨[s9,s10,s1,s2,s3,s4],2,30,8,10,1,2,1697780499971820,24860573440,1778452599398013,40,647⟩,
 ⟨[s9,s10,s1,s2,s3,s4],2,35,8,10,1,2,1981056411089002,27575293960,2067473479129545,40,683⟩,
 ⟨[s9,s10,s1,s2,s3,s4],2,48,6,10,1,2,2783034952550133,34633567312,2884388938987986,40,779⟩,
 ⟨[s9,s10,s1,s2,s3,s4],2,54,6,10,1,2,3185070904641525,37891231936,3293318853416598,40,823⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,23,8,10,1,2,1832072435690434,25346089872,1927900735422338,47,595⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,25,8,10,1,2,1958262552805652,26431978080,2056397362809032,47,610⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,26,8,10,1,2,2022196814194267,26974922184,2121484879333385,47,617⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,27,8,10,1,2,2086690578602205,27517866288,2187131898877061,47,625⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,28,8,10,1,2,2151743846029465,28060810392,2253338421440059,47,632⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,34,8,10,1,2,2553813234873795,31318475016,2662327341098817,47,676⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,52,6,10,1,2,3880872522978027,41091468888,4010145221646333,47,808⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,19,8,10,1,2,2049003135194864,27460438616,2163400525098145,54,566⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,25,8,10,1,2,2488033091546335,30718103240,2609375580741252,54,610⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,33,8,10,1,2,3104738354128869,35061656072,3235340975712634,54,669⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,36,8,10,1,2,3345234708332004,36690488384,3479309879561587,54,691⟩,
 ⟨[s9,s10,s1,s2,s5,s3,s4],4,37,8,10,1,2,3410979846597062,37233432488,3546212534375251,54,698⟩,
 ⟨[s9,s10,s1,s2,s6,s3,s4],4,38,8,10,1,2,3489646036442774,37776376592,3626036240769569,54,705⟩,
 ⟨[s9,s10,s1,s2,s6,s3,s4],4,43,6,10,1,2,3908952586529695,40491097112,4051130373599520,54,742⟩,
 ⟨[s9,s10,s1,s2,s7,s3,s4],4,50,6,10,1,2,4382706567521076,44291705840,4532986970431143,54,793⟩,
 ⟨[s9,s10,s1,s2,s3,s4],5,12,8,10,1,2,1954402067059434,27945955048,2083849121946726,62,515⟩
]
theorem nBatch_43_ok : nBatch_43.all NormalEntry.ok = true := by decide +kernel
def nBatch_44 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s3,s4],5,24,8,10,1,2,2932037656607275,34461284296,3075426047032255,62,603⟩,
 ⟨[s9,s10,s1,s2,s3,s4],5,34,8,10,1,2,3814875691248237,39890725336,3969881861287957,62,676⟩,
 ⟨[s9,s10,s1,s2,s8,s3,s4],5,42,6,10,1,2,4530167334844610,44234278168,4694467728576122,62,735⟩,
 ⟨[s9,s10,s1,s2,s3,s4],6,24,8,10,1,2,3450612874721980,38747409456,3617204682925629,69,603⟩,
 ⟨[s9,s10,s1,s2,s3,s4],7,3,10,10,1,2,1834194355913190,31631708432,1999413265364098,76,449⟩,
 ⟨[s0,s10,s1,s2],2,15,8,10,1,2,465459370038809,6279704550,518354044982856,57,1159⟩,
 ⟨[s0,s10,s1,s2],2,24,8,10,1,2,649316080936291,7567696080,711071521304954,57,1250⟩,
 ⟨[s0,s10,s1,s2],3,15,8,10,1,2,700344543480988,8346230550,772366505902719,67,1159⟩,
 ⟨[s0,s10,s1,s2],3,19,8,10,1,2,799988133093102,8918671230,875965259132801,67,1199⟩,
 ⟨[s0,s10,s1,s2],4,14,8,10,1,2,906836526821726,10269646380,996992724403781,77,1149⟩,
 ⟨[s0,s10,s1,s2],4,15,8,10,1,2,935229853800375,10412756550,1026379103699790,77,1159⟩,
 ⟨[s0,s10,s1,s2],5,9,8,10,1,2,973791067967479,11620621530,1078083722963210,87,1098⟩,
 ⟨[s0,s10,s1,s2],6,8,8,10,1,2,1143719031735042,13544037360,1266111830588153,98,1088⟩,
 ⟨[s0,s10,s1,s2],2,30,8,10,1,2,779140966891835,8426357100,846803584210242,57,1311⟩,
 ⟨[s0,s10,s1,s2],2,48,6,10,1,2,1203638176196827,11002340160,1289022324364466,57,1494⟩,
 ⟨[s0,s10,s1,s2],2,54,6,10,1,2,1356663959069719,11861001180,1447955284187102,57,1556⟩,
 ⟨[s0,s10,s1,s2],3,23,8,10,1,2,902235778670121,9491111910,982168068327788,67,1240⟩,
 ⟨[s0,s10,s1,s2],3,25,8,10,1,2,954324818950219,9777332250,1036234690416870,67,1261⟩,
 ⟨[s0,s10,s1,s2],3,26,8,10,1,2,980610617366566,9920442420,1063509279737709,67,1271⟩,
 ⟨[s0,s10,s1,s2],3,27,8,10,1,2,1007057281803143,10063552590,1090944735078778,67,1281⟩,
 ⟨[s0,s10,s1,s2],3,28,8,10,1,2,1033664812259950,10206662760,1118541056440077,67,1291⟩,
 ⟨[s0,s10,s1,s2],3,52,6,10,1,2,1720703881726086,13641306840,1829311107614021,67,1535⟩,
 ⟨[s0,s10,s1,s2],4,19,8,10,1,2,1054423843817037,10985197230,1149545302985892,77,1199⟩,
 ⟨[s0,s10,s1,s2],4,25,8,10,1,2,1238098312647270,11843858250,1339178085720285,77,1261⟩,
 ⟨[s0,s10,s1,s2,s7],4,50,6,10,1,2,2520908008990353,19967522400,2646818635907268,77,1429⟩,
 ⟨[s0,s10,s1,s2],5,12,8,10,1,2,1071327894796101,12049952040,1178612490982516,87,1128⟩,
 ⟨[s0,s10,s1,s2],5,24,8,10,1,2,1485967659039538,13767274080,1605220019988689,87,1250⟩,
 ⟨[s0,s10,s1,s2],7,3,10,10,1,2,1126776176910247,14895012510,1263237250571146,108,1037⟩,
 ⟨[s0,s10,s1,s2],6,24,8,10,1,2,1764851709231432,15833800080,1903269710374079,98,1250⟩,
 ⟨[s0,s10,s1,s2,s4],2,15,8,10,1,2,861852138488262,13894426863,914754428154622,40,537⟩,
 ⟨[s0,s10,s1,s2,s4],2,24,8,10,1,2,1285763673483422,17986395636,1347529532551641,40,603⟩,
 ⟨[s0,s10,s1,s2,s4],3,15,8,10,1,2,1249899938853652,17431666317,1321930986711150,47,537⟩
]
theorem nBatch_44_ok : nBatch_44.all NormalEntry.ok = true := by decide +kernel
def nBatch_45 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s4],3,19,8,10,1,2,1476096135527862,19250319105,1552083593215436,47,566⟩,
 ⟨[s0,s10,s1,s2,s4],4,14,8,10,1,2,1572951021282401,20514242574,1663117463460650,54,530⟩,
 ⟨[s0,s10,s1,s2,s4],4,15,8,10,1,2,1637947876096249,20968905771,1729107682144885,54,537⟩,
 ⟨[s0,s10,s1,s2,s4],5,9,8,10,1,2,1580258136592356,21778166043,1684560949132600,62,493⟩,
 ⟨[s0,s10,s1,s2,s4],6,8,8,10,1,2,1821719251991872,24860742300,1944123367549923,69,486⟩,
 ⟨[s0,s10,s1,s2,s4],2,30,8,10,1,2,1592669671741227,20714374818,1660344577077352,40,647⟩,
 ⟨[s0,s10,s1,s2,s4],2,48,6,10,1,2,2630223831926565,28898312364,2715625876066408,40,779⟩,
 ⟨[s0,s10,s1,s2,s4],2,54,6,10,1,2,3014873217583442,31626291546,3106184307991191,40,823⟩,
 ⟨[s0,s10,s1,s2,s4],3,23,8,10,1,2,1710956664239035,21068971893,1790900531756685,47,595⟩,
 ⟨[s0,s10,s1,s2,s4],3,25,8,10,1,2,1831624780441641,21978298287,1913546852874329,47,610⟩,
 ⟨[s0,s10,s1,s2,s4],3,26,8,10,1,2,1892768236994112,22432961484,1975679411884319,47,617⟩,
 ⟨[s0,s10,s1,s2,s4],3,27,8,10,1,2,1954451326578267,22887624681,2038351603925993,47,625⟩,
 ⟨[s0,s10,s1,s2,s4],3,28,8,10,1,2,2016674049194105,23342287878,2101563428999350,47,632⟩,
 ⟨[s0,s10,s1,s2,s4],3,52,6,10,1,2,3672108282602176,34254204606,3780736121387877,47,808⟩,
 ⟨[s0,s10,s1,s2,s4],4,19,8,10,1,2,1907343713896172,22787558559,2002476975426356,54,566⟩,
 ⟨[s0,s10,s1,s2,s4],4,25,8,10,1,2,2327684006658675,25515537741,2428777451411181,54,610⟩,
 ⟨[s0,s10,s1,s2,s5,s4],4,37,6,10,1,2,3211171125101468,30971496105,3324184936298618,54,698⟩,
 ⟨[s0,s10,s1,s2,s6,s4],4,38,6,10,1,2,3286416393266453,31426159302,3400423568333990,54,705⟩,
 ⟨[s0,s10,s1,s2,s6,s4],4,43,6,10,1,2,3684163395284009,33699475287,3803137389703481,54,742⟩,
 ⟨[s0,s10,s1,s2,s7,s4],4,50,6,10,1,2,4136878762885884,36882117666,4262806304398065,54,793⟩,
 ⟨[s0,s10,s1,s2,s4],5,12,8,10,1,2,1800797266180915,23142155634,1908092954570924,62,515⟩,
 ⟨[s0,s10,s1,s2,s4],5,24,8,10,1,2,2741535501533369,28598113998,2860802693322438,62,603⟩,
 ⟨[s0,s10,s1,s2,s8,s4],5,42,6,10,1,2,4266586364312704,36782051544,4403810811200363,62,735⟩,
 ⟨[s0,s10,s1,s2,s4],6,24,8,10,1,2,3226792968374162,32135353452,3365227271070181,69,603⟩,
 ⟨[s0,s10,s1,s2,s4],7,3,10,10,1,2,1661895214830049,26124665769,1798367518144207,76,449⟩,
 ⟨[s0,s10,s1,s2,s3],2,15,8,10,1,2,861852138488262,13894426863,914754428154622,40,537⟩,
 ⟨[s0,s10,s1,s2,s3],2,24,8,10,1,2,1285763673483422,17986395636,1347529532551641,40,603⟩,
 ⟨[s0,s10,s1,s2,s3],3,15,8,10,1,2,1249899938853652,17431666317,1321930986711150,47,537⟩,
 ⟨[s0,s10,s1,s2,s3],3,19,8,10,1,2,1476096135527862,19250319105,1552083593215436,47,566⟩,
 ⟨[s0,s10,s1,s2,s3],4,14,8,10,1,2,1572951021282401,20514242574,1663117463460650,54,530⟩,
 ⟨[s0,s10,s1,s2,s3],4,15,8,10,1,2,1637947876096249,20968905771,1729107682144885,54,537⟩,
 ⟨[s0,s10,s1,s2,s3],5,9,8,10,1,2,1580258136592356,21778166043,1684560949132600,62,493⟩
]
theorem nBatch_45_ok : nBatch_45.all NormalEntry.ok = true := by decide +kernel
def nBatch_46 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s3],6,8,8,10,1,2,1821719251991872,24860742300,1944123367549923,69,486⟩,
 ⟨[s0,s10,s1,s2,s3],2,30,8,10,1,2,1592669671741227,20714374818,1660344577077352,40,647⟩,
 ⟨[s0,s10,s1,s2,s3],2,48,6,10,1,2,2630223831926565,28898312364,2715625876066408,40,779⟩,
 ⟨[s0,s10,s1,s2,s3],2,54,6,10,1,2,3014873217583442,31626291546,3106184307991191,40,823⟩,
 ⟨[s0,s10,s1,s2,s3],3,23,8,10,1,2,1710956664239035,21068971893,1790900531756685,47,595⟩,
 ⟨[s0,s10,s1,s2,s3],3,25,8,10,1,2,1831624780441641,21978298287,1913546852874329,47,610⟩,
 ⟨[s0,s10,s1,s2,s3],3,26,8,10,1,2,1892768236994112,22432961484,1975679411884319,47,617⟩,
 ⟨[s0,s10,s1,s2,s3],3,27,8,10,1,2,1954451326578267,22887624681,2038351603925993,47,625⟩,
 ⟨[s0,s10,s1,s2,s3],3,28,8,10,1,2,2016674049194105,23342287878,2101563428999350,47,632⟩,
 ⟨[s0,s10,s1,s2,s3],3,52,6,10,1,2,3672108282602176,34254204606,3780736121387877,47,808⟩,
 ⟨[s0,s10,s1,s2,s3],4,19,8,10,1,2,1907343713896172,22787558559,2002476975426356,54,566⟩,
 ⟨[s0,s10,s1,s2,s3],4,25,8,10,1,2,2327684006658675,25515537741,2428777451411181,54,610⟩,
 ⟨[s0,s10,s1,s2,s5,s3],4,37,6,10,1,2,3211171125101468,30971496105,3324184936298618,54,698⟩,
 ⟨[s0,s10,s1,s2,s6,s3],4,38,6,10,1,2,3286416393266453,31426159302,3400423568333990,54,705⟩,
 ⟨[s0,s10,s1,s2,s6,s3],4,43,6,10,1,2,3684163395284009,33699475287,3803137389703481,54,742⟩,
 ⟨[s0,s10,s1,s2,s7,s3],4,50,6,10,1,2,4136878762885884,36882117666,4262806304398065,54,793⟩,
 ⟨[s0,s10,s1,s2,s3],5,12,8,10,1,2,1800797266180915,23142155634,1908092954570924,62,515⟩,
 ⟨[s0,s10,s1,s2,s3],5,24,8,10,1,2,2741535501533369,28598113998,2860802693322438,62,603⟩,
 ⟨[s0,s10,s1,s2,s8,s3],5,42,6,10,1,2,4266586364312704,36782051544,4403810811200363,62,735⟩,
 ⟨[s0,s10,s1,s2,s3],6,24,8,10,1,2,3226792968374162,32135353452,3365227271070181,69,603⟩,
 ⟨[s0,s10,s1,s2,s3],7,3,10,10,1,2,1661895214830049,26124665769,1798367518144207,76,449⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,15,8,10,1,2,861852138488262,13894426863,914754428154622,40,537⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,24,8,10,1,2,1285763673483422,17986395636,1347529532551641,40,603⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,15,8,10,1,2,1249899938853652,17431666317,1321930986711150,47,537⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,19,8,10,1,2,1476096135527862,19250319105,1552083593215436,47,566⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,14,8,10,1,2,1572951021282401,20514242574,1663117463460650,54,530⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,15,8,10,1,2,1637947876096249,20968905771,1729107682144885,54,537⟩,
 ⟨[s0,s10,s1,s2,s3,s4],5,9,8,10,1,2,1580258136592356,21778166043,1684560949132600,62,493⟩,
 ⟨[s0,s10,s1,s2,s3,s4],6,8,8,10,1,2,1821719251991872,24860742300,1944123367549923,69,486⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,30,8,10,1,2,1592669671741227,20714374818,1660344577077352,40,647⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,48,6,10,1,2,2630223831926565,28898312364,2715625876066408,40,779⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,54,6,10,1,2,3014873217583442,31626291546,3106184307991191,40,823⟩
]
theorem nBatch_46_ok : nBatch_46.all NormalEntry.ok = true := by decide +kernel
def nBatch_47 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s3,s4],3,23,8,10,1,2,1710956664239035,21068971893,1790900531756685,47,595⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,25,8,10,1,2,1831624780441641,21978298287,1913546852874329,47,610⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,26,8,10,1,2,1892768236994112,22432961484,1975679411884319,47,617⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,27,8,10,1,2,1954451326578267,22887624681,2038351603925993,47,625⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,28,8,10,1,2,2016674049194105,23342287878,2101563428999350,47,632⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,52,6,10,1,2,3672108282602176,34254204606,3780736121387877,47,808⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,19,8,10,1,2,1907343713896172,22787558559,2002476975426356,54,566⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,25,8,10,1,2,2327684006658675,25515537741,2428777451411181,54,610⟩,
 ⟨[s0,s10,s1,s2,s5,s3,s4],4,37,6,10,1,2,3211171125101468,30971496105,3324184936298618,54,698⟩,
 ⟨[s0,s10,s1,s2,s6,s3,s4],4,38,6,10,1,2,3286416393266453,31426159302,3400423568333990,54,705⟩,
 ⟨[s0,s10,s1,s2,s6,s3,s4],4,43,6,10,1,2,3684163395284009,33699475287,3803137389703481,54,742⟩,
 ⟨[s0,s10,s1,s2,s7,s3,s4],4,50,6,10,1,2,4136878762885884,36882117666,4262806304398065,54,793⟩,
 ⟨[s0,s10,s1,s2,s3,s4],5,12,8,10,1,2,1800797266180915,23142155634,1908092954570924,62,515⟩,
 ⟨[s0,s10,s1,s2,s3,s4],5,24,8,10,1,2,2741535501533369,28598113998,2860802693322438,62,603⟩,
 ⟨[s0,s10,s1,s2,s8,s3,s4],5,42,6,10,1,2,4266586364312704,36782051544,4403810811200363,62,735⟩,
 ⟨[s0,s10,s1,s2,s3,s4],6,24,8,10,1,2,3226792968374162,32135353452,3365227271070181,69,603⟩,
 ⟨[s0,s10,s1,s2,s3,s4],7,3,10,10,1,2,1661895214830049,26124665769,1798367518144207,76,449⟩,
 ⟨[s12,s13,s1,s2],2,15,8,10,1,1,729017777030263,10143486750,814192256906978,57,1159⟩,
 ⟨[s12,s13,s1,s2],2,24,8,10,1,1,982130385329822,12124246800,1080538533055017,57,1250⟩,
 ⟨[s12,s13,s1,s2],3,15,8,10,1,1,1077697822149956,13564596750,1194495406617379,67,1159⟩,
 ⟨[s12,s13,s1,s2],3,19,8,10,1,1,1212614764689153,14444934550,1335311024962928,67,1199⟩,
 ⟨[s12,s13,s1,s2],4,14,8,10,1,1,1387043432135675,16765622300,1533985190829350,77,1149⟩,
 ⟨[s12,s13,s1,s2],4,15,8,10,1,1,1426378267559971,16985706750,1574798956618102,77,1159⟩,
 ⟨[s12,s13,s1,s2],5,9,8,10,1,1,1505416387669388,19086310050,1676561030654283,87,1098⟩,
 ⟨[s12,s13,s1,s2],6,8,8,10,1,1,1767034073702391,22287335600,1968288799610594,98,1088⟩,
 ⟨[s12,s13,s1,s2],2,30,8,10,1,1,1160831506062072,13444753500,1268062099019587,57,1311⟩,
 ⟨[s12,s13,s1,s2],2,35,8,10,1,1,1316146326566755,14545175750,1430728957217870,57,1362⟩,
 ⟨[s12,s13,s1,s2],2,41,8,10,1,1,1509533500057788,15865682450,1632938575941223,57,1423⟩,
 ⟨[s12,s13,s1,s2],2,48,8,10,1,1,1744816372904537,17406273600,1878514301559012,57,1494⟩,
 ⟨[s12,s13,s1,s2],2,54,8,10,1,1,1954771251437908,18726780300,2097291625324703,57,1556⟩,
 ⟨[s12,s13,s1,s2],3,23,8,10,1,1,1350827456292453,15325272350,1479422392372580,67,1240⟩,
 ⟨[s12,s13,s1,s2],3,25,8,10,1,1,1421169729036920,15765441250,1552714003020223,67,1261⟩
]
theorem nBatch_47_ok : nBatch_47.all NormalEntry.ok = true := by decide +kernel
def nBatch_48 : List NormalEntry := [
 ⟨[s12,s13,s1,s2],3,26,8,10,1,1,1456649820866002,15985525700,1589668763800893,67,1271⟩,
 ⟨[s12,s13,s1,s2],3,27,8,10,1,1,1492335896959855,16205610150,1626829508846334,67,1281⟩,
 ⟨[s12,s13,s1,s2],3,28,8,10,1,1,1528504314704398,16425694600,1664472595542465,67,1291⟩,
 ⟨[s12,s13,s1,s2],3,34,8,10,1,1,1750113256808654,17746201300,1894929551356249,67,1352⟩,
 ⟨[s12,s13,s1,s2],3,39,8,10,1,1,1940628510181781,18846623550,2092818149487316,67,1403⟩,
 ⟨[s12,s13,s1,s2],3,42,8,10,1,1,2057486551700420,19506876900,2214100197860719,67,1433⟩,
 ⟨[s12,s13,s1,s2],3,44,8,10,1,1,2136453912527232,19947045800,2296016896590707,67,1454⟩,
 ⟨[s12,s13,s1,s2],3,52,8,10,1,1,2460819684586192,21707721400,2632180020262371,67,1535⟩,
 ⟨[s12,s13,s1,s2],4,19,8,10,1,1,1585777499209614,17866044550,1740113909725569,77,1199⟩,
 ⟨[s12,s13,s1,s2],4,25,8,10,1,1,1831055900142043,19186551250,1994265892844734,77,1261⟩,
 ⟨[s12,s13,s1,s2],4,33,8,10,1,1,2171911995953740,20947226850,2346953431572079,77,1342⟩,
 ⟨[s12,s13,s1,s2],4,36,8,10,1,1,2303518120237752,21607480200,2482996346949459,77,1372⟩,
 ⟨[s12,s13,s1,s2],4,37,8,10,1,1,2347811623488863,21827564650,2528768780565026,77,1383⟩,
 ⟨[s12,s13,s1,s2],4,43,8,10,1,1,2618033269475144,23148071350,2807864008738043,77,1444⟩,
 ⟨[s12,s13,s1,s2,s7],4,50,8,10,1,1,3398027633620468,32214364000,3598218411136059,77,1429⟩,
 ⟨[s12,s13,s1,s2],5,12,8,10,1,1,1639310794908949,19746563400,1814905013225816,87,1128⟩,
 ⟨[s12,s13,s1,s2],5,24,8,10,1,1,2193427168676885,22387576800,2386819688321640,87,1250⟩,
 ⟨[s12,s13,s1,s2],5,34,8,10,1,1,2681023782147053,24588421300,2889248219565048,87,1352⟩,
 ⟨[s12,s13,s1,s2],7,4,8,10,1,1,1858628589555517,24828107800,2085509731752112,108,1047⟩,
 ⟨[s12,s13,s1,s2],6,24,8,10,1,1,2597193563706550,25808686800,2822247540657825,98,1250⟩,
 ⟨[s12,s13,s1,s2,s4],2,30,8,10,1,1,1974360210911465,33428036570,2081610787152050,40,647⟩,
 ⟨[s12,s13,s1,s2,s4],2,35,8,10,1,1,2287658687441437,37047422935,2402263820339737,40,683⟩,
 ⟨[s12,s13,s1,s2,s4],2,41,8,10,1,1,2683125553587959,41390686573,2806556154475517,40,727⟩,
 ⟨[s12,s13,s1,s2,s4],2,48,8,10,1,1,3171402028634275,46457827484,3305129008842634,40,779⟩,
 ⟨[s12,s13,s1,s2,s4],2,54,8,10,1,1,3612980509951631,50801091122,3755532958149248,40,823⟩,
 ⟨[s12,s13,s1,s2,s4],3,23,8,10,1,1,2159548341861366,34216754849,2288162169423992,47,595⟩,
 ⟨[s12,s13,s1,s2,s4],3,25,8,10,1,1,2298469690528342,35664509395,2430033863579790,47,610⟩,
 ⟨[s12,s13,s1,s2,s4],3,26,8,10,1,1,2368807440493548,36388386668,2501846786289407,47,617⟩,
 ⟨[s12,s13,s1,s2,s4],3,27,8,10,1,1,2439729941734979,37112263941,2574244460275249,47,625⟩,
 ⟨[s12,s13,s1,s2,s4],3,28,8,10,1,1,2511513551638553,37836141214,2647503242923234,47,632⟩,
 ⟨[s12,s13,s1,s2,s4],3,34,8,10,1,1,2954767886000965,42179404852,3099608613752112,47,676⟩,
 ⟨[s12,s13,s1,s2,s4],3,39,8,10,1,1,3340403689007877,45798791217,3492620280481079,47,713⟩
]
theorem nBatch_48_ok : nBatch_48.all NormalEntry.ok = true := by decide +kernel
def nBatch_49 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s4],3,42,8,10,1,1,3578879294745724,47970423036,3735521404452159,47,735⟩,
 ⟨[s12,s13,s1,s2,s4],3,44,8,10,1,1,3740818821134449,49418177582,3900411276329706,47,749⟩,
 ⟨[s12,s13,s1,s2,s4],3,52,8,10,1,1,4412224085462283,55209195766,4583617922612828,47,808⟩,
 ⟨[s12,s13,s1,s2,s4],4,19,8,10,1,1,2438697369288749,37177104947,2593053090865101,54,566⟩,
 ⟨[s12,s13,s1,s2,s4],4,25,8,10,1,1,2920641594153448,41520368585,3083873920673474,54,610⟩,
 ⟨[s12,s13,s1,s2,s4],4,33,8,10,1,1,3598262970775062,47311386769,3773330770553320,54,669⟩,
 ⟨[s12,s13,s1,s2,s4],4,36,8,10,1,1,3862405779676718,49483018588,4041911881926813,54,691⟩,
 ⟨[s12,s13,s1,s2,s5,s4],4,37,8,10,1,1,3936096409377548,50206895861,4117081945784922,54,698⟩,
 ⟨[s12,s13,s1,s2,s6,s4],4,38,8,10,1,1,4022739760187875,50930773134,4205204730752528,54,705⟩,
 ⟨[s12,s13,s1,s2,s6,s4],4,43,8,10,1,1,4478250108869713,54550159499,4668112250220761,54,742⟩,
 ⟨[s12,s13,s1,s2,s7,s4],4,50,8,10,1,1,5013998387515998,59617300410,5214216567967999,54,793⟩,
 ⟨[s12,s13,s1,s2,s4],5,12,8,10,1,1,2368780166293763,37965823226,2544392603870456,62,515⟩,
 ⟨[s12,s13,s1,s2,s4],5,24,8,10,1,1,3448995011170716,46652350502,3642411795589173,62,603⟩,
 ⟨[s12,s13,s1,s2,s11,s4],5,34,8,10,1,1,4416671455830710,53891123232,4624925195950637,62,676⟩,
 ⟨[s12,s13,s1,s2,s8,s4],5,42,8,10,1,1,5197181188696695,59682141416,5417304493377798,62,735⟩,
 ⟨[s12,s13,s1,s2,s4],6,24,8,10,1,1,4059134822849281,52508209692,4284215499323448,69,603⟩,
 ⟨[s12,s13,s1,s2,s4],7,4,8,10,1,1,2436700881097884,43886523422,2663601081710101,76,456⟩,
 ⟨[s12,s13,s1,s2,s3],2,30,8,10,1,1,1974360210911465,33428036570,2081610787152050,40,647⟩,
 ⟨[s12,s13,s1,s2,s3],2,35,8,10,1,1,2287658687441437,37047422935,2402263820339737,40,683⟩,
 ⟨[s12,s13,s1,s2,s3],2,41,8,10,1,1,2683125553587959,41390686573,2806556154475517,40,727⟩,
 ⟨[s12,s13,s1,s2,s3],2,48,8,10,1,1,3171402028634275,46457827484,3305129008842634,40,779⟩,
 ⟨[s12,s13,s1,s2,s3],2,54,8,10,1,1,3612980509951631,50801091122,3755532958149248,40,823⟩,
 ⟨[s12,s13,s1,s2,s3],3,23,8,10,1,1,2159548341861366,34216754849,2288162169423992,47,595⟩,
 ⟨[s12,s13,s1,s2,s3],3,25,8,10,1,1,2298469690528342,35664509395,2430033863579790,47,610⟩,
 ⟨[s12,s13,s1,s2,s3],3,26,8,10,1,1,2368807440493548,36388386668,2501846786289407,47,617⟩,
 ⟨[s12,s13,s1,s2,s3],3,27,8,10,1,1,2439729941734979,37112263941,2574244460275249,47,625⟩,
 ⟨[s12,s13,s1,s2,s3],3,28,8,10,1,1,2511513551638553,37836141214,2647503242923234,47,632⟩,
 ⟨[s12,s13,s1,s2,s3],3,34,8,10,1,1,2954767886000965,42179404852,3099608613752112,47,676⟩,
 ⟨[s12,s13,s1,s2,s3],3,39,8,10,1,1,3340403689007877,45798791217,3492620280481079,47,713⟩,
 ⟨[s12,s13,s1,s2,s3],3,42,8,10,1,1,3578879294745724,47970423036,3735521404452159,47,735⟩,
 ⟨[s12,s13,s1,s2,s3],3,44,8,10,1,1,3740818821134449,49418177582,3900411276329706,47,749⟩,
 ⟨[s12,s13,s1,s2,s3],3,52,8,10,1,1,4412224085462283,55209195766,4583617922612828,47,808⟩
]
theorem nBatch_49_ok : nBatch_49.all NormalEntry.ok = true := by decide +kernel
def nBatch_50 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s3],4,19,8,10,1,1,2438697369288749,37177104947,2593053090865101,54,566⟩,
 ⟨[s12,s13,s1,s2,s3],4,25,8,10,1,1,2920641594153448,41520368585,3083873920673474,54,610⟩,
 ⟨[s12,s13,s1,s2,s3],4,33,8,10,1,1,3598262970775062,47311386769,3773330770553320,54,669⟩,
 ⟨[s12,s13,s1,s2,s3],4,36,8,10,1,1,3862405779676718,49483018588,4041911881926813,54,691⟩,
 ⟨[s12,s13,s1,s2,s5,s3],4,37,8,10,1,1,3936096409377548,50206895861,4117081945784922,54,698⟩,
 ⟨[s12,s13,s1,s2,s6,s3],4,38,8,10,1,1,4022739760187875,50930773134,4205204730752528,54,705⟩,
 ⟨[s12,s13,s1,s2,s6,s3],4,43,8,10,1,1,4478250108869713,54550159499,4668112250220761,54,742⟩,
 ⟨[s12,s13,s1,s2,s7,s3],4,50,8,10,1,1,5013998387515998,59617300410,5214216567967999,54,793⟩,
 ⟨[s12,s13,s1,s2,s3],5,12,8,10,1,1,2368780166293763,37965823226,2544392603870456,62,515⟩,
 ⟨[s12,s13,s1,s2,s3],5,24,8,10,1,1,3448995011170716,46652350502,3642411795589173,62,603⟩,
 ⟨[s12,s13,s1,s2,s3],5,34,8,10,1,1,4416671455830710,53891123232,4624925195950637,62,676⟩,
 ⟨[s12,s13,s1,s2,s8,s3],5,42,8,10,1,1,5197181188696695,59682141416,5417304493377798,62,735⟩,
 ⟨[s12,s13,s1,s2,s3],6,24,8,10,1,1,4059134822849281,52508209692,4284215499323448,69,603⟩,
 ⟨[s12,s13,s1,s2,s3],7,4,8,10,1,1,2436700881097884,43886523422,2663601081710101,76,456⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,30,8,10,1,1,1974360210911465,33428036570,2081610787152050,40,647⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,35,8,10,1,1,2287658687441437,37047422935,2402263820339737,40,683⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,41,8,10,1,1,2683125553587959,41390686573,2806556154475517,40,727⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,48,8,10,1,1,3171402028634275,46457827484,3305129008842634,40,779⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,54,8,10,1,1,3612980509951631,50801091122,3755532958149248,40,823⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,23,8,10,1,1,2159548341861366,34216754849,2288162169423992,47,595⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,25,8,10,1,1,2298469690528342,35664509395,2430033863579790,47,610⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,26,8,10,1,1,2368807440493548,36388386668,2501846786289407,47,617⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,27,8,10,1,1,2439729941734979,37112263941,2574244460275249,47,625⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,28,8,10,1,1,2511513551638553,37836141214,2647503242923234,47,632⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,34,8,10,1,1,2954767886000965,42179404852,3099608613752112,47,676⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,39,8,10,1,1,3340403689007877,45798791217,3492620280481079,47,713⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,42,8,10,1,1,3578879294745724,47970423036,3735521404452159,47,735⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,44,8,10,1,1,3740818821134449,49418177582,3900411276329706,47,749⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,52,8,10,1,1,4412224085462283,55209195766,4583617922612828,47,808⟩,
 ⟨[s12,s13,s1,s2,s3,s4],4,19,8,10,1,1,2438697369288749,37177104947,2593053090865101,54,566⟩,
 ⟨[s12,s13,s1,s2,s3,s4],4,25,8,10,1,1,2920641594153448,41520368585,3083873920673474,54,610⟩,
 ⟨[s12,s13,s1,s2,s3,s4],4,33,8,10,1,1,3598262970775062,47311386769,3773330770553320,54,669⟩
]
theorem nBatch_50_ok : nBatch_50.all NormalEntry.ok = true := by decide +kernel
def nBatch_51 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s3,s4],4,36,8,10,1,1,3862405779676718,49483018588,4041911881926813,54,691⟩,
 ⟨[s12,s13,s1,s2,s5,s3,s4],4,37,8,10,1,1,3936096409377548,50206895861,4117081945784922,54,698⟩,
 ⟨[s12,s13,s1,s2,s6,s3,s4],4,38,8,10,1,1,4022739760187875,50930773134,4205204730752528,54,705⟩,
 ⟨[s12,s13,s1,s2,s6,s3,s4],4,43,8,10,1,1,4478250108869713,54550159499,4668112250220761,54,742⟩,
 ⟨[s12,s13,s1,s2,s7,s3,s4],4,50,8,10,1,1,5013998387515998,59617300410,5214216567967999,54,793⟩,
 ⟨[s12,s13,s1,s2,s3,s4],5,12,8,10,1,1,2368780166293763,37965823226,2544392603870456,62,515⟩,
 ⟨[s12,s13,s1,s2,s3,s4],5,24,8,10,1,1,3448995011170716,46652350502,3642411795589173,62,603⟩,
 ⟨[s12,s13,s1,s2,s3,s4],5,34,8,10,1,1,4416671455830710,53891123232,4624925195950637,62,676⟩,
 ⟨[s12,s13,s1,s2,s8,s3,s4],5,42,8,10,1,1,5197181188696695,59682141416,5417304493377798,62,735⟩,
 ⟨[s12,s13,s1,s2,s3,s4],6,24,8,10,1,1,4059134822849281,52508209692,4284215499323448,69,603⟩,
 ⟨[s12,s13,s1,s2,s3,s4],7,4,8,10,1,1,2436700881097884,43886523422,2663601081710101,76,456⟩,
 ⟨[s0,s13,s1,s2],2,15,8,10,1,2,457208231238842,6279704550,510102906182889,57,1159⟩,
 ⟨[s0,s13,s1,s2],2,24,8,10,1,2,634117384023351,7567696080,695872824392014,57,1250⟩,
 ⟨[s0,s13,s1,s2],3,15,8,10,1,2,683170899603539,8346230550,755192862025270,67,1159⟩,
 ⟨[s0,s13,s1,s2],3,19,8,10,1,2,779011141484673,8918671230,854988267524372,67,1199⟩,
 ⟨[s0,s13,s1,s2],4,14,8,10,1,2,881218643082062,10269646380,971374840664117,77,1149⟩,
 ⟨[s0,s13,s1,s2],4,15,8,10,1,2,909133704845445,10412756550,1000282954744860,77,1159⟩,
 ⟨[s0,s13,s1,s2],5,9,8,10,1,2,942126054388342,11620621530,1046418709384073,87,1098⟩,
 ⟨[s0,s13,s1,s2],6,8,8,10,1,2,1104324836483274,13544037360,1226717635336385,98,1088⟩,
 ⟨[s0,s13,s1,s2],2,30,8,10,1,2,758405000716506,8426357100,826067618034913,57,1311⟩,
 ⟨[s0,s13,s1,s2],2,35,8,10,1,2,867914285407716,9141907950,940499550184243,57,1362⟩,
 ⟨[s0,s13,s1,s2],2,41,8,10,1,2,1008858528371830,10000568970,1087350970098101,57,1423⟩,
 ⟨[s0,s13,s1,s2],3,23,8,10,1,2,877117171072182,9491111910,957049460729849,67,1240⟩,
 ⟨[s0,s13,s1,s2],3,25,8,10,1,2,927015949711043,9777332250,1008925821177694,67,1261⟩,
 ⟨[s0,s13,s1,s2],3,26,8,10,1,2,952176756123546,9920442420,1035075418494689,67,1271⟩,
 ⟨[s0,s13,s1,s2],3,27,8,10,1,2,977478519933706,10063552590,1061365973209341,67,1281⟩,
 ⟨[s0,s13,s1,s2],3,28,8,10,1,2,1002921241141521,10206662760,1087797485321648,67,1291⟩,
 ⟨[s0,s13,s1,s2],3,34,8,10,1,2,1159725915638893,11065323780,1250534905245972,67,1352⟩,
 ⟨[s0,s13,s1,s2],3,39,8,10,1,2,1300619725490735,11780874630,1396372669620274,67,1403⟩,
 ⟨[s0,s13,s1,s2],3,42,8,10,1,2,1387211921422782,12210205140,1485931238265797,67,1433⟩,
 ⟨[s0,s13,s1,s2],3,44,8,10,1,2,1445796643346693,12496425480,1546493541998692,67,1454⟩,
 ⟨[s0,s13,s1,s2],4,19,8,10,1,2,1023601683075977,10985197230,1118723142244832,77,1199⟩
]
theorem nBatch_51_ok : nBatch_51.all NormalEntry.ok = true := by decide +kernel
def nBatch_52 : List NormalEntry := [
 ⟨[s0,s13,s1,s2],4,25,8,10,1,2,1199552406588280,11843858250,1300632179661295,77,1261⟩,
 ⟨[s0,s13,s1,s2],4,33,8,10,1,2,1442046915625071,12988739610,1551071107236966,77,1342⟩,
 ⟨[s0,s13,s1,s2],4,36,8,10,1,2,1540162222233958,13418070120,1652165570797933,77,1372⟩,
 ⟨[s0,s13,s1,s2],4,37,8,10,1,2,1573286013901390,13561180290,1686282414782725,77,1383⟩,
 ⟨[s0,s13,s1,s2],4,43,8,10,1,2,1775626677185091,14419841310,1894581391970586,77,1444⟩,
 ⟨[s0,s13,s1,s2,s7],4,50,6,10,0,1,2485718268466262,19967522400,2611628895383177,77,1429⟩,
 ⟨[s0,s13,s1,s2],5,12,8,10,1,2,1038008452438946,12049952040,1145293048625361,87,1128⟩,
 ⟨[s0,s13,s1,s2],5,24,8,10,1,2,1437753786302013,13767274080,1557006147251164,87,1250⟩,
 ⟨[s0,s13,s1,s2],5,34,8,10,1,2,1789131307678654,15198375780,1918356805930085,87,1352⟩,
 ⟨[s0,s13,s1,s2],7,4,8,10,1,2,1136882326905602,15038122680,1274349237122465,108,1047⟩,
 ⟨[s0,s13,s1,s2],6,25,8,10,1,2,1744625686965169,15976910250,1884045263250912,98,1261⟩,
 ⟨[s0,s13,s1,s2,s4],2,15,8,10,1,2,853600999688295,13894426863,906503289354655,40,537⟩,
 ⟨[s0,s13,s1,s2,s4],2,24,8,10,1,2,1270564976570483,17986395636,1332330835638702,40,603⟩,
 ⟨[s0,s13,s1,s2,s4],3,15,8,10,1,2,1232726294976203,17431666317,1304757342833701,47,537⟩,
 ⟨[s0,s13,s1,s2,s4],3,19,8,10,1,2,1455119143919433,19250319105,1531106601607007,47,566⟩,
 ⟨[s0,s13,s1,s2,s4],4,14,8,10,1,2,1547333137542738,20514242574,1637499579720987,54,530⟩,
 ⟨[s0,s13,s1,s2,s4],4,15,8,10,1,2,1611851727141319,20968905771,1703011533189955,54,537⟩,
 ⟨[s0,s13,s1,s2,s4],5,9,8,10,1,2,1548593123013218,21778166043,1652895935553462,62,493⟩,
 ⟨[s0,s13,s1,s2,s4],6,8,8,10,1,2,1782325056740103,24860742300,1904729172298154,69,486⟩,
 ⟨[s0,s13,s1,s2,s4],2,30,8,10,1,2,1571933705565898,20714374818,1639608610902023,40,647⟩,
 ⟨[s0,s13,s1,s2,s4],2,35,8,10,1,2,1839426646282398,22987690803,1912025756841778,40,683⟩,
 ⟨[s0,s13,s1,s2,s4],2,41,8,10,1,2,2182450581902001,25715669985,2260958738729287,40,727⟩,
 ⟨[s0,s13,s1,s2,s4],3,23,8,10,1,2,1685838056641096,21068971893,1765781924158746,47,595⟩,
 ⟨[s0,s13,s1,s2,s4],3,25,8,10,1,2,1804315911202465,21978298287,1886237983635153,47,610⟩,
 ⟨[s0,s13,s1,s2,s4],3,26,8,10,1,2,1864334375751093,22432961484,1947245550641300,47,617⟩,
 ⟨[s0,s13,s1,s2,s4],3,27,8,10,1,2,1924872564708830,22887624681,2008772842056556,47,625⟩,
 ⟨[s0,s13,s1,s2,s4],3,28,8,10,1,2,1985930478075675,23342287878,2070819857880920,47,632⟩,
 ⟨[s0,s13,s1,s2,s4],3,34,8,10,1,2,2364380544831204,26070267060,2455204539381563,47,676⟩,
 ⟨[s0,s13,s1,s2,s4],3,39,8,10,1,2,2700394904316832,28343583045,2796164411154786,47,713⟩,
 ⟨[s0,s13,s1,s2,s4],3,42,8,10,1,2,2908604664468086,29707572636,3007341478678597,47,735⟩,
 ⟨[s0,s13,s1,s2,s4],3,44,8,10,1,2,3050161551953910,30616899030,3150876571079459,47,749⟩,
 ⟨[s0,s13,s1,s2,s4],4,19,8,10,1,2,1876521553155112,22787558559,1971654814685296,54,566⟩
]
theorem nBatch_52_ok : nBatch_52.all NormalEntry.ok = true := by decide +kernel
def nBatch_53 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s4],4,25,8,10,1,2,2289138100599685,25515537741,2390231545352191,54,610⟩,
 ⟨[s0,s13,s1,s2,s4],4,33,8,10,1,2,2868397890446392,29152843317,2977438246161994,54,669⟩,
 ⟨[s0,s13,s1,s2,s4],4,36,8,10,1,2,3099049881672924,30516832908,3211070328999687,54,691⟩,
 ⟨[s0,s13,s1,s2,s5,s4],4,37,8,10,1,2,3161570799790075,30971496105,3274584610987225,54,698⟩,
 ⟨[s0,s13,s1,s2,s6,s4],4,38,8,10,1,2,3237003357920302,31426159302,3351010532987839,54,705⟩,
 ⟨[s0,s13,s1,s2,s6,s4],4,43,8,10,1,2,3635843516579660,33699475287,3754817510999132,54,742⟩,
 ⟨[s0,s13,s1,s2,s7,s4],4,50,6,10,0,1,4101689022361792,36882117666,4227616563873973,54,793⟩,
 ⟨[s0,s13,s1,s2,s4],5,12,8,10,1,2,1767477823823760,23142155634,1874773512213769,62,515⟩,
 ⟨[s0,s13,s1,s2,s4],5,24,8,10,1,2,2693321628795844,28598113998,2812588820584913,62,603⟩,
 ⟨[s0,s13,s1,s2,s11,s4],5,34,8,10,1,2,3524778981362311,33144745968,3654022425983930,62,676⟩,
 ⟨[s0,s13,s1,s2,s8,s4],5,42,8,10,1,2,4205474661264309,36782051544,4342699108151968,62,735⟩,
 ⟨[s0,s13,s1,s2,s4],6,25,8,10,1,2,3258782846016541,32590016649,3398219035408683,69,610⟩,
 ⟨[s0,s13,s1,s2,s4],7,4,8,10,1,2,1721783669078751,26579328966,1859262120501900,76,456⟩,
 ⟨[s0,s13,s1,s2,s3],2,15,8,10,1,2,853600999688295,13894426863,906503289354655,40,537⟩,
 ⟨[s0,s13,s1,s2,s3],2,24,8,10,1,2,1270564976570483,17986395636,1332330835638702,40,603⟩,
 ⟨[s0,s13,s1,s2,s3],3,15,8,10,1,2,1232726294976203,17431666317,1304757342833701,47,537⟩,
 ⟨[s0,s13,s1,s2,s3],3,19,8,10,1,2,1455119143919433,19250319105,1531106601607007,47,566⟩,
 ⟨[s0,s13,s1,s2,s3],4,14,8,10,1,2,1547333137542738,20514242574,1637499579720987,54,530⟩,
 ⟨[s0,s13,s1,s2,s3],4,15,8,10,1,2,1611851727141319,20968905771,1703011533189955,54,537⟩,
 ⟨[s0,s13,s1,s2,s3],5,9,8,10,1,2,1548593123013218,21778166043,1652895935553462,62,493⟩,
 ⟨[s0,s13,s1,s2,s3],6,8,8,10,1,2,1782325056740103,24860742300,1904729172298154,69,486⟩,
 ⟨[s0,s13,s1,s2,s3],2,30,8,10,1,2,1571933705565898,20714374818,1639608610902023,40,647⟩,
 ⟨[s0,s13,s1,s2,s3],2,35,8,10,1,2,1839426646282398,22987690803,1912025756841778,40,683⟩,
 ⟨[s0,s13,s1,s2,s3],2,41,8,10,1,2,2182450581902001,25715669985,2260958738729287,40,727⟩,
 ⟨[s0,s13,s1,s2,s3],3,23,8,10,1,2,1685838056641096,21068971893,1765781924158746,47,595⟩,
 ⟨[s0,s13,s1,s2,s3],3,25,8,10,1,2,1804315911202465,21978298287,1886237983635153,47,610⟩,
 ⟨[s0,s13,s1,s2,s3],3,26,8,10,1,2,1864334375751093,22432961484,1947245550641300,47,617⟩,
 ⟨[s0,s13,s1,s2,s3],3,27,8,10,1,2,1924872564708830,22887624681,2008772842056556,47,625⟩,
 ⟨[s0,s13,s1,s2,s3],3,28,8,10,1,2,1985930478075675,23342287878,2070819857880920,47,632⟩,
 ⟨[s0,s13,s1,s2,s3],3,34,8,10,1,2,2364380544831204,26070267060,2455204539381563,47,676⟩,
 ⟨[s0,s13,s1,s2,s3],3,39,8,10,1,2,2700394904316832,28343583045,2796164411154786,47,713⟩,
 ⟨[s0,s13,s1,s2,s3],3,42,8,10,1,2,2908604664468086,29707572636,3007341478678597,47,735⟩
]
theorem nBatch_53_ok : nBatch_53.all NormalEntry.ok = true := by decide +kernel
def nBatch_54 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s3],3,44,8,10,1,2,3050161551953910,30616899030,3150876571079459,47,749⟩,
 ⟨[s0,s13,s1,s2,s3],4,19,8,10,1,2,1876521553155112,22787558559,1971654814685296,54,566⟩,
 ⟨[s0,s13,s1,s2,s3],4,25,8,10,1,2,2289138100599685,25515537741,2390231545352191,54,610⟩,
 ⟨[s0,s13,s1,s2,s3],4,33,8,10,1,2,2868397890446392,29152843317,2977438246161994,54,669⟩,
 ⟨[s0,s13,s1,s2,s3],4,36,8,10,1,2,3099049881672924,30516832908,3211070328999687,54,691⟩,
 ⟨[s0,s13,s1,s2,s5,s3],4,37,8,10,1,2,3161570799790075,30971496105,3274584610987225,54,698⟩,
 ⟨[s0,s13,s1,s2,s6,s3],4,38,8,10,1,2,3237003357920302,31426159302,3351010532987839,54,705⟩,
 ⟨[s0,s13,s1,s2,s6,s3],4,43,8,10,1,2,3635843516579660,33699475287,3754817510999132,54,742⟩,
 ⟨[s0,s13,s1,s2,s7,s3],4,50,6,10,0,1,4101689022361792,36882117666,4227616563873973,54,793⟩,
 ⟨[s0,s13,s1,s2,s3],5,12,8,10,1,2,1767477823823760,23142155634,1874773512213769,62,515⟩,
 ⟨[s0,s13,s1,s2,s3],5,24,8,10,1,2,2693321628795844,28598113998,2812588820584913,62,603⟩,
 ⟨[s0,s13,s1,s2,s3],5,34,8,10,1,2,3524778981362311,33144745968,3654022425983930,62,676⟩,
 ⟨[s0,s13,s1,s2,s8,s3],5,42,8,10,1,2,4205474661264309,36782051544,4342699108151968,62,735⟩,
 ⟨[s0,s13,s1,s2,s3],6,25,8,10,1,2,3258782846016541,32590016649,3398219035408683,69,610⟩,
 ⟨[s0,s13,s1,s2,s3],7,4,8,10,1,2,1721783669078751,26579328966,1859262120501900,76,456⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,15,8,10,1,2,853600999688295,13894426863,906503289354655,40,537⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,24,8,10,1,2,1270564976570483,17986395636,1332330835638702,40,603⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,15,8,10,1,2,1232726294976203,17431666317,1304757342833701,47,537⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,19,8,10,1,2,1455119143919433,19250319105,1531106601607007,47,566⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,14,8,10,1,2,1547333137542738,20514242574,1637499579720987,54,530⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,15,8,10,1,2,1611851727141319,20968905771,1703011533189955,54,537⟩,
 ⟨[s0,s13,s1,s2,s3,s4],5,9,8,10,1,2,1548593123013218,21778166043,1652895935553462,62,493⟩,
 ⟨[s0,s13,s1,s2,s3,s4],6,8,8,10,1,2,1782325056740103,24860742300,1904729172298154,69,486⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,30,8,10,1,2,1571933705565898,20714374818,1639608610902023,40,647⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,35,8,10,1,2,1839426646282398,22987690803,1912025756841778,40,683⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,41,8,10,1,2,2182450581902001,25715669985,2260958738729287,40,727⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,23,8,10,1,2,1685838056641096,21068971893,1765781924158746,47,595⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,25,8,10,1,2,1804315911202465,21978298287,1886237983635153,47,610⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,26,8,10,1,2,1864334375751093,22432961484,1947245550641300,47,617⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,27,8,10,1,2,1924872564708830,22887624681,2008772842056556,47,625⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,28,8,10,1,2,1985930478075675,23342287878,2070819857880920,47,632⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,34,8,10,1,2,2364380544831204,26070267060,2455204539381563,47,676⟩
]
theorem nBatch_54_ok : nBatch_54.all NormalEntry.ok = true := by decide +kernel
def nBatch_55 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s3,s4],3,39,8,10,1,2,2700394904316832,28343583045,2796164411154786,47,713⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,42,8,10,1,2,2908604664468086,29707572636,3007341478678597,47,735⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,44,8,10,1,2,3050161551953910,30616899030,3150876571079459,47,749⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,19,8,10,1,2,1876521553155112,22787558559,1971654814685296,54,566⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,25,8,10,1,2,2289138100599685,25515537741,2390231545352191,54,610⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,33,8,10,1,2,2868397890446392,29152843317,2977438246161994,54,669⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,36,8,10,1,2,3099049881672924,30516832908,3211070328999687,54,691⟩,
 ⟨[s0,s13,s1,s2,s5,s3,s4],4,37,8,10,1,2,3161570799790075,30971496105,3274584610987225,54,698⟩,
 ⟨[s0,s13,s1,s2,s6,s3,s4],4,38,8,10,1,2,3237003357920302,31426159302,3351010532987839,54,705⟩,
 ⟨[s0,s13,s1,s2,s6,s3,s4],4,43,8,10,1,2,3635843516579660,33699475287,3754817510999132,54,742⟩,
 ⟨[s0,s13,s1,s2,s7,s3,s4],4,50,6,10,0,1,4101689022361792,36882117666,4227616563873973,54,793⟩,
 ⟨[s0,s13,s1,s2,s3,s4],5,12,8,10,1,2,1767477823823760,23142155634,1874773512213769,62,515⟩,
 ⟨[s0,s13,s1,s2,s3,s4],5,24,8,10,1,2,2693321628795844,28598113998,2812588820584913,62,603⟩,
 ⟨[s0,s13,s1,s2,s3,s4],5,34,8,10,1,2,3524778981362311,33144745968,3654022425983930,62,676⟩,
 ⟨[s0,s13,s1,s2,s8,s3,s4],5,42,8,10,1,2,4205474661264309,36782051544,4342699108151968,62,735⟩,
 ⟨[s0,s13,s1,s2,s3,s4],6,25,8,10,1,2,3258782846016541,32590016649,3398219035408683,69,610⟩,
 ⟨[s0,s13,s1,s2,s3,s4],7,4,8,10,1,2,1721783669078751,26579328966,1859262120501900,76,456⟩,
 ⟨[s9,s10,s13,s1,s2],2,15,8,10,1,1,521330542335467,7539297000,584758558803730,57,1159⟩,
 ⟨[s9,s10,s13,s1,s2],2,24,8,10,1,1,713061624397431,9058027200,786827216604788,57,1250⟩,
 ⟨[s9,s10,s13,s1,s2],3,15,8,10,1,1,777180866063121,10043337000,863772165509081,67,1159⟩,
 ⟨[s9,s10,s13,s1,s2],3,19,8,10,1,1,879916048942671,10718328200,971118872146367,67,1199⟩,
 ⟨[s9,s10,s13,s1,s2],4,14,8,10,1,1,1003275251263291,12378629200,1111872691334646,77,1149⟩,
 ⟨[s9,s10,s13,s1,s2],4,15,8,10,1,1,1033397388861518,12547377000,1143151971285175,77,1159⟩,
 ⟨[s9,s10,s13,s1,s2],5,9,8,10,1,1,1082146679187568,14038930200,1208096121997902,87,1098⟩,
 ⟨[s9,s10,s13,s1,s2],6,8,8,10,1,1,1270422432954145,16374222400,1418343925086930,98,1088⟩,
 ⟨[s9,s10,s13,s1,s2],2,30,8,10,1,1,848913372565257,10070514000,929570681932010,57,1311⟩,
 ⟨[s9,s10,s13,s1,s2],2,35,8,10,1,1,966577940153142,10914253000,1052978347152725,57,1362⟩,
 ⟨[s9,s10,s13,s1,s2],2,41,8,10,1,1,1113121173266599,11926739800,1206413297425578,57,1423⟩,
 ⟨[s9,s10,s13,s1,s2],2,48,8,10,1,1,1292851710076087,13107974400,1394184170921028,57,1494⟩,
 ⟨[s9,s10,s13,s1,s2],3,23,8,10,1,1,986266574338029,11393319400,1082080921299461,67,1240⟩,
 ⟨[s9,s10,s13,s1,s2],3,25,8,10,1,1,1040413812184650,11730815000,1138533921024950,67,1261⟩,
 ⟨[s9,s10,s13,s1,s2],3,26,8,10,1,1,1067730401273255,11899562800,1167003391052989,67,1271⟩
]
theorem nBatch_55_ok : nBatch_55.all NormalEntry.ok = true := by decide +kernel
def nBatch_56 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2],3,27,8,10,1,1,1095208983009658,12068310600,1195634853728826,67,1281⟩,
 ⟨[s9,s10,s13,s1,s2],3,28,8,10,1,1,1122849557393858,12237058400,1224428309052460,67,1291⟩,
 ⟨[s9,s10,s13,s1,s2],3,34,8,10,1,1,1292094927035071,13249545200,1400590964330277,67,1352⟩,
 ⟨[s9,s10,s13,s1,s2],3,39,8,10,1,1,1437587508682172,14093284200,1551847950674548,67,1403⟩,
 ⟨[s9,s10,s13,s1,s2],3,42,8,10,1,1,1526826985901971,14599527600,1644546070712649,67,1433⟩,
 ⟨[s9,s10,s13,s1,s2],3,44,8,10,1,1,1587493883180315,14937023200,1707518729869861,67,1454⟩,
 ⟨[s9,s10,s13,s1,s2],3,52,8,10,1,1,1837952356224845,16287005600,1967200250429863,67,1535⟩,
 ⟨[s9,s10,s13,s1,s2],4,19,8,10,1,1,1155525631627039,13222368200,1269908783459904,77,1199⟩,
 ⟨[s9,s10,s13,s1,s2],4,25,8,10,1,1,1345529191200118,14234855000,1466855197146795,77,1261⟩,
 ⟨[s9,s10,s13,s1,s2],4,33,8,10,1,1,1607938789745696,15584837400,1738521934510789,77,1342⟩,
 ⟨[s9,s10,s13,s1,s2],4,36,8,10,1,1,1709015296103421,16091080800,1843069867925420,77,1372⟩,
 ⟨[s9,s10,s13,s1,s2],4,37,8,10,1,1,1743031435501807,16259828600,1878243149676108,77,1383⟩,
 ⟨[s9,s10,s13,s1,s2,s7],4,50,8,10,1,1,2657877213204212,23961896000,2808137286304439,77,1429⟩,
 ⟨[s9,s10,s13,s1,s2],5,12,8,10,1,1,1185181944148864,14545173600,1314615598254708,87,1128⟩,
 ⟨[s9,s10,s13,s1,s2],5,24,8,10,1,1,1613654852683984,16570147200,1757025351971868,87,1250⟩,
 ⟨[s9,s10,s13,s1,s2],5,34,8,10,1,1,1990843252607523,18257625200,2145827789547107,87,1352⟩,
 ⟨[s9,s10,s13,s1,s2],7,5,8,10,1,1,1363065182580064,18372019000,1530610348027752,108,1057⟩,
 ⟨[s9,s10,s13,s1,s2],7,7,8,10,1,1,1449166403213277,18709514600,1619051421842777,108,1077⟩,
 ⟨[s9,s10,s13,s1,s2],6,24,8,10,1,1,1913852973731197,19074187200,2080425108712590,98,1250⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,15,8,10,1,1,917723310784920,16716411880,981160504368063,40,537⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,24,8,10,1,1,1349509216944563,21602908816,1423287354033536,40,603⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,15,8,10,1,1,1326736261435785,21002537040,1413338520081785,47,537⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,19,8,10,1,1,1556024051377432,23174313456,1647239330566384,47,566⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,14,8,10,1,1,1669389745723967,24745718096,1777999552884218,54,530⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,15,8,10,1,1,1736115411157392,25288662200,1845882734866249,54,537⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,9,8,10,1,1,1688613747812445,26317122736,1814575468815315,62,493⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,8,8,10,1,1,1948422653210975,30060303792,2096357831425152,69,486⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,30,8,10,1,1,1662442077414649,24860573440,1743114176840842,40,647⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,35,8,10,1,1,1938090301027824,27575293960,2024507369068367,40,683⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,41,8,10,1,1,2286713226796770,30832958584,2380024257174533,40,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,48,8,10,1,1,2719437365805825,34633567312,2820791352243678,40,779⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,23,8,10,1,1,1794987459906943,25346089872,1890815759638847,47,595⟩
]
theorem nBatch_56_ok : nBatch_56.all NormalEntry.ok = true := by decide +kernel
def nBatch_57 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s4],3,25,8,10,1,1,1917713773676071,26431978080,2015848583679451,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,26,8,10,1,1,1979888020900802,26974922184,2079176086039920,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,27,8,10,1,1,2042603027784782,27517866288,2143044348059638,47,625⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,28,8,10,1,1,2105858794328013,28060810392,2207453369738607,47,632⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,34,8,10,1,1,2496749556227382,31318475016,2605263662452404,47,676⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,39,8,10,1,1,2837362687508269,34033195536,2951643069411981,47,713⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,42,8,10,1,1,3048219728947275,35662027848,3165959876258201,47,735⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,44,8,10,1,1,3191858791787533,36747916056,3311905449369935,47,749⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,52,8,10,1,1,3789356757100936,41091468888,3918629455769242,47,808⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,19,8,10,1,1,2008445501706174,27460438616,2122842891609455,54,566⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,25,8,10,1,1,2435114885211523,30718103240,2556457374406440,54,610⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,33,8,10,1,1,3034289764567018,35061656072,3164892386150783,54,669⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,36,8,10,1,1,3267902955542387,36690488384,3401978126771970,54,691⟩,
 ⟨[s9,s10,s13,s1,s2,s5,s4],4,37,8,10,1,1,3331316221390492,37233432488,3466548909168681,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s4],4,38,8,10,1,1,3407631789121342,37776376592,3544021993448137,54,705⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s4],4,43,8,10,1,1,3810802405437478,40491097112,3952980192507303,54,742⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s4],4,50,8,10,1,1,4273847967099742,44291705840,4424128370009809,54,793⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,12,8,10,1,1,1914651315533678,27945955048,2044098370420970,62,515⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,24,8,10,1,1,2869222695177815,34461284296,3012611085602795,62,603⟩,
 ⟨[s9,s10,s13,s1,s2,s11,s4],5,34,8,10,1,1,3726490926291181,39890725336,3881497096330901,62,676⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s4],5,42,8,10,1,1,4413994131321028,44234278168,4578294525052540,62,735⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,24,8,10,1,1,3375794232873928,38747409456,3542386041077577,69,603⟩,
 ⟨[s9,s10,s13,s1,s2,s4],7,5,8,10,1,1,1998710819916990,32717596640,2166270330942318,76,464⟩,
 ⟨[s9,s10,s13,s1,s2,s4],7,7,8,10,1,1,2187254213214556,33803484848,2357154325814304,76,478⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,15,8,10,1,1,917723310784920,16716411880,981160504368063,40,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,24,8,10,1,1,1349509216944563,21602908816,1423287354033536,40,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,15,8,10,1,1,1326736261435785,21002537040,1413338520081785,47,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,19,8,10,1,1,1556024051377432,23174313456,1647239330566384,47,566⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,14,8,10,1,1,1669389745723967,24745718096,1777999552884218,54,530⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,15,8,10,1,1,1736115411157392,25288662200,1845882734866249,54,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,9,8,10,1,1,1688613747812445,26317122736,1814575468815315,62,493⟩,
 ⟨[s9,s10,s13,s1,s2,s3],6,8,8,10,1,1,1948422653210975,30060303792,2096357831425152,69,486⟩
]
theorem nBatch_57_ok : nBatch_57.all NormalEntry.ok = true := by decide +kernel
def nBatch_58 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s3],2,30,8,10,1,1,1662442077414649,24860573440,1743114176840842,40,647⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,35,8,10,1,1,1938090301027824,27575293960,2024507369068367,40,683⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,41,8,10,1,1,2286713226796770,30832958584,2380024257174533,40,727⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,48,8,10,1,1,2719437365805825,34633567312,2820791352243678,40,779⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,23,8,10,1,1,1794987459906943,25346089872,1890815759638847,47,595⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,25,8,10,1,1,1917713773676071,26431978080,2015848583679451,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,26,8,10,1,1,1979888020900802,26974922184,2079176086039920,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,27,8,10,1,1,2042603027784782,27517866288,2143044348059638,47,625⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,28,8,10,1,1,2105858794328013,28060810392,2207453369738607,47,632⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,34,8,10,1,1,2496749556227382,31318475016,2605263662452404,47,676⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,39,8,10,1,1,2837362687508269,34033195536,2951643069411981,47,713⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,42,8,10,1,1,3048219728947275,35662027848,3165959876258201,47,735⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,44,8,10,1,1,3191858791787533,36747916056,3311905449369935,47,749⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,52,8,10,1,1,3789356757100936,41091468888,3918629455769242,47,808⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,19,8,10,1,1,2008445501706174,27460438616,2122842891609455,54,566⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,25,8,10,1,1,2435114885211523,30718103240,2556457374406440,54,610⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,33,8,10,1,1,3034289764567018,35061656072,3164892386150783,54,669⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,36,8,10,1,1,3267902955542387,36690488384,3401978126771970,54,691⟩,
 ⟨[s9,s10,s13,s1,s2,s5,s3],4,37,8,10,1,1,3331316221390492,37233432488,3466548909168681,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s3],4,38,8,10,1,1,3407631789121342,37776376592,3544021993448137,54,705⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s3],4,43,8,10,1,1,3810802405437478,40491097112,3952980192507303,54,742⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s3],4,50,8,10,1,1,4273847967099742,44291705840,4424128370009809,54,793⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,12,8,10,1,1,1914651315533678,27945955048,2044098370420970,62,515⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,24,8,10,1,1,2869222695177815,34461284296,3012611085602795,62,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,34,8,10,1,1,3726490926291181,39890725336,3881497096330901,62,676⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s3],5,42,8,10,1,1,4413994131321028,44234278168,4578294525052540,62,735⟩,
 ⟨[s9,s10,s13,s1,s2,s3],6,24,8,10,1,1,3375794232873928,38747409456,3542386041077577,69,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3],7,5,8,10,1,1,1998710819916990,32717596640,2166270330942318,76,464⟩,
 ⟨[s9,s10,s13,s1,s2,s3],7,7,8,10,1,1,2187254213214556,33803484848,2357154325814304,76,478⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,15,8,10,1,1,917723310784920,16716411880,981160504368063,40,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,24,8,10,1,1,1349509216944563,21602908816,1423287354033536,40,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,15,8,10,1,1,1326736261435785,21002537040,1413338520081785,47,537⟩
]
theorem nBatch_58_ok : nBatch_58.all NormalEntry.ok = true := by decide +kernel
def nBatch_59 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,19,8,10,1,1,1556024051377432,23174313456,1647239330566384,47,566⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,14,8,10,1,1,1669389745723967,24745718096,1777999552884218,54,530⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,15,8,10,1,1,1736115411157392,25288662200,1845882734866249,54,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],5,9,8,10,1,1,1688613747812445,26317122736,1814575468815315,62,493⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],6,8,8,10,1,1,1948422653210975,30060303792,2096357831425152,69,486⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,30,8,10,1,1,1662442077414649,24860573440,1743114176840842,40,647⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,35,8,10,1,1,1938090301027824,27575293960,2024507369068367,40,683⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,41,8,10,1,1,2286713226796770,30832958584,2380024257174533,40,727⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,48,8,10,1,1,2719437365805825,34633567312,2820791352243678,40,779⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,23,8,10,1,1,1794987459906943,25346089872,1890815759638847,47,595⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,25,8,10,1,1,1917713773676071,26431978080,2015848583679451,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,26,8,10,1,1,1979888020900802,26974922184,2079176086039920,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,27,8,10,1,1,2042603027784782,27517866288,2143044348059638,47,625⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,28,8,10,1,1,2105858794328013,28060810392,2207453369738607,47,632⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,34,8,10,1,1,2496749556227382,31318475016,2605263662452404,47,676⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,39,8,10,1,1,2837362687508269,34033195536,2951643069411981,47,713⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,42,8,10,1,1,3048219728947275,35662027848,3165959876258201,47,735⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,44,8,10,1,1,3191858791787533,36747916056,3311905449369935,47,749⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,52,8,10,1,1,3789356757100936,41091468888,3918629455769242,47,808⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,19,8,10,1,1,2008445501706174,27460438616,2122842891609455,54,566⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,25,8,10,1,1,2435114885211523,30718103240,2556457374406440,54,610⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,33,8,10,1,1,3034289764567018,35061656072,3164892386150783,54,669⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,36,8,10,1,1,3267902955542387,36690488384,3401978126771970,54,691⟩,
 ⟨[s9,s10,s13,s1,s2,s5,s3,s4],4,37,8,10,1,1,3331316221390492,37233432488,3466548909168681,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s3,s4],4,38,8,10,1,1,3407631789121342,37776376592,3544021993448137,54,705⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s3,s4],4,43,8,10,1,1,3810802405437478,40491097112,3952980192507303,54,742⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s3,s4],4,50,8,10,1,1,4273847967099742,44291705840,4424128370009809,54,793⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],5,12,8,10,1,1,1914651315533678,27945955048,2044098370420970,62,515⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],5,24,8,10,1,1,2869222695177815,34461284296,3012611085602795,62,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],5,34,8,10,1,1,3726490926291181,39890725336,3881497096330901,62,676⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s3,s4],5,42,8,10,1,1,4413994131321028,44234278168,4578294525052540,62,735⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],6,24,8,10,1,1,3375794232873928,38747409456,3542386041077577,69,603⟩
]
theorem nBatch_59_ok : nBatch_59.all NormalEntry.ok = true := by decide +kernel
def nBatch_60 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s3,s4],7,5,8,10,1,1,1998710819916990,32717596640,2166270330942318,76,464⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],7,7,8,10,1,1,2187254213214556,33803484848,2357154325814304,76,478⟩,
 ⟨[s0,s14],6,6,8,10,0,1,4030008678336064,13327917876,4150398397003839,226,3084⟩,
 ⟨[s9,s10],2,14,6,10,1,2,981968291091757,7370549200,1044247688033454,217,4159⟩,
 ⟨[s9,s10],3,10,8,10,1,2,1313014093661468,9199598000,1393840988410258,256,4003⟩,
 ⟨[s9,s10],4,9,8,10,1,2,1745957409861800,11534890200,1848769138171645,295,3964⟩,
 ⟨[s9,s10],5,7,8,10,1,2,2085133153976367,13701434600,2208759789256361,334,3886⟩,
 ⟨[s9,s10,s14],6,6,8,10,1,2,2348143070000995,16121669040,2493733316719944,226,3084⟩,
 ⟨[s0,s10],2,14,8,10,1,2,914098907203203,6136594380,966009052655626,217,4159⟩,
 ⟨[s0,s10],3,10,8,10,1,2,1225854000135909,7630679700,1292932008035180,256,4003⟩,
 ⟨[s0,s10],4,9,8,10,1,2,1633857827016914,9554095530,1719048763012169,295,3964⟩,
 ⟨[s0,s10],5,7,8,10,1,2,1952082031551216,11334401190,2054380059086491,334,3886⟩,
 ⟨[s0,s10,s14],6,6,8,10,1,2,2192061143901657,13327917876,2312450862569432,226,3084⟩,
 ⟨[s12,s13],2,14,8,10,1,1,879144132821574,9923402300,962848205159569,119,2411⟩,
 ⟨[s12,s13],3,10,8,10,1,1,1162806066535151,12464174500,1272230306244634,140,2327⟩,
 ⟨[s12,s13],4,9,8,10,1,1,1532213688857322,15665200050,1671760795728717,161,2306⟩,
 ⟨[s12,s13],5,7,8,10,1,1,1828204703669085,18646141150,1996382963099332,182,2263⟩,
 ⟨[s12,s13],6,6,8,10,1,1,2161647201753383,21847166700,2359927021281202,203,2242⟩,
 ⟨[s0,s13],2,14,8,10,1,2,617883876110710,6136594380,669794021563133,119,2411⟩,
 ⟨[s0,s13],3,10,8,10,1,2,819767396951418,7630679700,886845404850689,140,2327⟩,
 ⟨[s0,s13],4,9,8,10,1,2,1085958135622237,9554095530,1171149071617492,161,2306⟩,
 ⟨[s0,s13],5,7,8,10,1,2,1293940371095932,11334401190,1396238398631207,182,2263⟩,
 ⟨[s0,s13],6,6,8,10,1,2,1527233148689125,13257817020,1647622797256044,203,2242⟩,
 ⟨[s9,s10,s13],2,14,8,10,1,1,679657275490249,7370549200,741936672431946,119,2411⟩,
 ⟨[s9,s10,s13],3,10,8,10,1,1,903352750876500,9199598000,984179645625290,140,2327⟩,
 ⟨[s9,s10,s13],4,9,8,10,1,1,1196143510147403,11534890200,1298955238457248,161,2306⟩,
 ⟨[s9,s10,s13],5,7,8,10,1,1,1427929799968641,13701434600,1551556435248635,182,2263⟩,
 ⟨[s9,s10,s13],6,6,8,10,1,1,1686585936872859,16036726800,1832176098649568,203,2242⟩,
 ⟨[s0,s10,s13],2,14,8,10,1,2,609591005575813,6136594380,661501151028236,119,2411⟩,
 ⟨[s0,s10,s13],3,10,8,10,1,2,812256373243663,7630679700,879334381142934,140,2327⟩,
 ⟨[s0,s10,s13],4,9,8,10,1,2,1077769424570820,9554095530,1162960360566075,161,2306⟩,
 ⟨[s0,s10,s13],5,7,8,10,1,2,1286460091859778,11334401190,1388758119395053,182,2263⟩
]
theorem nBatch_60_ok : nBatch_60.all NormalEntry.ok = true := by decide +kernel
def nBatch_61 : List NormalEntry := [
 ⟨[s0,s10,s13],6,6,8,10,1,2,1519868952473906,13257817020,1640258601040825,203,2242⟩,
 ⟨[s15,s1],2,14,8,10,1,1,1859422772440334,18258236360,2013376048089974,73,1481⟩,
 ⟨[s15,s1],3,10,8,10,1,1,2406615194163700,22919553400,2607746971470570,86,1428⟩,
 ⟨[s15,s1],4,9,8,10,1,1,3126142623517656,28799361660,3382582766100322,100,1414⟩,
 ⟨[s15,s1],5,7,8,10,1,1,3711496883921260,34273006180,4020511289233948,113,1388⟩,
 ⟨[s15,s1],6,6,8,10,1,1,4361946647494990,40152814440,4726248111019134,126,1375⟩,
 ⟨[s0,s1],2,14,8,10,0,1,534897961201978,6136594380,586808106654401,73,1481⟩,
 ⟨[s0,s1],3,10,1,1,0,1,698162311437413,7630679700,765240319336684,86,1428⟩,
 ⟨[s0,s1],4,9,1,1,0,1,925687376644857,9554095530,1010878312640112,100,1414⟩,
 ⟨[s0,s1],5,7,1,1,0,1,1095446377614930,11334401190,1197744405150205,113,1388⟩,
 ⟨[s0,s1],6,6,1,1,0,1,1289717770879328,13257817020,1410107419446247,126,1375⟩,
 ⟨[s9,s10,s1],2,14,8,10,1,2,549902691920730,7370549200,612182088862427,73,1481⟩,
 ⟨[s9,s10,s1],3,10,8,10,1,2,722224536531269,9199598000,803051431280059,86,1428⟩,
 ⟨[s9,s10,s1],4,9,8,10,1,2,950288982608607,11534890200,1053100710918452,100,1414⟩,
 ⟨[s9,s10,s1],5,7,1,1,1,2,1129095501355507,13701434600,1252722136635501,113,1388⟩,
 ⟨[s9,s10,s1],6,6,1,1,1,2,1326871290117107,16036726800,1472461451893816,126,1375⟩,
 ⟨[s0,s10,s1],2,14,8,10,1,2,479943309484879,6136594380,531853454937302,73,1481⟩,
 ⟨[s0,s10,s1],3,10,8,10,1,2,632447924192304,7630679700,699525932091575,86,1428⟩,
 ⟨[s0,s10,s1],4,9,8,10,1,2,834892806116584,9554095530,920083742111839,100,1414⟩,
 ⟨[s0,s10,s1],5,7,1,1,1,2,992853518173691,11334401190,1095151545708966,113,1388⟩,
 ⟨[s0,s10,s1],6,6,1,1,1,2,1167569520023485,13257817020,1287959168590404,126,1375⟩,
 ⟨[s12,s13,s1],2,14,8,10,1,1,735451868776692,9923402300,819155941114687,73,1481⟩,
 ⟨[s12,s13,s1],3,10,8,10,1,1,962993172621842,12464174500,1072417412331325,86,1428⟩,
 ⟨[s12,s13,s1],4,9,8,10,1,1,1261397710284352,15665200050,1400944817155747,100,1414⟩,
 ⟨[s12,s13,s1],5,7,8,10,1,1,1500796681804188,18646141150,1668974941234435,113,1388⟩,
 ⟨[s12,s13,s1],6,6,8,10,1,1,1770035347757634,21847166700,1968315167285453,126,1375⟩,
 ⟨[s0,s13,s1],2,14,8,10,1,2,471984208138404,6136594380,523894353590827,73,1481⟩,
 ⟨[s0,s13,s1],3,10,8,10,1,2,617150281446105,7630679700,684228289345376,86,1428⟩,
 ⟨[s0,s13,s1],4,9,8,10,1,2,811591614350310,9554095530,896782550345565,100,1414⟩,
 ⟨[s0,s13,s1],5,7,8,10,1,2,962382777428934,11334401190,1064680804964209,113,1388⟩,
 ⟨[s0,s13,s1],6,6,8,10,1,2,1132451819671413,13257817020,1252841468238332,126,1375⟩,
 ⟨[s9,s10,s13,s1],2,14,8,10,1,1,534477648087383,7370549200,596757045029080,73,1481⟩
]
theorem nBatch_61_ok : nBatch_61.all NormalEntry.ok = true := by decide +kernel
def nBatch_62 : List NormalEntry := [
 ⟨[s9,s10,s13,s1],3,10,8,10,1,1,701647979811088,9199598000,782474874559878,86,1428⟩,
 ⟨[s9,s10,s13,s1],4,9,8,10,1,1,922931366313565,11534890200,1025743094623410,100,1414⟩,
 ⟨[s9,s10,s13,s1],5,7,8,10,1,1,1097740998965613,13701434600,1221367634245607,113,1388⟩,
 ⟨[s9,s10,s13,s1],6,6,8,10,1,1,1293405177097428,16036726800,1438995338874137,126,1375⟩,
 ⟨[s0,s10,s13,s1],2,14,8,10,1,2,463691337603507,6136594380,515601483055930,73,1481⟩,
 ⟨[s0,s10,s13,s1],3,10,8,10,1,2,609639257738350,7630679700,676717265637621,86,1428⟩,
 ⟨[s0,s10,s13,s1],4,9,8,10,1,2,803402903298894,9554095530,888593839294149,100,1414⟩,
 ⟨[s0,s10,s13,s1],5,7,8,10,1,2,954902498192779,11334401190,1057200525728054,113,1388⟩,
 ⟨[s0,s10,s13,s1],6,6,8,10,1,2,1125087623456193,13257817020,1245477272023112,126,1375⟩,
 ⟨[s0,s10,s13,s1,s4],2,14,8,10,1,2,942120918671740,13439763666,994038367293449,40,530⟩,
 ⟨[s0,s10,s13,s1,s4],3,10,8,10,1,2,1124601077541782,15158350332,1191686613111685,47,500⟩,
 ⟨[s0,s10,s13,s1,s4],4,9,8,10,1,2,1432923818636540,18240926589,1518123441462854,54,493⟩,
 ⟨[s0,s10,s13,s1,s4],5,7,8,10,1,2,1632838039843163,20868839649,1735145601816897,62,478⟩,
 ⟨[s0,s10,s13,s1,s4],6,6,8,10,1,2,1880904250425632,23951415906,2001304592591437,69,471⟩,
 ⟨[s0,s10,s13,s1,s3],2,14,8,10,1,2,942120918671740,13439763666,994038367293449,40,530⟩,
 ⟨[s0,s10,s13,s1,s3],3,10,8,10,1,2,1124601077541782,15158350332,1191686613111685,47,500⟩,
 ⟨[s0,s10,s13,s1,s3],4,9,8,10,1,2,1432923818636540,18240926589,1518123441462854,54,493⟩,
 ⟨[s0,s10,s13,s1,s3],5,7,8,10,1,2,1632838039843163,20868839649,1735145601816897,62,478⟩,
 ⟨[s0,s10,s13,s1,s3],6,6,8,10,1,2,1880904250425632,23951415906,2001304592591437,69,471⟩,
 ⟨[s16,s2],2,14,8,10,1,1,14868420398836710,54771102260,15330118288488514,57,1149⟩,
 ⟨[s16,s2],3,10,8,10,1,1,19046022737674990,68721961900,19648902401939326,67,1108⟩,
 ⟨[s16,s2],4,9,8,10,1,1,24598232859854571,86336828310,25366752080725853,77,1098⟩,
 ⟨[s16,s2],5,7,8,10,1,1,29120806818884859,102730359130,30046788854358697,87,1077⟩,
 ⟨[s16,s2],6,6,8,10,1,1,34157507137166676,120345225540,35249107422183120,98,1067⟩,
 ⟨[s0,s2],2,14,6,10,0,1,1012869636923883,6136594380,1064779782376306,57,1149⟩,
 ⟨[s0,s2],3,10,6,10,0,1,1287010764802187,7630679700,1354088772701458,67,1108⟩,
 ⟨[s0,s2],4,9,8,10,0,1,1687380005895997,9554095530,1772570941891252,77,1098⟩,
 ⟨[s0,s2],5,7,8,10,0,1,1973445438346144,11334401190,2075743465881419,87,1077⟩,
 ⟨[s0,s2],6,6,8,10,0,1,2308703231445424,13257817020,2429092880012343,98,1067⟩,
 ⟨[s9,s10,s2],2,14,6,10,1,2,667993870136591,7370549200,730273267078288,57,1149⟩,
 ⟨[s9,s10,s2],3,10,8,10,1,2,858750203443884,9199598000,939577098192674,67,1108⟩,
 ⟨[s9,s10,s2],4,9,8,10,1,2,1123439336768857,11534890200,1226251065078702,77,1098⟩
]
theorem nBatch_62_ok : nBatch_62.all NormalEntry.ok = true := by decide +kernel
def nBatch_63 : List NormalEntry := [
 ⟨[s9,s10,s2],5,7,8,10,1,2,1323496730978548,13701434600,1447123366258542,87,1077⟩,
 ⟨[s9,s10,s2],6,6,8,10,1,2,1552200780325774,16036726800,1697790942102483,98,1067⟩,
 ⟨[s0,s10,s2],2,14,8,10,1,2,600124486248037,6136594380,652034631700460,57,1149⟩,
 ⟨[s0,s10,s2],3,10,8,10,1,2,771590109918324,7630679700,838668117817595,67,1108⟩,
 ⟨[s0,s10,s2],4,9,8,10,1,2,1011339753923970,9554095530,1096530689919225,77,1098⟩,
 ⟨[s0,s10,s2],5,7,8,10,1,2,1190445608553398,11334401190,1292743636088673,87,1077⟩,
 ⟨[s0,s10,s2],6,6,8,10,1,2,1396118854226436,13257817020,1516508502793355,98,1067⟩,
 ⟨[s12,s13,s2],2,14,8,10,1,1,751798012868845,9923402300,835502085206840,57,1149⟩,
 ⟨[s12,s13,s2],3,10,8,10,1,1,975487193844565,12464174500,1084911433554048,67,1108⟩,
 ⟨[s12,s13,s2],4,9,8,10,1,1,1274068732735402,15665200050,1413615839606797,77,1098⟩,
 ⟨[s12,s13,s2],5,7,8,10,1,1,1511653808759473,18646141150,1679832068189720,87,1077⟩,
 ⟨[s12,s13,s2],6,6,8,10,1,1,1780984165898562,21847166700,1979263985426381,98,1067⟩,
 ⟨[s0,s13,s2],2,14,8,10,1,2,490537756157981,6136594380,542447901610404,57,1149⟩,
 ⟨[s0,s13,s2],3,10,8,10,1,2,632448524260832,7630679700,699526532160103,67,1108⟩,
 ⟨[s0,s13,s2],4,9,8,10,1,2,827813179500317,9554095530,913004115495572,77,1098⟩,
 ⟨[s0,s13,s2],5,7,8,10,1,2,976166265375471,11334401190,1078464292910746,87,1077⟩,
 ⟨[s0,s13,s2],6,6,8,10,1,2,1145333669284948,13257817020,1265723317851867,98,1067⟩,
 ⟨[s9,s10,s13,s2],2,14,8,10,1,1,552311155537520,7370549200,614590552479217,57,1149⟩,
 ⟨[s9,s10,s13,s2],3,10,8,10,1,1,716033878185914,9199598000,796860772934704,67,1108⟩,
 ⟨[s9,s10,s13,s2],4,9,8,10,1,1,937998554025484,11534890200,1040810282335329,77,1098⟩,
 ⟨[s9,s10,s13,s2],5,7,8,10,1,1,1110155694248179,13701434600,1233782329528173,87,1077⟩,
 ⟨[s9,s10,s13,s2],6,6,8,10,1,1,1304686457468682,16036726800,1450276619245391,98,1067⟩,
 ⟨[s0,s10,s13,s2],2,14,8,10,1,2,482244885623084,6136594380,534155031075507,57,1149⟩,
 ⟨[s0,s10,s13,s2],3,10,8,10,1,2,624937500553077,7630679700,692015508452348,67,1108⟩,
 ⟨[s0,s10,s13,s2],4,9,8,10,1,2,819624468448901,9554095530,904815404444156,77,1098⟩,
 ⟨[s0,s10,s13,s2],5,7,8,10,1,2,968685986139316,11334401190,1070984013674591,87,1077⟩,
 ⟨[s0,s10,s13,s2],6,6,8,10,1,2,1137969473069728,13257817020,1258359121636647,98,1067⟩,
 ⟨[s0,s10,s13,s2,s3],2,14,8,10,1,2,853858742804060,13439763666,905776191425769,40,530⟩,
 ⟨[s0,s10,s13,s2,s3],3,10,8,10,1,2,1024824413915777,15158350332,1091909949485680,47,500⟩,
 ⟨[s0,s10,s13,s2,s3],4,9,8,10,1,2,1308402767438453,18240926589,1393602390264767,54,493⟩,
 ⟨[s0,s10,s13,s2,s3],5,7,8,10,1,2,1495045286565720,20868839649,1597352848539454,62,478⟩,
 ⟨[s0,s10,s13,s2,s3],6,6,8,10,1,2,1724794911638919,23951415906,1845195253804724,69,471⟩
]
theorem nBatch_63_ok : nBatch_63.all NormalEntry.ok = true := by decide +kernel
def nBatch_64 : List NormalEntry := [
 ⟨[s15,s1,s2],2,14,8,10,1,1,1826164699691713,18258236360,1980117975341353,57,1149⟩,
 ⟨[s15,s1,s2],3,10,8,10,1,1,2357604422247217,22919553400,2558736199554087,67,1108⟩,
 ⟨[s15,s1,s2],4,9,8,10,1,1,3058543885876578,28799361660,3314984028459244,77,1098⟩,
 ⟨[s15,s1,s2],5,7,8,10,1,1,3628307247103607,34273006180,3937321652416295,87,1077⟩,
 ⟨[s15,s1,s2],6,6,8,10,1,1,4261994941965342,40152814440,4626296405489486,98,1067⟩,
 ⟨[s0,s1,s2],2,14,8,10,0,1,501370175667482,6136594380,553280321119905,57,1149⟩,
 ⟨[s0,s1,s2],3,10,1,1,0,1,648855440046809,7630679700,715933447946080,67,1108⟩,
 ⟨[s0,s1,s2],4,9,1,1,0,1,857748639076230,9554095530,942939575071485,77,1098⟩,
 ⟨[s0,s1,s2],5,7,1,1,0,1,1011937871285456,11334401190,1114235898820731,87,1077⟩,
 ⟨[s0,s1,s2],6,6,1,1,0,1,1189443741598664,13257817020,1309833390165583,98,1067⟩,
 ⟨[s9,s10,s1,s2],2,14,8,10,1,2,516374906386235,7370549200,578654303327932,57,1149⟩,
 ⟨[s9,s10,s1,s2],3,10,8,10,1,2,672917665140665,9199598000,753744559889455,67,1108⟩,
 ⟨[s9,s10,s1,s2],4,9,8,10,1,2,882350245039981,11534890200,985161973349826,77,1098⟩,
 ⟨[s9,s10,s1,s2],5,7,1,1,1,2,1045586995026033,13701434600,1169213630306027,87,1077⟩,
 ⟨[s9,s10,s1,s2],6,6,1,1,1,2,1226597260836443,16036726800,1372187422613152,98,1067⟩,
 ⟨[s0,s10,s1,s2],2,14,8,10,1,2,446415523950383,6136594380,498325669402806,57,1149⟩,
 ⟨[s0,s10,s1,s2],3,10,8,10,1,2,583141052801701,7630679700,650219060700972,67,1108⟩,
 ⟨[s0,s10,s1,s2],4,9,8,10,1,2,766954068547957,9554095530,852145004543212,77,1098⟩,
 ⟨[s0,s10,s1,s2],5,7,1,1,1,2,909345011844218,11334401190,1011643039379493,87,1077⟩,
 ⟨[s0,s10,s1,s2],6,6,1,1,1,2,1067295490742821,13257817020,1187685139309740,98,1067⟩,
 ⟨[s0,s10,s1,s2,s3],2,14,8,10,1,2,818029381131359,13439763666,869946829753068,40,530⟩,
 ⟨[s0,s10,s1,s2,s3],3,10,8,10,1,2,983027966164400,15158350332,1050113501734303,47,500⟩,
 ⟨[s0,s10,s1,s2,s3],4,9,8,10,1,2,1255732367537509,18240926589,1340931990363823,54,493⟩,
 ⟨[s0,s10,s1,s2,s3],5,7,1,1,1,2,1435704312270621,20868839649,1538011874244355,62,478⟩,
 ⟨[s0,s10,s1,s2,s3],6,6,1,1,1,2,1654120929312013,23951415906,1774521271477818,69,471⟩,
 ⟨[s12,s13,s1,s2],2,14,8,10,1,1,701924083242196,9923402300,785628155580191,57,1149⟩,
 ⟨[s12,s13,s1,s2],3,10,8,10,1,1,913686301231238,12464174500,1023110540940721,67,1108⟩,
 ⟨[s12,s13,s1,s2],4,9,8,10,1,1,1193458972715726,15665200050,1333006079587121,77,1098⟩,
 ⟨[s12,s13,s1,s2],5,7,8,10,1,1,1417607044986535,18646141150,1585785304416782,87,1077⟩,
 ⟨[s12,s13,s1,s2],6,6,8,10,1,1,1670083642227985,21847166700,1868363461755804,98,1067⟩,
 ⟨[s0,s13,s1,s2],2,14,8,10,1,2,438456422603908,6136594380,490366568056331,57,1149⟩,
 ⟨[s0,s13,s1,s2],3,10,8,10,1,2,567843410055502,7630679700,634921417954773,67,1108⟩
]
theorem nBatch_64_ok : nBatch_64.all NormalEntry.ok = true := by decide +kernel
def nBatch_65 : List NormalEntry := [
 ⟨[s0,s13,s1,s2],4,9,8,10,1,2,743652876781684,9554095530,828843812776939,77,1098⟩,
 ⟨[s0,s13,s1,s2],5,7,8,10,1,2,878874271099460,11334401190,981172298634735,87,1077⟩,
 ⟨[s0,s13,s1,s2],6,6,8,10,1,2,1032177790390749,13257817020,1152567438957668,98,1067⟩,
 ⟨[s0,s13,s1,s2,s3],2,14,8,10,1,2,810070279784884,13439763666,861987728406593,40,530⟩,
 ⟨[s0,s13,s1,s2,s3],3,10,8,10,1,2,967730323418201,15158350332,1034815858988104,47,500⟩,
 ⟨[s0,s13,s1,s2,s3],4,9,8,10,1,2,1232431175771236,18240926589,1317630798597550,54,493⟩,
 ⟨[s0,s13,s1,s2,s3],5,7,8,10,1,2,1405233571525863,20868839649,1507541133499597,62,478⟩,
 ⟨[s0,s13,s1,s2,s3],6,6,8,10,1,2,1619003228959940,23951415906,1739403571125745,69,471⟩,
 ⟨[s9,s10,s13,s1,s2],2,14,8,10,1,1,500949862552887,7370549200,563229259494584,57,1149⟩,
 ⟨[s9,s10,s13,s1,s2],3,10,8,10,1,1,652341108420485,9199598000,733168003169275,67,1108⟩,
 ⟨[s9,s10,s13,s1,s2],4,9,8,10,1,1,854992628744939,11534890200,957804357054784,77,1098⟩,
 ⟨[s9,s10,s13,s1,s2],5,7,8,10,1,1,1014232492636140,13701434600,1137859127916134,87,1077⟩,
 ⟨[s9,s10,s13,s1,s2],6,6,8,10,1,1,1193131147816764,16036726800,1338721309593473,98,1067⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,14,8,10,1,1,872563719733864,16173467776,934851919594137,40,530⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,10,8,10,1,1,1052228021783184,18287816520,1133064004750494,47,500⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,9,8,10,1,1,1343770927734491,22030997576,1446593152151712,54,493⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,7,8,10,1,1,1540591793062543,25231234528,1664229958142465,62,478⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,6,8,10,1,1,1779956586385955,28974415584,1925559685851448,69,471⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,14,8,10,1,1,872563719733864,16173467776,934851919594137,40,530⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,10,8,10,1,1,1052228021783184,18287816520,1133064004750494,47,500⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,9,8,10,1,1,1343770927734491,22030997576,1446593152151712,54,493⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,7,8,10,1,1,1540591793062543,25231234528,1664229958142465,62,478⟩,
 ⟨[s9,s10,s13,s1,s2,s3],6,6,8,10,1,1,1779956586385955,28974415584,1925559685851448,69,471⟩,
 ⟨[s0,s17,s18,s19,s20,s21,s22],4,14,6,10,0,1,14372378322509992,45412972164,14462569663417831,267,6706⟩,
 ⟨[s0,s23,s24,s25,s26,s27,s28],4,15,6,10,0,1,10346741314433040,36574836480,10437916726412385,267,5356⟩,
 ⟨[s0,s29,s30,s31,s32,s33,s34,s35],5,9,1,1,0,1,4479451715908439,32537780505,4583765288063145,196,2405⟩,
 ⟨[s36,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,4111035067460053,54746928296,4281512237905383,207,1477⟩,
 ⟨[s0,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,0,1,3755311376342145,39341875644,3877729973033540,207,1477⟩,
 ⟨[s45,s46,s47,s48,s49,s50],2,41,6,10,1,4,14271373688683783,63648955156,14636399651540166,345,4861⟩,
 ⟨[s0,s46,s47,s48,s49,s50,s51],2,41,6,10,0,1,10376065345880510,28361219022,10454576148256833,316,4561⟩,
 ⟨[s0,s14],2,44,6,10,0,1,4406394621263952,10943972424,4487841165538039,130,3990⟩,
 ⟨[s52,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,3111490601541751,21042234867,3252837140463285,131,1885⟩
]
theorem nBatch_65_ok : nBatch_65.all NormalEntry.ok = true := by decide +kernel
def nBatch_66 : List NormalEntry := [
 ⟨[s0,s53,s54,s55,s56,s57,s58],2,51,6,10,0,1,2712810570269442,17473280202,2801154348521485,131,1885⟩,
 ⟨[s52,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,5243401333912029,35583266104,5384762413864800,120,1736⟩,
 ⟨[s0,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,0,1,4844721302639720,34014503250,4933081622114811,120,1736⟩,
 ⟨[s61,s62,s63,s64,s65,s66,s67],2,54,6,10,1,4,2992110102510241,17177504100,3103716637671023,131,1910⟩,
 ⟨[s0,s62,s63,s64,s65,s66,s67],2,54,6,10,0,1,2885145569554004,18257999508,2976443291669715,131,1910⟩,
 ⟨[s61,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,4,5204970485816850,28433056410,5316588276529942,120,1753⟩,
 ⟨[s0,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,0,1,5098005952860613,34711501374,5189320128478190,120,1753⟩,
 ⟨[s0,s70],3,27,6,10,0,1,4927931262805340,10588906440,5011819241434825,659,11646⟩,
 ⟨[s0,s71,s72,s73],3,28,6,10,0,1,11090820997750612,20288964402,11175707324232381,632,11064⟩,
 ⟨[s0,s74,s75,s76,s77],3,30,6,10,0,1,26015534738854539,45031735080,26102423103695630,544,7798⟩,
 ⟨[s0,s78,s79,s80,s81,s82,s83],3,31,6,10,0,1,12188150087873215,33378651774,12276015447425322,373,5077⟩,
 ⟨[s0,s84,s85,s86,s87,s88],3,32,6,10,0,1,6742679756038473,16677324864,6831517062057992,363,4461⟩,
 ⟨[s89,s84,s85,s86,s87,s88,s90],3,32,6,10,1,4,14934857296998832,95762955882,15258236625173000,363,4376⟩,
 ⟨[s91,s92,s93,s94,s95,s96],3,34,6,10,1,4,9635953875947652,47146252440,9942430699432706,308,3924⟩,
 ⟨[s91,s92,s93,s94,s95,s96,s97],3,34,6,10,1,4,11981679124923265,74560714182,12288183362870061,308,3771⟩,
 ⟨[s0,s92,s93,s94,s95,s96,s97],3,34,6,10,0,1,7775285811219434,25240304448,7866108975807181,308,3771⟩,
 ⟨[s98,s99,s100,s101,s102,s103,s104],3,39,6,10,1,4,8584831047741222,47551922802,8834951091606043,261,3148⟩,
 ⟨[s0,s99,s100,s101,s102,s103,s104],3,39,6,10,0,1,6182576148497468,21582763119,6278338894515496,261,3148⟩,
 ⟨[s0,s99,s100,s101,s102,s103,s104,s105],3,39,6,10,0,1,8952597474631349,36135913590,9048374773799848,242,3015⟩,
 ⟨[s106,s107,s108,s109,s110,s111],3,42,6,10,1,2,3572648301746381,24377087280,3759092446563236,165,2095⟩,
 ⟨[s0,s107,s108,s109,s110,s111],3,42,6,10,0,1,2614213064695588,14572432224,2712934743765687,165,2095⟩,
 ⟨[s106,s107,s108,s109,s110,s111,s112],3,42,6,10,1,2,4058485210140829,27187185480,4244932165055884,155,2029⟩,
 ⟨[s0,s107,s108,s109,s110,s111,s112],3,42,6,10,0,1,3100049973090035,17185648284,3198774265376194,155,2029⟩,
 ⟨[s113,s114,s115,s116,s117,s118,s119],3,44,6,10,1,2,3219185996050525,21514391580,3365303658833028,155,1818⟩,
 ⟨[s0,s114,s115,s116,s117,s118,s119],3,44,6,10,0,1,2798978423599190,17708794488,2899680534620197,155,1818⟩,
 ⟨[s113,s114,s115,s116,s117,s118,s119,s120,s121],3,44,6,10,1,2,5514980117364330,39683911617,5661115949666870,141,1691⟩,
 ⟨[s0,s114,s115,s116,s117,s118,s119,s120,s121],3,44,6,10,0,1,5094772544912995,35206403310,5195492153542824,141,1691⟩,
 ⟨[s122,s123,s124,s125,s126,s127],3,48,6,10,1,2,2984234110843529,19764556584,3135344399672704,165,1958⟩,
 ⟨[s122,s123,s124,s125,s126,s127,s128],3,48,6,10,1,2,3425707594722814,22057703544,3576820176698949,155,1852⟩,
 ⟨[s0,s123,s124,s125,s126,s127,s128],3,48,6,10,0,1,3019432249998053,18755086896,3124089998488756,155,1852⟩,
 ⟨[s122,s123,s124,s125,s126,s127,s128,s129,s130],3,48,6,10,1,2,5807435656109976,38186847357,5958564367229924,141,1709⟩,
 ⟨[s0,s123,s124,s125,s126,s127,s128,s129,s130],3,48,6,10,0,1,5401160311385214,35932112082,5505835236901103,141,1709⟩
]
theorem nBatch_66_ok : nBatch_66.all NormalEntry.ok = true := by decide +kernel
def nBatch_67 : List NormalEntry := [
 ⟨[s131,s132,s133,s134,s135,s136],3,52,6,10,0,1,2829518127683775,16052182520,2950355888496228,165,1986⟩,
 ⟨[s131,s132,s133,s134,s135,s136,s137],3,52,6,10,0,1,3308730992200131,18061203820,3429570762033884,155,1876⟩,
 ⟨[s0,s132,s133,s134,s135,s136,s137],3,52,6,10,0,1,3233423307947496,19801379304,3342036693907895,155,1876⟩,
 ⟨[s131,s132,s133,s134,s135,s136,s137,s138,s139],3,52,6,10,0,1,5741863452755788,29690708830,5862714852094551,141,1722⟩,
 ⟨[s0,s132,s133,s134,s135,s136,s137,s138,s139],3,52,6,10,0,1,5666555768503154,36400381740,5775185753465989,141,1722⟩,
 ⟨[s0,s140,s141,s142,s143,s144,s145,s146],4,19,6,10,0,1,16668851133282304,62925654231,16764024532908160,237,5096⟩,
 ⟨[s147,s148,s149,s150,s151,s152],4,25,8,10,1,2,11639963336366452,74159645172,12026389971780273,267,4576⟩,
 ⟨[s0,s148,s149,s150,s151,s152,s153],4,25,6,10,0,1,9094502298504089,33176103678,9195603403822532,237,4474⟩,
 ⟨[s154,s155,s156,s157,s158,s159],4,30,8,10,1,2,6990589073440127,39109745250,7264381346477062,264,3307⟩,
 ⟨[s0,s155,s156,s157,s158,s159],4,30,6,10,0,1,4437486901168342,15366663900,4543534743082957,264,3307⟩,
 ⟨[s0,s155,s156,s157,s158,s159,s160],4,30,6,10,0,1,6083364275103096,23641299054,6189420391652865,237,3138⟩,
 ⟨[s161,s162,s163,s164,s165,s166],4,33,6,10,1,4,4366296534636136,28634776104,4579152912818697,190,2470⟩,
 ⟨[s0,s162,s163,s164,s165,s166],4,33,6,10,0,1,3067318142431426,14844775176,3176344190078887,190,2470⟩,
 ⟨[s0,s162,s163,s164,s165,s166,s167],4,33,6,10,0,1,3848328977614196,18355661586,3957358536148067,179,2401⟩,
 ⟨[s161,s162,s163,s164,s165,s166],4,36,6,10,1,4,4693704314886202,29867981568,4913273651590254,190,2546⟩,
 ⟨[s0,s162,s163,s164,s165,s166],4,36,6,10,0,1,3315023653551476,15442836192,3427029026881523,190,2546⟩,
 ⟨[s161,s162,s163,s164,s165,s166],4,37,6,10,1,4,4804252210551347,30279050056,5026059200095896,190,2572⟩,
 ⟨[s168,s169,s170,s171,s172,s173,s174],4,43,6,10,1,2,3843363315230987,24101008020,4009646439639223,179,1868⟩,
 ⟨[s0,s169,s170,s171,s172,s173,s174],4,43,6,10,0,1,3322898704054878,19513747386,3441858512746449,179,1868⟩,
 ⟨[s168,s169,s170,s171,s172,s173,s174,s175],4,43,6,10,1,2,4800450318865467,28280319060,4966737622584743,173,1808⟩,
 ⟨[s0,s169,s170,s171,s172,s173,s174,s175],4,43,6,10,0,1,4279985707689358,24062180058,4398950064813601,173,1808⟩,
 ⟨[s176,s177,s178,s179,s180,s181,s182],4,50,6,10,0,1,3697478954450597,19714211100,3831443398233245,179,1869⟩,
 ⟨[s0,s177,s178,s179,s180,s181,s182],4,50,6,10,0,1,3619094353485813,21344759100,3745006357639428,179,1869⟩,
 ⟨[s176,s177,s178,s179,s180,s181,s182,s183,s184],4,50,6,10,0,1,6458387009411227,33298702542,6592365037685317,163,1718⟩,
 ⟨[s0,s177,s178,s179,s180,s181,s182,s183,s184],4,50,6,10,0,1,6380002408446443,38962931202,6505932030772160,163,1718⟩,
 ⟨[s0,s29,s30,s31,s32,s33,s34,s35],5,12,1,1,0,1,5071158633492797,34172443530,5178465352170702,196,2474⟩,
 ⟨[s185,s186,s187,s188,s189,s190],5,16,8,10,1,2,3918956946199711,30266367384,4166509248631994,216,2408⟩,
 ⟨[s0,s186,s187,s188,s189,s190,s191,s192],5,16,8,10,0,1,4749311262643913,31520568510,4860604011927030,196,2236⟩,
 ⟨[s185,s186,s187,s188,s189,s190],5,24,8,10,1,2,4826370533326342,33412383576,5087119316180201,216,2611⟩,
 ⟨[s0,s186,s187,s188,s189,s190],5,24,8,10,0,1,3240755702499211,15117118128,3360009413292410,216,2611⟩,
 ⟨[s0,s186,s187,s188,s189,s190,s191],5,24,8,10,0,1,4263050950119369,20929974750,4382310473769190,203,2489⟩,
 ⟨[s193,s194,s195,s196,s197,s198,s199],5,29,6,10,1,4,3759583913599815,25792016688,3940135939306252,203,1890⟩
]
theorem nBatch_67_ok : nBatch_67.all NormalEntry.ok = true := by decide +kernel
def nBatch_68 : List NormalEntry := [
 ⟨[s0,s194,s195,s196,s197,s198,s199],5,29,8,10,0,1,3180509971374410,17918249958,3304752336399729,203,1890⟩,
 ⟨[s0,s194,s195,s196,s197,s198,s199,s200],5,29,8,10,0,1,4407406491104293,26585419131,4531657523298785,196,1832⟩,
 ⟨[s201,s202,s203,s204,s205,s206,s207],5,34,6,10,1,4,3538702582988648,22830796172,3697433213556741,203,1782⟩,
 ⟨[s0,s202,s203,s204,s205,s206,s207],5,34,6,10,0,1,3221379299809811,19226115468,3350608825800930,203,1782⟩,
 ⟨[s201,s202,s203,s204,s205,s206,s207,s208],5,34,6,10,1,4,4579031167664740,29210212156,4737768177648817,196,1724⟩,
 ⟨[s0,s202,s203,s204,s205,s206,s207,s208],5,34,6,10,0,1,4261707884485904,24861183372,4390943045544927,196,1724⟩,
 ⟨[s209,s210,s211,s212,s213,s214,s215],5,42,6,10,0,1,3776168647798288,21529385682,3925175563484279,203,1806⟩,
 ⟨[s0,s210,s211,s212,s213,s214,s215],5,42,6,10,0,1,3627763387291914,21318700284,3764972370828313,203,1806⟩,
 ⟨[s0,s216,s217,s8],5,42,6,10,0,1,6146359160642950,19516689612,6283566342168677,119,1461⟩,
 ⟨[s218,s219,s220,s221,s222,s223,s224],6,24,8,10,1,2,3910195473718283,25456843320,4100309774648449,227,1903⟩,
 ⟨[s0,s219,s220,s221,s222,s223,s224],6,24,8,10,0,1,3414908303323386,18676910448,3553329147576401,227,1903⟩,
 ⟨[s225,s226,s227,s228,s229,s230],2,68,6,10,0,1,3406756880899954,17787989552,3539044663235328,140,2346⟩,
 ⟨[s0,s226,s227,s228,s229,s230],2,68,6,10,0,1,3247760984078621,17689101696,3352839546636876,140,2346⟩,
 ⟨[s225,s226,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,0,1,7281472627149670,32110629704,7413774732125196,120,2026⟩,
 ⟨[s0,s226,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,0,1,7122476730328337,41678723952,7227579282508848,120,2026⟩,
 ⟨[s0,s234,s235,s236,s237,s238],3,66,6,10,0,1,3634055845929964,19356920352,3756509856551919,165,2297⟩,
 ⟨[s0,s234,s235,s236,s237,s238,s239,s240,s241],3,66,6,10,0,1,7728696989977298,42975619848,7851174619298749,141,1984⟩,
 ⟨[s242,s243,s244,s245,s246,s247],4,62,6,10,0,1,4009523331234078,18596623376,4152981085297174,190,2196⟩,
 ⟨[s242,s243,s244,s245,s246,s247,s248],4,62,6,10,0,1,4596674479139698,20694028816,4740134330608234,179,2072⟩,
 ⟨[s0,s243,s244,s245,s246,s247,s248],4,62,6,10,0,1,4564632602652922,24483636324,4702462656170041,179,2072⟩,
 ⟨[s242,s243,s244,s245,s246,s247,s248,s249,s250],4,62,6,10,0,1,7954348202949641,31882002200,8097819242391561,163,1897⟩,
 ⟨[s0,s243,s244,s245,s246,s247,s248,s249,s250],4,62,6,10,0,1,7922306326462865,43154853264,8060155051196924,163,1897⟩,
 ⟨[s0,s251,s252,s253,s254,s255,s256],5,52,6,10,0,1,4241411753809111,23934431304,4388595059277110,203,1892⟩,
 ⟨[s0,s216,s217,s8],5,52,6,10,0,1,7520437480911106,21703370472,7667618555318273,119,1601⟩,
 ⟨[s0,s257,s258,s259,s260,s261,s262],6,33,6,10,0,1,3485526423084588,21031068366,3632962509791855,227,1694⟩,
 ⟨[s0,s257,s258,s259,s260,s261,s262,s263,s264],6,33,6,10,0,1,6399548107378755,42017942511,6547005180960167,207,1565⟩,
 ⟨[s265,s266,s267,s268,s269,s270,s271,s272,s273],7,8,8,10,1,2,3400813170368759,39835075797,3554121111438353,228,1224⟩,
 ⟨[s0,s266,s267,s268,s269,s270,s271,s272,s273],7,8,8,10,1,2,3287767111333709,36872289270,3429278629500338,228,1224⟩,
 ⟨[s0,s14,s4],2,44,6,10,0,1,7722874288558926,27079659576,7804336968520165,40,749⟩,
 ⟨[s0,s14,s4],2,48,6,10,0,1,8504565996013490,28898312364,8589968040153333,40,779⟩,
 ⟨[s0,s14,s4],2,51,6,10,0,1,9107537055063766,30262301955,9195893622337562,40,801⟩,
 ⟨[s0,s4],3,25,6,10,0,1,12422665075976832,21978298287,12504587148409520,47,610⟩
]
theorem nBatch_68_ok : nBatch_68.all NormalEntry.ok = true := by decide +kernel
def nBatch_69 : List NormalEntry := [
 ⟨[s0,s4],3,30,6,10,0,1,14676559026484094,24251614272,14763426611204377,47,647⟩,
 ⟨[s0,s4],3,31,6,10,0,1,15140162063125876,24706277469,15228018750303678,47,654⟩,
 ⟨[s0,s4],3,32,6,10,0,1,15608039901423355,25160940666,15696885691058676,47,661⟩,
 ⟨[s0,s4],3,34,6,10,0,1,16556620824494845,26070267060,16647444819045204,47,676⟩,
 ⟨[s0,s4],3,39,6,10,0,1,19002880953745923,28343583045,19098650460583877,47,713⟩,
 ⟨[s0,s14,s4],3,44,6,10,0,1,10175357048338123,30616899030,10276072067463672,47,749⟩,
 ⟨[s0,s14,s4],3,48,6,10,0,1,11106910747101875,32435551818,11211582176057500,47,779⟩,
 ⟨[s0,s14,s4],5,29,6,10,0,1,10689704138927282,30871429983,10813959457132626,62,639⟩,
 ⟨[s0,s14,s4],2,68,6,10,0,1,12794788784819850,37991576304,12899887649852713,40,925⟩,
 ⟨[s0,s14,s4],3,66,6,10,0,1,15613857674792380,40619489364,15736332947983347,47,910⟩,
 ⟨[s0,s14,s4],4,62,6,10,0,1,17694636889720507,42338076030,17832484797677332,54,881⟩,
 ⟨[s0,s14,s4],5,52,6,10,0,1,17568328880763014,41328683514,17715529580483223,62,808⟩,
 ⟨[s0,s14,s4],6,33,6,10,0,1,13865902557888632,36227322225,14013353840849758,69,669⟩,
 ⟨[s0,s14,s4],7,8,6,10,0,1,7351568314371603,28397981754,7493071358230716,76,486⟩,
 ⟨[s0,s14,s3],2,44,6,10,0,1,7722874288558926,27079659576,7804336968520165,40,749⟩,
 ⟨[s0,s14,s3],2,48,6,10,0,1,8504565996013490,28898312364,8589968040153333,40,779⟩,
 ⟨[s0,s14,s3],2,51,6,10,0,1,9107537055063766,30262301955,9195893622337562,40,801⟩,
 ⟨[s0,s3],3,30,6,10,0,1,14676559026484094,24251614272,14763426611204377,47,647⟩,
 ⟨[s0,s3],3,31,6,10,0,1,15140162063125876,24706277469,15228018750303678,47,654⟩,
 ⟨[s0,s3],3,32,6,10,0,1,15608039901423355,25160940666,15696885691058676,47,661⟩,
 ⟨[s0,s14,s3],3,44,6,10,0,1,10175357048338123,30616899030,10276072067463672,47,749⟩,
 ⟨[s0,s14,s3],3,48,6,10,0,1,11106910747101875,32435551818,11211582176057500,47,779⟩,
 ⟨[s0,s14,s3],5,29,6,10,0,1,10689704138927282,30871429983,10813959457132626,62,639⟩,
 ⟨[s0,s14,s3],2,68,6,10,0,1,12794788784819850,37991576304,12899887649852713,40,925⟩,
 ⟨[s0,s14,s3],3,66,6,10,0,1,15613857674792380,40619489364,15736332947983347,47,910⟩,
 ⟨[s0,s14,s3],4,62,6,10,0,1,17694636889720507,42338076030,17832484797677332,54,881⟩,
 ⟨[s0,s14,s3],5,52,6,10,0,1,17568328880763014,41328683514,17715529580483223,62,808⟩,
 ⟨[s0,s14,s3],6,33,6,10,0,1,13865902557888632,36227322225,14013353840849758,69,669⟩,
 ⟨[s0,s14,s3],7,8,6,10,0,1,7351568314371603,28397981754,7493071358230716,76,486⟩,
 ⟨[s9,s10,s29,s30,s31,s32,s33,s34,s35],5,9,8,10,1,2,4349210249424977,39314321144,4475184967626255,196,2405⟩,
 ⟨[s9,s10,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3865806925740351,47569922352,4013759613573088,207,1477⟩,
 ⟨[s9,s10,s46,s47,s48,s49,s50,s51],2,41,6,10,1,2,7530769761014613,34071515232,7624084029949024,217,4561⟩
]
theorem nBatch_69_ok : nBatch_69.all NormalEntry.ok = true := by decide +kernel
def nBatch_70 : List NormalEntry := [
 ⟨[s9,s10,s14],2,44,6,10,1,2,2317460275636619,13055892960,2414198881285056,130,3990⟩,
 ⟨[s9,s10,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,2779547847446357,20934925080,2884333487578276,131,1885⟩,
 ⟨[s9,s10,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,4911458579816635,40906006976,5016264191030450,120,1736⟩,
 ⟨[s9,s10,s62,s63,s64,s65,s66,s67],2,54,6,10,1,2,2955912753943532,21871798320,3064144683284989,131,1910⟩,
 ⟨[s9,s10,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,2,5168773137250140,41757538464,5277024952331741,120,1753⟩,
 ⟨[s9,s10],3,30,6,10,1,2,2395503404748830,12574554000,2499387918286300,256,4783⟩,
 ⟨[s9,s10],3,31,6,10,1,2,2452616335938432,12743301800,2557653730415336,256,4822⟩,
 ⟨[s9,s10,s84,s85,s86,s87,s88],3,32,6,10,1,2,4691341286381165,20051010304,4797538700758207,256,4461⟩,
 ⟨[s9,s10,s92,s93,s94,s95,s96,s97],3,34,6,10,1,2,6469298358362062,30347051448,6577811493163516,256,3771⟩,
 ⟨[s9,s10,s99,s100,s101,s102,s103,s104],3,39,6,10,1,2,5464868377229475,25951794120,5579140677731771,256,3148⟩,
 ⟨[s9,s10,s99,s100,s101,s102,s103,s104,s105],3,39,6,10,1,2,8220565738496318,43441057104,8334855528261598,242,3015⟩,
 ⟨[s9,s10,s107,s108,s109,s110,s111],3,42,6,10,1,2,2502922144873654,17461872960,2620644092029692,165,2095⟩,
 ⟨[s9,s10,s107,s108,s109,s110,s111,s112],3,42,6,10,1,2,2988759053268101,20628345360,3106484166896539,155,2029⟩,
 ⟨[s9,s10,s114,s115,s116,s117,s118,s119],3,44,6,10,1,2,2878108264378452,21252927520,2998139426972318,155,1818⟩,
 ⟨[s9,s10,s114,s115,s116,s117,s118,s119,s120,s121],3,44,6,10,1,2,5173902385692257,42346966264,5293954642324867,141,1691⟩,
 ⟨[s9,s10,s123,s124,s125,s126,s127,s128],3,48,6,10,1,2,3111572771998359,22502091840,3236216032523081,155,1852⟩,
 ⟨[s9,s10,s14,s274],3,48,6,10,1,2,8663479174473304,39491013984,8788139423920170,116,1593⟩,
 ⟨[s9,s10],4,19,6,10,1,2,2378837802317951,13222368200,2493220954150816,295,4354⟩,
 ⟨[s9,s10],4,25,6,10,1,2,2772228383618603,14234855000,2893554389565280,295,4588⟩,
 ⟨[s9,s10,s155,s156,s157,s158,s159],4,30,6,10,1,2,3870944144425015,18480186000,3998059263725202,264,3307⟩,
 ⟨[s9,s10,s155,s156,s157,s158,s159,s160],4,30,6,10,1,2,5516821518359769,28432967840,5643946590441796,237,3138⟩,
 ⟨[s9,s10,s162,s163,s164,s165,s166],4,33,6,10,1,2,2883108145833587,17833823040,3013693539584320,190,2470⟩,
 ⟨[s9,s10,s162,s163,s164,s165,s166,s167],4,33,6,10,1,2,3664118981016358,22068959400,3794708609903451,179,2401⟩,
 ⟨[s9,s10,s162,s163,s164,s165,s166],4,36,6,10,1,2,3098720727338965,18544519680,3232777752599844,190,2546⟩,
 ⟨[s9,s10,s14,s275],4,36,6,10,1,2,8779115945947777,43291446368,8913197718135344,163,1992⟩,
 ⟨[s9,s10,s169,s170,s171,s172,s173,s174],4,43,6,10,1,2,3410903630450083,23444676440,3553064371099236,179,1868⟩,
 ⟨[s9,s10,s169,s170,s171,s172,s173,s174,s175],4,43,6,10,1,2,4367990634084563,28956079320,4510156886136596,173,1808⟩,
 ⟨[s9,s10,s29,s30,s31,s32,s33,s34,s35],5,12,8,10,1,2,4907250305454848,41257670792,5036710672057884,196,2474⟩,
 ⟨[s9,s10,s186,s187,s188,s189,s190,s191,s192],5,16,8,10,1,2,4661646715443867,38024446376,4795748788891967,196,2236⟩,
 ⟨[s9,s10,s186,s187,s188,s189,s190],5,24,6,10,1,2,3082691008089398,18205773120,3226063143003202,216,2611⟩,
 ⟨[s9,s10,s194,s195,s196,s197,s198,s199],5,29,6,10,1,2,3239953336603697,21576641320,3389135017472551,203,1890⟩,
 ⟨[s9,s10,s194,s195,s196,s197,s198,s199,s200],5,29,6,10,1,2,4466849856333580,32022325848,4616041982886962,196,1832⟩
]
theorem nBatch_70_ok : nBatch_70.all NormalEntry.ok = true := by decide +kernel
def nBatch_71 : List NormalEntry := [
 ⟨[s9,s10,s202,s203,s204,s205,s206,s207],5,34,6,10,1,2,3323125795402145,23138096720,3478115212813249,203,1782⟩,
 ⟨[s9,s10,s202,s203,s204,s205,s206,s207,s208],5,34,6,10,1,2,4363454380078237,29943012272,4518450602404893,196,1724⟩,
 ⟨[s9,s10,s216,s217,s8],5,42,6,10,1,2,4990698545814873,23452902480,5154978158170697,119,1461⟩,
 ⟨[s9,s10,s219,s220,s221,s222,s223,s224],6,24,6,10,1,2,3484500976506104,22519225920,3651076556526217,227,1903⟩,
 ⟨[s9,s10,s226,s227,s228,s229,s230],2,68,6,10,1,2,3296300423153419,21117203840,3420609908803120,140,2346⟩,
 ⟨[s9,s10,s226,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,1,2,7171016169403135,50142041920,7295354679890916,120,2026⟩,
 ⟨[s276,s234,s235,s236,s237,s238],3,64,6,10,0,1,3583406241332266,17982377792,3719772390149545,165,2246⟩,
 ⟨[s276,s234,s235,s236,s237,s238,s239,s240,s241],3,64,6,10,0,1,7470440356791110,31618021408,7606820141252005,141,1941⟩,
 ⟨[s277,s251,s252,s253,s254,s255,s256],5,50,6,10,0,1,4052386619152834,19993967200,4193587221713915,203,1844⟩,
 ⟨[s277,s251,s252,s253,s254,s255,s256,s278,s279],5,50,6,10,0,1,7036307524644450,32180329700,7177520313568031,185,1693⟩,
 ⟨[s9,s10,s216,s217,s8],5,50,6,10,1,2,5846447787635010,25535322000,6020019362549314,119,1573⟩,
 ⟨[s280,s257,s258,s259,s260,s261,s262],6,32,6,10,0,1,3537860254725267,20978347376,3691645793842745,227,1670⟩,
 ⟨[s280,s257,s258,s259,s260,s261,s262,s263,s264],6,32,6,10,0,1,6354187142964437,41214468254,6507992918202793,207,1544⟩,
 ⟨[s9,s10,s14,s4],2,44,6,10,1,2,5633939942931594,32461790896,5730697954477967,40,749⟩,
 ⟨[s9,s10,s14,s4],2,48,6,10,1,2,6205699796744186,34633567312,6307053783182039,40,779⟩,
 ⟨[s9,s10,s14,s4],2,51,6,10,1,2,6646956837314381,36262399624,6751757804920844,40,801⟩,
 ⟨[s9,s10,s4],3,30,6,10,1,2,6257272678391676,29146698600,6361173764073746,47,647⟩,
 ⟨[s9,s10,s4],3,31,6,10,1,2,6450024783679854,29689642704,6555079124497662,47,654⟩,
 ⟨[s9,s10,s4],3,32,6,10,1,2,6644502958054543,30232586808,6750710554008089,47,661⟩,
 ⟨[s9,s10,s14,s4],3,44,6,10,1,2,7357781691856268,36747916056,7477828349438670,47,749⟩,
 ⟨[s9,s10,s14,s4],3,48,6,10,1,2,8035944842681744,38919692472,8160604520807098,47,779⟩,
 ⟨[s9,s10,s4],4,30,6,10,1,2,7847271668950165,33432823760,7974401740888112,54,647⟩,
 ⟨[s9,s10,s6,s4],4,43,6,10,1,2,7105996116505508,40491097112,7248173903575333,54,742⟩,
 ⟨[s9,s10,s7,s4],4,50,6,10,1,2,7559830074442285,44291705840,7710110477352352,54,793⟩,
 ⟨[s9,s10,s4],5,16,6,10,1,2,6012468806933586,30117731464,6146562973666774,62,544⟩,
 ⟨[s9,s10,s11,s4],5,29,6,10,1,2,6528062828770089,37176004816,6677260109002439,62,639⟩,
 ⟨[s9,s10,s11,s4],5,34,6,10,1,2,7420224991762582,39890725336,7575231161802302,62,676⟩,
 ⟨[s9,s10,s8,s4],5,42,6,10,1,2,7771206492422226,44234278168,7935506886153738,62,735⟩,
 ⟨[s9,s10,s14,s4],7,2,8,10,1,2,3811489575792316,31088764328,3975538184456014,76,442⟩,
 ⟨[s9,s10,s14,s4],2,68,6,10,1,2,9348775315053276,45492449392,9473109175948529,40,925⟩,
 ⟨[s9,s10,s14,s4],3,64,6,10,1,2,10938114945481068,47606798136,11081226705778230,47,896⟩,
 ⟨[s9,s10,s7,s4],4,62,6,10,1,2,9602749503045311,50807035088,9766920104538650,54,881⟩
]
theorem nBatch_71_ok : nBatch_71.all NormalEntry.ok = true := by decide +kernel
def nBatch_72 : List NormalEntry := [
 ⟨[s9,s10,s8,s4],5,50,6,10,1,2,9172825438037317,48577831000,9346420055460621,62,793⟩,
 ⟨[s9,s10,s14,s4],6,32,6,10,1,2,9650899252781160,43090962288,9826819375979545,69,661⟩,
 ⟨[s9,s10,s14,s4],7,8,6,10,1,2,5171993482250199,34346428952,5343063895637157,76,486⟩,
 ⟨[s9,s10,s14,s3],2,44,6,10,1,2,5633939942931594,32461790896,5730697954477967,40,749⟩,
 ⟨[s9,s10,s14,s3],2,48,6,10,1,2,6205699796744186,34633567312,6307053783182039,40,779⟩,
 ⟨[s9,s10,s14,s3],2,51,6,10,1,2,6646956837314381,36262399624,6751757804920844,40,801⟩,
 ⟨[s9,s10,s3],3,30,6,10,1,2,6257272678391676,29146698600,6361173764073746,47,647⟩,
 ⟨[s9,s10,s3],3,31,6,10,1,2,6450024783679854,29689642704,6555079124497662,47,654⟩,
 ⟨[s9,s10,s3],3,32,6,10,1,2,6644502958054543,30232586808,6750710554008089,47,661⟩,
 ⟨[s9,s10,s14,s3],3,44,6,10,1,2,7357781691856268,36747916056,7477828349438670,47,749⟩,
 ⟨[s9,s10,s14,s3],3,48,6,10,1,2,8035944842681744,38919692472,8160604520807098,47,779⟩,
 ⟨[s9,s10,s3],4,30,6,10,1,2,7847271668950165,33432823760,7974401740888112,54,647⟩,
 ⟨[s9,s10,s6,s3],4,43,6,10,1,2,7105996116505508,40491097112,7248173903575333,54,742⟩,
 ⟨[s9,s10,s7,s3],4,50,6,10,1,2,7559830074442285,44291705840,7710110477352352,54,793⟩,
 ⟨[s9,s10,s3],5,16,6,10,1,2,6012468806933586,30117731464,6146562973666774,62,544⟩,
 ⟨[s9,s10,s11,s3],5,29,6,10,1,2,6528062828770089,37176004816,6677260109002439,62,639⟩,
 ⟨[s9,s10,s11,s3],5,34,6,10,1,2,7420224991762582,39890725336,7575231161802302,62,676⟩,
 ⟨[s9,s10,s8,s3],5,42,6,10,1,2,7771206492422226,44234278168,7935506886153738,62,735⟩,
 ⟨[s9,s10,s14,s3],7,2,8,10,1,2,3811489575792316,31088764328,3975538184456014,76,442⟩,
 ⟨[s9,s10,s14,s3],2,68,6,10,1,2,9348775315053276,45492449392,9473109175948529,40,925⟩,
 ⟨[s9,s10,s14,s3],3,64,6,10,1,2,10938114945481068,47606798136,11081226705778230,47,896⟩,
 ⟨[s9,s10,s7,s3],4,62,6,10,1,2,9602749503045311,50807035088,9766920104538650,54,881⟩,
 ⟨[s9,s10,s8,s3],5,50,6,10,1,2,9172825438037317,48577831000,9346420055460621,62,793⟩,
 ⟨[s9,s10,s14,s3],6,32,6,10,1,2,9650899252781160,43090962288,9826819375979545,69,661⟩,
 ⟨[s9,s10,s14,s3],7,8,6,10,1,2,5171993482250199,34346428952,5343063895637157,76,486⟩,
 ⟨[s0,s10],2,15,8,10,1,2,953608116010956,6279704550,1006502790955003,217,4198⟩,
 ⟨[s0,s10],2,24,8,10,1,2,1321104655216895,7567696080,1382860095585558,217,4549⟩,
 ⟨[s0,s10],3,15,8,10,1,2,1473141039465195,8346230550,1545163001886926,256,4198⟩,
 ⟨[s0,s10],3,19,8,10,1,2,1675736091805032,8918671230,1751713217844731,256,4354⟩,
 ⟨[s0,s10],4,14,8,10,1,2,1932209508679103,10269646380,2022365706261158,295,4159⟩,
 ⟨[s0,s10],4,15,8,10,1,2,1992674058331506,10412756550,2083823308230921,295,4198⟩,
 ⟨[s0,s10,s29,s30,s31,s32,s33,s34,s35],5,9,8,10,1,2,4209698230964780,32537780505,4314011803119486,196,2405⟩
]
theorem nBatch_72_ok : nBatch_72.all NormalEntry.ok = true := by decide +kernel
def nBatch_73 : List NormalEntry := [
 ⟨[s0,s10,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3700310647393508,39341875644,3822729244084903,207,1477⟩,
 ⟨[s0,s10],2,30,8,10,1,2,1578015909377742,8426357100,1645678526696149,217,4783⟩,
 ⟨[s0,s10],2,35,8,10,1,2,1799389044876306,9141907950,1871974309652833,217,4978⟩,
 ⟨[s0,s10,s46,s47,s48,s49,s50,s51],2,41,8,10,1,2,7397105541592683,28361219022,7475616343969006,217,4561⟩,
 ⟨[s0,s10,s14],2,44,8,10,1,2,2175591369149797,10943972424,2257037913423884,130,3990⟩,
 ⟨[s0,s10,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,2618132810395687,17473280202,2706476588647730,131,1885⟩,
 ⟨[s0,s10,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,4750043542765965,34014503250,4838403862241056,120,1736⟩,
 ⟨[s0,s10,s62,s63,s64,s65,s66,s67],2,54,6,10,1,2,2785715066885448,18257999508,2877012789001159,131,1910⟩,
 ⟨[s0,s10,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,2,4998575450192056,34711501374,5089889625809633,120,1753⟩,
 ⟨[s0,s10],3,23,8,10,1,2,1882567058167255,9491111910,1962499347824922,256,4510⟩,
 ⟨[s0,s10],3,25,8,10,1,2,1987571055264979,9777332250,2069480926731630,256,4588⟩,
 ⟨[s0,s10],3,26,8,10,1,2,2040470124667061,9920442420,2123368787038204,256,4627⟩,
 ⟨[s0,s10],3,27,8,10,1,2,2093633938551865,10063552590,2177521391827500,256,4666⟩,
 ⟨[s0,s10],3,28,8,10,1,2,2147062496919391,10206662760,2231938741099518,256,4705⟩,
 ⟨[s0,s10],3,30,8,10,1,2,2254713940855816,10492883100,2341567766844927,256,4783⟩,
 ⟨[s0,s10],3,31,8,10,1,2,2308936732958862,10635993270,2396779349852465,256,4822⟩,
 ⟨[s0,s10,s84,s85,s86,s87,s88],3,32,8,10,1,2,4544751674327399,16677324864,4633588980346918,256,4461⟩,
 ⟨[s0,s10,s92,s93,s94,s95,s96,s97],3,34,8,10,1,2,6316829116993748,25240304448,6407652281581495,256,3771⟩,
 ⟨[s0,s10,s99,s100,s101,s102,s103,s104],3,39,8,10,1,2,5297352339595969,21582763119,5393115085613997,256,3148⟩,
 ⟨[s0,s10,s99,s100,s101,s102,s103,s104,s105],3,39,8,10,1,2,8053049700862812,36135913590,8148827000031311,242,3015⟩,
 ⟨[s0,s10,s107,s108,s109,s110,s111],3,42,8,10,1,2,2326139589148070,14572432224,2424861268218169,165,2095⟩,
 ⟨[s0,s10,s107,s108,s109,s110,s111,s112],3,42,8,10,1,2,2811976497542517,17185648284,2910700789828676,155,2029⟩,
 ⟨[s0,s10,s114,s115,s116,s117,s118,s119],3,44,8,10,1,2,2694760136857071,17708794488,2795462247878078,155,1818⟩,
 ⟨[s0,s10,s114,s115,s116,s117,s118,s119,s120,s121],3,44,8,10,1,2,4990554258170876,35206403310,5091273866800705,141,1691⟩,
 ⟨[s0,s10,s123,s124,s125,s126,s127,s128],3,48,6,10,1,2,2915902627096260,18755086896,3020560375586963,155,1852⟩,
 ⟨[s0,s10,s14,s274],3,48,6,10,1,2,8467809029571204,32866246152,8572480889221163,116,1593⟩,
 ⟨[s0,s10,s132,s133,s134,s135,s136,s137],3,52,6,10,1,2,3128304822400015,19801379304,3236918208360414,155,1876⟩,
 ⟨[s0,s10,s132,s133,s134,s135,s136,s137,s138,s139],3,52,6,10,1,2,5561437282955672,36400381740,5670067267918507,141,1722⟩,
 ⟨[s0,s10],4,19,8,10,1,2,2237179805282883,10985197230,2332301264451738,295,4354⟩,
 ⟨[s0,s10],4,25,8,10,1,2,2611880817121261,11843858250,2712960590194276,295,4588⟩,
 ⟨[s0,s10,s155,s156,s157,s158,s159],4,30,8,10,1,2,3694475512974052,15366663900,3800523354888667,264,3307⟩,
 ⟨[s0,s10,s155,s156,s157,s158,s159,s160],4,30,8,10,1,2,5340352886908807,23641299054,5446409003458576,237,3138⟩
]
theorem nBatch_73_ok : nBatch_73.all NormalEntry.ok = true := by decide +kernel
def nBatch_74 : List NormalEntry := [
 ⟨[s0,s10,s162,s163,s164,s165,s166],4,33,8,10,1,2,2696728436391298,14844775176,2805754484038759,190,2470⟩,
 ⟨[s0,s10,s162,s163,s164,s165,s166,s167],4,33,8,10,1,2,3477739271574068,18355661586,3586768830107939,179,2401⟩,
 ⟨[s0,s10,s162,s163,s164,s165,s166],4,36,8,10,1,2,2902251108629078,15442836192,3014256481959125,190,2546⟩,
 ⟨[s0,s10,s14,s275],4,36,8,10,1,2,8582646327237890,36002167488,8694672259899233,163,1992⟩,
 ⟨[s0,s10,s14,s5],4,37,8,10,1,2,3990812902864204,16925153616,4103812667718865,158,1690⟩,
 ⟨[s0,s10,s169,s170,s171,s172,s173,s174],4,43,8,10,1,2,3189555238477793,19513747386,3308515047169364,179,1868⟩,
 ⟨[s0,s10,s169,s170,s171,s172,s173,s174,s175],4,43,8,10,1,2,4146642242112273,24062180058,4265606599236516,173,1808⟩,
 ⟨[s0,s10,s177,s178,s179,s180,s181,s182],4,50,6,10,1,2,3500889912993607,21344759100,3626801917147222,179,1869⟩,
 ⟨[s0,s10,s177,s178,s179,s180,s181,s182,s183,s184],4,50,6,10,1,2,6261797967954237,38962931202,6387727590279954,163,1718⟩,
 ⟨[s0,s10,s29,s30,s31,s32,s33,s34,s35],5,12,6,10,1,2,4757893019570865,34172443530,4865199738248770,196,2474⟩,
 ⟨[s0,s10,s186,s187,s188,s189,s190,s191,s192],5,16,8,10,1,2,4498895660179883,31520568510,4610188409463000,196,2236⟩,
 ⟨[s0,s10,s186,s187,s188,s189,s190],5,24,6,10,1,2,2892184347401309,15117118128,3011438058194508,216,2611⟩,
 ⟨[s0,s10,s194,s195,s196,s197,s198,s199],5,29,6,10,1,2,3031456299905644,17918249958,3155698664930963,203,1890⟩,
 ⟨[s0,s10,s194,s195,s196,s197,s198,s199,s200],5,29,6,10,1,2,4258352819635527,26585419131,4382603851830019,196,1832⟩,
 ⟨[s0,s10,s202,s203,s204,s205,s206,s207],5,34,8,10,1,2,3093443728433416,19226115468,3222673254424535,203,1782⟩,
 ⟨[s0,s10,s202,s203,s204,s205,s206,s207,s208],5,34,8,10,1,2,4133772313109509,24861183372,4263007474168532,196,1724⟩,
 ⟨[s0,s10,s216,s217,s8],5,42,6,10,1,2,4733102998404815,19516689612,4870310179930542,119,1461⟩,
 ⟨[s0,s10,s219,s220,s221,s222,s223,s224],6,24,6,10,1,2,3260630039776502,18676910448,3399050884029517,227,1903⟩,
 ⟨[s0,s10,s226,s227,s228,s229,s230],2,68,6,10,1,2,3082753782641543,17689101696,3187832345199798,140,2346⟩,
 ⟨[s0,s10,s226,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,1,2,6957469528891259,41678723952,7062572081071770,120,2026⟩,
 ⟨[s0,s10,s234,s235,s236,s237,s238],3,66,6,10,1,2,3464022314776530,19356920352,3586476325398485,165,2297⟩,
 ⟨[s0,s10,s234,s235,s236,s237,s238,s239,s240,s241],3,66,6,10,1,2,7558663458823864,42975619848,7681141088145315,141,1984⟩,
 ⟨[s0,s10,s243,s244,s245,s246,s247,s248],4,64,6,10,1,2,4586642679135860,25006782528,4726459074213563,179,2120⟩,
 ⟨[s0,s10,s243,s244,s245,s246,s247,s248,s249,s250],4,64,6,10,1,2,8110951607007243,44242864416,8250787238166834,163,1941⟩,
 ⟨[s0,s10,s216,s217,s8],5,56,6,10,1,2,6198538762535662,22578042816,6349709394095405,119,1658⟩,
 ⟨[s0,s10,s257,s258,s259,s260,s261,s262],6,35,6,10,1,2,3551046874868155,21554214570,3700486348787478,227,1742⟩,
 ⟨[s0,s10,s257,s258,s259,s260,s261,s262,s263],6,35,6,10,1,2,4605916816542051,26342503803,4755361078750607,219,1683⟩,
 ⟨[s0,s10,s266,s267,s268,s269,s270,s271,s272,s273],7,8,8,10,1,2,3260235934004819,36872289270,3401747452171448,228,1224⟩,
 ⟨[s0,s10,s4],2,15,8,10,1,2,2399236745196994,13894426863,2452139034863354,40,537⟩,
 ⟨[s0,s10,s4],2,24,8,10,1,2,3650925273426124,17986395636,3712691132494343,40,603⟩,
 ⟨[s0,s10,s4],3,15,8,10,1,2,3473296424495285,17431666317,3545327472352783,47,537⟩,
 ⟨[s0,s10,s4],3,19,8,10,1,2,4140609809526159,19250319105,4216597267213733,47,566⟩
]
theorem nBatch_74_ok : nBatch_74.all NormalEntry.ok = true := by decide +kernel
def nBatch_75 : List NormalEntry := [
 ⟨[s0,s10,s4],4,14,8,10,1,2,4352776101399992,20514242574,4442942543578241,54,530⟩,
 ⟨[s0,s10,s4],4,15,8,10,1,2,4547356199205649,20968905771,4638516005254285,54,537⟩,
 ⟨[s0,s10,s4],2,30,8,10,1,2,4562163486910195,20714374818,4629838392246320,40,647⟩,
 ⟨[s0,s10,s4],2,35,8,10,1,2,5368448979622217,22987690803,5441048090181597,40,683⟩,
 ⟨[s0,s10,s4],2,41,8,10,1,2,6392296106908692,25715669985,6470804263735978,40,727⟩,
 ⟨[s0,s10,s14,s4],2,44,8,10,1,2,5492071036444771,27079659576,5573533716406010,40,749⟩,
 ⟨[s0,s10,s14,s4],2,48,6,10,1,2,6052888676120617,28898312364,6138290720260460,40,779⟩,
 ⟨[s0,s10,s14,s4],2,51,6,10,1,2,6485541800263711,30262301955,6573898367537507,40,801⟩,
 ⟨[s0,s10,s4],3,23,8,10,1,2,4835222397237283,21068971893,4915166264754933,47,595⟩,
 ⟨[s0,s10,s4],3,25,8,10,1,2,5192766051389844,21978298287,5274688123822532,47,610⟩,
 ⟨[s0,s10,s4],3,26,8,10,1,2,5374097019959815,22432961484,5457008194850022,47,617⟩,
 ⟨[s0,s10,s4],3,27,8,10,1,2,5557134187628658,22887624681,5641034464976384,47,625⟩,
 ⟨[s0,s10,s4],3,28,8,10,1,2,5741877554396375,23342287878,5826766934201620,47,632⟩,
 ⟨[s0,s10,s4],3,30,8,10,1,2,6116483214498663,24251614272,6203350799218946,47,647⟩,
 ⟨[s0,s10,s4],3,31,8,10,1,2,6306345180700284,24706277469,6394201867878086,47,654⟩,
 ⟨[s0,s10,s4],3,32,8,10,1,2,6497913346000778,25160940666,6586759135636099,47,661⟩,
 ⟨[s0,s10,s4],3,34,8,10,1,2,6886168611717762,26070267060,6976992606268121,47,676⟩,
 ⟨[s0,s10,s4],3,39,8,10,1,2,7886664774884287,28343583045,7982434281722241,47,713⟩,
 ⟨[s0,s10,s14,s4],3,42,8,10,1,2,6849024605718223,29707572636,6947761419928734,47,735⟩,
 ⟨[s0,s10,s14,s4],3,44,8,10,1,2,7174722108266597,30616899030,7275437127392146,47,749⟩,
 ⟨[s0,s10,s14,s4],3,48,6,10,1,2,7840274697779645,32435551818,7944946126735270,47,779⟩,
 ⟨[s0,s10,s4],4,19,8,10,1,2,5342738927742853,22787558559,5437872189273037,54,566⟩,
 ⟨[s0,s10,s4],4,25,8,10,1,2,6586999205148908,25515537741,6688092649901414,54,610⟩,
 ⟨[s0,s10,s4],4,30,8,10,1,2,7670803037499203,27788853726,7776863301603644,54,647⟩,
 ⟨[s0,s10,s4],4,33,8,10,1,2,8341559510606121,29152843317,8450599866321723,54,669⟩,
 ⟨[s0,s10,s14,s4],4,36,8,10,1,2,7372876332917695,30516832908,7484896780244458,54,691⟩,
 ⟨[s0,s10,s6,s4],4,43,8,10,1,2,6885287927066370,33699475287,7004261921485842,54,742⟩,
 ⟨[s0,s10,s7,s4],4,50,6,10,1,2,7314002269807093,36882117666,7439929811319274,54,793⟩,
 ⟨[s0,s10,s4],5,16,6,10,1,2,5849714063066808,24960808422,5961000252589837,62,544⟩,
 ⟨[s0,s10,s11,s4],5,29,6,10,1,2,6319565792072036,30871429983,6443821110277380,62,639⟩,
 ⟨[s0,s10,s11,s4],5,34,6,10,1,2,7193241098458831,33144745968,7322484543080450,62,676⟩,
 ⟨[s0,s10,s8,s4],5,42,6,10,1,2,7513610945012168,36782051544,7650835391899827,62,735⟩
]
theorem nBatch_75_ok : nBatch_75.all NormalEntry.ok = true := by decide +kernel
def nBatch_76 : List NormalEntry := [
 ⟨[s0,s10,s14,s4],2,68,6,10,1,2,9135228674541400,37991576304,9240327539574263,40,925⟩,
 ⟨[s0,s10,s14,s4],3,66,6,10,1,2,11065110926891865,40619489364,11187586200082832,47,910⟩,
 ⟨[s0,s10,s7,s4],4,64,6,10,1,2,9661036899461983,43247402424,9800871535159582,54,896⟩,
 ⟨[s0,s10,s8,s4],5,56,6,10,1,2,9955919702192447,43147336302,10107110903045676,62,837⟩,
 ⟨[s0,s10,s14,s4],6,35,6,10,1,2,10086053999963045,37136648619,10235509056316417,69,683⟩,
 ⟨[s0,s10,s14,s4],7,8,6,10,1,2,4981650955102243,28397981754,5123153998961356,76,486⟩,
 ⟨[s0,s10,s3],2,15,8,10,1,2,2399236745196994,13894426863,2452139034863354,40,537⟩,
 ⟨[s0,s10,s3],2,24,8,10,1,2,3650925273426124,17986395636,3712691132494343,40,603⟩,
 ⟨[s0,s10,s3],3,15,8,10,1,2,3473296424495285,17431666317,3545327472352783,47,537⟩,
 ⟨[s0,s10,s3],3,19,8,10,1,2,4140609809526159,19250319105,4216597267213733,47,566⟩,
 ⟨[s0,s10,s3],4,14,8,10,1,2,4352776101399992,20514242574,4442942543578241,54,530⟩,
 ⟨[s0,s10,s3],4,15,8,10,1,2,4547356199205649,20968905771,4638516005254285,54,537⟩,
 ⟨[s0,s10,s3],2,30,8,10,1,2,4562163486910195,20714374818,4629838392246320,40,647⟩,
 ⟨[s0,s10,s3],2,35,8,10,1,2,5368448979622217,22987690803,5441048090181597,40,683⟩,
 ⟨[s0,s10,s3],2,41,8,10,1,2,6392296106908692,25715669985,6470804263735978,40,727⟩,
 ⟨[s0,s10,s14,s3],2,44,8,10,1,2,5492071036444771,27079659576,5573533716406010,40,749⟩,
 ⟨[s0,s10,s14,s3],2,48,6,10,1,2,6052888676120617,28898312364,6138290720260460,40,779⟩,
 ⟨[s0,s10,s14,s3],2,51,6,10,1,2,6485541800263711,30262301955,6573898367537507,40,801⟩,
 ⟨[s0,s10,s3],3,23,8,10,1,2,4835222397237283,21068971893,4915166264754933,47,595⟩,
 ⟨[s0,s10,s3],3,25,8,10,1,2,5192766051389844,21978298287,5274688123822532,47,610⟩,
 ⟨[s0,s10,s3],3,26,8,10,1,2,5374097019959815,22432961484,5457008194850022,47,617⟩,
 ⟨[s0,s10,s3],3,27,8,10,1,2,5557134187628658,22887624681,5641034464976384,47,625⟩,
 ⟨[s0,s10,s3],3,28,8,10,1,2,5741877554396375,23342287878,5826766934201620,47,632⟩,
 ⟨[s0,s10,s3],3,30,8,10,1,2,6116483214498663,24251614272,6203350799218946,47,647⟩,
 ⟨[s0,s10,s3],3,31,8,10,1,2,6306345180700284,24706277469,6394201867878086,47,654⟩,
 ⟨[s0,s10,s3],3,32,8,10,1,2,6497913346000778,25160940666,6586759135636099,47,661⟩,
 ⟨[s0,s10,s3],3,34,8,10,1,2,6886168611717762,26070267060,6976992606268121,47,676⟩,
 ⟨[s0,s10,s3],3,39,8,10,1,2,7886664774884287,28343583045,7982434281722241,47,713⟩,
 ⟨[s0,s10,s14,s3],3,42,8,10,1,2,6849024605718223,29707572636,6947761419928734,47,735⟩,
 ⟨[s0,s10,s14,s3],3,44,8,10,1,2,7174722108266597,30616899030,7275437127392146,47,749⟩,
 ⟨[s0,s10,s14,s3],3,48,6,10,1,2,7840274697779645,32435551818,7944946126735270,47,779⟩,
 ⟨[s0,s10,s3],4,19,8,10,1,2,5342738927742853,22787558559,5437872189273037,54,566⟩
]
theorem nBatch_76_ok : nBatch_76.all NormalEntry.ok = true := by decide +kernel
def nBatch_77 : List NormalEntry := [
 ⟨[s0,s10,s3],4,25,8,10,1,2,6586999205148908,25515537741,6688092649901414,54,610⟩,
 ⟨[s0,s10,s3],4,30,8,10,1,2,7670803037499203,27788853726,7776863301603644,54,647⟩,
 ⟨[s0,s10,s3],4,33,8,10,1,2,8341559510606121,29152843317,8450599866321723,54,669⟩,
 ⟨[s0,s10,s14,s3],4,36,8,10,1,2,7372876332917695,30516832908,7484896780244458,54,691⟩,
 ⟨[s0,s10,s6,s3],4,43,8,10,1,2,6885287927066370,33699475287,7004261921485842,54,742⟩,
 ⟨[s0,s10,s7,s3],4,50,6,10,1,2,7314002269807093,36882117666,7439929811319274,54,793⟩,
 ⟨[s0,s10,s3],5,16,6,10,1,2,5849714063066808,24960808422,5961000252589837,62,544⟩,
 ⟨[s0,s10,s11,s3],5,29,6,10,1,2,6319565792072036,30871429983,6443821110277380,62,639⟩,
 ⟨[s0,s10,s11,s3],5,34,6,10,1,2,7193241098458831,33144745968,7322484543080450,62,676⟩,
 ⟨[s0,s10,s8,s3],5,42,6,10,1,2,7513610945012168,36782051544,7650835391899827,62,735⟩,
 ⟨[s0,s10,s14,s3],2,68,6,10,1,2,9135228674541400,37991576304,9240327539574263,40,925⟩,
 ⟨[s0,s10,s14,s3],3,66,6,10,1,2,11065110926891865,40619489364,11187586200082832,47,910⟩,
 ⟨[s0,s10,s7,s3],4,64,6,10,1,2,9661036899461983,43247402424,9800871535159582,54,896⟩,
 ⟨[s0,s10,s8,s3],5,56,6,10,1,2,9955919702192447,43147336302,10107110903045676,62,837⟩,
 ⟨[s0,s10,s14,s3],6,35,6,10,1,2,10086053999963045,37136648619,10235509056316417,69,683⟩,
 ⟨[s0,s10,s14,s3],7,8,6,10,1,2,4981650955102243,28397981754,5123153998961356,76,486⟩,
 ⟨[s12,s13],2,44,8,10,1,1,2020205623926997,16525935800,2148021922426592,119,3046⟩,
 ⟨[s12,s13],2,48,8,10,1,1,2189068988318979,17406273600,2322766916973454,119,3130⟩,
 ⟨[s12,s13,s54,s55,s56,s57,s58],2,51,8,10,1,1,3058173780497702,28068341970,3196292933583357,119,1885⟩,
 ⟨[s12,s13,s54,s55,s56,s57,s58,s59,s60],2,51,8,10,1,1,5184225004313043,55191534922,5322371280591650,119,1736⟩,
 ⟨[s12,s13],3,30,8,10,1,1,2043592658007137,16865863500,2182510276748380,140,2750⟩,
 ⟨[s12,s13],3,31,8,10,1,1,2090214019091362,17085947950,2230606306784193,140,2771⟩,
 ⟨[s12,s13],3,32,8,10,1,1,2137081289344807,17306032400,2278948245989226,140,2792⟩,
 ⟨[s12,s13,s108,s109,s110,s111],3,42,8,10,1,1,2774545465545983,23417516640,2931163022346022,140,2095⟩,
 ⟨[s12,s13,s108,s109,s110,s111,s112],3,42,8,10,1,1,3270735212679034,27743665740,3427357095628173,140,2029⟩,
 ⟨[s12,s13,s115,s116,s117,s118,s119],3,44,8,10,1,1,3233068092083844,28576062680,3392639705164199,140,1818⟩,
 ⟨[s12,s13,s115,s116,s117,s118,s119,s120],3,44,8,10,1,1,4027427517292641,36281054040,4187006835364356,140,1758⟩,
 ⟨[s12,s13,s124,s125,s126,s127,s128],3,48,8,10,1,1,3500323639167513,30240856560,3665794712510300,140,1852⟩,
 ⟨[s12,s13,s274],3,48,8,10,1,1,7096500644803923,53205258408,7261994682548558,116,1593⟩,
 ⟨[s12,s13,s274],3,52,8,10,1,1,7736993652921409,56364081472,7908388644957660,116,1663⟩,
 ⟨[s12,s13],4,30,8,10,1,1,2627017251486773,20286973500,2797621896011744,161,2750⟩,
 ⟨[s12,s13,s163,s164,s165,s166],4,33,8,10,1,1,3067894569341169,24019872360,3242939077605018,161,2470⟩
]
theorem nBatch_77_ok : nBatch_77.all NormalEntry.ok = true := by decide +kernel
def nBatch_78 : List NormalEntry := [
 ⟨[s12,s13,s163,s164,s165,s166,s167],4,33,8,10,1,1,3838153718894334,29763282330,4013203970568153,161,2401⟩,
 ⟨[s12,s13,s163,s164,s165,s166],4,36,8,10,1,1,3274517905813187,24959457120,3453999484501814,161,2546⟩,
 ⟨[s12,s13,s275],4,36,8,10,1,1,7160779694230158,58398871936,7340294712333601,161,1992⟩,
 ⟨[s12,s13,s5],4,37,8,10,1,1,3633073934340640,27396583760,3814036660435913,158,1690⟩,
 ⟨[s12,s13,s170,s171,s172,s173,s174],4,43,8,10,1,1,3846851873659874,31580974210,4036691045825633,161,1868⟩,
 ⟨[s12,s13,s170,s171,s172,s173,s174,s175],4,43,8,10,1,1,4804030369599517,39110852130,4993877071643196,161,1808⟩,
 ⟨[s12,s13,s187,s188,s189,s190,s191],5,16,8,10,1,1,3256670276671996,30354374974,3438206989571933,182,2298⟩,
 ⟨[s12,s13],5,24,8,10,1,1,2837272469784017,22387576800,3030664989428772,182,2623⟩,
 ⟨[s12,s13,s187,s188,s189,s190,s191],5,24,8,10,1,1,4117056244394879,34109831286,4310460486294120,182,2489⟩,
 ⟨[s12,s13,s195,s196,s197,s198,s199],5,29,8,10,1,1,3619937281173100,29175305630,3820751447011055,182,1890⟩,
 ⟨[s12,s13,s195,s196,s197,s198,s199,s200],5,29,8,10,1,1,4824017674358996,43319828511,5024845984719832,182,1832⟩,
 ⟨[s12,s13,s203,s204,s205,s206,s207,s208],5,34,8,10,1,1,4820347459507212,40501376444,5028587809880351,182,1724⟩,
 ⟨[s12,s13,s216,s217,s8],5,42,8,10,1,1,4700624974104074,31602677820,4920720199321581,119,1461⟩,
 ⟨[s12,s13,s220,s221,s222,s223,s224],6,24,6,10,1,1,3883069737875713,30515423280,4108128421563468,203,1903⟩,
 ⟨[s12,s13],7,2,1,1,1,1,2261791459754283,24387938900,2485689172744758,225,2158⟩,
 ⟨[s12,s13,s216,s217,s8],5,50,8,10,1,1,5458915629357787,34364035500,5690877389475966,119,1573⟩,
 ⟨[s0,s13,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3569664586863924,39341875644,3692083183555319,203,1477⟩,
 ⟨[s0,s13],2,44,8,10,1,2,1492754584948732,10429899480,1574200615149875,119,3046⟩,
 ⟨[s0,s13],2,48,6,10,1,4,1620913292409974,11002340160,1706297440577613,119,3130⟩,
 ⟨[s0,s13,s54,s55,s56,s57,s58],2,51,6,10,1,4,2458331030690890,17473280202,2546674808942933,119,1885⟩,
 ⟨[s0,s13,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,4,4584382254506232,34014503250,4672742573981323,119,1736⟩,
 ⟨[s0,s13,s63,s64,s65,s66],2,54,6,10,1,4,2093979705273477,14898150288,2185274067539968,119,2023⟩,
 ⟨[s0,s13,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,4,4832091658342697,34711501374,4923405833960274,119,1753⟩,
 ⟨[s0,s13],3,30,8,10,1,2,1496297899912001,10492883100,1583151725901112,140,2750⟩,
 ⟨[s0,s13],3,31,8,10,1,2,1531956248355826,10635993270,1619798865249429,140,2771⟩,
 ⟨[s0,s13],3,32,8,10,1,2,1567789057453210,10779103440,1656620465251305,140,2792⟩,
 ⟨[s0,s13,s108,s109,s110,s111],3,42,8,10,1,2,2104270835268345,14572432224,2202992514338444,140,2095⟩,
 ⟨[s0,s13,s108,s109,s110,s111,s112],3,42,8,10,1,2,2600460582401396,17185648284,2699184874687555,140,2029⟩,
 ⟨[s0,s13,s115,s116,s117,s118,s119],3,44,8,10,1,2,2542410822903306,17708794488,2643112933924313,140,1818⟩,
 ⟨[s0,s13,s115,s116,s117,s118,s119,s120],3,44,8,10,1,2,3336770248112103,22363004664,3437477013343286,140,1758⟩,
 ⟨[s0,s13,s124,s125,s126,s127,s128],3,48,8,10,1,2,2768408113057817,18755086896,2873065861548520,140,1852⟩,
 ⟨[s0,s13,s274],3,48,8,10,1,2,6364585118694227,32866246152,6469256978344186,116,1593⟩
]
theorem nBatch_78_ok : nBatch_78.all NormalEntry.ok = true := by decide +kernel
def nBatch_79 : List NormalEntry := [
 ⟨[s0,s13,s133,s134,s135,s136],3,52,8,10,1,2,2484028129321990,16565968944,2592638279872029,140,1986⟩,
 ⟨[s0,s13,s274],3,52,8,10,1,2,6963162563748353,34834965696,7071790983295144,116,1663⟩,
 ⟨[s0,s13],4,30,8,10,1,2,1934853986844798,12559409100,2040899021504613,161,2750⟩,
 ⟨[s0,s13,s163,s164,s165,s166],4,33,8,10,1,2,2338029489012500,14844775176,2447055536659961,161,2470⟩,
 ⟨[s0,s13,s163,s164,s165,s166,s167],4,33,8,10,1,2,3108288638565664,18355661586,3217318197099535,161,2401⟩,
 ⟨[s0,s13,s163,s164,s165,s166],4,36,8,10,1,2,2511162007809394,15442836192,2623167381139441,161,2546⟩,
 ⟨[s0,s13,s5],4,37,8,10,1,2,2858548324753167,16925153616,2971548089607828,158,1690⟩,
 ⟨[s0,s13,s170,s171,s172,s173,s174],4,43,8,10,1,2,3004445281369822,19513747386,3123405090061393,161,1868⟩,
 ⟨[s0,s13,s170,s171,s172,s173,s174,s175],4,43,8,10,1,2,3961623777309464,24062180058,4080588134433707,161,1808⟩,
 ⟨[s0,s13,s178,s179,s180,s181,s182],4,50,8,10,1,2,3350810717154750,21344759100,3476722721308365,161,1869⟩,
 ⟨[s0,s13,s187,s188,s189,s190,s191],5,16,8,10,1,2,2608537060094005,18552857670,2719816841666282,182,2298⟩,
 ⟨[s0,s13],5,24,8,10,1,2,2082911843125893,13767274080,2202164204075044,182,2623⟩,
 ⟨[s0,s13,s187,s188,s189,s190,s191],5,24,8,10,1,2,3362695617736754,20929974750,3481955141386575,182,2489⟩,
 ⟨[s0,s13,s195,s196,s197,s198,s199],5,29,8,10,1,2,2796862441790760,17918249958,2921104806816079,182,1890⟩,
 ⟨[s0,s13,s195,s196,s197,s198,s199,s200],5,29,8,10,1,2,4000942834976656,26585419131,4125193867171148,182,1832⟩,
 ⟨[s0,s13,s203,s204,s205,s206,s207],5,34,8,10,1,2,2897494715479582,19226115468,3026724241470701,182,1782⟩,
 ⟨[s0,s13,s203,s204,s205,s206,s207,s208],5,34,8,10,1,2,3928454985038813,24861183372,4057690146097836,182,1724⟩,
 ⟨[s0,s13,s216,s217,s8],5,42,8,10,1,2,3708918446671688,19516689612,3846125628197415,119,1461⟩,
 ⟨[s0,s13,s220,s221,s222,s223,s224],6,24,8,10,1,2,2993038490690480,18676910448,3131459334943495,203,1903⟩,
 ⟨[s0,s13],7,2,1,1,1,1,1579433490790914,14751902340,1714888727895849,225,2158⟩,
 ⟨[s0,s13,s227,s228,s229,s230],2,68,6,10,1,4,2799686787485718,17689101696,2904765350043973,119,2346⟩,
 ⟨[s0,s13,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,1,4,6706517990959411,41678723952,6811620543139922,119,2026⟩,
 ⟨[s0,s13,s235,s236,s237,s238],3,66,6,10,1,4,3218062774138713,19356920352,3340516784760668,140,2297⟩,
 ⟨[s0,s13,s274],3,66,6,10,1,4,9186425440114711,41725484100,9308901819300414,116,1911⟩,
 ⟨[s0,s13,s244,s245,s246,s247],4,62,6,10,0,1,3600924635623789,20626031664,3738750831536248,161,2196⟩,
 ⟨[s0,s13,s244,s245,s246,s247,s248,s249,s250],4,62,6,10,0,1,7584595670829025,43154853264,7722444395563084,161,1897⟩,
 ⟨[s0,s13,s216,s217,s8],5,52,8,10,1,2,4533318067943828,21703370472,4680499142350995,119,1601⟩,
 ⟨[s0,s13,s258,s259,s260,s261,s262],6,33,8,10,1,2,3189935219242819,21031068366,3337371305950086,203,1694⟩,
 ⟨[s0,s13,s258,s259,s260,s261,s262,s263],6,33,8,10,1,2,4162091816417555,25593506577,4309532465563033,203,1637⟩,
 ⟨[s0,s13,s267,s268,s269,s270,s271,s272,s273],7,8,8,10,1,2,3182580105802075,36872289270,3324091623968704,225,1224⟩,
 ⟨[s9,s10,s13,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,1,3734110517305594,47569922352,3882063205138331,203,1477⟩,
 ⟨[s9,s10,s13],2,44,8,10,1,1,1599986959398416,12432983200,1696724942137093,119,3046⟩
]
theorem nBatch_79_ok : nBatch_79.all NormalEntry.ok = true := by decide +kernel

end Koala6978.Band78A1.RescuePlansN1
