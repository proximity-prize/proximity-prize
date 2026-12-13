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
 ⟨[s0,s1,s2],5,12,10,10,0,1,1224960303304310,12049952040,1332244899490725,87,1128⟩,
 ⟨[s0,s1,s2],5,24,8,10,0,1,1759010430177485,13767274080,1878262791126636,87,1250⟩,
 ⟨[s0,s1,s2],7,3,10,10,0,1,1246311509864868,14895012510,1382772583525767,108,1037⟩,
 ⟨[s0,s1,s2],6,24,8,10,0,1,2093908677564766,15833800080,2232326678707413,98,1250⟩,
 ⟨[s0,s1,s2,s3,s4],2,30,8,10,0,1,1731856035656430,20714374818,1799530940992555,40,647⟩,
 ⟨[s0,s1,s2,s3,s4],2,41,6,10,0,1,2413705953986971,25715669985,2492214110814257,40,727⟩,
 ⟨[s0,s1,s2,s3,s4],2,48,6,10,0,1,2885838401743747,28898312364,2971240445883590,40,779⟩,
 ⟨[s0,s1,s2,s3,s4],2,54,6,10,0,1,3314187748663742,31626291546,3405498839071491,40,823⟩,
 ⟨[s0,s1,s2,s3,s4],3,23,8,10,0,1,1865158147519311,21068971893,1945102015036961,47,595⟩,
 ⟨[s0,s1,s2,s3,s4],3,25,8,10,0,1,1999832809394199,21978298287,2081754881826887,47,610⟩,
 ⟨[s0,s1,s2,s3,s4],3,26,8,10,0,1,2068080251297046,22432961484,2150991426187253,47,617⟩,
 ⟨[s0,s1,s2,s3,s4],3,27,8,10,0,1,2136934474410625,22887624681,2220834751758351,47,625⟩,
 ⟨[s0,s1,s2,s3,s4],3,28,8,10,0,1,2206395604329254,23342287878,2291284984134499,47,632⟩,
 ⟨[s0,s1,s2,s3,s4],3,39,6,10,0,1,3010511654033286,28343583045,3106281160871240,47,713⟩,
 ⟨[s0,s1,s2,s3,s4],3,42,6,10,0,1,3242559158953090,29707572636,3341295973163601,47,735⟩,
 ⟨[s0,s1,s2,s3,s4],3,44,6,10,0,1,3400291312180780,30616899030,3501006331306329,47,749⟩,
 ⟨[s0,s1,s2,s3,s4],3,52,6,10,0,1,4055491606361928,34254204606,4164119445147629,47,808⟩,
 ⟨[s0,s1,s2,s3,s4],4,19,8,10,0,1,2082755492508616,22787558559,2177888754038800,54,566⟩,
 ⟨[s0,s1,s2,s3,s4],4,25,8,10,0,1,2553470757552770,25515537741,2654564202305276,54,610⟩,
 ⟨[s0,s1,s2,s5,s3,s4],4,37,6,10,0,1,3544887133766018,30971496105,3657900944963168,54,698⟩,
 ⟨[s0,s1,s2,s6,s3,s4],4,38,6,10,0,1,3629566409758624,31426159302,3743573584826161,54,705⟩,
 ⟨[s0,s1,s2,s6,s3,s4],4,43,6,10,0,1,4075492899489682,33699475287,4194466893909154,54,742⟩,
 ⟨[s0,s1,s2,s7,s3,s4],4,50,6,10,0,1,4598455905041844,36882117666,4724383446554025,54,793⟩,
 ⟨[s0,s1,s2,s3,s4],5,12,10,10,0,1,1954564555291349,23142155634,2061860243681358,62,515⟩,
 ⟨[s0,s1,s2,s3,s4],5,24,8,10,0,1,3014810461606157,28598113998,3134077653395226,62,603⟩,
 ⟨[s0,s1,s2,s8,s3,s4],5,42,6,10,0,1,4731758412166929,36782051544,4868982859054588,62,735⟩,
 ⟨[s0,s1,s2,s3,s4],6,24,8,10,0,1,3556120627524876,32135353452,3694554930220895,69,603⟩,
 ⟨[s0,s1,s2,s3,s4],7,3,10,10,0,1,1781529440778222,26124665769,1918001744092380,76,449⟩,
 ⟨[s9,s10,s1,s2],2,15,8,10,1,2,537752968474853,7539297000,601180984943116,57,1159⟩,
 ⟨[s9,s10,s1,s2],2,24,8,10,1,2,740002182923265,9058027200,813767775130622,57,1250⟩,
 ⟨[s9,s10,s1,s2],3,15,8,10,1,2,803237787662827,10043337000,889829087108787,67,1159⟩,
 ⟨[s9,s10,s1,s2],3,19,8,10,1,2,910466648504356,10718328200,1001669471708052,67,1199⟩
]
theorem nBatch_40_ok : nBatch_40.all NormalEntry.ok = true := by decide +kernel
def nBatch_41 : List NormalEntry := [
 ⟨[s9,s10,s1,s2],4,14,8,10,1,2,1037289233056182,12378629200,1145886673127537,77,1149⟩,
 ⟨[s9,s10,s1,s2],4,15,8,10,1,2,1068722813768851,12547377000,1178477396192508,77,1159⟩,
 ⟨[s9,s10,s1,s2],5,9,8,10,1,2,1117545556890559,14038930200,1243494999700893,87,1098⟩,
 ⟨[s9,s10,s1,s2],6,8,8,10,1,2,1311950597754791,16374222400,1459872089887576,98,1088⟩,
 ⟨[s9,s10,s1,s2],2,30,8,10,1,2,884415280127959,10070514000,965072589494712,57,1311⟩,
 ⟨[s9,s10,s1,s2],2,35,8,10,1,2,1009730733240088,10914253000,1096131140239671,57,1362⟩,
 ⟨[s9,s10,s1,s2],2,48,6,10,1,2,1356700145631743,13107974400,1458032606476684,57,1494⟩,
 ⟨[s9,s10,s1,s2],2,54,6,10,1,2,1527143954905311,14120461200,1635368132909648,57,1556⟩,
 ⟨[s9,s10,s1,s2],3,23,8,10,1,2,1023540751449839,11393319400,1119355098411271,67,1240⟩,
 ⟨[s9,s10,s1,s2],3,25,8,10,1,2,1081162441396338,11730815000,1179282550236638,67,1261⟩,
 ⟨[s9,s10,s1,s2],3,26,8,10,1,2,1110244419139404,11899562800,1209517408919138,67,1271⟩,
 ⟨[s9,s10,s1,s2],3,27,8,10,1,2,1139507166299457,12068310600,1239933037018625,67,1281⟩,
 ⟨[s9,s10,s1,s2],3,28,8,10,1,2,1168950726358033,12237058400,1270529478016635,67,1291⟩,
 ⟨[s9,s10,s1,s2],3,34,8,10,1,2,1349408028907057,13249545200,1457904066202263,67,1352⟩,
 ⟨[s9,s10,s1,s2],3,52,6,10,1,2,1929824904132415,16287005600,2059072798337433,67,1535⟩,
 ⟨[s9,s10,s1,s2],4,19,8,10,1,2,1196304400237867,13222368200,1310687552070732,77,1199⟩,
 ⟨[s9,s10,s1,s2],4,25,8,10,1,2,1398705936861011,14234855000,1520031942807688,77,1261⟩,
 ⟨[s9,s10,s1,s2],4,33,8,10,1,2,1678697712002921,15584837400,1809280856768014,77,1342⟩,
 ⟨[s9,s10,s1,s2],4,36,8,10,1,2,1786677336994478,16091080800,1920731908816477,77,1372⟩,
 ⟨[s9,s10,s1,s2],4,37,8,10,1,2,1823032067430079,16259828600,1958243781604380,77,1383⟩,
 ⟨[s9,s10,s1,s2,s7],4,50,6,10,1,2,2767247355580366,23961896000,2917507428680593,77,1429⟩,
 ⟨[s9,s10,s1,s2],5,12,8,10,1,2,1225159170103620,14545173600,1354592824209464,87,1128⟩,
 ⟨[s9,s10,s1,s2],5,24,8,10,1,2,1676779803386655,16570147200,1820150302674539,87,1250⟩,
 ⟨[s9,s10,s1,s2],5,34,8,10,1,2,2079612395834110,18257625200,2234596932773694,87,1352⟩,
 ⟨[s9,s10,s1,s2],7,3,10,10,1,2,1299315451613428,18034523400,1464520763879304,108,1037⟩,
 ⟨[s9,s10,s1,s2],6,24,8,10,1,2,1989039785180362,19074187200,2155611920161755,98,1250⟩,
 ⟨[s9,s10,s1,s2,s4],2,30,8,10,1,2,1698094386031512,24860573440,1778766485457705,40,647⟩,
 ⟨[s9,s10,s1,s2,s4],2,35,8,10,1,2,1981422752839739,27575293960,2067839820880282,40,683⟩,
 ⟨[s9,s10,s1,s2,s4],2,48,6,10,1,2,2783549638211278,34633567312,2884903624649131,40,779⟩,
 ⟨[s9,s10,s1,s2,s4],2,54,6,10,1,2,3185659796263833,37891231936,3293907745038906,40,823⟩,
 ⟨[s9,s10,s1,s2,s4],3,23,8,10,1,2,1832411153833293,25346089872,1928239453565197,47,595⟩,
 ⟨[s9,s10,s1,s2,s4],3,25,8,10,1,2,1958624594487484,26431978080,2056759404490864,47,610⟩
]
theorem nBatch_41_ok : nBatch_41.all NormalEntry.ok = true := by decide +kernel
def nBatch_42 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s4],3,26,8,10,1,2,2022570672757089,26974922184,2121858737896207,47,617⟩,
 ⟨[s9,s10,s1,s2,s4],3,27,8,10,1,2,2087076357453686,27517866288,2187517677728542,47,625⟩,
 ⟨[s9,s10,s1,s2,s4],3,28,8,10,1,2,2152141755173929,28060810392,2253736330584523,47,632⟩,
 ⟨[s9,s10,s1,s2,s4],3,34,8,10,1,2,2554285351160609,31318475016,2662799457385631,47,676⟩,
 ⟨[s9,s10,s1,s2,s4],3,52,6,10,1,2,3881590160203365,41091468888,4010862858871671,47,808⟩,
 ⟨[s9,s10,s1,s2,s4],4,19,8,10,1,2,2049381961073572,27460438616,2163779350976853,54,566⟩,
 ⟨[s9,s10,s1,s2,s4],4,25,8,10,1,2,2488493061794669,30718103240,2609835550989586,54,610⟩,
 ⟨[s9,s10,s1,s2,s4],4,33,8,10,1,2,3105312431019522,35061656072,3235915052603287,54,669⟩,
 ⟨[s9,s10,s1,s2,s4],4,36,8,10,1,2,3345853237115468,36690488384,3479928408345051,54,691⟩,
 ⟨[s9,s10,s1,s2,s5,s4],4,37,8,10,1,2,3411610527755845,37233432488,3546843215534034,54,698⟩,
 ⟨[s9,s10,s1,s2,s6,s4],4,38,8,10,1,2,3490291257838209,37776376592,3626681462165004,54,705⟩,
 ⟨[s9,s10,s1,s2,s6,s4],4,43,6,10,1,2,3909675311002854,40491097112,4051853098072679,54,742⟩,
 ⟨[s9,s10,s1,s2,s7,s4],4,50,6,10,1,2,4383516855594178,44291705840,4533797258504245,54,793⟩,
 ⟨[s9,s10,s1,s2,s4],5,12,8,10,1,2,1954763422090659,27945955048,2084210476977951,62,515⟩,
 ⟨[s9,s10,s1,s2,s4],5,24,8,10,1,2,2932579834815326,34461284296,3075968225240306,62,603⟩,
 ⟨[s9,s10,s1,s2,s11,s4],5,34,8,10,1,2,3815580908602244,39890725336,3970587078641964,62,676⟩,
 ⟨[s9,s10,s1,s2,s8,s4],5,42,6,10,1,2,4531004899895323,44234278168,4695305293626835,62,735⟩,
 ⟨[s9,s10,s1,s2,s4],6,24,8,10,1,2,3451251735140472,38747409456,3617843543344121,69,603⟩,
 ⟨[s9,s10,s1,s2,s4],7,3,10,10,1,2,1834533382526782,31631708432,1999752291977690,76,449⟩,
 ⟨[s9,s10,s1,s2,s3],2,30,8,10,1,2,1698094386031512,24860573440,1778766485457705,40,647⟩,
 ⟨[s9,s10,s1,s2,s3],2,35,8,10,1,2,1981422752839739,27575293960,2067839820880282,40,683⟩,
 ⟨[s9,s10,s1,s2,s3],2,48,6,10,1,2,2783549638211278,34633567312,2884903624649131,40,779⟩,
 ⟨[s9,s10,s1,s2,s3],2,54,6,10,1,2,3185659796263833,37891231936,3293907745038906,40,823⟩,
 ⟨[s9,s10,s1,s2,s3],3,23,8,10,1,2,1832411153833293,25346089872,1928239453565197,47,595⟩,
 ⟨[s9,s10,s1,s2,s3],3,25,8,10,1,2,1958624594487484,26431978080,2056759404490864,47,610⟩,
 ⟨[s9,s10,s1,s2,s3],3,26,8,10,1,2,2022570672757089,26974922184,2121858737896207,47,617⟩,
 ⟨[s9,s10,s1,s2,s3],3,27,8,10,1,2,2087076357453686,27517866288,2187517677728542,47,625⟩,
 ⟨[s9,s10,s1,s2,s3],3,28,8,10,1,2,2152141755173929,28060810392,2253736330584523,47,632⟩,
 ⟨[s9,s10,s1,s2,s3],3,34,8,10,1,2,2554285351160609,31318475016,2662799457385631,47,676⟩,
 ⟨[s9,s10,s1,s2,s3],3,52,6,10,1,2,3881590160203365,41091468888,4010862858871671,47,808⟩,
 ⟨[s9,s10,s1,s2,s3],4,19,8,10,1,2,2049381961073572,27460438616,2163779350976853,54,566⟩,
 ⟨[s9,s10,s1,s2,s3],4,25,8,10,1,2,2488493061794669,30718103240,2609835550989586,54,610⟩
]
theorem nBatch_42_ok : nBatch_42.all NormalEntry.ok = true := by decide +kernel
def nBatch_43 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s3],4,33,8,10,1,2,3105312431019522,35061656072,3235915052603287,54,669⟩,
 ⟨[s9,s10,s1,s2,s3],4,36,8,10,1,2,3345853237115468,36690488384,3479928408345051,54,691⟩,
 ⟨[s9,s10,s1,s2,s5,s3],4,37,8,10,1,2,3411610527755845,37233432488,3546843215534034,54,698⟩,
 ⟨[s9,s10,s1,s2,s6,s3],4,38,8,10,1,2,3490291257838209,37776376592,3626681462165004,54,705⟩,
 ⟨[s9,s10,s1,s2,s6,s3],4,43,6,10,1,2,3909675311002854,40491097112,4051853098072679,54,742⟩,
 ⟨[s9,s10,s1,s2,s7,s3],4,50,6,10,1,2,4383516855594178,44291705840,4533797258504245,54,793⟩,
 ⟨[s9,s10,s1,s2,s3],5,12,8,10,1,2,1954763422090659,27945955048,2084210476977951,62,515⟩,
 ⟨[s9,s10,s1,s2,s3],5,24,8,10,1,2,2932579834815326,34461284296,3075968225240306,62,603⟩,
 ⟨[s9,s10,s1,s2,s3],5,34,8,10,1,2,3815580908602244,39890725336,3970587078641964,62,676⟩,
 ⟨[s9,s10,s1,s2,s8,s3],5,42,6,10,1,2,4531004899895323,44234278168,4695305293626835,62,735⟩,
 ⟨[s9,s10,s1,s2,s3],6,24,8,10,1,2,3451251735140472,38747409456,3617843543344121,69,603⟩,
 ⟨[s9,s10,s1,s2,s3],7,3,10,10,1,2,1834533382526782,31631708432,1999752291977690,76,449⟩,
 ⟨[s9,s10,s1,s2,s3,s4],2,30,8,10,1,2,1698094386031512,24860573440,1778766485457705,40,647⟩,
 ⟨[s9,s10,s1,s2,s3,s4],2,35,8,10,1,2,1981422752839739,27575293960,2067839820880282,40,683⟩,
 ⟨[s9,s10,s1,s2,s3,s4],2,48,6,10,1,2,2783549638211278,34633567312,2884903624649131,40,779⟩,
 ⟨[s9,s10,s1,s2,s3,s4],2,54,6,10,1,2,3185659796263833,37891231936,3293907745038906,40,823⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,23,8,10,1,2,1832411153833293,25346089872,1928239453565197,47,595⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,25,8,10,1,2,1958624594487484,26431978080,2056759404490864,47,610⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,26,8,10,1,2,2022570672757089,26974922184,2121858737896207,47,617⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,27,8,10,1,2,2087076357453686,27517866288,2187517677728542,47,625⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,28,8,10,1,2,2152141755173929,28060810392,2253736330584523,47,632⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,34,8,10,1,2,2554285351160609,31318475016,2662799457385631,47,676⟩,
 ⟨[s9,s10,s1,s2,s3,s4],3,52,6,10,1,2,3881590160203365,41091468888,4010862858871671,47,808⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,19,8,10,1,2,2049381961073572,27460438616,2163779350976853,54,566⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,25,8,10,1,2,2488493061794669,30718103240,2609835550989586,54,610⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,33,8,10,1,2,3105312431019522,35061656072,3235915052603287,54,669⟩,
 ⟨[s9,s10,s1,s2,s3,s4],4,36,8,10,1,2,3345853237115468,36690488384,3479928408345051,54,691⟩,
 ⟨[s9,s10,s1,s2,s5,s3,s4],4,37,8,10,1,2,3411610527755845,37233432488,3546843215534034,54,698⟩,
 ⟨[s9,s10,s1,s2,s6,s3,s4],4,38,8,10,1,2,3490291257838209,37776376592,3626681462165004,54,705⟩,
 ⟨[s9,s10,s1,s2,s6,s3,s4],4,43,6,10,1,2,3909675311002854,40491097112,4051853098072679,54,742⟩,
 ⟨[s9,s10,s1,s2,s7,s3,s4],4,50,6,10,1,2,4383516855594178,44291705840,4533797258504245,54,793⟩,
 ⟨[s9,s10,s1,s2,s3,s4],5,12,8,10,1,2,1954763422090659,27945955048,2084210476977951,62,515⟩
]
theorem nBatch_43_ok : nBatch_43.all NormalEntry.ok = true := by decide +kernel
def nBatch_44 : List NormalEntry := [
 ⟨[s9,s10,s1,s2,s3,s4],5,24,8,10,1,2,2932579834815326,34461284296,3075968225240306,62,603⟩,
 ⟨[s9,s10,s1,s2,s3,s4],5,34,8,10,1,2,3815580908602244,39890725336,3970587078641964,62,676⟩,
 ⟨[s9,s10,s1,s2,s8,s3,s4],5,42,6,10,1,2,4531004899895323,44234278168,4695305293626835,62,735⟩,
 ⟨[s9,s10,s1,s2,s3,s4],6,24,8,10,1,2,3451251735140472,38747409456,3617843543344121,69,603⟩,
 ⟨[s9,s10,s1,s2,s3,s4],7,3,10,10,1,2,1834533382526782,31631708432,1999752291977690,76,449⟩,
 ⟨[s0,s10,s1,s2],2,15,8,10,1,2,465545437265948,6279704550,518440112209995,57,1159⟩,
 ⟨[s0,s10,s1,s2],2,24,8,10,1,2,649436167605052,7567696080,711191607973715,57,1250⟩,
 ⟨[s0,s10,s1,s2],3,15,8,10,1,2,700474030249765,8346230550,772495992671496,67,1159⟩,
 ⟨[s0,s10,s1,s2],3,19,8,10,1,2,800136037710314,8918671230,876113163750013,67,1199⟩,
 ⟨[s0,s10,s1,s2],4,14,8,10,1,2,907004185187564,10269646380,997160382769619,77,1149⟩,
 ⟨[s0,s10,s1,s2],4,15,8,10,1,2,935402760110790,10412756550,1026552010010205,77,1159⟩,
 ⟨[s0,s10,s1,s2],5,9,8,10,1,2,973971060193447,11620621530,1078263715189178,87,1098⟩,
 ⟨[s0,s10,s1,s2],6,8,8,10,1,2,1143930850042512,13544037360,1266323648895623,98,1088⟩,
 ⟨[s0,s10,s1,s2],2,30,8,10,1,2,779285013824195,8426357100,846947631142602,57,1311⟩,
 ⟨[s0,s10,s1,s2],2,48,6,10,1,2,1203860764464346,11002340160,1289244912631985,57,1494⟩,
 ⟨[s0,s10,s1,s2],2,54,6,10,1,2,1356914793274437,11861001180,1448206118391820,57,1556⟩,
 ⟨[s0,s10,s1,s2],3,23,8,10,1,2,902402581869303,9491111910,982334871526970,67,1240⟩,
 ⟨[s0,s10,s1,s2],3,25,8,10,1,2,954501249846876,9777332250,1036411121313527,67,1261⟩,
 ⟨[s0,s10,s1,s2],3,26,8,10,1,2,980791906713584,9920442420,1063690569084727,67,1271⟩,
 ⟨[s0,s10,s1,s2],3,27,8,10,1,2,1007243459334937,10063552590,1091130912610572,67,1281⟩,
 ⟨[s0,s10,s1,s2],3,28,8,10,1,2,1033855949989228,10206662760,1118732194169355,67,1291⟩,
 ⟨[s0,s10,s1,s2],3,52,6,10,1,2,1721022056177979,13641306840,1829629282065914,67,1535⟩,
 ⟨[s0,s10,s1,s2],4,19,8,10,1,2,1054618781410294,10985197230,1149740240579149,77,1199⟩,
 ⟨[s0,s10,s1,s2],4,25,8,10,1,2,1238327198656812,11843858250,1339406971729827,77,1261⟩,
 ⟨[s0,s10,s1,s2,s7],4,50,6,10,1,2,2521374090653855,19967522400,2647284717570770,77,1429⟩,
 ⟨[s0,s10,s1,s2],5,12,8,10,1,2,1071525961923765,12049952040,1178810558110180,87,1128⟩,
 ⟨[s0,s10,s1,s2],5,24,8,10,1,2,1486242417230555,13767274080,1605494778179706,87,1250⟩,
 ⟨[s0,s10,s1,s2],7,3,10,10,1,2,1126984446524669,14895012510,1263445520185568,108,1037⟩,
 ⟨[s0,s10,s1,s2],6,24,8,10,1,2,1765178480902492,15833800080,1903596482045139,98,1250⟩,
 ⟨[s0,s10,s1,s2,s4],2,15,8,10,1,2,862011510329860,13894426863,914913799996220,40,537⟩,
 ⟨[s0,s10,s1,s2,s4],2,24,8,10,1,2,1286001486252627,17986395636,1347767345320846,40,603⟩,
 ⟨[s0,s10,s1,s2,s4],3,15,8,10,1,2,1250131043238208,17431666317,1322162091095706,47,537⟩
]
theorem nBatch_44_ok : nBatch_44.all NormalEntry.ok = true := by decide +kernel
def nBatch_45 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s4],3,19,8,10,1,2,1476369047371839,19250319105,1552356505059413,47,566⟩,
 ⟨[s0,s10,s1,s2,s4],4,14,8,10,1,2,1573241845226846,20514242574,1663408287405095,54,530⟩,
 ⟨[s0,s10,s1,s2,s4],4,15,8,10,1,2,1638250713023765,20968905771,1729410519072401,54,537⟩,
 ⟨[s0,s10,s1,s2,s4],5,9,8,10,1,2,1580550207336648,21778166043,1684853019876892,62,493⟩,
 ⟨[s0,s10,s1,s2,s4],6,8,8,10,1,2,1822056670970308,24860742300,1944460786528359,69,486⟩,
 ⟨[s0,s10,s1,s2,s4],2,30,8,10,1,2,1592964119727748,20714374818,1660639025063873,40,647⟩,
 ⟨[s0,s10,s1,s2,s4],2,48,6,10,1,2,2630710257043881,28898312364,2716112301183724,40,779⟩,
 ⟨[s0,s10,s1,s2,s4],2,54,6,10,1,2,3015430634632960,31626291546,3106741725040709,40,823⟩,
 ⟨[s0,s10,s1,s2,s4],3,23,8,10,1,2,1711272984252757,21068971893,1791216851770407,47,595⟩,
 ⟨[s0,s10,s1,s2,s4],3,25,8,10,1,2,1831963402938022,21978298287,1913885475370710,47,610⟩,
 ⟨[s0,s10,s1,s2,s4],3,26,8,10,1,2,1893118160331269,22432961484,1976029335221476,47,617⟩,
 ⟨[s0,s10,s1,s2,s4],3,27,8,10,1,2,1954812650489165,22887624681,2038712927836891,47,625⟩,
 ⟨[s0,s10,s1,s2,s4],3,28,8,10,1,2,2017046978805124,23342287878,2101936358610369,47,632⟩,
 ⟨[s0,s10,s1,s2,s4],3,52,6,10,1,2,3672787312248929,34254204606,3781415151034630,47,808⟩,
 ⟨[s0,s10,s1,s2,s4],4,19,8,10,1,2,1907696342245999,22787558559,2002829603776183,54,566⟩,
 ⟨[s0,s10,s1,s2,s4],4,25,8,10,1,2,2328114323590471,25515537741,2429207768342977,54,610⟩,
 ⟨[s0,s10,s1,s2,s5,s4],4,37,6,10,1,2,3211764855253384,30971496105,3324778666450534,54,698⟩,
 ⟨[s0,s10,s1,s2,s6,s4],4,38,6,10,1,2,3287024031103851,31426159302,3401031206171388,54,705⟩,
 ⟨[s0,s10,s1,s2,s6,s4],4,43,6,10,1,2,3684844548858334,33699475287,3803818543277806,54,742⟩,
 ⟨[s0,s10,s1,s2,s7,s4],4,50,6,10,1,2,4137643590667666,36882117666,4263571132179847,54,793⟩,
 ⟨[s0,s10,s1,s2,s4],5,12,8,10,1,2,1801130213910804,23142155634,1908425902300813,62,515⟩,
 ⟨[s0,s10,s1,s2,s4],5,24,8,10,1,2,2742042448659227,28598113998,2861309640448296,62,603⟩,
 ⟨[s0,s10,s1,s2,s8,s4],5,42,6,10,1,2,4267375185003717,36782051544,4404599631891376,62,735⟩,
 ⟨[s0,s10,s1,s2,s4],6,24,8,10,1,2,3227390430862602,32135353452,3365824733558621,69,603⟩,
 ⟨[s0,s10,s1,s2,s4],7,3,10,10,1,2,1662202377438023,26124665769,1798674680752181,76,449⟩,
 ⟨[s0,s10,s1,s2,s3],2,15,8,10,1,2,862011510329860,13894426863,914913799996220,40,537⟩,
 ⟨[s0,s10,s1,s2,s3],2,24,8,10,1,2,1286001486252627,17986395636,1347767345320846,40,603⟩,
 ⟨[s0,s10,s1,s2,s3],3,15,8,10,1,2,1250131043238208,17431666317,1322162091095706,47,537⟩,
 ⟨[s0,s10,s1,s2,s3],3,19,8,10,1,2,1476369047371839,19250319105,1552356505059413,47,566⟩,
 ⟨[s0,s10,s1,s2,s3],4,14,8,10,1,2,1573241845226846,20514242574,1663408287405095,54,530⟩,
 ⟨[s0,s10,s1,s2,s3],4,15,8,10,1,2,1638250713023765,20968905771,1729410519072401,54,537⟩,
 ⟨[s0,s10,s1,s2,s3],5,9,8,10,1,2,1580550207336648,21778166043,1684853019876892,62,493⟩
]
theorem nBatch_45_ok : nBatch_45.all NormalEntry.ok = true := by decide +kernel
def nBatch_46 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s3],6,8,8,10,1,2,1822056670970308,24860742300,1944460786528359,69,486⟩,
 ⟨[s0,s10,s1,s2,s3],2,30,8,10,1,2,1592964119727748,20714374818,1660639025063873,40,647⟩,
 ⟨[s0,s10,s1,s2,s3],2,48,6,10,1,2,2630710257043881,28898312364,2716112301183724,40,779⟩,
 ⟨[s0,s10,s1,s2,s3],2,54,6,10,1,2,3015430634632960,31626291546,3106741725040709,40,823⟩,
 ⟨[s0,s10,s1,s2,s3],3,23,8,10,1,2,1711272984252757,21068971893,1791216851770407,47,595⟩,
 ⟨[s0,s10,s1,s2,s3],3,25,8,10,1,2,1831963402938022,21978298287,1913885475370710,47,610⟩,
 ⟨[s0,s10,s1,s2,s3],3,26,8,10,1,2,1893118160331269,22432961484,1976029335221476,47,617⟩,
 ⟨[s0,s10,s1,s2,s3],3,27,8,10,1,2,1954812650489165,22887624681,2038712927836891,47,625⟩,
 ⟨[s0,s10,s1,s2,s3],3,28,8,10,1,2,2017046978805124,23342287878,2101936358610369,47,632⟩,
 ⟨[s0,s10,s1,s2,s3],3,52,6,10,1,2,3672787312248929,34254204606,3781415151034630,47,808⟩,
 ⟨[s0,s10,s1,s2,s3],4,19,8,10,1,2,1907696342245999,22787558559,2002829603776183,54,566⟩,
 ⟨[s0,s10,s1,s2,s3],4,25,8,10,1,2,2328114323590471,25515537741,2429207768342977,54,610⟩,
 ⟨[s0,s10,s1,s2,s5,s3],4,37,6,10,1,2,3211764855253384,30971496105,3324778666450534,54,698⟩,
 ⟨[s0,s10,s1,s2,s6,s3],4,38,6,10,1,2,3287024031103851,31426159302,3401031206171388,54,705⟩,
 ⟨[s0,s10,s1,s2,s6,s3],4,43,6,10,1,2,3684844548858334,33699475287,3803818543277806,54,742⟩,
 ⟨[s0,s10,s1,s2,s7,s3],4,50,6,10,1,2,4137643590667666,36882117666,4263571132179847,54,793⟩,
 ⟨[s0,s10,s1,s2,s3],5,12,8,10,1,2,1801130213910804,23142155634,1908425902300813,62,515⟩,
 ⟨[s0,s10,s1,s2,s3],5,24,8,10,1,2,2742042448659227,28598113998,2861309640448296,62,603⟩,
 ⟨[s0,s10,s1,s2,s8,s3],5,42,6,10,1,2,4267375185003717,36782051544,4404599631891376,62,735⟩,
 ⟨[s0,s10,s1,s2,s3],6,24,8,10,1,2,3227390430862602,32135353452,3365824733558621,69,603⟩,
 ⟨[s0,s10,s1,s2,s3],7,3,10,10,1,2,1662202377438023,26124665769,1798674680752181,76,449⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,15,8,10,1,2,862011510329860,13894426863,914913799996220,40,537⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,24,8,10,1,2,1286001486252627,17986395636,1347767345320846,40,603⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,15,8,10,1,2,1250131043238208,17431666317,1322162091095706,47,537⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,19,8,10,1,2,1476369047371839,19250319105,1552356505059413,47,566⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,14,8,10,1,2,1573241845226846,20514242574,1663408287405095,54,530⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,15,8,10,1,2,1638250713023765,20968905771,1729410519072401,54,537⟩,
 ⟨[s0,s10,s1,s2,s3,s4],5,9,8,10,1,2,1580550207336648,21778166043,1684853019876892,62,493⟩,
 ⟨[s0,s10,s1,s2,s3,s4],6,8,8,10,1,2,1822056670970308,24860742300,1944460786528359,69,486⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,30,8,10,1,2,1592964119727748,20714374818,1660639025063873,40,647⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,48,6,10,1,2,2630710257043881,28898312364,2716112301183724,40,779⟩,
 ⟨[s0,s10,s1,s2,s3,s4],2,54,6,10,1,2,3015430634632960,31626291546,3106741725040709,40,823⟩
]
theorem nBatch_46_ok : nBatch_46.all NormalEntry.ok = true := by decide +kernel
def nBatch_47 : List NormalEntry := [
 ⟨[s0,s10,s1,s2,s3,s4],3,23,8,10,1,2,1711272984252757,21068971893,1791216851770407,47,595⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,25,8,10,1,2,1831963402938022,21978298287,1913885475370710,47,610⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,26,8,10,1,2,1893118160331269,22432961484,1976029335221476,47,617⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,27,8,10,1,2,1954812650489165,22887624681,2038712927836891,47,625⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,28,8,10,1,2,2017046978805124,23342287878,2101936358610369,47,632⟩,
 ⟨[s0,s10,s1,s2,s3,s4],3,52,6,10,1,2,3672787312248929,34254204606,3781415151034630,47,808⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,19,8,10,1,2,1907696342245999,22787558559,2002829603776183,54,566⟩,
 ⟨[s0,s10,s1,s2,s3,s4],4,25,8,10,1,2,2328114323590471,25515537741,2429207768342977,54,610⟩,
 ⟨[s0,s10,s1,s2,s5,s3,s4],4,37,6,10,1,2,3211764855253384,30971496105,3324778666450534,54,698⟩,
 ⟨[s0,s10,s1,s2,s6,s3,s4],4,38,6,10,1,2,3287024031103851,31426159302,3401031206171388,54,705⟩,
 ⟨[s0,s10,s1,s2,s6,s3,s4],4,43,6,10,1,2,3684844548858334,33699475287,3803818543277806,54,742⟩,
 ⟨[s0,s10,s1,s2,s7,s3,s4],4,50,6,10,1,2,4137643590667666,36882117666,4263571132179847,54,793⟩,
 ⟨[s0,s10,s1,s2,s3,s4],5,12,8,10,1,2,1801130213910804,23142155634,1908425902300813,62,515⟩,
 ⟨[s0,s10,s1,s2,s3,s4],5,24,8,10,1,2,2742042448659227,28598113998,2861309640448296,62,603⟩,
 ⟨[s0,s10,s1,s2,s8,s3,s4],5,42,6,10,1,2,4267375185003717,36782051544,4404599631891376,62,735⟩,
 ⟨[s0,s10,s1,s2,s3,s4],6,24,8,10,1,2,3227390430862602,32135353452,3365824733558621,69,603⟩,
 ⟨[s0,s10,s1,s2,s3,s4],7,3,10,10,1,2,1662202377438023,26124665769,1798674680752181,76,449⟩,
 ⟨[s12,s13,s1,s2],2,15,8,10,1,1,729152588641540,10143486750,814327068518255,57,1159⟩,
 ⟨[s12,s13,s1,s2],2,24,8,10,1,1,982312023829088,12124246800,1080720171554283,57,1250⟩,
 ⟨[s12,s13,s1,s2],3,15,8,10,1,1,1077897100204241,13564596750,1194694684671664,67,1159⟩,
 ⟨[s12,s13,s1,s2],3,19,8,10,1,1,1212838983044595,14444934550,1335535243318370,67,1199⟩,
 ⟨[s12,s13,s1,s2],4,14,8,10,1,1,1387299905453710,16765622300,1534241664147385,77,1149⟩,
 ⟨[s12,s13,s1,s2],4,15,8,10,1,1,1426642012057264,16985706750,1575062701115395,77,1159⟩,
 ⟨[s12,s13,s1,s2],5,9,8,10,1,1,1505694702802293,19086310050,1676839345787188,87,1098⟩,
 ⟨[s12,s13,s1,s2],6,8,8,10,1,1,1767361141164265,22287335600,1968615867072468,98,1088⟩,
 ⟨[s12,s13,s1,s2],2,30,8,10,1,1,1161046143229271,13444753500,1268276736186786,57,1311⟩,
 ⟨[s12,s13,s1,s2],2,35,8,10,1,1,1316389713744801,14545175750,1430972344395916,57,1362⟩,
 ⟨[s12,s13,s1,s2],2,41,8,10,1,1,1509812676910088,15865682450,1633217752793523,57,1423⟩,
 ⟨[s12,s13,s1,s2],2,48,8,10,1,1,1745139046711360,17406273600,1878836975365835,57,1494⟩,
 ⟨[s12,s13,s1,s2],2,54,8,10,1,1,1955132699613375,18726780300,2097653073500170,57,1556⟩,
 ⟨[s12,s13,s1,s2],3,23,8,10,1,1,1351077224286954,15325272350,1479672160367081,67,1240⟩,
 ⟨[s12,s13,s1,s2],3,25,8,10,1,1,1421432500352664,15765441250,1552976774335967,67,1261⟩
]
theorem nBatch_47_ok : nBatch_47.all NormalEntry.ok = true := by decide +kernel
def nBatch_48 : List NormalEntry := [
 ⟨[s12,s13,s1,s2],3,26,8,10,1,1,1456919150967795,15985525700,1589938093902686,67,1271⟩,
 ⟨[s12,s13,s1,s2],3,27,8,10,1,1,1492611823931317,16205610150,1627105435817796,67,1281⟩,
 ⟨[s12,s13,s1,s2],3,28,8,10,1,1,1528786970720278,16425694600,1664755251558345,67,1291⟩,
 ⟨[s12,s13,s1,s2],3,34,8,10,1,1,1750436835664991,17746201300,1895253130212586,67,1352⟩,
 ⟨[s12,s13,s1,s2],3,39,8,10,1,1,1940987352108670,18846623550,2093176991414205,67,1403⟩,
 ⟨[s12,s13,s1,s2],3,42,8,10,1,1,2057866996276401,19506876900,2214480642436700,67,1433⟩,
 ⟨[s12,s13,s1,s2],3,44,8,10,1,1,2136848955220073,19947045800,2296411939283548,67,1454⟩,
 ⟨[s12,s13,s1,s2],3,52,8,10,1,1,2461274736662401,21707721400,2632635072338580,67,1535⟩,
 ⟨[s12,s13,s1,s2],4,19,8,10,1,1,1586070709260127,17866044550,1740407119776082,77,1199⟩,
 ⟨[s12,s13,s1,s2],4,25,8,10,1,1,1831394451030952,19186551250,1994604443733643,77,1261⟩,
 ⟨[s12,s13,s1,s2],4,33,8,10,1,1,2172313605421801,20947226850,2347355041040140,77,1342⟩,
 ⟨[s12,s13,s1,s2],4,36,8,10,1,1,2303944058172916,21607480200,2483422284884623,77,1372⟩,
 ⟨[s12,s13,s1,s2],4,37,8,10,1,1,2348245749453382,21827564650,2529202906529545,77,1383⟩,
 ⟨[s12,s13,s1,s2],4,43,8,10,1,1,2618517348289152,23148071350,2808348087552051,77,1444⟩,
 ⟨[s12,s13,s1,s2,s7],4,50,8,10,1,1,3398655930844369,32214364000,3598846708359960,77,1429⟩,
 ⟨[s12,s13,s1,s2],5,12,8,10,1,1,1639613912623286,19746563400,1815208130940153,87,1128⟩,
 ⟨[s12,s13,s1,s2],5,24,8,10,1,1,2193832769470562,22387576800,2387225289115317,87,1250⟩,
 ⟨[s12,s13,s1,s2],5,34,8,10,1,1,2681519462415543,24588421300,2889743899833538,87,1352⟩,
 ⟨[s12,s13,s1,s2],7,4,8,10,1,1,1858972269171430,24828107800,2085853411368025,108,1047⟩,
 ⟨[s12,s13,s1,s2],6,24,8,10,1,1,2597674242612688,25808686800,2822728219563963,98,1250⟩,
 ⟨[s12,s13,s1,s2,s4],2,30,8,10,1,1,1974725249132824,33428036570,2081975825373409,40,647⟩,
 ⟨[s12,s13,s1,s2,s4],2,35,8,10,1,1,2288081733344451,37047422935,2402686866242751,40,683⟩,
 ⟨[s12,s13,s1,s2,s4],2,41,8,10,1,1,2683621802369517,41390686573,2807052403257075,40,727⟩,
 ⟨[s12,s13,s1,s2,s4],2,48,8,10,1,1,3171988539290895,46457827484,3305715519499254,40,779⟩,
 ⟨[s12,s13,s1,s2,s4],2,54,8,10,1,1,3613648540971898,50801091122,3756200989169515,40,823⟩,
 ⟨[s12,s13,s1,s2,s4],3,23,8,10,1,1,2159947626670407,34216754849,2288561454233033,47,595⟩,
 ⟨[s12,s13,s1,s2,s4],3,25,8,10,1,1,2298894653443809,35664509395,2430458826495257,47,610⟩,
 ⟨[s12,s13,s1,s2,s4],3,26,8,10,1,1,2369245404585481,36388386668,2502284750381340,47,617⟩,
 ⟨[s12,s13,s1,s2,s4],3,27,8,10,1,1,2440181015085545,37112263941,2574695533625815,47,625⟩,
 ⟨[s12,s13,s1,s2,s4],3,28,8,10,1,1,2511977999536174,37836141214,2647967690820855,47,632⟩,
 ⟨[s12,s13,s1,s2,s4],3,34,8,10,1,1,2955314157918543,42179404852,3100154885669690,47,676⟩,
 ⟨[s12,s13,s1,s2,s4],3,39,8,10,1,1,3341021354330533,45798791217,3493237945803735,47,713⟩
]
theorem nBatch_48_ok : nBatch_48.all NormalEntry.ok = true := by decide +kernel
def nBatch_49 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s4],3,42,8,10,1,1,3579541041281742,47970423036,3736183150988177,47,735⟩,
 ⟨[s12,s13,s1,s2,s4],3,44,8,10,1,1,3741510501489588,49418177582,3901102956684845,47,749⟩,
 ⟨[s12,s13,s1,s2,s4],3,52,8,10,1,1,4413039992733351,55209195766,4584433829883896,47,808⟩,
 ⟨[s12,s13,s1,s2,s4],4,19,8,10,1,1,2439148270095832,37177104947,2593503991672184,54,566⟩,
 ⟨[s12,s13,s1,s2,s4],4,25,8,10,1,1,2921181575964611,41520368585,3084413902484637,54,610⟩,
 ⟨[s12,s13,s1,s2,s4],4,33,8,10,1,1,3598928324438402,47311386769,3773996124216660,54,669⟩,
 ⟨[s12,s13,s1,s2,s4],4,36,8,10,1,1,3863119958293906,49483018588,4042626060544001,54,691⟩,
 ⟨[s12,s13,s1,s2,s5,s4],4,37,8,10,1,1,3936824209779147,50206895861,4117809746186521,54,698⟩,
 ⟨[s12,s13,s1,s2,s6,s4],4,38,8,10,1,1,4023483576096262,50930773134,4205948546660915,54,705⟩,
 ⟨[s12,s13,s1,s2,s6,s4],4,43,8,10,1,1,4479078122628044,54550159499,4668940263979092,54,742⟩,
 ⟨[s12,s13,s1,s2,s7,s4],4,50,8,10,1,1,5014925430858181,59617300410,5215143611310182,54,793⟩,
 ⟨[s12,s13,s1,s2,s4],5,12,8,10,1,1,2369218164610326,37965823226,2544830602187019,62,515⟩,
 ⟨[s12,s13,s1,s2,s4],5,24,8,10,1,1,3449632800899233,46652350502,3643049585317690,62,603⟩,
 ⟨[s12,s13,s1,s2,s11,s4],5,34,8,10,1,1,4417487975183677,53891123232,4625741715303604,62,676⟩,
 ⟨[s12,s13,s1,s2,s8,s4],5,42,8,10,1,1,5198142116246222,59682141416,5418265420927325,62,735⟩,
 ⟨[s12,s13,s1,s2,s4],6,24,8,10,1,1,4059886192572798,52508209692,4284966869046965,69,603⟩,
 ⟨[s12,s13,s1,s2,s4],7,4,8,10,1,1,2437151477879482,43886523422,2664051678491699,76,456⟩,
 ⟨[s12,s13,s1,s2,s3],2,30,8,10,1,1,1974725249132824,33428036570,2081975825373409,40,647⟩,
 ⟨[s12,s13,s1,s2,s3],2,35,8,10,1,1,2288081733344451,37047422935,2402686866242751,40,683⟩,
 ⟨[s12,s13,s1,s2,s3],2,41,8,10,1,1,2683621802369517,41390686573,2807052403257075,40,727⟩,
 ⟨[s12,s13,s1,s2,s3],2,48,8,10,1,1,3171988539290895,46457827484,3305715519499254,40,779⟩,
 ⟨[s12,s13,s1,s2,s3],2,54,8,10,1,1,3613648540971898,50801091122,3756200989169515,40,823⟩,
 ⟨[s12,s13,s1,s2,s3],3,23,8,10,1,1,2159947626670407,34216754849,2288561454233033,47,595⟩,
 ⟨[s12,s13,s1,s2,s3],3,25,8,10,1,1,2298894653443809,35664509395,2430458826495257,47,610⟩,
 ⟨[s12,s13,s1,s2,s3],3,26,8,10,1,1,2369245404585481,36388386668,2502284750381340,47,617⟩,
 ⟨[s12,s13,s1,s2,s3],3,27,8,10,1,1,2440181015085545,37112263941,2574695533625815,47,625⟩,
 ⟨[s12,s13,s1,s2,s3],3,28,8,10,1,1,2511977999536174,37836141214,2647967690820855,47,632⟩,
 ⟨[s12,s13,s1,s2,s3],3,34,8,10,1,1,2955314157918543,42179404852,3100154885669690,47,676⟩,
 ⟨[s12,s13,s1,s2,s3],3,39,8,10,1,1,3341021354330533,45798791217,3493237945803735,47,713⟩,
 ⟨[s12,s13,s1,s2,s3],3,42,8,10,1,1,3579541041281742,47970423036,3736183150988177,47,735⟩,
 ⟨[s12,s13,s1,s2,s3],3,44,8,10,1,1,3741510501489588,49418177582,3901102956684845,47,749⟩,
 ⟨[s12,s13,s1,s2,s3],3,52,8,10,1,1,4413039992733351,55209195766,4584433829883896,47,808⟩
]
theorem nBatch_49_ok : nBatch_49.all NormalEntry.ok = true := by decide +kernel
def nBatch_50 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s3],4,19,8,10,1,1,2439148270095832,37177104947,2593503991672184,54,566⟩,
 ⟨[s12,s13,s1,s2,s3],4,25,8,10,1,1,2921181575964611,41520368585,3084413902484637,54,610⟩,
 ⟨[s12,s13,s1,s2,s3],4,33,8,10,1,1,3598928324438402,47311386769,3773996124216660,54,669⟩,
 ⟨[s12,s13,s1,s2,s3],4,36,8,10,1,1,3863119958293906,49483018588,4042626060544001,54,691⟩,
 ⟨[s12,s13,s1,s2,s5,s3],4,37,8,10,1,1,3936824209779147,50206895861,4117809746186521,54,698⟩,
 ⟨[s12,s13,s1,s2,s6,s3],4,38,8,10,1,1,4023483576096262,50930773134,4205948546660915,54,705⟩,
 ⟨[s12,s13,s1,s2,s6,s3],4,43,8,10,1,1,4479078122628044,54550159499,4668940263979092,54,742⟩,
 ⟨[s12,s13,s1,s2,s7,s3],4,50,8,10,1,1,5014925430858181,59617300410,5215143611310182,54,793⟩,
 ⟨[s12,s13,s1,s2,s3],5,12,8,10,1,1,2369218164610326,37965823226,2544830602187019,62,515⟩,
 ⟨[s12,s13,s1,s2,s3],5,24,8,10,1,1,3449632800899233,46652350502,3643049585317690,62,603⟩,
 ⟨[s12,s13,s1,s2,s3],5,34,8,10,1,1,4417487975183677,53891123232,4625741715303604,62,676⟩,
 ⟨[s12,s13,s1,s2,s8,s3],5,42,8,10,1,1,5198142116246222,59682141416,5418265420927325,62,735⟩,
 ⟨[s12,s13,s1,s2,s3],6,24,8,10,1,1,4059886192572798,52508209692,4284966869046965,69,603⟩,
 ⟨[s12,s13,s1,s2,s3],7,4,8,10,1,1,2437151477879482,43886523422,2664051678491699,76,456⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,30,8,10,1,1,1974725249132824,33428036570,2081975825373409,40,647⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,35,8,10,1,1,2288081733344451,37047422935,2402686866242751,40,683⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,41,8,10,1,1,2683621802369517,41390686573,2807052403257075,40,727⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,48,8,10,1,1,3171988539290895,46457827484,3305715519499254,40,779⟩,
 ⟨[s12,s13,s1,s2,s3,s4],2,54,8,10,1,1,3613648540971898,50801091122,3756200989169515,40,823⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,23,8,10,1,1,2159947626670407,34216754849,2288561454233033,47,595⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,25,8,10,1,1,2298894653443809,35664509395,2430458826495257,47,610⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,26,8,10,1,1,2369245404585481,36388386668,2502284750381340,47,617⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,27,8,10,1,1,2440181015085545,37112263941,2574695533625815,47,625⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,28,8,10,1,1,2511977999536174,37836141214,2647967690820855,47,632⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,34,8,10,1,1,2955314157918543,42179404852,3100154885669690,47,676⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,39,8,10,1,1,3341021354330533,45798791217,3493237945803735,47,713⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,42,8,10,1,1,3579541041281742,47970423036,3736183150988177,47,735⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,44,8,10,1,1,3741510501489588,49418177582,3901102956684845,47,749⟩,
 ⟨[s12,s13,s1,s2,s3,s4],3,52,8,10,1,1,4413039992733351,55209195766,4584433829883896,47,808⟩,
 ⟨[s12,s13,s1,s2,s3,s4],4,19,8,10,1,1,2439148270095832,37177104947,2593503991672184,54,566⟩,
 ⟨[s12,s13,s1,s2,s3,s4],4,25,8,10,1,1,2921181575964611,41520368585,3084413902484637,54,610⟩,
 ⟨[s12,s13,s1,s2,s3,s4],4,33,8,10,1,1,3598928324438402,47311386769,3773996124216660,54,669⟩
]
theorem nBatch_50_ok : nBatch_50.all NormalEntry.ok = true := by decide +kernel
def nBatch_51 : List NormalEntry := [
 ⟨[s12,s13,s1,s2,s3,s4],4,36,8,10,1,1,3863119958293906,49483018588,4042626060544001,54,691⟩,
 ⟨[s12,s13,s1,s2,s5,s3,s4],4,37,8,10,1,1,3936824209779147,50206895861,4117809746186521,54,698⟩,
 ⟨[s12,s13,s1,s2,s6,s3,s4],4,38,8,10,1,1,4023483576096262,50930773134,4205948546660915,54,705⟩,
 ⟨[s12,s13,s1,s2,s6,s3,s4],4,43,8,10,1,1,4479078122628044,54550159499,4668940263979092,54,742⟩,
 ⟨[s12,s13,s1,s2,s7,s3,s4],4,50,8,10,1,1,5014925430858181,59617300410,5215143611310182,54,793⟩,
 ⟨[s12,s13,s1,s2,s3,s4],5,12,8,10,1,1,2369218164610326,37965823226,2544830602187019,62,515⟩,
 ⟨[s12,s13,s1,s2,s3,s4],5,24,8,10,1,1,3449632800899233,46652350502,3643049585317690,62,603⟩,
 ⟨[s12,s13,s1,s2,s3,s4],5,34,8,10,1,1,4417487975183677,53891123232,4625741715303604,62,676⟩,
 ⟨[s12,s13,s1,s2,s8,s3,s4],5,42,8,10,1,1,5198142116246222,59682141416,5418265420927325,62,735⟩,
 ⟨[s12,s13,s1,s2,s3,s4],6,24,8,10,1,1,4059886192572798,52508209692,4284966869046965,69,603⟩,
 ⟨[s12,s13,s1,s2,s3,s4],7,4,8,10,1,1,2437151477879482,43886523422,2664051678491699,76,456⟩,
 ⟨[s0,s13,s1,s2],2,15,8,10,1,2,457292774716698,6279704550,510187449660745,57,1159⟩,
 ⟨[s0,s13,s1,s2],2,24,8,10,1,2,634234660259501,7567696080,695990100628164,57,1250⟩,
 ⟨[s0,s13,s1,s2],3,15,8,10,1,2,683297215010022,8346230550,755319177431753,67,1159⟩,
 ⟨[s0,s13,s1,s2],3,19,8,10,1,2,779155171824818,8918671230,855132297864517,67,1199⟩,
 ⟨[s0,s13,s1,s2],4,14,8,10,1,2,881381570765650,10269646380,971537768347705,77,1149⟩,
 ⟨[s0,s13,s1,s2],4,15,8,10,1,2,909301792180554,10412756550,1000451042079969,77,1159⟩,
 ⟨[s0,s13,s1,s2],5,9,8,10,1,2,942300200625893,11620621530,1046592855621624,87,1098⟩,
 ⟨[s0,s13,s1,s2],6,8,8,10,1,2,1104529335207431,13544037360,1226922134060542,98,1088⟩,
 ⟨[s0,s13,s1,s2],2,30,8,10,1,2,758545217571126,8426357100,826207834889533,57,1311⟩,
 ⟨[s0,s13,s1,s2],2,35,8,10,1,2,868074779214594,9141907950,940660043991121,57,1362⟩,
 ⟨[s0,s13,s1,s2],2,41,8,10,1,2,1009045113628100,10000568970,1087537555354371,57,1423⟩,
 ⟨[s0,s13,s1,s2],3,23,8,10,1,2,877279334979906,9491111910,957211624637573,67,1240⟩,
 ⟨[s0,s13,s1,s2],3,25,8,10,1,2,927187336742522,9777332250,1009097208209173,67,1261⟩,
 ⟨[s0,s13,s1,s2],3,26,8,10,1,2,952352793801893,9920442420,1035251456173036,67,1271⟩,
 ⟨[s0,s13,s1,s2],3,27,8,10,1,2,977659234315582,10063552590,1061546687591217,67,1281⟩,
 ⟨[s0,s13,s1,s2],3,28,8,10,1,2,1003106696860108,10206662760,1087982941040235,67,1291⟩,
 ⟨[s0,s13,s1,s2],3,34,8,10,1,2,1159940312870296,11065323780,1250749302477375,67,1352⟩,
 ⟨[s0,s13,s1,s2],3,39,8,10,1,2,1300860209436190,11780874630,1396613153565729,67,1403⟩,
 ⟨[s0,s13,s1,s2],3,42,8,10,1,2,1387468410938152,12210205140,1486187727781167,67,1433⟩,
 ⟨[s0,s13,s1,s2],3,44,8,10,1,2,1446063961578119,12496425480,1546760860230118,67,1454⟩,
 ⟨[s0,s13,s1,s2],4,19,8,10,1,2,1023790928214495,10985197230,1118912387383350,77,1199⟩
]
theorem nBatch_51_ok : nBatch_51.all NormalEntry.ok = true := by decide +kernel
def nBatch_52 : List NormalEntry := [
 ⟨[s0,s13,s1,s2],4,25,8,10,1,2,1199774173425096,11843858250,1300853946498111,77,1261⟩,
 ⟨[s0,s13,s1,s2],4,33,8,10,1,2,1442313548400548,12988739610,1551337740012443,77,1342⟩,
 ⟨[s0,s13,s1,s2],4,36,8,10,1,2,1540446992267011,13418070120,1652450340830986,77,1372⟩,
 ⟨[s0,s13,s1,s2],4,37,8,10,1,2,1573576906388232,13561180290,1686573307269567,77,1383⟩,
 ⟨[s0,s13,s1,s2],4,43,8,10,1,2,1775954969406344,14419841310,1894909684191839,77,1444⟩,
 ⟨[s0,s13,s1,s2,s7],4,50,6,10,0,1,2486177827084471,19967522400,2612088454001386,77,1429⟩,
 ⟨[s0,s13,s1,s2],5,12,8,10,1,2,1038200366686939,12049952040,1145484962873354,87,1128⟩,
 ⟨[s0,s13,s1,s2],5,24,8,10,1,2,1438019635515815,13767274080,1557271996464966,87,1250⟩,
 ⟨[s0,s13,s1,s2],5,34,8,10,1,2,1789462049752403,15198375780,1918687548003834,87,1352⟩,
 ⟨[s0,s13,s1,s2],7,4,8,10,1,2,1137092524133806,15038122680,1274559434350669,108,1047⟩,
 ⟨[s0,s13,s1,s2],6,25,8,10,1,2,1744948621796105,15976910250,1884368198081848,98,1261⟩,
 ⟨[s0,s13,s1,s2,s4],2,15,8,10,1,2,853758847780611,13894426863,906661137446971,40,537⟩,
 ⟨[s0,s13,s1,s2,s4],2,24,8,10,1,2,1270799978907076,17986395636,1332565837975295,40,603⟩,
 ⟨[s0,s13,s1,s2,s4],3,15,8,10,1,2,1232954227998466,17431666317,1304985275855964,47,537⟩,
 ⟨[s0,s13,s1,s2,s4],3,19,8,10,1,2,1455388181486343,19250319105,1531375639173917,47,566⟩,
 ⟨[s0,s13,s1,s2,s4],4,14,8,10,1,2,1547619230804933,20514242574,1637785672983182,54,530⟩,
 ⟨[s0,s13,s1,s2,s4],4,15,8,10,1,2,1612149745093529,20968905771,1703309551142165,54,537⟩,
 ⟨[s0,s13,s1,s2,s4],5,9,8,10,1,2,1548879347769094,21778166043,1653182160309338,62,493⟩,
 ⟨[s0,s13,s1,s2,s4],6,8,8,10,1,2,1782655156135228,24860742300,1905059271693279,69,486⟩,
 ⟨[s0,s13,s1,s2,s4],2,30,8,10,1,2,1572224323474678,20714374818,1639899228810803,40,647⟩,
 ⟨[s0,s13,s1,s2,s4],2,35,8,10,1,2,1839766798814244,22987690803,1912365909373624,40,683⟩,
 ⟨[s0,s13,s1,s2,s4],2,41,8,10,1,2,2182854239087528,25715669985,2261362395914814,40,727⟩,
 ⟨[s0,s13,s1,s2,s4],3,23,8,10,1,2,1686149737363360,21068971893,1766093604881010,47,595⟩,
 ⟨[s0,s13,s1,s2,s4],3,25,8,10,1,2,1804649489833667,21978298287,1886571562266355,47,610⟩,
 ⟨[s0,s13,s1,s2,s4],3,26,8,10,1,2,1864679047419579,22432961484,1947590222309786,47,617⟩,
 ⟨[s0,s13,s1,s2,s4],3,27,8,10,1,2,1925228425469810,22887624681,2009128702817536,47,625⟩,
 ⟨[s0,s13,s1,s2,s4],3,28,8,10,1,2,1986297725676005,23342287878,2071187105481250,47,632⟩,
 ⟨[s0,s13,s1,s2,s4],3,34,8,10,1,2,2364817635123848,26070267060,2455641629674207,47,676⟩,
 ⟨[s0,s13,s1,s2,s4],3,39,8,10,1,2,2700894211658053,28343583045,2796663718496007,47,713⟩,
 ⟨[s0,s13,s1,s2,s4],3,42,8,10,1,2,2909142455943493,29707572636,3007879270154004,47,735⟩,
 ⟨[s0,s13,s1,s2,s4],3,44,8,10,1,2,3050725507847634,30616899030,3151440526973183,47,749⟩,
 ⟨[s0,s13,s1,s2,s4],4,19,8,10,1,2,1876868489050200,22787558559,1972001750580384,54,566⟩
]
theorem nBatch_52_ok : nBatch_52.all NormalEntry.ok = true := by decide +kernel
def nBatch_53 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s4],4,25,8,10,1,2,2289561298358754,25515537741,2390654743111260,54,610⟩,
 ⟨[s0,s13,s1,s2,s4],4,33,8,10,1,2,2868928267417149,29152843317,2977968623132751,54,669⟩,
 ⟨[s0,s13,s1,s2,s4],4,36,8,10,1,2,3099622892388001,30516832908,3211643339714764,54,691⟩,
 ⟨[s0,s13,s1,s2,s5,s4],4,37,8,10,1,2,3162155366713998,30971496105,3275169177911148,54,698⟩,
 ⟨[s0,s13,s1,s2,s6,s4],4,38,8,10,1,2,3237601867172509,31426159302,3351609042240046,54,705⟩,
 ⟨[s0,s13,s1,s2,s6,s4],4,43,8,10,1,2,3636515743745235,33699475287,3755489738164707,54,742⟩,
 ⟨[s0,s13,s1,s2,s7,s4],4,50,6,10,0,1,4102447327098283,36882117666,4228374868610464,54,793⟩,
 ⟨[s0,s13,s1,s2,s4],5,12,8,10,1,2,1767804618673979,23142155634,1875100307063988,62,515⟩,
 ⟨[s0,s13,s1,s2,s4],5,24,8,10,1,2,2693819666944487,28598113998,2813086858733556,62,603⟩,
 ⟨[s0,s13,s1,s2,s11,s4],5,34,8,10,1,2,3525430562520537,33144745968,3654674007142156,62,676⟩,
 ⟨[s0,s13,s1,s2,s8,s4],5,42,8,10,1,2,4206252193075316,36782051544,4343476639962975,62,735⟩,
 ⟨[s0,s13,s1,s2,s4],6,25,8,10,1,2,3259386045606920,32590016649,3398822234999062,69,610⟩,
 ⟨[s0,s13,s1,s2,s4],7,4,8,10,1,2,1722102046371481,26579328966,1859580497794630,76,456⟩,
 ⟨[s0,s13,s1,s2,s3],2,15,8,10,1,2,853758847780611,13894426863,906661137446971,40,537⟩,
 ⟨[s0,s13,s1,s2,s3],2,24,8,10,1,2,1270799978907076,17986395636,1332565837975295,40,603⟩,
 ⟨[s0,s13,s1,s2,s3],3,15,8,10,1,2,1232954227998466,17431666317,1304985275855964,47,537⟩,
 ⟨[s0,s13,s1,s2,s3],3,19,8,10,1,2,1455388181486343,19250319105,1531375639173917,47,566⟩,
 ⟨[s0,s13,s1,s2,s3],4,14,8,10,1,2,1547619230804933,20514242574,1637785672983182,54,530⟩,
 ⟨[s0,s13,s1,s2,s3],4,15,8,10,1,2,1612149745093529,20968905771,1703309551142165,54,537⟩,
 ⟨[s0,s13,s1,s2,s3],5,9,8,10,1,2,1548879347769094,21778166043,1653182160309338,62,493⟩,
 ⟨[s0,s13,s1,s2,s3],6,8,8,10,1,2,1782655156135228,24860742300,1905059271693279,69,486⟩,
 ⟨[s0,s13,s1,s2,s3],2,30,8,10,1,2,1572224323474678,20714374818,1639899228810803,40,647⟩,
 ⟨[s0,s13,s1,s2,s3],2,35,8,10,1,2,1839766798814244,22987690803,1912365909373624,40,683⟩,
 ⟨[s0,s13,s1,s2,s3],2,41,8,10,1,2,2182854239087528,25715669985,2261362395914814,40,727⟩,
 ⟨[s0,s13,s1,s2,s3],3,23,8,10,1,2,1686149737363360,21068971893,1766093604881010,47,595⟩,
 ⟨[s0,s13,s1,s2,s3],3,25,8,10,1,2,1804649489833667,21978298287,1886571562266355,47,610⟩,
 ⟨[s0,s13,s1,s2,s3],3,26,8,10,1,2,1864679047419579,22432961484,1947590222309786,47,617⟩,
 ⟨[s0,s13,s1,s2,s3],3,27,8,10,1,2,1925228425469810,22887624681,2009128702817536,47,625⟩,
 ⟨[s0,s13,s1,s2,s3],3,28,8,10,1,2,1986297725676005,23342287878,2071187105481250,47,632⟩,
 ⟨[s0,s13,s1,s2,s3],3,34,8,10,1,2,2364817635123848,26070267060,2455641629674207,47,676⟩,
 ⟨[s0,s13,s1,s2,s3],3,39,8,10,1,2,2700894211658053,28343583045,2796663718496007,47,713⟩,
 ⟨[s0,s13,s1,s2,s3],3,42,8,10,1,2,2909142455943493,29707572636,3007879270154004,47,735⟩
]
theorem nBatch_53_ok : nBatch_53.all NormalEntry.ok = true := by decide +kernel
def nBatch_54 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s3],3,44,8,10,1,2,3050725507847634,30616899030,3151440526973183,47,749⟩,
 ⟨[s0,s13,s1,s2,s3],4,19,8,10,1,2,1876868489050200,22787558559,1972001750580384,54,566⟩,
 ⟨[s0,s13,s1,s2,s3],4,25,8,10,1,2,2289561298358754,25515537741,2390654743111260,54,610⟩,
 ⟨[s0,s13,s1,s2,s3],4,33,8,10,1,2,2868928267417149,29152843317,2977968623132751,54,669⟩,
 ⟨[s0,s13,s1,s2,s3],4,36,8,10,1,2,3099622892388001,30516832908,3211643339714764,54,691⟩,
 ⟨[s0,s13,s1,s2,s5,s3],4,37,8,10,1,2,3162155366713998,30971496105,3275169177911148,54,698⟩,
 ⟨[s0,s13,s1,s2,s6,s3],4,38,8,10,1,2,3237601867172509,31426159302,3351609042240046,54,705⟩,
 ⟨[s0,s13,s1,s2,s6,s3],4,43,8,10,1,2,3636515743745235,33699475287,3755489738164707,54,742⟩,
 ⟨[s0,s13,s1,s2,s7,s3],4,50,6,10,0,1,4102447327098283,36882117666,4228374868610464,54,793⟩,
 ⟨[s0,s13,s1,s2,s3],5,12,8,10,1,2,1767804618673979,23142155634,1875100307063988,62,515⟩,
 ⟨[s0,s13,s1,s2,s3],5,24,8,10,1,2,2693819666944487,28598113998,2813086858733556,62,603⟩,
 ⟨[s0,s13,s1,s2,s3],5,34,8,10,1,2,3525430562520537,33144745968,3654674007142156,62,676⟩,
 ⟨[s0,s13,s1,s2,s8,s3],5,42,8,10,1,2,4206252193075316,36782051544,4343476639962975,62,735⟩,
 ⟨[s0,s13,s1,s2,s3],6,25,8,10,1,2,3259386045606920,32590016649,3398822234999062,69,610⟩,
 ⟨[s0,s13,s1,s2,s3],7,4,8,10,1,2,1722102046371481,26579328966,1859580497794630,76,456⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,15,8,10,1,2,853758847780611,13894426863,906661137446971,40,537⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,24,8,10,1,2,1270799978907076,17986395636,1332565837975295,40,603⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,15,8,10,1,2,1232954227998466,17431666317,1304985275855964,47,537⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,19,8,10,1,2,1455388181486343,19250319105,1531375639173917,47,566⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,14,8,10,1,2,1547619230804933,20514242574,1637785672983182,54,530⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,15,8,10,1,2,1612149745093529,20968905771,1703309551142165,54,537⟩,
 ⟨[s0,s13,s1,s2,s3,s4],5,9,8,10,1,2,1548879347769094,21778166043,1653182160309338,62,493⟩,
 ⟨[s0,s13,s1,s2,s3,s4],6,8,8,10,1,2,1782655156135228,24860742300,1905059271693279,69,486⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,30,8,10,1,2,1572224323474678,20714374818,1639899228810803,40,647⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,35,8,10,1,2,1839766798814244,22987690803,1912365909373624,40,683⟩,
 ⟨[s0,s13,s1,s2,s3,s4],2,41,8,10,1,2,2182854239087528,25715669985,2261362395914814,40,727⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,23,8,10,1,2,1686149737363360,21068971893,1766093604881010,47,595⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,25,8,10,1,2,1804649489833667,21978298287,1886571562266355,47,610⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,26,8,10,1,2,1864679047419579,22432961484,1947590222309786,47,617⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,27,8,10,1,2,1925228425469810,22887624681,2009128702817536,47,625⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,28,8,10,1,2,1986297725676005,23342287878,2071187105481250,47,632⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,34,8,10,1,2,2364817635123848,26070267060,2455641629674207,47,676⟩
]
theorem nBatch_54_ok : nBatch_54.all NormalEntry.ok = true := by decide +kernel
def nBatch_55 : List NormalEntry := [
 ⟨[s0,s13,s1,s2,s3,s4],3,39,8,10,1,2,2700894211658053,28343583045,2796663718496007,47,713⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,42,8,10,1,2,2909142455943493,29707572636,3007879270154004,47,735⟩,
 ⟨[s0,s13,s1,s2,s3,s4],3,44,8,10,1,2,3050725507847634,30616899030,3151440526973183,47,749⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,19,8,10,1,2,1876868489050200,22787558559,1972001750580384,54,566⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,25,8,10,1,2,2289561298358754,25515537741,2390654743111260,54,610⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,33,8,10,1,2,2868928267417149,29152843317,2977968623132751,54,669⟩,
 ⟨[s0,s13,s1,s2,s3,s4],4,36,8,10,1,2,3099622892388001,30516832908,3211643339714764,54,691⟩,
 ⟨[s0,s13,s1,s2,s5,s3,s4],4,37,8,10,1,2,3162155366713998,30971496105,3275169177911148,54,698⟩,
 ⟨[s0,s13,s1,s2,s6,s3,s4],4,38,8,10,1,2,3237601867172509,31426159302,3351609042240046,54,705⟩,
 ⟨[s0,s13,s1,s2,s6,s3,s4],4,43,8,10,1,2,3636515743745235,33699475287,3755489738164707,54,742⟩,
 ⟨[s0,s13,s1,s2,s7,s3,s4],4,50,6,10,0,1,4102447327098283,36882117666,4228374868610464,54,793⟩,
 ⟨[s0,s13,s1,s2,s3,s4],5,12,8,10,1,2,1767804618673979,23142155634,1875100307063988,62,515⟩,
 ⟨[s0,s13,s1,s2,s3,s4],5,24,8,10,1,2,2693819666944487,28598113998,2813086858733556,62,603⟩,
 ⟨[s0,s13,s1,s2,s3,s4],5,34,8,10,1,2,3525430562520537,33144745968,3654674007142156,62,676⟩,
 ⟨[s0,s13,s1,s2,s8,s3,s4],5,42,8,10,1,2,4206252193075316,36782051544,4343476639962975,62,735⟩,
 ⟨[s0,s13,s1,s2,s3,s4],6,25,8,10,1,2,3259386045606920,32590016649,3398822234999062,69,610⟩,
 ⟨[s0,s13,s1,s2,s3,s4],7,4,8,10,1,2,1722102046371481,26579328966,1859580497794630,76,456⟩,
 ⟨[s9,s10,s13,s1,s2],2,15,8,10,1,1,521426943164903,7539297000,584854959633166,57,1159⟩,
 ⟨[s9,s10,s13,s1,s2],2,24,8,10,1,1,713193500083157,9058027200,786959092290514,57,1250⟩,
 ⟨[s9,s10,s13,s1,s2],3,15,8,10,1,1,777324567275154,10043337000,863915866721114,67,1159⟩,
 ⟨[s9,s10,s13,s1,s2],3,19,8,10,1,1,880078740282068,10718328200,971281563485764,67,1199⟩,
 ⟨[s9,s10,s13,s1,s2],4,14,8,10,1,1,1003460751536274,12378629200,1112058191607629,77,1149⟩,
 ⟨[s9,s10,s13,s1,s2],4,15,8,10,1,1,1033588456971265,12547377000,1143343039394922,77,1159⟩,
 ⟨[s9,s10,s13,s1,s2],5,9,8,10,1,1,1082346720584296,14038930200,1208296163394630,87,1098⟩,
 ⟨[s9,s10,s13,s1,s2],6,8,8,10,1,1,1270657649271684,16374222400,1418579141404469,98,1088⟩,
 ⟨[s9,s10,s13,s1,s2],2,30,8,10,1,1,849070327934952,10070514000,929727637301705,57,1311⟩,
 ⟨[s9,s10,s13,s1,s2],2,35,8,10,1,1,966756679505841,10914253000,1053157086505424,57,1362⟩,
 ⟨[s9,s10,s13,s1,s2],2,41,8,10,1,1,1113327036276131,11926739800,1206619160435110,57,1423⟩,
 ⟨[s9,s10,s13,s1,s2],2,48,8,10,1,1,1293090798800255,13107974400,1394423259645196,57,1494⟩,
 ⟨[s9,s10,s13,s1,s2],3,23,8,10,1,1,986448924019236,11393319400,1082263270980668,67,1240⟩,
 ⟨[s9,s10,s13,s1,s2],3,25,8,10,1,1,1040606170717950,11730815000,1138726279558250,67,1261⟩,
 ⟨[s9,s10,s13,s1,s2],3,26,8,10,1,1,1067927809152900,11899562800,1167200798932634,67,1271⟩
]
theorem nBatch_55_ok : nBatch_55.all NormalEntry.ok = true := by decide +kernel
def nBatch_56 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2],3,27,8,10,1,1,1095411470182511,12068310600,1195837340901679,67,1281⟩,
 ⟨[s9,s10,s13,s1,s2],3,28,8,10,1,1,1123057191989283,12237058400,1224635943647885,67,1291⟩,
 ⟨[s9,s10,s13,s1,s2],3,34,8,10,1,1,1292333807772595,13249545200,1400829845067801,67,1352⟩,
 ⟨[s9,s10,s13,s1,s2],3,39,8,10,1,1,1437853322664810,14093284200,1552113764657186,67,1403⟩,
 ⟨[s9,s10,s13,s1,s2],3,42,8,10,1,1,1527109295874371,14599527600,1644828380685049,67,1433⟩,
 ⟨[s9,s10,s13,s1,s2],3,44,8,10,1,1,1587787407289364,14937023200,1707812253978910,67,1454⟩,
 ⟨[s9,s10,s13,s1,s2],3,52,8,10,1,1,1838292219836178,16287005600,1967540114041196,67,1535⟩,
 ⟨[s9,s10,s13,s1,s2],4,19,8,10,1,1,1155739274272213,13222368200,1270122426105078,77,1199⟩,
 ⟨[s9,s10,s13,s1,s2],4,25,8,10,1,1,1345777954525484,14234855000,1467103960472161,77,1261⟩,
 ⟨[s9,s10,s13,s1,s2],4,33,8,10,1,1,1608236101718422,15584837400,1738819246483515,77,1342⟩,
 ⟨[s9,s10,s13,s1,s2],4,36,8,10,1,1,1709331291765488,16091080800,1843385863587487,77,1372⟩,
 ⟨[s9,s10,s13,s1,s2],4,37,8,10,1,1,1743353718954051,16259828600,1878565433128352,77,1383⟩,
 ⟨[s9,s10,s13,s1,s2,s7],4,50,8,10,1,1,2658368637763514,23961896000,2808628710863741,77,1429⟩,
 ⟨[s9,s10,s13,s1,s2],5,12,8,10,1,1,1185401075921395,14545173600,1314834730027239,87,1128⟩,
 ⟨[s9,s10,s13,s1,s2],5,24,8,10,1,1,1613953231894215,16570147200,1757323731182099,87,1250⟩,
 ⟨[s9,s10,s13,s1,s2],5,34,8,10,1,1,1991211303388039,18257625200,2146195840327623,87,1352⟩,
 ⟨[s9,s10,s13,s1,s2],7,5,8,10,1,1,1363317157967394,18372019000,1530862323415082,108,1057⟩,
 ⟨[s9,s10,s13,s1,s2],7,7,8,10,1,1,1449434346297020,18709514600,1619319364926520,108,1077⟩,
 ⟨[s9,s10,s13,s1,s2],6,24,8,10,1,1,1914207258652507,19074187200,2080779393633900,98,1250⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,15,8,10,1,1,917893016228815,16716411880,981330209811958,40,537⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,24,8,10,1,1,1349758818730732,21602908816,1423536955819705,40,603⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,15,8,10,1,1,1326981580263597,21002537040,1413583838909597,47,537⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,19,8,10,1,1,1556311749943593,23174313456,1647527029132545,47,566⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,14,8,10,1,1,1669698411575557,24745718096,1778308218735808,54,530⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,15,8,10,1,1,1736436409884240,25288662200,1846203733593097,54,537⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,9,8,10,1,1,1688925867727496,26317122736,1814887588730366,62,493⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,8,8,10,1,1,1948783470199481,30060303792,2096718648413658,69,486⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,30,8,10,1,1,1662749433838504,24860573440,1743421533264697,40,647⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,35,8,10,1,1,1938448699105492,27575293960,2024865767146035,40,683⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,41,8,10,1,1,2287136161735559,30832958584,2380447192113322,40,727⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,48,8,10,1,1,2719940291379790,34633567312,2821294277817643,40,779⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,23,8,10,1,1,1795319326402690,25346089872,1891147626134594,47,595⟩
]
theorem nBatch_56_ok : nBatch_56.all NormalEntry.ok = true := by decide +kernel
def nBatch_57 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s4],3,25,8,10,1,1,1918068323809095,26431978080,2016203133812475,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,26,8,10,1,1,1980254062770585,26974922184,2079542127909703,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,27,8,10,1,1,2042980661336739,27517866288,2143421981611595,47,625⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,28,8,10,1,1,2106248220805179,28060810392,2207842796215773,47,632⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,34,8,10,1,1,2497211130026147,31318475016,2605725236251169,47,676⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,39,8,10,1,1,2837887324886674,34033195536,2952167706790386,47,713⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,42,8,10,1,1,3048783340879712,35662027848,3166523488190638,47,735⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,44,8,10,1,1,3192448953558880,36747916056,3312495611141282,47,749⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,52,8,10,1,1,3790057475907127,41091468888,3919330174575433,47,808⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,19,8,10,1,1,2008816835107918,27460438616,2123214225011199,54,566⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,25,8,10,1,1,2435565079459142,30718103240,2556907568654059,54,610⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,33,8,10,1,1,3034850820735023,35061656072,3165453442318788,54,669⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,36,8,10,1,1,3268507191886478,36690488384,3402582363116061,54,691⟩,
 ⟨[s9,s10,s13,s1,s2,s5,s4],4,37,8,10,1,1,3331932179279816,37233432488,3467164867058005,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s4],4,38,8,10,1,1,3408261852954980,37776376592,3544652057281775,54,705⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s4],4,43,8,10,1,1,3811506989508067,40491097112,3953684776577892,54,742⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s4],4,50,8,10,1,1,4274638137777326,44291705840,4424918540687393,54,793⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,12,8,10,1,1,1915005327908435,27945955048,2044452382795727,62,515⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,24,8,10,1,1,2869753263322886,34461284296,3013141653747866,62,603⟩,
 ⟨[s9,s10,s13,s1,s2,s11,s4],5,34,8,10,1,1,3727179816156173,39890725336,3882185986195893,62,676⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s4],5,42,8,10,1,1,4414810226358941,44234278168,4579110620090453,62,735⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,24,8,10,1,1,3376419208612617,38747409456,3543011016816266,69,603⟩,
 ⟨[s9,s10,s13,s1,s2,s4],7,5,8,10,1,1,1999080264593983,32717596640,2166639775619311,76,464⟩,
 ⟨[s9,s10,s13,s1,s2,s4],7,7,8,10,1,1,2187658642399892,33803484848,2357558754999640,76,478⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,15,8,10,1,1,917893016228815,16716411880,981330209811958,40,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,24,8,10,1,1,1349758818730732,21602908816,1423536955819705,40,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,15,8,10,1,1,1326981580263597,21002537040,1413583838909597,47,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,19,8,10,1,1,1556311749943593,23174313456,1647527029132545,47,566⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,14,8,10,1,1,1669698411575557,24745718096,1778308218735808,54,530⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,15,8,10,1,1,1736436409884240,25288662200,1846203733593097,54,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,9,8,10,1,1,1688925867727496,26317122736,1814887588730366,62,493⟩,
 ⟨[s9,s10,s13,s1,s2,s3],6,8,8,10,1,1,1948783470199481,30060303792,2096718648413658,69,486⟩
]
theorem nBatch_57_ok : nBatch_57.all NormalEntry.ok = true := by decide +kernel
def nBatch_58 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s3],2,30,8,10,1,1,1662749433838504,24860573440,1743421533264697,40,647⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,35,8,10,1,1,1938448699105492,27575293960,2024865767146035,40,683⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,41,8,10,1,1,2287136161735559,30832958584,2380447192113322,40,727⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,48,8,10,1,1,2719940291379790,34633567312,2821294277817643,40,779⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,23,8,10,1,1,1795319326402690,25346089872,1891147626134594,47,595⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,25,8,10,1,1,1918068323809095,26431978080,2016203133812475,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,26,8,10,1,1,1980254062770585,26974922184,2079542127909703,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,27,8,10,1,1,2042980661336739,27517866288,2143421981611595,47,625⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,28,8,10,1,1,2106248220805179,28060810392,2207842796215773,47,632⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,34,8,10,1,1,2497211130026147,31318475016,2605725236251169,47,676⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,39,8,10,1,1,2837887324886674,34033195536,2952167706790386,47,713⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,42,8,10,1,1,3048783340879712,35662027848,3166523488190638,47,735⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,44,8,10,1,1,3192448953558880,36747916056,3312495611141282,47,749⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,52,8,10,1,1,3790057475907127,41091468888,3919330174575433,47,808⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,19,8,10,1,1,2008816835107918,27460438616,2123214225011199,54,566⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,25,8,10,1,1,2435565079459142,30718103240,2556907568654059,54,610⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,33,8,10,1,1,3034850820735023,35061656072,3165453442318788,54,669⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,36,8,10,1,1,3268507191886478,36690488384,3402582363116061,54,691⟩,
 ⟨[s9,s10,s13,s1,s2,s5,s3],4,37,8,10,1,1,3331932179279816,37233432488,3467164867058005,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s3],4,38,8,10,1,1,3408261852954980,37776376592,3544652057281775,54,705⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s3],4,43,8,10,1,1,3811506989508067,40491097112,3953684776577892,54,742⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s3],4,50,8,10,1,1,4274638137777326,44291705840,4424918540687393,54,793⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,12,8,10,1,1,1915005327908435,27945955048,2044452382795727,62,515⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,24,8,10,1,1,2869753263322886,34461284296,3013141653747866,62,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,34,8,10,1,1,3727179816156173,39890725336,3882185986195893,62,676⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s3],5,42,8,10,1,1,4414810226358941,44234278168,4579110620090453,62,735⟩,
 ⟨[s9,s10,s13,s1,s2,s3],6,24,8,10,1,1,3376419208612617,38747409456,3543011016816266,69,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3],7,5,8,10,1,1,1999080264593983,32717596640,2166639775619311,76,464⟩,
 ⟨[s9,s10,s13,s1,s2,s3],7,7,8,10,1,1,2187658642399892,33803484848,2357558754999640,76,478⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,15,8,10,1,1,917893016228815,16716411880,981330209811958,40,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,24,8,10,1,1,1349758818730732,21602908816,1423536955819705,40,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,15,8,10,1,1,1326981580263597,21002537040,1413583838909597,47,537⟩
]
theorem nBatch_58_ok : nBatch_58.all NormalEntry.ok = true := by decide +kernel
def nBatch_59 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,19,8,10,1,1,1556311749943593,23174313456,1647527029132545,47,566⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,14,8,10,1,1,1669698411575557,24745718096,1778308218735808,54,530⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,15,8,10,1,1,1736436409884240,25288662200,1846203733593097,54,537⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],5,9,8,10,1,1,1688925867727496,26317122736,1814887588730366,62,493⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],6,8,8,10,1,1,1948783470199481,30060303792,2096718648413658,69,486⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,30,8,10,1,1,1662749433838504,24860573440,1743421533264697,40,647⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,35,8,10,1,1,1938448699105492,27575293960,2024865767146035,40,683⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,41,8,10,1,1,2287136161735559,30832958584,2380447192113322,40,727⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],2,48,8,10,1,1,2719940291379790,34633567312,2821294277817643,40,779⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,23,8,10,1,1,1795319326402690,25346089872,1891147626134594,47,595⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,25,8,10,1,1,1918068323809095,26431978080,2016203133812475,47,610⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,26,8,10,1,1,1980254062770585,26974922184,2079542127909703,47,617⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,27,8,10,1,1,2042980661336739,27517866288,2143421981611595,47,625⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,28,8,10,1,1,2106248220805179,28060810392,2207842796215773,47,632⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,34,8,10,1,1,2497211130026147,31318475016,2605725236251169,47,676⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,39,8,10,1,1,2837887324886674,34033195536,2952167706790386,47,713⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,42,8,10,1,1,3048783340879712,35662027848,3166523488190638,47,735⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,44,8,10,1,1,3192448953558880,36747916056,3312495611141282,47,749⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],3,52,8,10,1,1,3790057475907127,41091468888,3919330174575433,47,808⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,19,8,10,1,1,2008816835107918,27460438616,2123214225011199,54,566⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,25,8,10,1,1,2435565079459142,30718103240,2556907568654059,54,610⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,33,8,10,1,1,3034850820735023,35061656072,3165453442318788,54,669⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],4,36,8,10,1,1,3268507191886478,36690488384,3402582363116061,54,691⟩,
 ⟨[s9,s10,s13,s1,s2,s5,s3,s4],4,37,8,10,1,1,3331932179279816,37233432488,3467164867058005,54,698⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s3,s4],4,38,8,10,1,1,3408261852954980,37776376592,3544652057281775,54,705⟩,
 ⟨[s9,s10,s13,s1,s2,s6,s3,s4],4,43,8,10,1,1,3811506989508067,40491097112,3953684776577892,54,742⟩,
 ⟨[s9,s10,s13,s1,s2,s7,s3,s4],4,50,8,10,1,1,4274638137777326,44291705840,4424918540687393,54,793⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],5,12,8,10,1,1,1915005327908435,27945955048,2044452382795727,62,515⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],5,24,8,10,1,1,2869753263322886,34461284296,3013141653747866,62,603⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],5,34,8,10,1,1,3727179816156173,39890725336,3882185986195893,62,676⟩,
 ⟨[s9,s10,s13,s1,s2,s8,s3,s4],5,42,8,10,1,1,4414810226358941,44234278168,4579110620090453,62,735⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],6,24,8,10,1,1,3376419208612617,38747409456,3543011016816266,69,603⟩
]
theorem nBatch_59_ok : nBatch_59.all NormalEntry.ok = true := by decide +kernel
def nBatch_60 : List NormalEntry := [
 ⟨[s9,s10,s13,s1,s2,s3,s4],7,5,8,10,1,1,1999080264593983,32717596640,2166639775619311,76,464⟩,
 ⟨[s9,s10,s13,s1,s2,s3,s4],7,7,8,10,1,1,2187658642399892,33803484848,2357558754999640,76,478⟩,
 ⟨[s0,s14],6,6,8,10,0,1,4030755193602916,13327917876,4151144912270691,226,3084⟩,
 ⟨[s9,s10],2,14,6,10,1,2,982149862257659,7370549200,1044429259199356,217,4159⟩,
 ⟨[s9,s10],3,10,8,10,1,2,1313256773426950,9199598000,1394083668175740,256,4003⟩,
 ⟨[s9,s10],4,9,8,10,1,2,1746280108367406,11534890200,1849091836677251,295,3964⟩,
 ⟨[s9,s10],5,7,8,10,1,2,2085518655955311,13701434600,2209145291235305,334,3886⟩,
 ⟨[s9,s10,s14],6,6,8,10,1,2,2348577929372924,16121669040,2494168176091873,226,3084⟩,
 ⟨[s0,s10],2,14,8,10,1,2,914267926622759,6136594380,966178072075182,217,4159⟩,
 ⟨[s0,s10],3,10,8,10,1,2,1226080561557874,7630679700,1293158569457145,256,4003⟩,
 ⟨[s0,s10],4,9,8,10,1,2,1634159795050914,9554095530,1719350731046169,295,3964⟩,
 ⟨[s0,s10],5,7,8,10,1,2,1952442926722943,11334401190,2054740954258218,334,3886⟩,
 ⟨[s0,s10,s14],6,6,8,10,1,2,2192467137485684,13327917876,2312856856153459,226,3084⟩,
 ⟨[s12,s13],2,14,8,10,1,1,879306702055160,9923402300,963010774393155,119,2411⟩,
 ⟨[s12,s13],3,10,8,10,1,1,1163021023171750,12464174500,1272445262881233,140,2327⟩,
 ⟨[s12,s13],4,9,8,10,1,1,1532496933749436,15665200050,1672044040620831,161,2306⟩,
 ⟨[s12,s13],5,7,8,10,1,1,1828542736058625,18646141150,1996720995488872,182,2263⟩,
 ⟨[s12,s13],6,6,8,10,1,1,2162047350273389,21847166700,2360327169801208,203,2242⟩,
 ⟨[s0,s13],2,14,8,10,1,2,617998127913365,6136594380,669908273365788,119,2411⟩,
 ⟨[s0,s13],3,10,8,10,1,2,819918916164963,7630679700,886996924064234,140,2327⟩,
 ⟨[s0,s13],4,9,8,10,1,2,1086158854877476,9554095530,1171349790872731,161,2306⟩,
 ⟨[s0,s13],5,7,8,10,1,2,1294179601983085,11334401190,1396477629518360,182,2263⟩,
 ⟨[s0,s13],6,6,8,10,1,2,1527515965303947,13257817020,1647905613870866,203,2242⟩,
 ⟨[s9,s10,s13],2,14,8,10,1,1,679782950289622,7370549200,742062347231319,119,2411⟩,
 ⟨[s9,s10,s13],3,10,8,10,1,1,903519728318230,9199598000,984346623067020,140,2327⟩,
 ⟨[s9,s10,s13],4,9,8,10,1,1,1196364606941039,11534890200,1299176335250884,161,2306⟩,
 ⟨[s9,s10,s13],5,7,8,10,1,1,1428193810089449,13701434600,1551820445369443,182,2263⟩,
 ⟨[s9,s10,s13],6,6,8,10,1,1,1686898224150239,16036726800,1832488385926948,203,2242⟩,
 ⟨[s0,s10,s13],2,14,8,10,1,2,609703723454127,6136594380,661613868906550,119,2411⟩,
 ⟨[s0,s10,s13],3,10,8,10,1,2,812406504377368,7630679700,879484512276639,140,2327⟩,
 ⟨[s0,s10,s13],4,9,8,10,1,2,1077968630505436,9554095530,1163159566500691,161,2306⟩,
 ⟨[s0,s10,s13],5,7,8,10,1,2,1286697938266912,11334401190,1388995965802187,182,2263⟩
]
theorem nBatch_60_ok : nBatch_60.all NormalEntry.ok = true := by decide +kernel
def nBatch_61 : List NormalEntry := [
 ⟨[s0,s10,s13],6,6,8,10,1,2,1520150407151411,13257817020,1640540055718330,203,2242⟩,
 ⟨[s15,s1],2,14,8,10,1,1,1859766644215268,18258236360,2013719919864908,73,1481⟩,
 ⟨[s15,s1],3,10,8,10,1,1,2407060188072218,22919553400,2608191965379088,86,1428⟩,
 ⟨[s15,s1],4,9,8,10,1,1,3126720664214523,28799361660,3383160806797189,100,1414⟩,
 ⟨[s15,s1],5,7,8,10,1,1,3712183259269596,34273006180,4021197664582284,113,1388⟩,
 ⟨[s15,s1],6,6,8,10,1,1,4362753575061886,40152814440,4727055038586030,126,1375⟩,
 ⟨[s0,s1],2,14,8,10,0,1,534996864021713,6136594380,586907009474136,73,1481⟩,
 ⟨[s0,s1],3,10,1,1,0,1,698291335301714,7630679700,765369343200985,86,1428⟩,
 ⟨[s0,s1],4,9,1,1,0,1,925858448587568,9554095530,1011049384582823,100,1414⟩,
 ⟨[s0,s1],5,7,1,1,0,1,1095648898936952,11334401190,1197946926472227,113,1388⟩,
 ⟨[s0,s1],6,6,1,1,0,1,1289956677763208,13257817020,1410346326330127,126,1375⟩,
 ⟨[s9,s10,s1],2,14,8,10,1,2,550004376077579,7370549200,612283773019276,73,1481⟩,
 ⟨[s9,s10,s1],3,10,8,10,1,2,722358037458184,9199598000,803184932206974,86,1428⟩,
 ⟨[s9,s10,s1],4,9,8,10,1,2,950464639844211,11534890200,1053276368154056,100,1414⟩,
 ⟨[s9,s10,s1],5,7,1,1,1,2,1129304268841203,13701434600,1252930904121197,113,1388⟩,
 ⟨[s9,s10,s1],6,6,1,1,1,2,1327116955829781,16036726800,1472707117606490,126,1375⟩,
 ⟨[s0,s10,s1],2,14,8,10,1,2,480032055379658,6136594380,531942200832081,73,1481⟩,
 ⟨[s0,s10,s1],3,10,8,10,1,2,632564822890111,7630679700,699642830789382,86,1428⟩,
 ⟨[s0,s10,s1],4,9,8,10,1,2,835047123229006,9554095530,920238059224261,100,1414⟩,
 ⟨[s0,s10,s1],5,7,1,1,1,2,993037087831191,11334401190,1095335115366466,113,1388⟩,
 ⟨[s0,s10,s1],6,6,1,1,1,2,1167785724681151,13257817020,1288175373248070,126,1375⟩,
 ⟨[s12,s13,s1],2,14,8,10,1,1,735587870484628,9923402300,819291942822623,73,1481⟩,
 ⟨[s12,s13,s1],3,10,8,10,1,1,963171203793064,12464174500,1072595443502547,86,1428⟩,
 ⟨[s12,s13,s1],4,9,8,10,1,1,1261630908125030,15665200050,1401178014996425,100,1414⟩,
 ⟨[s12,s13,s1],5,7,8,10,1,1,1501074191310650,18646141150,1669252450740897,113,1388⟩,
 ⟨[s12,s13,s1],6,6,8,10,1,1,1770362944397126,21847166700,1968642763924945,126,1375⟩,
 ⟨[s0,s13,s1],2,14,8,10,1,2,472071484187221,6136594380,523981629639644,73,1481⟩,
 ⟨[s0,s13,s1],3,10,8,10,1,2,617264356595912,7630679700,684342364495183,86,1428⟩,
 ⟨[s0,s13,s1],4,9,8,10,1,2,811741629938825,9554095530,896932565934080,100,1414⟩,
 ⟨[s0,s13,s1],5,7,8,10,1,2,962560715472027,11334401190,1064858743007302,113,1388⟩,
 ⟨[s0,s13,s1],6,6,8,10,1,2,1132661499630409,13257817020,1253051148197328,126,1375⟩,
 ⟨[s9,s10,s13,s1],2,14,8,10,1,1,534576480294254,7370549200,596855877235951,73,1481⟩
]
theorem nBatch_61_ok : nBatch_61.all NormalEntry.ok = true := by decide +kernel
def nBatch_62 : List NormalEntry := [
 ⟨[s9,s10,s13,s1],3,10,8,10,1,1,701777681913390,9199598000,782604576662180,86,1428⟩,
 ⟨[s9,s10,s13,s1],4,9,8,10,1,1,923101972923878,11534890200,1025913701233723,100,1414⟩,
 ⟨[s9,s10,s13,s1],5,7,8,10,1,1,1097943969376870,13701434600,1221570604656864,113,1388⟩,
 ⟨[s9,s10,s13,s1],6,6,8,10,1,1,1293644623714747,16036726800,1439234785491456,126,1375⟩,
 ⟨[s0,s10,s13,s1],2,14,8,10,1,2,463777079727983,6136594380,515687225180406,73,1481⟩,
 ⟨[s0,s10,s13,s1],3,10,8,10,1,2,609751944808317,7630679700,676829952707588,86,1428⟩,
 ⟨[s0,s10,s13,s1],4,9,8,10,1,2,803551405566785,9554095530,888742341562040,100,1414⟩,
 ⟨[s0,s10,s13,s1],5,7,8,10,1,2,955079051755853,11334401190,1057377079291128,113,1388⟩,
 ⟨[s0,s10,s13,s1],6,6,8,10,1,2,1125295941477874,13257817020,1245685590044793,126,1375⟩,
 ⟨[s0,s10,s13,s1,s4],2,14,8,10,1,2,942295139707056,13439763666,994212588328765,40,530⟩,
 ⟨[s0,s10,s13,s1,s4],3,10,8,10,1,2,1124808932263484,15158350332,1191894467833387,47,500⟩,
 ⟨[s0,s10,s13,s1,s4],4,9,8,10,1,2,1433188659805532,18240926589,1518388282631846,54,493⟩,
 ⟨[s0,s10,s13,s1,s4],5,7,8,10,1,2,1633139967360829,20868839649,1735447529334563,62,478⟩,
 ⟨[s0,s10,s13,s1,s4],6,6,8,10,1,2,1881252519406033,23951415906,2001652861571838,69,471⟩,
 ⟨[s0,s10,s13,s1,s3],2,14,8,10,1,2,942295139707056,13439763666,994212588328765,40,530⟩,
 ⟨[s0,s10,s13,s1,s3],3,10,8,10,1,2,1124808932263484,15158350332,1191894467833387,47,500⟩,
 ⟨[s0,s10,s13,s1,s3],4,9,8,10,1,2,1433188659805532,18240926589,1518388282631846,54,493⟩,
 ⟨[s0,s10,s13,s1,s3],5,7,8,10,1,2,1633139967360829,20868839649,1735447529334563,62,478⟩,
 ⟨[s0,s10,s13,s1,s3],6,6,8,10,1,2,1881252519406033,23951415906,2001652861571838,69,471⟩,
 ⟨[s16,s2],2,14,8,10,1,1,14871170179207480,54771102260,15332868068859284,57,1149⟩,
 ⟨[s16,s2],3,10,8,10,1,1,19049544732681083,68721961900,19652424396945419,67,1108⟩,
 ⟨[s16,s2],4,9,8,10,1,1,24602781618272246,86336828310,25371300839143528,77,1098⟩,
 ⟨[s16,s2],5,7,8,10,1,1,29126192576444797,102730359130,30052174611918635,87,1077⟩,
 ⟨[s16,s2],6,6,8,10,1,1,34163824404793108,120345225540,35255424689809552,98,1067⟩,
 ⟨[s0,s2],2,14,6,10,0,1,1013056925555961,6136594380,1064967071008384,57,1149⟩,
 ⟨[s0,s2],3,10,6,10,0,1,1287248610836653,7630679700,1354326618735924,67,1108⟩,
 ⟨[s0,s2],4,9,8,10,0,1,1687691842710975,9554095530,1772882778706230,77,1098⟩,
 ⟨[s0,s2],5,7,8,10,0,1,1973810294222923,11334401190,2076108321758198,87,1077⟩,
 ⟨[s0,s2],6,6,8,10,0,1,2309130875468052,13257817020,2429520524034971,98,1067⟩,
 ⟨[s9,s10,s2],2,14,6,10,1,2,668117392317312,7370549200,730396789259009,57,1149⟩,
 ⟨[s9,s10,s2],3,10,8,10,1,2,858908933043812,9199598000,939735827792602,67,1108⟩,
 ⟨[s9,s10,s2],4,9,8,10,1,2,1123646990667276,11534890200,1226458718977121,77,1098⟩
]
theorem nBatch_62_ok : nBatch_62.all NormalEntry.ok = true := by decide +kernel
def nBatch_63 : List NormalEntry := [
 ⟨[s9,s10,s2],5,7,8,10,1,2,1323741439752234,13701434600,1447368075032228,87,1077⟩,
 ⟨[s9,s10,s2],6,6,8,10,1,2,1552488183430498,16036726800,1698078345207207,98,1067⟩,
 ⟨[s0,s10,s2],2,14,8,10,1,2,600235456682411,6136594380,652145602134834,57,1149⟩,
 ⟨[s0,s10,s2],3,10,8,10,1,2,771732721174736,7630679700,838810729074007,67,1108⟩,
 ⟨[s0,s10,s2],4,9,8,10,1,2,1011526677350784,9554095530,1096717613346039,77,1098⟩,
 ⟨[s0,s10,s2],5,7,8,10,1,2,1190665710519865,11334401190,1292963738055140,87,1077⟩,
 ⟨[s0,s10,s2],6,6,8,10,1,2,1396377391543258,13257817020,1516767040110177,98,1067⟩,
 ⟨[s12,s13,s2],2,14,8,10,1,1,751937038243677,9923402300,835641110581672,57,1149⟩,
 ⟨[s12,s13,s2],3,10,8,10,1,1,975667533051313,12464174500,1085091772760796,67,1108⟩,
 ⟨[s12,s13,s2],4,9,8,10,1,1,1274304271087609,15665200050,1413851377959004,77,1098⟩,
 ⟨[s12,s13,s2],5,7,8,10,1,1,1511933326353758,18646141150,1680111585784005,87,1077⟩,
 ⟨[s12,s13,s2],6,6,8,10,1,1,1781313789657749,21847166700,1979593609185568,98,1067⟩,
 ⟨[s0,s13,s2],2,14,8,10,1,2,490628464101882,6136594380,542538609554305,57,1149⟩,
 ⟨[s0,s13,s2],3,10,8,10,1,2,632565426044526,7630679700,699643433943797,67,1108⟩,
 ⟨[s0,s13,s2],4,9,8,10,1,2,827966192215649,9554095530,913157128210904,77,1098⟩,
 ⟨[s0,s13,s2],5,7,8,10,1,2,976346754962213,11334401190,1078644782497488,87,1077⟩,
 ⟨[s0,s13,s2],6,6,8,10,1,2,1145545732636917,13257817020,1265935381203836,98,1067⟩,
 ⟨[s9,s10,s13,s2],2,14,8,10,1,1,552413286478138,7370549200,614692683419835,57,1149⟩,
 ⟨[s9,s10,s13,s2],3,10,8,10,1,1,716166238197794,9199598000,796993132946584,67,1108⟩,
 ⟨[s9,s10,s13,s2],4,9,8,10,1,1,938171944279212,11534890200,1040983672589057,77,1098⟩,
 ⟨[s9,s10,s13,s2],5,7,8,10,1,1,1110360963068577,13701434600,1233987598348571,87,1077⟩,
 ⟨[s9,s10,s13,s2],6,6,8,10,1,1,1304927991483209,16036726800,1450518153259918,98,1067⟩,
 ⟨[s0,s10,s13,s2],2,14,8,10,1,2,482334059642644,6136594380,534244205095067,57,1149⟩,
 ⟨[s0,s10,s13,s2],3,10,8,10,1,2,625053014256931,7630679700,692131022156202,67,1108⟩,
 ⟨[s0,s10,s13,s2],4,9,8,10,1,2,819775967843609,9554095530,904966903838864,77,1098⟩,
 ⟨[s0,s10,s13,s2],5,7,8,10,1,2,968865091246040,11334401190,1071163118781315,87,1077⟩,
 ⟨[s0,s10,s13,s2],6,6,8,10,1,2,1138180174484381,13257817020,1258569823051300,98,1067⟩,
 ⟨[s0,s10,s13,s2,s3],2,14,8,10,1,2,854016641663826,13439763666,905934090285535,40,530⟩,
 ⟨[s0,s10,s13,s2,s3],3,10,8,10,1,2,1025013828823734,15158350332,1092099364393637,47,500⟩,
 ⟨[s0,s10,s13,s2,s3],4,9,8,10,1,2,1308644595730612,18240926589,1393844218556926,54,493⟩,
 ⟨[s0,s10,s13,s2,s3],5,7,8,10,1,2,1495321733885328,20868839649,1597629295859062,62,478⟩,
 ⟨[s0,s10,s13,s2,s3],6,6,8,10,1,2,1725114272737792,23951415906,1845514614903597,69,471⟩
]
theorem nBatch_63_ok : nBatch_63.all NormalEntry.ok = true := by decide +kernel
def nBatch_64 : List NormalEntry := [
 ⟨[s15,s1,s2],2,14,8,10,1,1,1826502422512334,18258236360,1980455698161974,57,1149⟩,
 ⟨[s15,s1,s2],3,10,8,10,1,1,2358040358729209,22919553400,2559172136036079,67,1108⟩,
 ⟨[s15,s1,s2],4,9,8,10,1,1,3059109433972767,28799361660,3315549576555433,77,1098⟩,
 ⟨[s15,s1,s2],5,7,8,10,1,1,3628978244661261,34273006180,3937992649973949,87,1077⟩,
 ⟨[s15,s1,s2],6,6,8,10,1,1,4262783351804417,40152814440,4627084815328561,98,1067⟩,
 ⟨[s0,s1,s2],2,14,8,10,0,1,501462879837331,6136594380,553373025289754,57,1149⟩,
 ⟨[s0,s1,s2],3,10,1,1,0,1,648975351763619,7630679700,716053359662890,67,1108⟩,
 ⟨[s0,s1,s2],4,9,1,1,0,1,857907155584243,9554095530,943098091579498,77,1098⟩,
 ⟨[s0,s1,s2],5,7,1,1,0,1,1012124955770893,11334401190,1114422983306168,87,1077⟩,
 ⟨[s0,s1,s2],6,6,1,1,0,1,1189664071187401,13257817020,1310053719754320,98,1067⟩,
 ⟨[s9,s10,s1,s2],2,14,8,10,1,2,516470391893197,7370549200,578749788834894,57,1149⟩,
 ⟨[s9,s10,s1,s2],3,10,8,10,1,2,673042053920089,9199598000,753868948668879,67,1108⟩,
 ⟨[s9,s10,s1,s2],4,9,8,10,1,2,882513346840886,11534890200,985325075150731,77,1098⟩,
 ⟨[s9,s10,s1,s2],5,7,1,1,1,2,1045780325675144,13701434600,1169406960955138,87,1077⟩,
 ⟨[s9,s10,s1,s2],6,6,1,1,1,2,1226824349253973,16036726800,1372414511030682,98,1067⟩,
 ⟨[s0,s10,s1,s2],2,14,8,10,1,2,446498071195276,6136594380,498408216647699,57,1149⟩,
 ⟨[s0,s10,s1,s2],3,10,8,10,1,2,583248839352015,7630679700,650326847251286,67,1108⟩,
 ⟨[s0,s10,s1,s2],4,9,8,10,1,2,767095830225681,9554095530,852286766220936,77,1098⟩,
 ⟨[s0,s10,s1,s2],5,7,1,1,1,2,909513144665132,11334401190,1011811172200407,87,1077⟩,
 ⟨[s0,s10,s1,s2],6,6,1,1,1,2,1067493118105344,13257817020,1187882766672263,98,1067⟩,
 ⟨[s0,s10,s1,s2,s3],2,14,8,10,1,2,818180653216458,13439763666,870098101838167,40,530⟩,
 ⟨[s0,s10,s1,s2,s3],3,10,8,10,1,2,983209653918818,15158350332,1050295189488721,47,500⟩,
 ⟨[s0,s10,s1,s2,s3],4,9,8,10,1,2,1255964458112684,18240926589,1341164080938998,54,493⟩,
 ⟨[s0,s10,s1,s2,s3],5,7,1,1,1,2,1435969787304420,20868839649,1538277349278154,62,478⟩,
 ⟨[s0,s10,s1,s2,s3],6,6,1,1,1,2,1654427216358754,23951415906,1774827558524559,69,471⟩,
 ⟨[s12,s13,s1,s2],2,14,8,10,1,1,702053886300246,9923402300,785757958638241,57,1149⟩,
 ⟨[s12,s13,s1,s2],3,10,8,10,1,1,913855220254969,12464174500,1023279459964452,67,1108⟩,
 ⟨[s12,s13,s1,s2],4,9,8,10,1,1,1193679615121704,15665200050,1333226721993099,77,1098⟩,
 ⟨[s12,s13,s1,s2],5,7,8,10,1,1,1417869176702315,18646141150,1586047436132562,87,1077⟩,
 ⟨[s12,s13,s1,s2],6,6,8,10,1,1,1670392721139658,21847166700,1868672540667477,98,1067⟩,
 ⟨[s0,s13,s1,s2],2,14,8,10,1,2,438537500002839,6136594380,490447645455262,57,1149⟩,
 ⟨[s0,s13,s1,s2],3,10,8,10,1,2,567948373057816,7630679700,635026380957087,67,1108⟩
]
theorem nBatch_64_ok : nBatch_64.all NormalEntry.ok = true := by decide +kernel
def nBatch_65 : List NormalEntry := [
 ⟨[s0,s13,s1,s2],4,9,8,10,1,2,743790336935500,9554095530,828981272930755,77,1098⟩,
 ⟨[s0,s13,s1,s2],5,7,8,10,1,2,879036772305967,11334401190,981334799841242,87,1077⟩,
 ⟨[s0,s13,s1,s2],6,6,8,10,1,2,1032368893054602,13257817020,1152758541621521,98,1067⟩,
 ⟨[s0,s13,s1,s2,s3],2,14,8,10,1,2,810220082024021,13439763666,862137530645730,40,530⟩,
 ⟨[s0,s13,s1,s2,s3],3,10,8,10,1,2,967909187624619,15158350332,1034994723194522,47,500⟩,
 ⟨[s0,s13,s1,s2,s3],4,9,8,10,1,2,1232658964822503,18240926589,1317858587648817,54,493⟩,
 ⟨[s0,s13,s1,s2,s3],5,7,8,10,1,2,1405493414945255,20868839649,1507800976918989,62,478⟩,
 ⟨[s0,s13,s1,s2,s3],6,6,8,10,1,2,1619302991308012,23951415906,1739703333473817,69,471⟩,
 ⟨[s9,s10,s13,s1,s2],2,14,8,10,1,1,501042496109872,7370549200,563321893051569,57,1149⟩,
 ⟨[s9,s10,s13,s1,s2],3,10,8,10,1,1,652461698375294,9199598000,733288593124084,67,1108⟩,
 ⟨[s9,s10,s13,s1,s2],4,9,8,10,1,1,855150679920553,11534890200,957962408230398,77,1098⟩,
 ⟨[s9,s10,s13,s1,s2],5,7,8,10,1,1,1014420026210810,13701434600,1138046661490804,87,1077⟩,
 ⟨[s9,s10,s13,s1,s2],6,6,8,10,1,1,1193352017138939,16036726800,1338942178915648,98,1067⟩,
 ⟨[s9,s10,s13,s1,s2,s4],2,14,8,10,1,1,872725078131054,16173467776,935013277991327,40,530⟩,
 ⟨[s9,s10,s13,s1,s2,s4],3,10,8,10,1,1,1052422512942097,18287816520,1133258495909407,47,500⟩,
 ⟨[s9,s10,s13,s1,s2,s4],4,9,8,10,1,1,1344019307807556,22030997576,1446841532224777,54,493⟩,
 ⟨[s9,s10,s13,s1,s2,s4],5,7,8,10,1,1,1540876668850098,25231234528,1664514833930020,62,478⟩,
 ⟨[s9,s10,s13,s1,s2,s4],6,6,8,10,1,1,1780286115392350,28974415584,1925889214857843,69,471⟩,
 ⟨[s9,s10,s13,s1,s2,s3],2,14,8,10,1,1,872725078131054,16173467776,935013277991327,40,530⟩,
 ⟨[s9,s10,s13,s1,s2,s3],3,10,8,10,1,1,1052422512942097,18287816520,1133258495909407,47,500⟩,
 ⟨[s9,s10,s13,s1,s2,s3],4,9,8,10,1,1,1344019307807556,22030997576,1446841532224777,54,493⟩,
 ⟨[s9,s10,s13,s1,s2,s3],5,7,8,10,1,1,1540876668850098,25231234528,1664514833930020,62,478⟩,
 ⟨[s9,s10,s13,s1,s2,s3],6,6,8,10,1,1,1780286115392350,28974415584,1925889214857843,69,471⟩,
 ⟨[s0,s17,s18,s19,s20,s21,s22],4,14,6,10,0,1,14375035169463590,45412972164,14465226510371429,267,6706⟩,
 ⟨[s0,s23,s24,s25,s26,s27,s28],4,15,6,10,0,1,10348654054729661,36574836480,10439829466709006,267,5356⟩,
 ⟨[s0,s29,s30,s31,s32,s33,s34,s35],5,9,1,1,0,1,4480279543411782,32537780505,4584593115566488,196,2405⟩,
 ⟨[s36,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,4111796488990512,54746928296,4282273659435842,207,1477⟩,
 ⟨[s0,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,0,1,3756007077907509,39341875644,3878425674598904,207,1477⟩,
 ⟨[s45,s46,s47,s48,s49,s50],2,41,6,10,1,4,14274013315579770,63648955156,14639039278436153,345,4861⟩,
 ⟨[s0,s46,s47,s48,s49,s50,s51],2,41,6,10,0,1,10377984586595123,28361219022,10456495388971446,316,4561⟩,
 ⟨[s0,s14],2,44,6,10,0,1,4407209332909033,10943972424,4488655877183120,130,3990⟩,
 ⟨[s52,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,3112065936165856,21042234867,3253412475087390,131,1885⟩
]
theorem nBatch_65_ok : nBatch_65.all NormalEntry.ok = true := by decide +kernel
def nBatch_66 : List NormalEntry := [
 ⟨[s0,s53,s54,s55,s56,s57,s58],2,51,6,10,0,1,2713312161668959,17473280202,2801655939921002,131,1885⟩,
 ⟨[s52,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,5244370849905345,35583266104,5385731929858116,120,1736⟩,
 ⟨[s0,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,0,1,4845617075408449,34014503250,4933977394883540,120,1736⟩,
 ⟨[s61,s62,s63,s64,s65,s66,s67],2,54,6,10,1,4,2992663325718183,17177504100,3104269860878965,131,1910⟩,
 ⟨[s0,s62,s63,s64,s65,s66,s67],2,54,6,10,0,1,2885679012750796,18257999508,2976976734866507,131,1910⟩,
 ⟨[s61,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,4,5205932848507496,28433056410,5317550639220588,120,1753⟩,
 ⟨[s0,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,0,1,5098948535540109,34711501374,5190262711157686,120,1753⟩,
 ⟨[s0,s70],3,27,6,10,0,1,4928842215180742,10588906440,5012730193810227,659,11646⟩,
 ⟨[s0,s71,s72,s73],3,28,6,10,0,1,11092871871612578,20288964402,11177758198094347,632,11064⟩,
 ⟨[s0,s74,s75,s76,s77],3,30,6,10,0,1,26020344003711976,45031735080,26107232368553067,544,7798⟩,
 ⟨[s0,s78,s79,s80,s81,s82,s83],3,31,6,10,0,1,12190403932049143,33378651774,12278269291601250,373,5077⟩,
 ⟨[s0,s84,s85,s86,s87,s88],3,32,6,10,0,1,6743926611692349,16677324864,6832763917711868,363,4461⟩,
 ⟨[s89,s84,s85,s86,s87,s88,s90],3,32,6,10,1,4,14937619148993529,95762955882,15260998477167697,363,4376⟩,
 ⟨[s91,s92,s93,s94,s95,s96],3,34,6,10,1,4,9637735422827771,47146252440,9944212246312825,308,3924⟩,
 ⟨[s91,s92,s93,s94,s95,s96,s97],3,34,6,10,1,4,11983894305467998,74560714182,12290398543414794,308,3771⟩,
 ⟨[s0,s92,s93,s94,s95,s96,s97],3,34,6,10,0,1,7776723157040720,25240304448,7867546321628467,308,3771⟩,
 ⟨[s98,s99,s100,s101,s102,s103,s104],3,39,6,10,1,4,8586418503258239,47551922802,8836538547123060,261,3148⟩,
 ⟨[s0,s99,s100,s101,s102,s103,s104],3,39,6,10,0,1,6183719341992497,21582763119,6279482088010525,261,3148⟩,
 ⟨[s0,s99,s100,s101,s102,s103,s104,s105],3,39,6,10,0,1,8954252863833087,36135913590,9050030163001586,242,3015⟩,
 ⟨[s106,s107,s108,s109,s110,s111],3,42,6,10,1,2,3573308885915775,24377087280,3759753030732630,165,2095⟩,
 ⟨[s0,s107,s108,s109,s110,s111],3,42,6,10,0,1,2614696415827852,14572432224,2713418094897951,165,2095⟩,
 ⟨[s106,s107,s108,s109,s110,s111,s112],3,42,6,10,1,2,4059235646279032,27187185480,4245682601194087,155,2029⟩,
 ⟨[s0,s107,s108,s109,s110,s111,s112],3,42,6,10,0,1,3100623176191109,17185648284,3199347468477268,155,2029⟩,
 ⟨[s113,s114,s115,s116,s117,s118,s119],3,44,6,10,1,2,3219781237619952,21514391580,3365898900402455,155,1818⟩,
 ⟨[s0,s114,s115,s116,s117,s118,s119],3,44,6,10,0,1,2799495957584550,17708794488,2900198068605557,155,1818⟩,
 ⟨[s113,s114,s115,s116,s117,s118,s119,s120,s121],3,44,6,10,1,2,5515999845762392,39683911617,5662135678064932,141,1691⟩,
 ⟨[s0,s114,s115,s116,s117,s118,s119,s120,s121],3,44,6,10,0,1,5095714565726990,35206403310,5196434174356819,141,1691⟩,
 ⟨[s122,s123,s124,s125,s126,s127],3,48,6,10,1,2,2984785985689735,19764556584,3135896274518910,165,1958⟩,
 ⟨[s122,s123,s124,s125,s126,s127,s128],3,48,6,10,1,2,3426341149607924,22057703544,3577453731584059,155,1852⟩,
 ⟨[s0,s123,s124,s125,s126,s127,s128],3,48,6,10,0,1,3019990663014868,18755086896,3124648411505571,155,1852⟩,
 ⟨[s122,s123,s124,s125,s126,s127,s128,s129,s130],3,48,6,10,1,2,5808509676102401,38186847357,5959638387222349,141,1709⟩,
 ⟨[s0,s123,s124,s125,s126,s127,s128,s129,s130],3,48,6,10,0,1,5402159189509345,35932112082,5506834115025234,141,1709⟩
]
theorem nBatch_66_ok : nBatch_66.all NormalEntry.ok = true := by decide +kernel
def nBatch_67 : List NormalEntry := [
 ⟨[s131,s132,s133,s134,s135,s136],3,52,6,10,0,1,2830041374378646,16052182520,2950879135191099,165,1986⟩,
 ⟨[s131,s132,s133,s134,s135,s136,s137],3,52,6,10,0,1,3309342895080194,18061203820,3430182664913947,155,1876⟩,
 ⟨[s0,s132,s133,s134,s135,s136,s137],3,52,6,10,0,1,3234021271778249,19801379304,3342634657738648,155,1876⟩,
 ⟨[s131,s132,s133,s134,s135,s136,s137,s138,s139],3,52,6,10,0,1,5742925309907121,29690708830,5863776709245884,141,1722⟩,
 ⟨[s0,s132,s133,s134,s135,s136,s137,s138,s139],3,52,6,10,0,1,5667603686605177,36400381740,5776233671568012,141,1722⟩,
 ⟨[s0,s140,s141,s142,s143,s144,s145,s146],4,19,6,10,0,1,16671932501975780,62925654231,16767105901601636,237,5096⟩,
 ⟨[s147,s148,s149,s150,s151,s152],4,25,8,10,1,2,11642115413675020,74159645172,12028542049088841,267,4576⟩,
 ⟨[s0,s148,s149,s150,s151,s152,s153],4,25,6,10,0,1,9096183458116283,33176103678,9197284563434726,237,4474⟩,
 ⟨[s154,s155,s156,s157,s158,s159],4,30,8,10,1,2,6991881506889573,39109745250,7265673779926508,264,3307⟩,
 ⟨[s0,s155,s156,s157,s158,s159],4,30,6,10,0,1,4438307198227812,15366663900,4544355040142427,264,3307⟩,
 ⟨[s0,s155,s156,s157,s158,s159,s160],4,30,6,10,0,1,6084488818820153,23641299054,6190544935369922,237,3138⟩,
 ⟨[s161,s162,s163,s164,s165,s166],4,33,6,10,1,4,4367103898235727,28634776104,4579960276418288,190,2470⟩,
 ⟨[s0,s162,s163,s164,s165,s166],4,33,6,10,0,1,3067885275327410,14844775176,3176911322974871,190,2470⟩,
 ⟨[s0,s162,s163,s164,s165,s166,s167],4,33,6,10,0,1,3849040539484117,18355661586,3958070098017988,179,2401⟩,
 ⟨[s161,s162,s163,s164,s165,s166],4,36,6,10,1,4,4694572199470843,29867981568,4914141536174895,190,2546⟩,
 ⟨[s0,s162,s163,s164,s165,s166],4,36,6,10,0,1,3315636568216756,15442836192,3427641941546803,190,2546⟩,
 ⟨[s161,s162,s163,s164,s165,s166],4,37,6,10,1,4,4805140529814627,30279050056,5026947519359176,190,2572⟩,
 ⟨[s168,s169,s170,s171,s172,s173,s174],4,43,6,10,1,2,3844073947906857,24101008020,4010357072315093,179,1868⟩,
 ⟨[s0,s169,s170,s171,s172,s173,s174],4,43,6,10,0,1,3323513092487561,19513747386,3442472901179132,179,1868⟩,
 ⟨[s168,s169,s170,s171,s172,s173,s174,s175],4,43,6,10,1,2,4801337903106831,28280319060,4967625206826107,173,1808⟩,
 ⟨[s0,s169,s170,s171,s172,s173,s174,s175],4,43,6,10,0,1,4280777047687535,24062180058,4399741404811778,173,1808⟩,
 ⟨[s176,s177,s178,s179,s180,s181,s182],4,50,6,10,0,1,3698162597773743,19714211100,3832127041556391,179,1869⟩,
 ⟨[s0,s177,s178,s179,s180,s181,s182],4,50,6,10,0,1,3619763479453899,21344759100,3745675483607514,179,1869⟩,
 ⟨[s176,s177,s178,s179,s180,s181,s182,s183,s184],4,50,6,10,0,1,6459581099328784,33298702542,6593559127602874,163,1718⟩,
 ⟨[s0,s177,s178,s179,s180,s181,s182,s183,s184],4,50,6,10,0,1,6381181981008940,38962931202,6507111603334657,163,1718⟩,
 ⟨[s0,s29,s30,s31,s32,s33,s34,s35],5,12,1,1,0,1,5072096152885410,34172443530,5179402871563315,196,2474⟩,
 ⟨[s185,s186,s187,s188,s189,s190],5,16,8,10,1,2,3919681536588107,30266367384,4167233839020390,216,2408⟩,
 ⟨[s0,s186,s187,s188,s189,s190,s191,s192],5,16,8,10,0,1,4750189264459590,31520568510,4861482013742707,196,2236⟩,
 ⟨[s185,s186,s187,s188,s189,s190],5,24,8,10,1,2,4827263001312890,33412383576,5088011784166749,216,2611⟩,
 ⟨[s0,s186,s187,s188,s189,s190],5,24,8,10,0,1,3241354918335877,15117118128,3360608629129076,216,2611⟩,
 ⟨[s0,s186,s187,s188,s189,s190,s191],5,24,8,10,0,1,4263839218630966,20929974750,4383098742280787,203,2489⟩,
 ⟨[s193,s194,s195,s196,s197,s198,s199],5,29,6,10,1,4,3760278971394123,25792016688,3940830997100560,203,1890⟩
]
theorem nBatch_67_ok : nBatch_67.all NormalEntry.ok = true := by decide +kernel
def nBatch_68 : List NormalEntry := [
 ⟨[s0,s194,s195,s196,s197,s198,s199],5,29,8,10,0,1,3181097941167154,17918249958,3305340306192473,203,1890⟩,
 ⟨[s0,s194,s195,s196,s197,s198,s199,s200],5,29,8,10,0,1,4408221259421922,26585419131,4532472291616414,196,1832⟩,
 ⟨[s201,s202,s203,s204,s205,s206,s207],5,34,6,10,1,4,3539356748269019,22830796172,3698087378837112,203,1782⟩,
 ⟨[s0,s202,s203,s204,s205,s206,s207],5,34,6,10,0,1,3221974797298712,19226115468,3351204323289831,203,1782⟩,
 ⟨[s201,s202,s203,s204,s205,s206,s207,s208],5,34,6,10,1,4,4579877637327443,29210212156,4738614647311520,196,1724⟩,
 ⟨[s0,s202,s203,s204,s205,s206,s207,s208],5,34,6,10,0,1,4262495686357136,24861183372,4391730847416159,196,1724⟩,
 ⟨[s209,s210,s211,s212,s213,s214,s215],5,42,6,10,0,1,3776866867069400,21529385682,3925873782755391,203,1806⟩,
 ⟨[s0,s210,s211,s212,s213,s214,s215],5,42,6,10,0,1,3628434136621632,21318700284,3765643120158031,203,1806⟩,
 ⟨[s0,s216,s217,s8],5,42,6,10,0,1,6147495485173428,19516689612,6284702666699155,119,1461⟩,
 ⟨[s218,s219,s220,s221,s222,s223,s224],6,24,8,10,1,2,3910919343033284,25456843320,4101033643963450,227,1903⟩,
 ⟨[s0,s219,s220,s221,s222,s223,s224],6,24,8,10,0,1,3415540635573597,18676910448,3553961479826612,227,1903⟩,
 ⟨[s225,s226,s227,s228,s229,s230],2,68,6,10,0,1,3407386844302364,17787989552,3539674626637738,140,2346⟩,
 ⟨[s0,s226,s227,s228,s229,s230],2,68,6,10,0,1,3248361532915267,17689101696,3353440095473522,140,2346⟩,
 ⟨[s225,s226,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,0,1,7282819065357679,32110629704,7415121170333205,120,2026⟩,
 ⟨[s0,s226,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,0,1,7123793753970581,41678723952,7228896306151092,120,2026⟩,
 ⟨[s0,s234,s235,s236,s237,s238],3,66,6,10,0,1,3634727891589870,19356920352,3757181902211825,165,2297⟩,
 ⟨[s0,s234,s235,s236,s237,s238,s239,s240,s241],3,66,6,10,0,1,7730126343487588,42975619848,7852603972809039,141,1984⟩,
 ⟨[s242,s243,s244,s245,s246,s247],4,62,6,10,0,1,4010264692204828,18596623376,4153722446267924,190,2196⟩,
 ⟨[s242,s243,s244,s245,s246,s247,s248],4,62,6,10,0,1,4597524457245112,20694028816,4740984308713648,179,2072⟩,
 ⟨[s0,s243,s244,s245,s246,s247,s248],4,62,6,10,0,1,4565476645183211,24483636324,4703306698700330,179,2072⟩,
 ⟨[s242,s243,s244,s245,s246,s247,s248,s249,s250],4,62,6,10,0,1,7955819032190107,31882002200,8099290071632027,163,1897⟩,
 ⟨[s0,s243,s244,s245,s246,s247,s248,s249,s250],4,62,6,10,0,1,7923771220128206,43154853264,8061619944862265,163,1897⟩,
 ⟨[s0,s251,s252,s253,s254,s255,s256],5,52,6,10,0,1,4242196075382459,23934431304,4389379380850458,203,1892⟩,
 ⟨[s0,s216,s217,s8],5,52,6,10,0,1,7521827993644148,21703370472,7669009068051315,119,1601⟩,
 ⟨[s0,s257,s258,s259,s260,s261,s262],6,33,6,10,0,1,3486171656344747,21031068366,3633607743052014,227,1694⟩,
 ⟨[s0,s257,s258,s259,s260,s261,s262,s263,s264],6,33,6,10,0,1,6400732660086573,42017942511,6548189733667985,207,1565⟩,
 ⟨[s265,s266,s267,s268,s269,s270,s271,s272,s273],7,8,8,10,1,2,3401442025878075,39835075797,3554749966947669,228,1224⟩,
 ⟨[s0,s266,s267,s268,s269,s270,s271,s272,s273],7,8,8,10,1,2,3288375054785127,36872289270,3429886572951756,228,1224⟩,
 ⟨[s0,s14,s4],2,44,6,10,0,1,7724302228607939,27079659576,7805764908569178,40,749⟩,
 ⟨[s0,s14,s4],2,48,6,10,0,1,8506138777305420,28898312364,8591540821445263,40,779⟩,
 ⟨[s0,s14,s4],2,51,6,10,0,1,9109220917490228,30262301955,9197577484764024,40,801⟩,
 ⟨[s0,s4],3,25,6,10,0,1,12424961644830222,21978298287,12506883717262910,47,610⟩
]
theorem nBatch_68_ok : nBatch_68.all NormalEntry.ok = true := by decide +kernel
def nBatch_69 : List NormalEntry := [
 ⟨[s0,s4],3,30,6,10,0,1,14679272155732836,24251614272,14766139740453119,47,647⟩,
 ⟨[s0,s4],3,31,6,10,0,1,15142961699536070,24706277469,15230818386713872,47,654⟩,
 ⟨[s0,s4],3,32,6,10,0,1,15610926015440786,25160940666,15699771805076107,47,661⟩,
 ⟨[s0,s4],3,34,6,10,0,1,16559681422248796,26070267060,16650505416799155,47,676⟩,
 ⟨[s0,s4],3,39,6,10,0,1,19006394531307910,28343583045,19102164038145864,47,713⟩,
 ⟨[s0,s14,s4],3,44,6,10,0,1,10177238318800392,30616899030,10277953337925941,47,749⟩,
 ⟨[s0,s14,s4],3,48,6,10,0,1,11108964602328330,32435551818,11213636031283955,47,779⟩,
 ⟨[s0,s14,s4],5,29,6,10,0,1,10691680127063508,30871429983,10815935445268852,62,639⟩,
 ⟨[s0,s14,s4],2,68,6,10,0,1,12797154547094866,37991576304,12902253412127729,40,925⟩,
 ⟨[s0,s14,s4],3,66,6,10,0,1,15616744999470828,40619489364,15739220272661795,47,910⟩,
 ⟨[s0,s14,s4],4,62,6,10,0,1,17697908426969715,42338076030,17835756334926540,54,881⟩,
 ⟨[s0,s14,s4],5,52,6,10,0,1,17571577159383448,41328683514,17718777859103657,62,808⟩,
 ⟨[s0,s14,s4],6,33,6,10,0,1,13868469759276694,36227322225,14015921042237820,69,669⟩,
 ⟨[s0,s14,s4],7,8,6,10,0,1,7352927448592660,28397981754,7494430492451773,76,486⟩,
 ⟨[s0,s14,s3],2,44,6,10,0,1,7724302228607939,27079659576,7805764908569178,40,749⟩,
 ⟨[s0,s14,s3],2,48,6,10,0,1,8506138777305420,28898312364,8591540821445263,40,779⟩,
 ⟨[s0,s14,s3],2,51,6,10,0,1,9109220917490228,30262301955,9197577484764024,40,801⟩,
 ⟨[s0,s3],3,30,6,10,0,1,14679272155732836,24251614272,14766139740453119,47,647⟩,
 ⟨[s0,s3],3,31,6,10,0,1,15142961699536070,24706277469,15230818386713872,47,654⟩,
 ⟨[s0,s3],3,32,6,10,0,1,15610926015440786,25160940666,15699771805076107,47,661⟩,
 ⟨[s0,s14,s3],3,44,6,10,0,1,10177238318800392,30616899030,10277953337925941,47,749⟩,
 ⟨[s0,s14,s3],3,48,6,10,0,1,11108964602328330,32435551818,11213636031283955,47,779⟩,
 ⟨[s0,s14,s3],5,29,6,10,0,1,10691680127063508,30871429983,10815935445268852,62,639⟩,
 ⟨[s0,s14,s3],2,68,6,10,0,1,12797154547094866,37991576304,12902253412127729,40,925⟩,
 ⟨[s0,s14,s3],3,66,6,10,0,1,15616744999470828,40619489364,15739220272661795,47,910⟩,
 ⟨[s0,s14,s3],4,62,6,10,0,1,17697908426969715,42338076030,17835756334926540,54,881⟩,
 ⟨[s0,s14,s3],5,52,6,10,0,1,17571577159383448,41328683514,17718777859103657,62,808⟩,
 ⟨[s0,s14,s3],6,33,6,10,0,1,13868469759276694,36227322225,14015921042237820,69,669⟩,
 ⟨[s0,s14,s3],7,8,6,10,0,1,7352927448592660,28397981754,7494430492451773,76,486⟩,
 ⟨[s9,s10,s29,s30,s31,s32,s33,s34,s35],5,9,8,10,1,2,4350014052625393,39314321144,4475988770826671,196,2405⟩,
 ⟨[s9,s10,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3866522975994353,47569922352,4014475663827090,207,1477⟩,
 ⟨[s9,s10,s46,s47,s48,s49,s50,s51],2,41,6,10,1,2,7532162675912285,34071515232,7625476944846696,217,4561⟩
]
theorem nBatch_69_ok : nBatch_69.all NormalEntry.ok = true := by decide +kernel
def nBatch_70 : List NormalEntry := [
 ⟨[s9,s10,s14],2,44,6,10,1,2,2317888768586363,13055892960,2414627374234800,130,3990⟩,
 ⟨[s9,s10,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,2780061795109062,20934925080,2884847435240981,131,1885⟩,
 ⟨[s9,s10,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,4912366708848551,40906006976,5017172320062366,120,1736⟩,
 ⟨[s9,s10,s62,s63,s64,s65,s66,s67],2,54,6,10,1,2,2956459300712907,21871798320,3064691230054364,131,1910⟩,
 ⟨[s9,s10,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,2,5169728823502220,41757538464,5277980638583821,120,1753⟩,
 ⟨[s9,s10],3,30,6,10,1,2,2395946245105291,12574554000,2499830758642761,256,4783⟩,
 ⟨[s9,s10],3,31,6,10,1,2,2453069827482887,12743301800,2558107221959791,256,4822⟩,
 ⟨[s9,s10,s84,s85,s86,s87,s88],3,32,6,10,1,2,4692208795864360,20051010304,4798406210241402,256,4461⟩,
 ⟨[s9,s10,s92,s93,s94,s95,s96,s97],3,34,6,10,1,2,6470494298507246,30347051448,6579007433308700,256,3771⟩,
 ⟨[s9,s10,s99,s100,s101,s102,s103,s104],3,39,6,10,1,2,5465878871678458,25951794120,5580151172180754,256,3148⟩,
 ⟨[s9,s10,s99,s100,s101,s102,s103,s104,s105],3,39,6,10,1,2,8222085779609503,43441057104,8336375569374783,242,3015⟩,
 ⟨[s9,s10,s107,s108,s109,s110,s111],3,42,6,10,1,2,2503384934550138,17461872960,2621106881706176,165,2095⟩,
 ⟨[s9,s10,s107,s108,s109,s110,s111,s112],3,42,6,10,1,2,2989311694913395,20628345360,3107036808541833,155,2029⟩,
 ⟨[s9,s10,s114,s115,s116,s117,s118,s119],3,44,6,10,1,2,2878640448187345,21252927520,2998671610781211,155,1818⟩,
 ⟨[s9,s10,s114,s115,s116,s117,s118,s119,s120,s121],3,44,6,10,1,2,5174859056329785,42346966264,5294911312962395,141,1691⟩,
 ⟨[s9,s10,s123,s124,s125,s126,s127,s128],3,48,6,10,1,2,3112148228221619,22502091840,3236791488746341,155,1852⟩,
 ⟨[s9,s10,s14,s274],3,48,6,10,1,2,8665081255171236,39491013984,8789741504618102,116,1593⟩,
 ⟨[s9,s10],4,19,6,10,1,2,2379277573793508,13222368200,2493660725626373,295,4354⟩,
 ⟨[s9,s10],4,25,6,10,1,2,2772740862912566,14234855000,2894066868859243,295,4588⟩,
 ⟨[s9,s10,s155,s156,s157,s158,s159],4,30,6,10,1,2,3871659747339237,18480186000,3998774866639424,264,3307⟩,
 ⟨[s9,s10,s155,s156,s157,s158,s159,s160],4,30,6,10,1,2,5517841367931577,28432967840,5644966440013604,237,3138⟩,
 ⟨[s9,s10,s162,s163,s164,s165,s166],4,33,6,10,1,2,2883641233284984,17833823040,3014226627035717,190,2470⟩,
 ⟨[s9,s10,s162,s163,s164,s165,s166,s167],4,33,6,10,1,2,3664796497441691,22068959400,3795386126328784,179,2401⟩,
 ⟨[s9,s10,s162,s163,s164,s165,s166],4,36,6,10,1,2,3099293667179248,18544519680,3233350692440127,190,2546⟩,
 ⟨[s9,s10,s14,s275],4,36,6,10,1,2,8780739148672163,43291446368,8914820920859730,163,1992⟩,
 ⟨[s9,s10,s169,s170,s171,s172,s173,s174],4,43,6,10,1,2,3411534316239377,23444676440,3553695056888530,179,1868⟩,
 ⟨[s9,s10,s169,s170,s171,s172,s173,s174,s175],4,43,6,10,1,2,4368798271439351,28956079320,4510964523491384,173,1808⟩,
 ⟨[s9,s10,s29,s30,s31,s32,s33,s34,s35],5,12,8,10,1,2,4908157550642849,41257670792,5037617917245885,196,2474⟩,
 ⟨[s9,s10,s186,s187,s188,s189,s190,s191,s192],5,16,8,10,1,2,4662508541357699,38024446376,4796610614805799,196,2236⟩,
 ⟨[s9,s10,s186,s187,s188,s189,s190],5,24,6,10,1,2,3083261016415598,18205773120,3226633151329402,216,2611⟩,
 ⟨[s9,s10,s194,s195,s196,s197,s198,s199],5,29,6,10,1,2,3240552309417635,21576641320,3389733990286489,203,1890⟩,
 ⟨[s9,s10,s194,s195,s196,s197,s198,s199,s200],5,29,6,10,1,2,4467675627672403,32022325848,4616867754225785,196,1832⟩
]
theorem nBatch_70_ok : nBatch_70.all NormalEntry.ok = true := by decide +kernel
def nBatch_71 : List NormalEntry := [
 ⟨[s9,s10,s202,s203,s204,s205,s206,s207],5,34,6,10,1,2,3323740139414995,23138096720,3478729556826099,203,1782⟩,
 ⟨[s9,s10,s202,s203,s204,s205,s206,s207,s208],5,34,6,10,1,2,4364261028473420,29943012272,4519257250800076,196,1724⟩,
 ⟨[s9,s10,s216,s217,s8],5,42,6,10,1,2,4991621252077249,23452902480,5155900864433073,119,1461⟩,
 ⟨[s9,s10,s219,s220,s221,s222,s223,s224],6,24,6,10,1,2,3485146064988851,22519225920,3651721645008964,227,1903⟩,
 ⟨[s9,s10,s226,s227,s228,s229,s230],2,68,6,10,1,2,3296909962324450,21117203840,3421219447974151,140,2346⟩,
 ⟨[s9,s10,s226,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,1,2,7172342183379764,50142041920,7296680693867545,120,2026⟩,
 ⟨[s276,s234,s235,s236,s237,s238],3,64,6,10,0,1,3584068827026058,17982377792,3720434975843337,165,2246⟩,
 ⟨[s276,s234,s235,s236,s237,s238,s239,s240,s241],3,64,6,10,0,1,7471821724863698,31618021408,7608201509324593,141,1941⟩,
 ⟨[s277,s251,s252,s253,s254,s255,s256],5,50,6,10,0,1,4053135850702982,19993967200,4194336453264063,203,1844⟩,
 ⟨[s277,s251,s252,s253,s254,s255,s256,s278,s279],5,50,6,10,0,1,7037608421359834,32180329700,7178821210283415,185,1693⟩,
 ⟨[s9,s10,s216,s217,s8],5,50,6,10,1,2,5847528661386845,25535322000,6021100236301149,119,1573⟩,
 ⟨[s280,s257,s258,s259,s260,s261,s262],6,32,6,10,0,1,3538515168810938,20978347376,3692300707928416,227,1670⟩,
 ⟨[s280,s257,s258,s259,s260,s261,s262,s263,s264],6,32,6,10,0,1,6355363308954893,41214468254,6509169084193249,207,1544⟩,
 ⟨[s9,s10,s14,s4],2,44,6,10,1,2,5634981664285269,32461790896,5731739675831642,40,749⟩,
 ⟨[s9,s10,s14,s4],2,48,6,10,1,2,6206847450654093,34633567312,6308201437091946,40,779⟩,
 ⟨[s9,s10,s14,s4],2,51,6,10,1,2,6648185796604141,36262399624,6752986764210604,40,801⟩,
 ⟨[s9,s10,s4],3,30,6,10,1,2,6258429431083565,29146698600,6362330516765635,47,647⟩,
 ⟨[s9,s10,s4],3,31,6,10,1,2,6451217493712151,29689642704,6556271834529959,47,654⟩,
 ⟨[s9,s10,s4],3,32,6,10,1,2,6645731613950259,30232586808,6751939209903805,47,661⟩,
 ⟨[s9,s10,s14,s4],3,44,6,10,1,2,7359142068372419,36747916056,7479188725954821,47,749⟩,
 ⟨[s9,s10,s14,s4],3,48,6,10,1,2,8037430849389166,38919692472,8162090527514520,47,779⟩,
 ⟨[s9,s10,s4],4,30,6,10,1,2,7848722314747967,33432823760,7975852386685914,54,647⟩,
 ⟨[s9,s10,s6,s4],4,43,6,10,1,2,7107309938313015,40491097112,7249487725382840,54,742⟩,
 ⟨[s9,s10,s7,s4],4,50,6,10,1,2,7561227753489359,44291705840,7711508156399426,54,793⟩,
 ⟨[s9,s10,s4],5,16,6,10,1,2,6013580378563661,30117731464,6147674545296849,62,544⟩,
 ⟨[s9,s10,s11,s4],5,29,6,10,1,2,6529269594663789,37176004816,6678466874896139,62,639⟩,
 ⟨[s9,s10,s11,s4],5,34,6,10,1,2,7421596646735950,39890725336,7576602816775670,62,676⟩,
 ⟨[s9,s10,s8,s4],5,42,6,10,1,2,7772643260921686,44234278168,7936943654653198,62,735⟩,
 ⟨[s9,s10,s14,s4],7,2,8,10,1,2,3812194016894692,31088764328,3976242625558390,76,442⟩,
 ⟨[s9,s10,s14,s4],2,68,6,10,1,2,9350503934031729,45492449392,9474837794926982,40,925⟩,
 ⟨[s9,s10,s14,s4],3,64,6,10,1,2,10940137376552174,47606798136,11083249136849336,47,896⟩,
 ⟨[s9,s10,s7,s4],4,62,6,10,1,2,9604525044682020,50807035088,9768695646175359,54,881⟩
]
theorem nBatch_71_ok : nBatch_71.all NormalEntry.ok = true := by decide +kernel
def nBatch_72 : List NormalEntry := [
 ⟨[s9,s10,s8,s4],5,50,6,10,1,2,9174521264606572,48577831000,9348115882029876,62,793⟩,
 ⟨[s9,s10,s14,s4],6,32,6,10,1,2,9652685928033426,43090962288,9828606051231811,69,661⟩,
 ⟨[s9,s10,s14,s4],7,8,6,10,1,2,5172949719245078,34346428952,5344020132632036,76,486⟩,
 ⟨[s9,s10,s14,s3],2,44,6,10,1,2,5634981664285269,32461790896,5731739675831642,40,749⟩,
 ⟨[s9,s10,s14,s3],2,48,6,10,1,2,6206847450654093,34633567312,6308201437091946,40,779⟩,
 ⟨[s9,s10,s14,s3],2,51,6,10,1,2,6648185796604141,36262399624,6752986764210604,40,801⟩,
 ⟨[s9,s10,s3],3,30,6,10,1,2,6258429431083565,29146698600,6362330516765635,47,647⟩,
 ⟨[s9,s10,s3],3,31,6,10,1,2,6451217493712151,29689642704,6556271834529959,47,654⟩,
 ⟨[s9,s10,s3],3,32,6,10,1,2,6645731613950259,30232586808,6751939209903805,47,661⟩,
 ⟨[s9,s10,s14,s3],3,44,6,10,1,2,7359142068372419,36747916056,7479188725954821,47,749⟩,
 ⟨[s9,s10,s14,s3],3,48,6,10,1,2,8037430849389166,38919692472,8162090527514520,47,779⟩,
 ⟨[s9,s10,s3],4,30,6,10,1,2,7848722314747967,33432823760,7975852386685914,54,647⟩,
 ⟨[s9,s10,s6,s3],4,43,6,10,1,2,7107309938313015,40491097112,7249487725382840,54,742⟩,
 ⟨[s9,s10,s7,s3],4,50,6,10,1,2,7561227753489359,44291705840,7711508156399426,54,793⟩,
 ⟨[s9,s10,s3],5,16,6,10,1,2,6013580378563661,30117731464,6147674545296849,62,544⟩,
 ⟨[s9,s10,s11,s3],5,29,6,10,1,2,6529269594663789,37176004816,6678466874896139,62,639⟩,
 ⟨[s9,s10,s11,s3],5,34,6,10,1,2,7421596646735950,39890725336,7576602816775670,62,676⟩,
 ⟨[s9,s10,s8,s3],5,42,6,10,1,2,7772643260921686,44234278168,7936943654653198,62,735⟩,
 ⟨[s9,s10,s14,s3],7,2,8,10,1,2,3812194016894692,31088764328,3976242625558390,76,442⟩,
 ⟨[s9,s10,s14,s3],2,68,6,10,1,2,9350503934031729,45492449392,9474837794926982,40,925⟩,
 ⟨[s9,s10,s14,s3],3,64,6,10,1,2,10940137376552174,47606798136,11083249136849336,47,896⟩,
 ⟨[s9,s10,s7,s3],4,62,6,10,1,2,9604525044682020,50807035088,9768695646175359,54,881⟩,
 ⟨[s9,s10,s8,s3],5,50,6,10,1,2,9174521264606572,48577831000,9348115882029876,62,793⟩,
 ⟨[s9,s10,s14,s3],6,32,6,10,1,2,9652685928033426,43090962288,9828606051231811,69,661⟩,
 ⟨[s9,s10,s14,s3],7,8,6,10,1,2,5172949719245078,34346428952,5344020132632036,76,486⟩,
 ⟨[s0,s10],2,15,8,10,1,2,953784437659735,6279704550,1006679112603782,217,4198⟩,
 ⟨[s0,s10],2,24,8,10,1,2,1321348977967178,7567696080,1383104418335841,217,4549⟩,
 ⟨[s0,s10],3,15,8,10,1,2,1473413392696718,8346230550,1545435355118449,256,4198⟩,
 ⟨[s0,s10],3,19,8,10,1,2,1676045888851978,8918671230,1752023014891677,256,4354⟩,
 ⟨[s0,s10],4,14,8,10,1,2,1932566718473954,10269646380,2022722916056009,295,4159⟩,
 ⟨[s0,s10],4,15,8,10,1,2,1993042443145773,10412756550,2084191693045188,295,4198⟩,
 ⟨[s0,s10,s29,s30,s31,s32,s33,s34,s35],5,9,8,10,1,2,4210476234320556,32537780505,4314789806475262,196,2405⟩
]
theorem nBatch_72_ok : nBatch_72.all NormalEntry.ok = true := by decide +kernel
def nBatch_73 : List NormalEntry := [
 ⟨[s0,s10,s37,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3700996088901048,39341875644,3823414685592443,207,1477⟩,
 ⟨[s0,s10],2,30,8,10,1,2,1578307636282626,8426357100,1645970253601033,217,4783⟩,
 ⟨[s0,s10],2,35,8,10,1,2,1799721769058375,9141907950,1872307033834902,217,4978⟩,
 ⟨[s0,s10,s46,s47,s48,s49,s50,s51],2,41,8,10,1,2,7398473736482871,28361219022,7476984538859194,217,4561⟩,
 ⟨[s0,s10,s14],2,44,8,10,1,2,2175993625946747,10943972424,2257440170220834,130,3990⟩,
 ⟨[s0,s10,s53,s54,s55,s56,s57,s58],2,51,6,10,1,2,2618616907536826,17473280202,2706960685788869,131,1885⟩,
 ⟨[s0,s10,s53,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,2,4750921821276315,34014503250,4839282140751406,120,1736⟩,
 ⟨[s0,s10,s62,s63,s64,s65,s66,s67],2,54,6,10,1,2,2786230139082034,18257999508,2877527861197745,131,1910⟩,
 ⟨[s0,s10,s62,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,2,4999499661871346,34711501374,5090813837488923,120,1753⟩,
 ⟨[s0,s10],3,23,8,10,1,2,1882915081938661,9491111910,1962847371596328,256,4510⟩,
 ⟨[s0,s10],3,25,8,10,1,2,1987938485989503,9777332250,2069848357456154,256,4588⟩,
 ⟨[s0,s10],3,26,8,10,1,2,2040847332265866,9920442420,2123745994637009,256,4627⟩,
 ⟨[s0,s10],3,27,8,10,1,2,2094020971956766,10063552590,2177908425232401,256,4666⟩,
 ⟨[s0,s10],3,28,8,10,1,2,2147459498240702,10206662760,2232335742420829,256,4705⟩,
 ⟨[s0,s10],3,30,8,10,1,2,2255130745269894,10492883100,2341984571259005,256,4783⟩,
 ⟨[s0,s10],3,31,8,10,1,2,2309363652946859,10635993270,2397206269840462,256,4822⟩,
 ⟨[s0,s10,s84,s85,s86,s87,s88],3,32,8,10,1,2,4545592074168599,16677324864,4634429380188118,256,4461⟩,
 ⟨[s0,s10,s92,s93,s94,s95,s96,s97],3,34,8,10,1,2,6317996861504989,25240304448,6408820026092736,256,3771⟩,
 ⟨[s0,s10,s99,s100,s101,s102,s103,s104],3,39,8,10,1,2,5298331854912475,21582763119,5394094600930503,256,3148⟩,
 ⟨[s0,s10,s99,s100,s101,s102,s103,s104,s105],3,39,8,10,1,2,8054538762843520,36135913590,8150316062012019,242,3015⟩,
 ⟨[s0,s10,s107,s108,s109,s110,s111],3,42,8,10,1,2,2326569686218449,14572432224,2425291365288548,165,2095⟩,
 ⟨[s0,s10,s107,s108,s109,s110,s111,s112],3,42,8,10,1,2,2812496446581706,17185648284,2911220738867865,155,2029⟩,
 ⟨[s0,s10,s114,s115,s116,s117,s118,s119],3,44,8,10,1,2,2695258413928732,17708794488,2795960524949739,155,1818⟩,
 ⟨[s0,s10,s114,s115,s116,s117,s118,s119,s120,s121],3,44,8,10,1,2,4991477022071172,35206403310,5092196630701001,141,1691⟩,
 ⟨[s0,s10,s123,s124,s125,s126,s127,s128],3,48,6,10,1,2,2916441896992795,18755086896,3021099645483498,155,1852⟩,
 ⟨[s0,s10,s14,s274],3,48,6,10,1,2,8469374923942412,32866246152,8574046783592371,116,1593⟩,
 ⟨[s0,s10,s132,s133,s134,s135,s136,s137],3,52,6,10,1,2,3128883352034625,19801379304,3237496737995024,155,1876⟩,
 ⟨[s0,s10,s132,s133,s134,s135,s136,s137,s138,s139],3,52,6,10,1,2,5562465766861553,36400381740,5671095751824388,141,1722⟩,
 ⟨[s0,s10],4,19,8,10,1,2,2237593379492960,10985197230,2332714838661815,295,4354⟩,
 ⟨[s0,s10],4,25,8,10,1,2,2612363643379494,11843858250,2713443416452509,295,4588⟩,
 ⟨[s0,s10,s155,s156,s157,s158,s159],4,30,8,10,1,2,3695158481989638,15366663900,3801206323904253,264,3307⟩,
 ⟨[s0,s10,s155,s156,s157,s158,s159,s160],4,30,8,10,1,2,5341340102581978,23641299054,5447396219131747,237,3138⟩
]
theorem nBatch_73_ok : nBatch_73.all NormalEntry.ok = true := by decide +kernel
def nBatch_74 : List NormalEntry := [
 ⟨[s0,s10,s162,s163,s164,s165,s166],4,33,8,10,1,2,2697227055942342,14844775176,2806253103589803,190,2470⟩,
 ⟨[s0,s10,s162,s163,s164,s165,s166,s167],4,33,8,10,1,2,3478382320099049,18355661586,3587411878632920,179,2401⟩,
 ⟨[s0,s10,s162,s163,s164,s165,s166],4,36,8,10,1,2,2902787714882476,15442836192,3014793088212523,190,2546⟩,
 ⟨[s0,s10,s14,s275],4,36,8,10,1,2,8584233196375391,36002167488,8696259129036734,163,1992⟩,
 ⟨[s0,s10,s14,s5],4,37,8,10,1,2,3991550799881841,16925153616,4104550564736502,158,1690⟩,
 ⟨[s0,s10,s169,s170,s171,s172,s173,s174],4,43,8,10,1,2,3190144990298284,19513747386,3309104798989855,179,1868⟩,
 ⟨[s0,s10,s169,s170,s171,s172,s173,s174,s175],4,43,8,10,1,2,4147408945498258,24062180058,4266373302622501,173,1808⟩,
 ⟨[s0,s10,s177,s178,s179,s180,s181,s182],4,50,6,10,1,2,3501537205984619,21344759100,3627449210138234,179,1869⟩,
 ⟨[s0,s10,s177,s178,s179,s180,s181,s182,s183,s184],4,50,6,10,1,2,6262955707539659,38962931202,6388885329865376,163,1718⟩,
 ⟨[s0,s10,s29,s30,s31,s32,s33,s34,s35],5,12,6,10,1,2,4758772642961961,34172443530,4866079361639866,196,2474⟩,
 ⟨[s0,s10,s186,s187,s188,s189,s190,s191,s192],5,16,8,10,1,2,4499727387791815,31520568510,4611020137074932,196,2236⟩,
 ⟨[s0,s10,s186,s187,s188,s189,s190],5,24,6,10,1,2,2892719123812053,15117118128,3011972834605252,216,2611⟩,
 ⟨[s0,s10,s194,s195,s196,s197,s198,s199],5,29,6,10,1,2,3032016715912612,17918249958,3156259080937931,203,1890⟩,
 ⟨[s0,s10,s194,s195,s196,s197,s198,s199,s200],5,29,6,10,1,2,4259140034167380,26585419131,4383391066361872,196,1832⟩,
 ⟨[s0,s10,s202,s203,s204,s205,s206,s207],5,34,8,10,1,2,3094015597804579,19226115468,3223245123795698,203,1782⟩,
 ⟨[s0,s10,s202,s203,s204,s205,s206,s207,s208],5,34,8,10,1,2,4134536486863004,24861183372,4263771647922027,196,1724⟩,
 ⟨[s0,s10,s216,s217,s8],5,42,6,10,1,2,4733978067774953,19516689612,4871185249300680,119,1461⟩,
 ⟨[s0,s10,s219,s220,s221,s222,s223,s224],6,24,6,10,1,2,3261233720891709,18676910448,3399654565144724,227,1903⟩,
 ⟨[s0,s10,s226,s227,s228,s229,s230],2,68,6,10,1,2,3083323830260810,17689101696,3188402392819065,140,2346⟩,
 ⟨[s0,s10,s226,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,1,2,6958756051316125,41678723952,7063858603496636,120,2026⟩,
 ⟨[s0,s10,s234,s235,s236,s237,s238],3,66,6,10,1,2,3464662916721186,19356920352,3587116927343141,165,2297⟩,
 ⟨[s0,s10,s234,s235,s236,s237,s238,s239,s240,s241],3,66,6,10,1,2,7560061368618904,42975619848,7682538997940355,141,1984⟩,
 ⟨[s0,s10,s243,s244,s245,s246,s247,s248],4,64,6,10,1,2,4587490796860094,25006782528,4727307191937797,179,2120⟩,
 ⟨[s0,s10,s243,s244,s245,s246,s247,s248,s249,s250],4,64,6,10,1,2,8112451378536976,44242864416,8252287009696567,163,1941⟩,
 ⟨[s0,s10,s216,s217,s8],5,56,6,10,1,2,6199684849881158,22578042816,6350855481440901,119,1658⟩,
 ⟨[s0,s10,s257,s258,s259,s260,s261,s262],6,35,6,10,1,2,3551704144935711,21554214570,3701143618855034,227,1742⟩,
 ⟨[s0,s10,s257,s258,s259,s260,s261,s262,s263],6,35,6,10,1,2,4606769266311520,26342503803,4756213528520076,219,1683⟩,
 ⟨[s0,s10,s266,s267,s268,s269,s270,s271,s272,s273],7,8,8,10,1,2,3260838785823904,36872289270,3402350303990533,228,1224⟩,
 ⟨[s0,s10,s4],2,15,8,10,1,2,2399680406531577,13894426863,2452582696197937,40,537⟩,
 ⟨[s0,s10,s4],2,24,8,10,1,2,3651600553112506,17986395636,3713366412180725,40,603⟩,
 ⟨[s0,s10,s4],3,15,8,10,1,2,3473938625076520,17431666317,3545969672934018,47,537⟩,
 ⟨[s0,s10,s4],3,19,8,10,1,2,4141375344006378,19250319105,4217362801693952,47,566⟩
]
theorem nBatch_74_ok : nBatch_74.all NormalEntry.ok = true := by decide +kernel
def nBatch_75 : List NormalEntry := [
 ⟨[s0,s10,s4],4,14,8,10,1,2,4353580878997388,20514242574,4443747321175637,54,530⟩,
 ⟨[s0,s10,s4],4,15,8,10,1,2,4548196939033535,20968905771,4639356745082171,54,537⟩,
 ⟨[s0,s10,s4],2,30,8,10,1,2,4563006908510039,20714374818,4630681813846164,40,647⟩,
 ⟨[s0,s10,s4],2,35,8,10,1,2,5369441720123867,22987690803,5442040830683247,40,683⟩,
 ⟨[s0,s10,s4],2,41,8,10,1,2,6393478401480582,25715669985,6471986558307868,40,727⟩,
 ⟨[s0,s10,s14,s4],2,44,8,10,1,2,5493086521645653,27079659576,5574549201606892,40,749⟩,
 ⟨[s0,s10,s14,s4],2,48,6,10,1,2,6054008069486696,28898312364,6139410113626539,40,779⟩,
 ⟨[s0,s10,s14,s4],2,51,6,10,1,2,6486740909031905,30262301955,6575097476305701,40,801⟩,
 ⟨[s0,s10,s4],3,23,8,10,1,2,4836116310765011,21068971893,4916060178282661,47,595⟩,
 ⟨[s0,s10,s4],3,25,8,10,1,2,5193726046372023,21978298287,5275648118804711,47,610⟩,
 ⟨[s0,s10,s4],3,26,8,10,1,2,5375090528651893,22432961484,5458001703542100,47,617⟩,
 ⟨[s0,s10,s4],3,27,8,10,1,2,5558161525352419,22887624681,5642061802700145,47,625⟩,
 ⟨[s0,s10,s4],3,28,8,10,1,2,5742939361469266,23342287878,5827828741274511,47,632⟩,
 ⟨[s0,s10,s4],3,30,8,10,1,2,6117613931248167,24251614272,6204481515968450,47,647⟩,
 ⟨[s0,s10,s4],3,31,8,10,1,2,6307511319176123,24706277469,6395368006353925,47,654⟩,
 ⟨[s0,s10,s4],3,32,8,10,1,2,6499114892254499,25160940666,6587960681889820,47,661⟩,
 ⟨[s0,s10,s4],3,34,8,10,1,2,6887441581673216,26070267060,6978265576223575,47,676⟩,
 ⟨[s0,s10,s4],3,39,8,10,1,2,7888123004593096,28343583045,7983892511431050,47,713⟩,
 ⟨[s0,s10,s14,s4],3,42,8,10,1,2,6850290931076790,29707572636,6949027745287301,47,735⟩,
 ⟨[s0,s10,s14,s4],3,44,8,10,1,2,7176048631487371,30616899030,7276763650612920,47,749⟩,
 ⟨[s0,s10,s14,s4],3,48,6,10,1,2,7841724518160342,32435551818,7946395947115967,47,779⟩,
 ⟨[s0,s10,s4],4,19,8,10,1,2,5343726669710526,22787558559,5438859931240710,54,566⟩,
 ⟨[s0,s10,s4],4,25,8,10,1,2,6588216909979744,25515537741,6689310354732250,54,610⟩,
 ⟨[s0,s10,s4],4,30,8,10,1,2,7672221049398368,27788853726,7778281313502809,54,647⟩,
 ⟨[s0,s10,s4],4,33,8,10,1,2,8343101866855516,29152843317,8452142222571118,54,669⟩,
 ⟨[s0,s10,s14,s4],4,36,8,10,1,2,7374239521913566,30516832908,7486259969240329,54,691⟩,
 ⟨[s0,s10,s6,s4],4,43,8,10,1,2,6886560933403765,33699475287,7005534927823237,54,742⟩,
 ⟨[s0,s10,s7,s4],4,50,6,10,1,2,7315354488562847,36882117666,7441282030075028,54,793⟩,
 ⟨[s0,s10,s4],5,16,6,10,1,2,5850795535712818,24960808422,5962081725235847,62,544⟩,
 ⟨[s0,s10,s11,s4],5,29,6,10,1,2,6320734001158766,30871429983,6444989319364110,62,639⟩,
 ⟨[s0,s10,s11,s4],5,34,6,10,1,2,7194570778343784,33144745968,7323814222965403,62,676⟩,
 ⟨[s0,s10,s8,s4],5,42,6,10,1,2,7515000076619389,36782051544,7652224523507048,62,735⟩
]
theorem nBatch_75_ok : nBatch_75.all NormalEntry.ok = true := by decide +kernel
def nBatch_76 : List NormalEntry := [
 ⟨[s0,s10,s14,s4],2,68,6,10,1,2,9136917801968090,37991576304,9242016667000953,40,925⟩,
 ⟨[s0,s10,s14,s4],3,66,6,10,1,2,11067157117578464,40619489364,11189632390769431,47,910⟩,
 ⟨[s0,s10,s7,s4],4,64,6,10,1,2,9662823187470803,43247402424,9802657823168402,54,896⟩,
 ⟨[s0,s10,s8,s4],5,56,6,10,1,2,9957760515563249,43147336302,10108951716416478,62,837⟩,
 ⟨[s0,s10,s14,s4],6,35,6,10,1,2,10087921164999296,37136648619,10237376221352668,69,683⟩,
 ⟨[s0,s10,s14,s4],7,8,6,10,1,2,4982571990139178,28397981754,5124075033998291,76,486⟩,
 ⟨[s0,s10,s3],2,15,8,10,1,2,2399680406531577,13894426863,2452582696197937,40,537⟩,
 ⟨[s0,s10,s3],2,24,8,10,1,2,3651600553112506,17986395636,3713366412180725,40,603⟩,
 ⟨[s0,s10,s3],3,15,8,10,1,2,3473938625076520,17431666317,3545969672934018,47,537⟩,
 ⟨[s0,s10,s3],3,19,8,10,1,2,4141375344006378,19250319105,4217362801693952,47,566⟩,
 ⟨[s0,s10,s3],4,14,8,10,1,2,4353580878997388,20514242574,4443747321175637,54,530⟩,
 ⟨[s0,s10,s3],4,15,8,10,1,2,4548196939033535,20968905771,4639356745082171,54,537⟩,
 ⟨[s0,s10,s3],2,30,8,10,1,2,4563006908510039,20714374818,4630681813846164,40,647⟩,
 ⟨[s0,s10,s3],2,35,8,10,1,2,5369441720123867,22987690803,5442040830683247,40,683⟩,
 ⟨[s0,s10,s3],2,41,8,10,1,2,6393478401480582,25715669985,6471986558307868,40,727⟩,
 ⟨[s0,s10,s14,s3],2,44,8,10,1,2,5493086521645653,27079659576,5574549201606892,40,749⟩,
 ⟨[s0,s10,s14,s3],2,48,6,10,1,2,6054008069486696,28898312364,6139410113626539,40,779⟩,
 ⟨[s0,s10,s14,s3],2,51,6,10,1,2,6486740909031905,30262301955,6575097476305701,40,801⟩,
 ⟨[s0,s10,s3],3,23,8,10,1,2,4836116310765011,21068971893,4916060178282661,47,595⟩,
 ⟨[s0,s10,s3],3,25,8,10,1,2,5193726046372023,21978298287,5275648118804711,47,610⟩,
 ⟨[s0,s10,s3],3,26,8,10,1,2,5375090528651893,22432961484,5458001703542100,47,617⟩,
 ⟨[s0,s10,s3],3,27,8,10,1,2,5558161525352419,22887624681,5642061802700145,47,625⟩,
 ⟨[s0,s10,s3],3,28,8,10,1,2,5742939361469266,23342287878,5827828741274511,47,632⟩,
 ⟨[s0,s10,s3],3,30,8,10,1,2,6117613931248167,24251614272,6204481515968450,47,647⟩,
 ⟨[s0,s10,s3],3,31,8,10,1,2,6307511319176123,24706277469,6395368006353925,47,654⟩,
 ⟨[s0,s10,s3],3,32,8,10,1,2,6499114892254499,25160940666,6587960681889820,47,661⟩,
 ⟨[s0,s10,s3],3,34,8,10,1,2,6887441581673216,26070267060,6978265576223575,47,676⟩,
 ⟨[s0,s10,s3],3,39,8,10,1,2,7888123004593096,28343583045,7983892511431050,47,713⟩,
 ⟨[s0,s10,s14,s3],3,42,8,10,1,2,6850290931076790,29707572636,6949027745287301,47,735⟩,
 ⟨[s0,s10,s14,s3],3,44,8,10,1,2,7176048631487371,30616899030,7276763650612920,47,749⟩,
 ⟨[s0,s10,s14,s3],3,48,6,10,1,2,7841724518160342,32435551818,7946395947115967,47,779⟩,
 ⟨[s0,s10,s3],4,19,8,10,1,2,5343726669710526,22787558559,5438859931240710,54,566⟩
]
theorem nBatch_76_ok : nBatch_76.all NormalEntry.ok = true := by decide +kernel
def nBatch_77 : List NormalEntry := [
 ⟨[s0,s10,s3],4,25,8,10,1,2,6588216909979744,25515537741,6689310354732250,54,610⟩,
 ⟨[s0,s10,s3],4,30,8,10,1,2,7672221049398368,27788853726,7778281313502809,54,647⟩,
 ⟨[s0,s10,s3],4,33,8,10,1,2,8343101866855516,29152843317,8452142222571118,54,669⟩,
 ⟨[s0,s10,s14,s3],4,36,8,10,1,2,7374239521913566,30516832908,7486259969240329,54,691⟩,
 ⟨[s0,s10,s6,s3],4,43,8,10,1,2,6886560933403765,33699475287,7005534927823237,54,742⟩,
 ⟨[s0,s10,s7,s3],4,50,6,10,1,2,7315354488562847,36882117666,7441282030075028,54,793⟩,
 ⟨[s0,s10,s3],5,16,6,10,1,2,5850795535712818,24960808422,5962081725235847,62,544⟩,
 ⟨[s0,s10,s11,s3],5,29,6,10,1,2,6320734001158766,30871429983,6444989319364110,62,639⟩,
 ⟨[s0,s10,s11,s3],5,34,6,10,1,2,7194570778343784,33144745968,7323814222965403,62,676⟩,
 ⟨[s0,s10,s8,s3],5,42,6,10,1,2,7515000076619389,36782051544,7652224523507048,62,735⟩,
 ⟨[s0,s10,s14,s3],2,68,6,10,1,2,9136917801968090,37991576304,9242016667000953,40,925⟩,
 ⟨[s0,s10,s14,s3],3,66,6,10,1,2,11067157117578464,40619489364,11189632390769431,47,910⟩,
 ⟨[s0,s10,s7,s3],4,64,6,10,1,2,9662823187470803,43247402424,9802657823168402,54,896⟩,
 ⟨[s0,s10,s8,s3],5,56,6,10,1,2,9957760515563249,43147336302,10108951716416478,62,837⟩,
 ⟨[s0,s10,s14,s3],6,35,6,10,1,2,10087921164999296,37136648619,10237376221352668,69,683⟩,
 ⟨[s0,s10,s14,s3],7,8,6,10,1,2,4982571990139178,28397981754,5124075033998291,76,486⟩,
 ⟨[s12,s13],2,44,8,10,1,1,2020579176183037,16525935800,2148395474682632,119,3046⟩,
 ⟨[s12,s13],2,48,8,10,1,1,2189473812603423,17406273600,2323171741257898,119,3130⟩,
 ⟨[s12,s13,s54,s55,s56,s57,s58],2,51,8,10,1,1,3058739261410430,28068341970,3196858414496085,119,1885⟩,
 ⟨[s12,s13,s54,s55,s56,s57,s58,s59,s60],2,51,8,10,1,1,5185183583131768,55191534922,5323329859410375,119,1736⟩,
 ⟨[s12,s13],3,30,8,10,1,1,2043970484132750,16865863500,2182888102873993,140,2750⟩,
 ⟨[s12,s13],3,31,8,10,1,1,2090600525447276,17085947950,2230992813140107,140,2771⟩,
 ⟨[s12,s13],3,32,8,10,1,1,2137476459189278,17306032400,2279343415833697,140,2792⟩,
 ⟨[s12,s13,s108,s109,s110,s111],3,42,8,10,1,1,2775058493643138,23417516640,2931676050443177,140,2095⟩,
 ⟨[s12,s13,s108,s109,s110,s111,s112],3,42,8,10,1,1,3271340007278869,27743665740,3427961890228008,140,2029⟩,
 ⟨[s12,s13,s115,s116,s117,s118,s119],3,44,8,10,1,1,3233665924015323,28576062680,3393237537095678,140,1818⟩,
 ⟨[s12,s13,s115,s116,s117,s118,s119,s120],3,44,8,10,1,1,4028172221813903,36281054040,4187751539885618,140,1758⟩,
 ⟨[s12,s13,s124,s125,s126,s127,s128],3,48,8,10,1,1,3500970985051155,30240856560,3666442058393942,140,1852⟩,
 ⟨[s12,s13,s274],3,48,8,10,1,1,7097812978773490,53205258408,7263307016518125,116,1593⟩,
 ⟨[s12,s13,s274],3,52,8,10,1,1,7738424379365071,56364081472,7909819371401322,116,1663⟩,
 ⟨[s12,s13],4,30,8,10,1,1,2627502931669185,20286973500,2798107576194156,161,2750⟩,
 ⟨[s12,s13,s163,s164,s165,s166],4,33,8,10,1,1,3068461838481702,24019872360,3243506346745551,161,2470⟩
]
theorem nBatch_77_ok : nBatch_77.all NormalEntry.ok = true := by decide +kernel
def nBatch_78 : List NormalEntry := [
 ⟨[s12,s13,s163,s164,s165,s166,s167],4,33,8,10,1,1,3838863428358481,29763282330,4013913680032300,161,2401⟩,
 ⟨[s12,s13,s163,s164,s165,s166],4,36,8,10,1,1,3275123368332272,24959457120,3454604947020899,161,2546⟩,
 ⟨[s12,s13,s275],4,36,8,10,1,1,7162103722561828,58398871936,7341618740665271,161,1992⟩,
 ⟨[s12,s13,s5],4,37,8,10,1,1,3633745728087427,27396583760,3814708454182700,158,1690⟩,
 ⟨[s12,s13,s170,s171,s172,s173,s174],4,43,8,10,1,1,3847563186311782,31580974210,4037402358477541,161,1868⟩,
 ⟨[s12,s13,s170,s171,s172,s173,s174,s175],4,43,8,10,1,1,4804918650736184,39110852130,4994765352779863,161,1808⟩,
 ⟨[s12,s13,s187,s188,s189,s190,s191],5,16,8,10,1,1,3257272397326253,30354374974,3438809110226190,182,2298⟩,
 ⟨[s12,s13],5,24,8,10,1,1,2837797104886403,22387576800,3031189624531158,182,2623⟩,
 ⟨[s12,s13,s187,s188,s189,s190,s191],5,24,8,10,1,1,4117817548952691,34109831286,4311221790851932,182,2489⟩,
 ⟨[s12,s13,s195,s196,s197,s198,s199],5,29,8,10,1,1,3620606542959574,29175305630,3821420708797529,182,1890⟩,
 ⟨[s12,s13,s195,s196,s197,s198,s199,s200],5,29,8,10,1,1,4824909516090688,43319828511,5025737826451524,182,1832⟩,
 ⟨[s12,s13,s203,s204,s205,s206,s207,s208],5,34,8,10,1,1,4821238617526573,40501376444,5029478967899712,182,1724⟩,
 ⟨[s12,s13,s216,s217,s8],5,42,8,10,1,1,4701494101717802,31602677820,4921589326935309,119,1461⟩,
 ⟨[s12,s13,s220,s221,s222,s223,s224],6,24,6,10,1,1,3883788481373743,30515423280,4108847165061498,203,1903⟩,
 ⟨[s12,s13],7,2,1,1,1,1,2262209583980271,24387938900,2486107296970746,225,2158⟩,
 ⟨[s12,s13,s216,s217,s8],5,50,8,10,1,1,5459924920910499,34364035500,5691886681028678,119,1573⟩,
 ⟨[s0,s13,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,2,3570325811365330,39341875644,3692744408056725,203,1477⟩,
 ⟨[s0,s13],2,44,8,10,1,2,1493030593670825,10429899480,1574476623871968,119,3046⟩,
 ⟨[s0,s13],2,48,6,10,1,4,1621213043241558,11002340160,1706597191409197,119,3130⟩,
 ⟨[s0,s13,s54,s55,s56,s57,s58],2,51,6,10,1,4,2458785582875231,17473280202,2547129361127274,119,1885⟩,
 ⟨[s0,s13,s54,s55,s56,s57,s58,s59,s60],2,51,6,10,1,4,4585229904596569,34014503250,4673590224071660,119,1736⟩,
 ⟨[s0,s13,s63,s64,s65,s66],2,54,6,10,1,4,2094366883855662,14898150288,2185661246122153,119,2023⟩,
 ⟨[s0,s13,s63,s64,s65,s66,s67,s68,s69],2,54,6,10,1,4,4832985090853022,34711501374,4924299266470599,119,1753⟩,
 ⟨[s0,s13],3,30,8,10,1,2,1496574515904625,10492883100,1583428341893736,140,2750⟩,
 ⟨[s0,s13],3,31,8,10,1,2,1532239512642992,10635993270,1620082129536595,140,2771⟩,
 ⟨[s0,s13],3,32,8,10,1,2,1568078944878116,10779103440,1656910352676211,140,2792⟩,
 ⟨[s0,s13,s108,s109,s110,s111],3,42,8,10,1,2,2104659908304890,14572432224,2203381587374989,140,2095⟩,
 ⟨[s0,s13,s108,s109,s110,s111,s112],3,42,8,10,1,2,2600941421940620,17185648284,2699665714226779,140,2029⟩,
 ⟨[s0,s13,s115,s116,s117,s118,s119],3,44,8,10,1,2,2542880930373368,17708794488,2643583041394375,140,1818⟩,
 ⟨[s0,s13,s115,s116,s117,s118,s119,s120],3,44,8,10,1,2,3337387228171949,22363004664,3438093993403132,140,1758⟩,
 ⟨[s0,s13,s124,s125,s126,s127,s128],3,48,8,10,1,2,2768920105240917,18755086896,2873577853731620,140,1852⟩,
 ⟨[s0,s13,s274],3,48,8,10,1,2,6365762098963252,32866246152,6470433958613211,116,1593⟩
]
theorem nBatch_78_ok : nBatch_78.all NormalEntry.ok = true := by decide +kernel
def nBatch_79 : List NormalEntry := [
 ⟨[s0,s13,s133,s134,s135,s136],3,52,8,10,1,2,2484487476373652,16565968944,2593097626923691,140,1986⟩,
 ⟨[s0,s13,s274],3,52,8,10,1,2,6964450185021235,34834965696,7073078604568026,116,1663⟩,
 ⟨[s0,s13],4,30,8,10,1,2,1935211667073810,12559409100,2041256701733625,161,2750⟩,
 ⟨[s0,s13,s163,s164,s165,s166],4,33,8,10,1,2,2338461781460449,14844775176,2447487829107910,161,2470⟩,
 ⟨[s0,s13,s163,s164,s165,s166,s167],4,33,8,10,1,2,3108863371337228,18355661586,3217892929871099,161,2401⟩,
 ⟨[s0,s13,s163,s164,s165,s166],4,36,8,10,1,2,2511626302426366,15442836192,2623631675756413,161,2546⟩,
 ⟨[s0,s13,s5],4,37,8,10,1,2,2859076885022277,16925153616,2972076649876938,158,1690⟩,
 ⟨[s0,s13,s170,s171,s172,s173,s174],4,43,8,10,1,2,3005000807428973,19513747386,3123960616120544,161,1868⟩,
 ⟨[s0,s13,s170,s171,s172,s173,s174,s175],4,43,8,10,1,2,3962356271853375,24062180058,4081320628977618,161,1808⟩,
 ⟨[s0,s13,s178,s179,s180,s181,s182],4,50,8,10,1,2,3351430262464218,21344759100,3477342266617833,161,1869⟩,
 ⟨[s0,s13,s187,s188,s189,s190,s191],5,16,8,10,1,2,2609019318468640,18552857670,2720299100040917,182,2298⟩,
 ⟨[s0,s13],5,24,8,10,1,2,2083296968284333,13767274080,2202549329233484,182,2623⟩,
 ⟨[s0,s13,s187,s188,s189,s190,s191],5,24,8,10,1,2,3363317412350621,20929974750,3482576936000442,182,2489⟩,
 ⟨[s0,s13,s195,s196,s197,s198,s199],5,29,8,10,1,2,2797379494512182,17918249958,2921621859537501,182,1890⟩,
 ⟨[s0,s13,s195,s196,s197,s198,s199,s200],5,29,8,10,1,2,4001682467643296,26585419131,4125933499837788,182,1832⟩,
 ⟨[s0,s13,s203,s204,s205,s206,s207],5,34,8,10,1,2,2898030362951413,19226115468,3027259888942532,182,1782⟩,
 ⟨[s0,s13,s203,s204,s205,s206,s207,s208],5,34,8,10,1,2,3929181204863433,24861183372,4058416365922456,182,1724⟩,
 ⟨[s0,s13,s216,s217,s8],5,42,8,10,1,2,3709604178546896,19516689612,3846811360072623,119,1461⟩,
 ⟨[s0,s13,s220,s221,s222,s223,s224],6,24,8,10,1,2,2993592613521708,18676910448,3132013457774723,203,1903⟩,
 ⟨[s0,s13],7,2,1,1,1,1,1579725422672334,14751902340,1715180659777269,225,2158⟩,
 ⟨[s0,s13,s227,s228,s229,s230],2,68,6,10,1,4,2800204480624541,17689101696,2905283043182796,119,2346⟩,
 ⟨[s0,s13,s227,s228,s229,s230,s231,s232,s233],2,68,6,10,1,4,6707758097676097,41678723952,6812860649856608,119,2026⟩,
 ⟨[s0,s13,s235,s236,s237,s238],3,66,6,10,1,4,3218657867474671,19356920352,3341111878096626,140,2297⟩,
 ⟨[s0,s13,s274],3,66,6,10,1,4,9188124253522734,41725484100,9310600632708437,116,1911⟩,
 ⟨[s0,s13,s244,s245,s246,s247],4,62,6,10,0,1,3601590420574442,20626031664,3739416616486901,161,2196⟩,
 ⟨[s0,s13,s244,s245,s246,s247,s248,s249,s250],4,62,6,10,0,1,7585998107885490,43154853264,7723846832619549,161,1897⟩,
 ⟨[s0,s13,s216,s217,s8],5,52,8,10,1,2,4534156303978936,21703370472,4681337378386103,119,1601⟩,
 ⟨[s0,s13,s258,s259,s260,s261,s262],6,33,8,10,1,2,3190525670032405,21031068366,3337961756739672,203,1694⟩,
 ⟨[s0,s13,s258,s259,s260,s261,s262,s263],6,33,8,10,1,2,4162862151762140,25593506577,4310302800907618,203,1637⟩,
 ⟨[s0,s13,s267,s268,s269,s270,s271,s272,s273],7,8,8,10,1,2,3183168591541763,36872289270,3324680109708392,225,1224⟩,
 ⟨[s9,s10,s13,s38,s39,s40,s41,s42,s43,s44],6,8,8,10,1,1,3734802153955162,47569922352,3882754841787899,203,1477⟩,
 ⟨[s9,s10,s13],2,44,8,10,1,1,1600282800149198,12432983200,1697020782887875,119,3046⟩
]
theorem nBatch_79_ok : nBatch_79.all NormalEntry.ok = true := by decide +kernel

end Koala6978.Band78A1.RescuePlansN1
