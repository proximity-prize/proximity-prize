import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.SpRateF73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf
abbrev _P1 (m:Mode53) (P:ℤ) (z:Site74):=∀ (d:Line53),ub6 m P d->0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
abbrev _P2 (s:FifthJet.Trial) (P:ℤ) (z:Site74):=∀ (d:Line53) (C:ℤ),udV s P d C->0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix
abbrev _P3 (s:FifthJet.Trial) (P:ℤ) (z:Site74):=∀ (d:Line53) (C E:ℤ),uiA s P d C E->0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23
abbrev _P4 (m:Mode53) (P:ℤ) (z:Site74):=∀ (d:Line53) (E:ℤ),0<=d.n->0<=d.p->0<=d.l->RulesSp73 m P d E->0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23
abbrev _P5 (b:FifthJet.Branch) (s:FifthJet.Trial) (P:ℤ) (z:Site74):=∀ (d:Line53) (C E:ℤ),ule b s P d C E->0<=d.total P z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB
theorem JQM (z:Site74) (h:0<=0x4b20a0c187880-4178553200*z.x1-84921040*z.back-2717975113*z.x4-4976208520*z.x5+5074039447*z.x6-7665929200*z.db-1850840640*z.dt+4263474240*z.du-6793683200*z.ix-18059411353*z.j-12200000000*z.l+20840000000*z.g):F0 z:=by
 change (-0x4b20a0c187880)+(84921040*z.back+(7665929200*z.db+(1850840640*z.dt+((-4263474240)*z.du+((-20840000000)*z.g+(6793683200*z.ix+(18059411353*z.j+(12200000000*z.l+(4178553200*z.x1+(2717975113*z.x4+(4976208520*z.x5+((-5074039447)*z.x6))))))))))))<=0
 linear_combination (1:ℚ)*h
theorem JY4 (z:Site74) (h:0<=0x495ede0487b80-4080424400*z.x1-87101680*z.back-2577184851*z.x4-2789394400*z.x5+4978354149*z.x6-7862777960*z.db-2103794880*z.dt+4167526080*z.du-6968134400*z.ix-19906763251*z.j-12200000000*z.l+20840000000*z.g):F1 z:=by
 change (-0x495ede0487b80)+(87101680*z.back+(7862777960*z.db+(2103794880*z.dt+((-4167526080)*z.du+((-20840000000)*z.g+(6968134400*z.ix+(19906763251*z.j+(12200000000*z.l+(4080424400*z.x1+(2577184851*z.x4+(2789394400*z.x5+((-4978354149)*z.x6))))))))))))<=0
 linear_combination (1:ℚ)*h
theorem JQJ (z:Site74) (h:0<=0x4497fab3a3980-3807119600*z.x1-93175120*z.back-2173094689*z.x4-3814346440*z.x5+4687838271*z.x6-8411034840*z.db-2808313920*z.dt+3900294720*z.du-7454009600*z.ix-17745870769*z.j-12200000000*z.l+20840000000*z.g):F2 z:=by
 change (-0x4497fab3a3980)+(93175120*z.back+(8411034840*z.db+(2808313920*z.dt+((-3900294720)*z.du+((-20840000000)*z.g+(7454009600*z.ix+(17745870769*z.j+(12200000000*z.l+(3807119600*z.x1+(2173094689*z.x4+(3814346440*z.x5+((-4687838271)*z.x6))))))))))))<=0
 linear_combination (1:ℚ)*h
theorem Jsz (z:Site74) (h:0<=0x3f7463308a280-3503538800*z.x1-99921360*z.back-1729438377*z.x4-2868127840*z.x5+4375527543*z.x6-9020027000*z.db-3590877760*z.dt+3603460160*z.du-7993708800*z.ix-17109353017*z.j-12200000000*z.l+20840000000*z.g):F3 z:=by
 change (-0x3f7463308a280)+(99921360*z.back+(9020027000*z.db+(3590877760*z.dt+((-3603460160)*z.du+((-20840000000)*z.g+(7993708800*z.ix+(17109353017*z.j+(12200000000*z.l+(3503538800*z.x1+(1729438377*z.x4+(2868127840*z.x5+((-4375527543)*z.x6))))))))))))<=0
 linear_combination (1:ℚ)*h
theorem JXI (z:Site74) (h:0<=0x4f25ee9969400-4398279200*z.x1-80038240*z.back-5478925358*z.x4-5673928600*z.x5+5315231162*z.x6-7225152160*z.db-1284435840*z.dt+4478317440*z.du-6403059200*z.ix-17925546518*z.j-7600000000*z.l+20840000000*z.g):F4 z:=by
 change (-696194683324928)+(40019120*z.back+(3612576080*z.db+(642217920*z.dt+((-2239158720)*z.du+((-10420000000)*z.g+(3201529600*z.ix+(8962773259*z.j+(3800000000*z.l+(2199139600*z.x1+(2739462679*z.x4+(2836964300*z.x5+((-2657615581)*z.x6))))))))))))<=0
 linear_combination (1/2:ℚ)*h
theorem JXA (z:Site74) (h:0<=0x4f25e9c573000-4398279200*z.x1-80038240*z.back-3046649318*z.x4-5673928600*z.x5+5315231162*z.x6-7225152160*z.db-1284435840*z.dt+4478317440*z.du-6403059200*z.ix-17925441118*z.j-12200000000*z.l+20840000000*z.g):F5 z:=by
 change (-696194035324928)+(40019120*z.back+(3612576080*z.db+(642217920*z.dt+((-2239158720)*z.du+((-10420000000)*z.g+(3201529600*z.ix+(8962720559*z.j+(6100000000*z.l+(2199139600*z.x1+(1523324659*z.x4+(2836964300*z.x5+((-2657615581)*z.x6))))))))))))<=0
 linear_combination (1/2:ℚ)*h
theorem Jss (z:Site74) (h:0<=0x406a55e52d380-3561182000*z.x1-98640400*(z.back+z.boost)-1813420525*z.x4-3047282880*z.x5+4434357795*z.x6-8904392360*z.db-3442286400*z.dt+3659822400*z.du-7891232000*z.ix-17253281205*z.j-12200000000*z.l+20840000000*z.g):F6 z:=by
 change (-0xce2112dd5d80)+(19728080*z.back+(19728080*z.boost+(1780878472*z.db+(688457280*z.dt+((-731964480)*z.du+((-4168000000)*z.g+(1578246400*z.ix+(3450656241*z.j+(2440000000*z.l+(712236400*z.x1+(362684105*z.x4+(609456576*z.x5+((-886871559)*z.x6)))))))))))))<=0
 linear_combination (1/5:ℚ)*h
theorem Jsw (z:Site74) (h:0<=0x418e63e40a000-3629052800*z.x1-97132160*(z.back+z.boost)+1369518808*z.x4-3259896440*z.x5+4505231208*z.x6-9538319880*z.db-3267330560*z.dt+3726184960*z.du-7770572800*z.ix-17407055312*z.j-17968000000*z.l+27200000000*z.g):F7 z:=by
 change (-0x831cc7c81400)+(12141520*z.back+(12141520*z.boost+(1192289985*z.db+(408416320*z.dt+((-465773120)*z.du+((-3400000000)*z.g+(971321600*z.ix+(2175881914*z.j+(2246000000*z.l+(453631600*z.x1+((-171189851)*z.x4+(407487055*z.x5+((-563153901)*z.x6)))))))))))))<=0
 linear_combination (1/8:ℚ)*h
theorem JXH (z:Site74) (h:1000000*z.x1+2350477*z.x4+1175133*z.x5-1103560*z.x6-85519*z.x27<289730000000):F8 z:=by
 change (-289730000000)+(1000000*z.x1+((-85519)*z.x27+(2350477*z.x4+(1175133*z.x5+((-1103560)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem JQP (z:Site74) (h:1000000*z.x1+2308008*z.x4+1153875*z.x5-1087569*z.x6-89769*z.x27<288139319423):F9 z:=by
 change (-288139319423)+(1000000*z.x1+((-89769)*z.x27+(2308008*z.x4+(1153875*z.x5+((-1087569)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem JrN (z:Site74) (h:1000000*z.x1+2294668*z.x4+1147192*z.x5-1103801*z.x6-96674*z.x27<285933000000):F10 z:=by
 change (-285933000000)+(1000000*z.x1+((-96674)*z.x27+(2294668*z.x4+(1147192*z.x5+((-1103801)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem JrI (z:Site74) (h:1000000*z.x1+2277384*z.x4+1138549*z.x5-1095446*z.x6-99008*z.x27<285218250227):F11 z:=by
 change (-285218250227)+(1000000*z.x1+((-99008)*z.x27+(2277384*z.x4+(1138549*z.x5+((-1095446)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem JsB (z:Site74) (h:1000000*z.x1+2244772*z.x4+1122289*z.x5-1101832*z.x6-109671*z.x27<282447000000):F12 z:=by
 change (-282447000000)+(1000000*z.x1+((-109671)*z.x27+(2244772*z.x4+(1122289*z.x5+((-1101832)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem JsA (z:Site74) (h:1000000*z.x1+2143824*z.x4+1071734*z.x5-1075335*z.x6-123822*z.x27<279323275305):F13 z:=by
 change (-279323275305)+(1000000*z.x1+((-123822)*z.x27+(2143824*z.x4+(1071734*z.x5+((-1075335)*z.x6)))))<0
 linear_combination (1:ℚ)*h
theorem Jli (z:Site74) (h:-342812128000+1100000*z.x1+20000*(z.back+z.boost)+3863250*z.x4+1413000*z.x5-1336750*z.x6-8000000*z.db-9680000*z.dt-1120000*z.du-8400000*z.ix-5519750*z.j-8100000*z.l+12000000*z.g<=0):F17 z:=by
 change (-1371248512)+(80*z.back+(80*z.boost+((-32000)*z.db+((-38720)*z.dt+((-4480)*z.du+(48000*z.g+((-33600)*z.ix+((-22079)*z.j+((-32400)*z.l+(4400*z.x1+(15453*z.x4+(5652*z.x5+((-5347)*z.x6)))))))))))))<=0
 linear_combination (1/250:ℚ)*h
theorem JXw (z:Site74) (h:1000*z.x1+1266*(2*z.x4+z.x5)<=316571000+1186*z.x6):F18 z:=by
 change (-158285500)+(500*z.x1+(1266*z.x4+(633*z.x5+((-593)*z.x6))))<=0
 linear_combination (1/2:ℚ)*h
theorem Jg3 (z:Site74) (h:1000*z.x1+1278*(2*z.x4+z.x5)<=316179000+1210*z.x6):F19 z:=by
 change (-158089500)+(500*z.x1+(1278*z.x4+(639*z.x5+((-605)*z.x6))))<=0
 linear_combination (1/2:ℚ)*h
theorem Jst (z:Site74) (h:1000*z.x1+1275*(2*z.x4+z.x5)<=316277000+1200*z.x6):F20 z:=by
 change (-12651080)+(40*z.x1+(102*z.x4+(51*z.x5+((-48)*z.x6))))<=0
 linear_combination (1/25:ℚ)*h
theorem yAj (z:Site74) (h:4*(z.x8-z.x27)+6*(z.x15-2*z.x19)+8*z.x14+8*(z.x4+z.x5)+12*(z.x1+z.x4+z.x5)<=4380000+8*z.x6):F21 z:=by
 change (-2190000)+(6*z.x1+(4*z.x14+(3*z.x15+((-6)*z.x19+((-2)*z.x27+(10*z.x4+(10*z.x5+((-4)*z.x6+(2*z.x8)))))))))<=0
 linear_combination (1/2:ℚ)*h
theorem yAk (z:Site74) (h:4*z.x1+5*(z.x4+z.x5)<=1048577+z.x27):F27 z:=by
 change (-1048577)+(4*z.x1+((-1)*z.x27+(5*z.x4+(5*z.x5))))<=0
 linear_combination (1:ℚ)*h
theorem JQH (z:Site74) (h:128*z.joint<=524288+((z.x18-z.x19)/2)):F28 z:=by
 change (-1048576)+(256*z.joint+((-1)*z.x18+(z.x19)))<=0
 linear_combination (2:ℚ)*h
theorem JQI (z:Site74) (h:256*z.joint<=524288+((z.x18-z.x19)/2)):F29 z:=by
 change (-1048576)+(512*z.joint+((-1)*z.x18+(z.x19)))<=0
 linear_combination (2:ℚ)*h
theorem Jsq (z:Site74) (h:512*z.joint<=524288+((z.x18-z.x19)/2)):F30 z:=by
 change (-1048576)+(1024*z.joint+((-1)*z.x18+(z.x19)))<=0
 linear_combination (2:ℚ)*h
theorem JQE (z:Site74) (h:2048*z.joint<=524288+((z.x18-z.x19)/2)):F31 z:=by
 change (-1048576)+(4096*z.joint+((-1)*z.x18+(z.x19)))<=0
 linear_combination (2:ℚ)*h
theorem JoS (z:Site74) (h:z.x27<195350):F34 z:=by
 change (-195350)+(z.x27)<0
 linear_combination (1:ℚ)*h
theorem JXJ (z:Site74) (h:2*z.x14+3*(z.x15-2*z.x19)+2*z.x4+2*z.x5<=145000):F35 z:=by
 change (-145000)+(2*z.x14+(3*z.x15+((-6)*z.x19+(2*z.x4+(2*z.x5)))))<=0
 linear_combination (1:ℚ)*h
theorem JsC (z:Site74) (h:z.x4+z.x5+z.x6<=23300):F43 z:=by
 change (-23300)+(z.x4+(z.x5+(z.x6)))<=0
 linear_combination (1:ℚ)*h
theorem JsE (z:Site74) (h:3*z.joint<=4550+(z.x15-2*z.x19)):F65 z:=by
 change (-4550)+(3*z.joint+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem urv (z:Site74) (h:2*z.x13+1<=z.x8+z.x9):xew z:=by
 change 1+(2*z.x13+((-1)*z.x8+((-1)*z.x9)))<=0
 linear_combination (1:ℚ)*h
theorem udf (z:Site74) (h:2*z.x17+z.x15+1<=z.x8+z.x9):x8t z:=by
 change 1+(z.x15+(2*z.x17+((-1)*z.x8+((-1)*z.x9))))<=0
 linear_combination (1:ℚ)*h
theorem yIZ (z:Site74) (h:z.x9+2*z.ix+z.sl+2<=z.x1):x_F z:=by
 change 2+(2*z.ix+(z.sl+((-1)*z.x1+(z.x9))))<=0
 linear_combination (1:ℚ)*h
theorem ue8 (z:Site74) (h:z.x9+2*z.ix+2<=z.x1):x9o z:=by
 change 2+(2*z.ix+((-1)*z.x1+(z.x9)))<=0
 linear_combination (1:ℚ)*h
theorem udr (z:Site74) (h:z.x9+2<=z.x1):x8B z:=by
 change 2+((-1)*z.x1+(z.x9))<=0
 linear_combination (1:ℚ)*h
theorem JZQ (z:Site74) (h:2*z.x13+z.x12+5*z.ix+3<=2*z.x1):xdO z:=by
 change 3+(5*z.ix+((-2)*z.x1+(z.x12+(2*z.x13))))<=0
 linear_combination (1:ℚ)*h
theorem uz4 (z:Site74) (h:2*z.x13+7*z.ix+3<=2*z.x1):xdP z:=by
 change 3+(7*z.ix+((-2)*z.x1+(2*z.x13)))<=0
 linear_combination (1:ℚ)*h
theorem ug9 (z:Site74) (h:2*z.x13+z.x12+3<=2*z.x1):xag z:=by
 change 3+((-2)*z.x1+(z.x12+(2*z.x13)))<=0
 linear_combination (1:ℚ)*h
theorem ud8 (z:Site74) (h:z.x10+z.x12+3*z.ix+5<=2*z.x1):x9p z:=by
 change 5+(3*z.ix+((-2)*z.x1+(z.x10+(z.x12))))<=0
 linear_combination (1:ℚ)*h
theorem uen (z:Site74) (h:z.x10+5*z.ix+5<=2*z.x1):x9t z:=by
 change 5+(5*z.ix+((-2)*z.x1+(z.x10)))<=0
 linear_combination (1:ℚ)*h
theorem ueo (z:Site74) (h:z.x10+z.x12+5<=2*z.x1):xaJ z:=by
 change 5+((-2)*z.x1+(z.x10+(z.x12)))<=0
 linear_combination (1:ℚ)*h
theorem uwd (z:Site74) (h:9+2*z.x11+z.x17+z.x18<=3*z.x1+z.x12+2*z.x13):xKL z:=by
 change 9+((-3)*z.x1+(2*z.x11+((-1)*z.x12+((-2)*z.x13+(z.x17+(z.x18))))))<=0
 linear_combination (1:ℚ)*h
theorem ueR (z:Site74) (h:z.x8+(z.x15-2*z.x19)+4*(z.x10+z.x14-(524288+(z.x18-z.x19)/2))+2097176<=9*z.x1):x9c z:=by
 change 24+((-9)*z.x1+(4*z.x10+(4*z.x14+(z.x15+((-2)*z.x18+(z.x8))))))<=0
 linear_combination (1:ℚ)*h
theorem up9 (z:Site74) (h:2*z.cr+32<=(z.x15-2*z.x19)):xvJ z:=by
 change 32+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem uuD (z:Site74) (h:4*((z.x18-z.x19)/2)+32<=(z.x15-2*z.x19)):xKM z:=by
 change 32+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem ueE (z:Site74) (h:52+8*z.x11+16*z.x17+28*z.ix<=17*z.x1+7*z.x8+4*z.x12+16*z.x16):x9d z:=by
 change 52+(28*z.ix+((-17)*z.x1+(8*z.x11+((-4)*z.x12+((-16)*z.x16+(16*z.x17+((-7)*z.x8)))))))<=0
 linear_combination (1:ℚ)*h
theorem uiy (z:Site74) (h:52+8*z.x11+16*z.x17<=17*z.x1+7*z.x8+4*z.x12+16*z.x16):xD3 z:=by
 change 52+((-17)*z.x1+(8*z.x11+((-4)*z.x12+((-16)*z.x16+(16*z.x17+((-7)*z.x8))))))<=0
 linear_combination (1:ℚ)*h
theorem yJ0 (z:Site74) (h:z.JB+64<=4*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):xD5 z:=by
 change 64+(z.JB+((-1)*z.x15+((-2)*z.x18+(4*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem umC (z:Site74) (h:2*z.cr+64<=(z.x15-2*z.x19)):xbL z:=by
 change 64+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem uon (z:Site74) (h:4*((z.x18-z.x19)/2)+64<=(z.x15-2*z.x19)):xcK z:=by
 change 64+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem uk5 (z:Site74) (h:70+16*z.x11+9*z.x17+3*z.x18+25*z.ix<=22*z.x1+3*z.x8+15*z.x12+13*z.x13+6*z.x16):xch z:=by
 change 70+(25*z.ix+((-22)*z.x1+(16*z.x11+((-15)*z.x12+((-13)*z.x13+((-6)*z.x16+(9*z.x17+(3*z.x18+((-3)*z.x8)))))))))<=0
 linear_combination (1:ℚ)*h
theorem uoP (z:Site74) (h:70+16*z.x11+9*z.x17+3*z.x18<=22*z.x1+3*z.x8+15*z.x12+13*z.x13+6*z.x16):xKN z:=by
 change 70+((-22)*z.x1+(16*z.x11+((-15)*z.x12+((-13)*z.x13+((-6)*z.x16+(9*z.x17+(3*z.x18+((-3)*z.x8))))))))<=0
 linear_combination (1:ℚ)*h
theorem uiz (z:Site74) (h:108+2*z.x8+8*z.x10+14*z.x11+4*z.x14+7*z.x17+7*z.x18<=39*z.x1+14*z.x13):xKO z:=by
 change 108+((-39)*z.x1+(8*z.x10+(14*z.x11+((-14)*z.x13+(4*z.x14+(7*z.x17+(7*z.x18+(2*z.x8))))))))<=0
 linear_combination (1:ℚ)*h
theorem yIU (z:Site74) (h:z.JB+2*64<=8*((z.x18-z.x19)/2)+2*(z.x15-2*z.x19)):xD6 z:=by
 change 128+(z.JB+((-2)*z.x15+((-4)*z.x18+(8*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yIv (z:Site74) (h:128<=z.cash):xD7 z:=by
 change 128+((-1)*z.cash)<=0
 linear_combination (1:ℚ)*h
theorem ume (z:Site74) (h:2*z.cr+128<=(z.x15-2*z.x19)):xgz z:=by
 change 128+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem uph (z:Site74) (h:4*((z.x18-z.x19)/2)+128<=(z.x15-2*z.x19)):xhM z:=by
 change 128+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem urw (z:Site74) (h:2*z.mix+160<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):x_G z:=by
 rw[max_eq_right e] at h
 change 160+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem yAl (z:Site74) (h:2*z.mix+160<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):x_H z:=by
 change 160+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem urx (z:Site74) (h:2*z.mix+160<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):x_I z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 160+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem upJ (z:Site74) (h:4*z.xr+192<=3*(z.x15-2*z.x19)):xcL z:=by
 change 192+((-3)*z.x15+(6*z.x19+(4*z.xr)))<=0
 linear_combination (1:ℚ)*h
theorem yIw (z:Site74) (h:256<=z.cash):xna z:=by
 change 256+((-1)*z.cash)<=0
 linear_combination (1:ℚ)*h
theorem umS (z:Site74) (h:2*z.cr+256<=(z.x15-2*z.x19)):xcZ z:=by
 change 256+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem uoQ (z:Site74) (h:4*((z.x18-z.x19)/2)+256<=(z.x15-2*z.x19)):xdQ z:=by
 change 256+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem u3q (z:Site74) (h:2*z.mix+320<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):xKP z:=by
 rw[max_eq_right e] at h
 change 320+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem yAm (z:Site74) (h:2*z.mix+320<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):xw0 z:=by
 change 320+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem u6H (z:Site74) (h:2*z.mix+320<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):xw1 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 320+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yAn (z:Site74) (h:4*z.sr+1536<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):xD8 z:=by
 change 384+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem usm (z:Site74) (h:4*z.xr+384<=3*(z.x15-2*z.x19)):xnb z:=by
 change 384+((-3)*z.x15+(6*z.x19+(4*z.xr)))<=0
 linear_combination (1:ℚ)*h
theorem um2 (z:Site74) (h:2*z.cr+512<=(z.x15-2*z.x19)):xhN z:=by
 change 512+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem upi (z:Site74) (h:4*((z.x18-z.x19)/2)+512<=(z.x15-2*z.x19)):xnZ z:=by
 change 512+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem uxe (z:Site74) (h:2*z.mix+640<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):xKQ z:=by
 rw[max_eq_right e] at h
 change 640+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem yAo (z:Site74) (h:2*z.mix+640<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):x_J z:=by
 change 640+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem uxf (z:Site74) (h:2*z.mix+640<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):xKR z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 640+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ujJ (z:Site74) (h:4*z.sr+672<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):x_K z:=by
 rw[max_eq_right e] at h
 change 672+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujK (z:Site74) (h:4*z.sr+672<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):xKS z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 672+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yAp (z:Site74) (h:4*z.sr+3072<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):xD9 z:=by
 change 768+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem um3 (z:Site74) (h:2*z.cr+1024<=(z.x15-2*z.x19)):xw2 z:=by
 change 1024+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem un3 (z:Site74) (h:4*((z.x18-z.x19)/2)+1024<=(z.x15-2*z.x19)):xDa z:=by
 change 1024+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem u1g (z:Site74) (h:2*z.mix+1280<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):xw3 z:=by
 rw[max_eq_right e] at h
 change 1280+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem yAq (z:Site74) (h:2*z.mix+1280<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):x_L z:=by
 change 1280+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem uz5 (z:Site74) (h:2*z.mix+1280<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):xDb z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 1280+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem uim (z:Site74) (h:4*z.sr+1344<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):xfv z:=by
 rw[max_eq_right e] at h
 change 1344+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem uin (z:Site74) (h:4*z.sr+1344<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):xhT z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 1344+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yAr (z:Site74) (h:4*z.sr+6144<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):xo2 z:=by
 change 1536+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem um4 (z:Site74) (h:2*z.cr+2048<=(z.x15-2*z.x19)):xDc z:=by
 change 2048+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem unM (z:Site74) (h:4*((z.x18-z.x19)/2)+2048<=(z.x15-2*z.x19)):xo3 z:=by
 change 2048+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem yzs (z:Site74) (h:2*z.mix+2560<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):xL7 z:=by
 rw[max_eq_right e] at h
 change 2560+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem yIy (z:Site74) (h:2*z.mix+2560<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):x_M z:=by
 change 2560+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yzt (z:Site74) (h:2*z.mix+2560<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):x_N z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 2560+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ui2 (z:Site74) (h:4*z.sr+2688<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):xLv z:=by
 rw[max_eq_right e] at h
 change 2688+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ui3 (z:Site74) (h:4*z.sr+2688<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):xLw z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 2688+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yAs (z:Site74) (h:4*z.sr+12288<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):x_O z:=by
 change 3072+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem um5 (z:Site74) (h:2*z.cr+4096<=(z.x15-2*z.x19)):xDd z:=by
 change 4096+(2*z.cr+((-1)*z.x15+(2*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem unN (z:Site74) (h:4*((z.x18-z.x19)/2)+4096<=(z.x15-2*z.x19)):xbV z:=by
 change 4096+((-1)*z.x15+(2*z.x18))<=0
 linear_combination (1:ℚ)*h
theorem yAe (z:Site74) (h:2*z.mix+5120<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):x_P z:=by
 rw[max_eq_right e] at h
 change 5120+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem yIz (z:Site74) (h:2*z.mix+5120<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):x_Q z:=by
 change 5120+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yAf (z:Site74) (h:2*z.mix+5120<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):xLx z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 5120+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ui4 (z:Site74) (h:4*z.sr+5376<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):xw5 z:=by
 rw[max_eq_right e] at h
 change 5376+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ui5 (z:Site74) (h:4*z.sr+5376<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):xw6 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 5376+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yAt (z:Site74) (h:4*z.sr+24576<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):xLy z:=by
 change 6144+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem yIA (z:Site74) (h:2*z.mix+10240<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):x_R z:=by
 rw[max_eq_right e] at h
 change 10240+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem yIB (z:Site74) (h:2*z.mix+10240<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):x_S z:=by
 change 10240+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yAu (z:Site74) (h:2*z.mix+10240<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):x_T z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 10240+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ujL (z:Site74) (h:4*z.sr+10752<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):xLQ z:=by
 rw[max_eq_right e] at h
 change 10752+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujM (z:Site74) (h:4*z.sr+10752<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):x_U z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 10752+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yAv (z:Site74) (h:4*z.sr+49152<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):x_V z:=by
 change 12288+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem ugb (z:Site74) (h:15000<z.x4):x_W z:=by
 change 15000+((-1)*z.x4)<0
 linear_combination (1:ℚ)*h
theorem ugS (z:Site74) (h:19000<z.x4+z.x5):xLS z:=by
 change 19000+((-1)*z.x4+((-1)*z.x5))<0
 linear_combination (1:ℚ)*h
theorem uf9 (z:Site74) (h:20400<z.x6):xDh z:=by
 change 20400+((-1)*z.x6)<0
 linear_combination (1:ℚ)*h
theorem yIO (z:Site74) (h:2*z.mix+20480<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):x_X z:=by
 rw[max_eq_right e] at h
 change 20480+(2*z.mix+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem yIC (z:Site74) (h:2*z.mix+20480<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):x_Y z:=by
 change 20480+(2*z.mix+((-5)*z.x15+((-8)*z.x18+(18*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yIP (z:Site74) (h:2*z.mix+20480<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):xw9 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 20480+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ujN (z:Site74) (h:4*z.sr+21504<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):x_Z z:=by
 rw[max_eq_right e] at h
 change 21504+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujO (z:Site74) (h:4*z.sr+21504<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):xLY z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 21504+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ugA (z:Site74) (h:23300<z.x4+z.x5+z.x6):Z_0 z:=by
 change 23300+((-1)*z.x4+((-1)*z.x5+((-1)*z.x6)))<0
 linear_combination (1:ℚ)*h
theorem yAw (z:Site74) (h:4*z.sr+98304<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))):Z_1 z:=by
 change 24576+(z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19))))<=0
 linear_combination (1/4:ℚ)*h
theorem ugJ (z:Site74) (h:3*z.x27+32500<=2*z.x1+4*(z.x4+z.x5)):Z_2 z:=by
 change 32500+((-2)*z.x1+(3*z.x27+((-4)*z.x4+((-4)*z.x5))))<=0
 linear_combination (1:ℚ)*h
theorem ujP (z:Site74) (h:4*z.sr+43008<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):Z_3 z:=by
 rw[max_eq_right e] at h
 change 43008+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujQ (z:Site74) (h:4*z.sr+43008<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):Z_4 z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 43008+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ujR (z:Site74) (h:4*z.sr+86016<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):Z_5 z:=by
 rw[max_eq_right e] at h
 change 86016+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem ujS (z:Site74) (h:4*z.sr+86016<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):xwo z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 86016+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem ugK (z:Site74) (h:106850+z.x27<z.x1+(z.x4+z.x5)):Z_6 z:=by
 change 106850+((-1)*z.x1+(z.x27+((-1)*z.x4+((-1)*z.x5))))<0
 linear_combination (1:ℚ)*h
theorem ugB (z:Site74) (h:145000<2*z.x14+3*(z.x15-2*z.x19)+2*z.x4+2*z.x5):Z_7 z:=by
 change 145000+((-2)*z.x14+((-3)*z.x15+(6*z.x19+((-2)*z.x4+((-2)*z.x5)))))<0
 linear_combination (1:ℚ)*h
theorem ugC (z:Site74) (h:343800<z.x1+3*(z.x4+z.x5)):xwp z:=by
 change 343800+((-1)*z.x1+((-3)*z.x4+((-3)*z.x5)))<0
 linear_combination (1:ℚ)*h
theorem u1h (z:Site74) (h:524288+(z.x18-z.x19)/2+2*(z.x15-2*z.x19)<=z.x10/2+(z.x17+z.x15-z.x19)+z.x14+2*z.x6+2*(z.x4+z.x5)):Z_8 z:=by
 change 1048576+((-1)*z.x10+((-2)*z.x14+(2*z.x15+((-2)*z.x17+(z.x18+((-7)*z.x19+((-4)*z.x4+((-4)*z.x5+((-4)*z.x6)))))))))<=0
 linear_combination (2:ℚ)*h
theorem ugL (z:Site74) (h:1048577+z.x27<4*z.x1+5*(z.x4+z.x5)):Z_9 z:=by
 change 1048577+((-4)*z.x1+(z.x27+((-5)*z.x4+((-5)*z.x5))))<0
 linear_combination (1:ℚ)*h
theorem ugD (z:Site74) (h:1640000<150*z.db+230*z.dt+90*z.x4+183*z.ix):xM0 z:=by
 change 1640000+((-150)*z.db+((-230)*z.dt+((-183)*z.ix+((-90)*z.x4))))<0
 linear_combination (1:ℚ)*h
theorem ugE (z:Site74) (h:4380000+8*z.x6<4*(z.x8-z.x27)+6*(z.x15-2*z.x19)+8*z.x14+8*(z.x4+z.x5)+12*(z.x1+z.x4+z.x5)):Z_a z:=by
 change 2190000+((-6)*z.x1+((-4)*z.x14+((-3)*z.x15+(6*z.x19+(2*z.x27+((-10)*z.x4+((-10)*z.x5+(4*z.x6+((-2)*z.x8)))))))))<0
 linear_combination (1/2:ℚ)*h
theorem umf (z:Site74) (h:3145727+6*z.x6<8*(z.x1+z.x4+z.x5)+6*(z.x8-z.x27)+6*(z.x4+z.x5)+6*z.x14+8*(z.x15-2*z.x19)):Z_b z:=by
 change 3145727+((-8)*z.x1+((-6)*z.x14+((-8)*z.x15+(16*z.x19+(6*z.x27+((-14)*z.x4+((-14)*z.x5+(6*z.x6+((-6)*z.x8)))))))))<0
 linear_combination (1:ℚ)*h
theorem ugj (z:Site74) (h:4194303+8*z.x6<4*(z.x8-z.x27)+6*(z.x15-2*z.x19)+8*z.x14+8*(z.x4+z.x5)+12*(z.x1+z.x4+z.x5)):Z_c z:=by
 change 4194303+((-12)*z.x1+((-8)*z.x14+((-6)*z.x15+(12*z.x19+(4*z.x27+((-20)*z.x4+((-20)*z.x5+(8*z.x6+((-4)*z.x8)))))))))<0
 linear_combination (1:ℚ)*h
theorem ulD (z:Site74) (h:4*z.x6+z.x23<=2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):xMc z:=by
 change 5242880+((-4)*z.x10+((-2)*z.x14+((-8)*z.x15+((-8)*z.x17+(z.x18+(7*z.x19+(2*z.x23+((-20)*z.x4+((-20)*z.x5+(8*z.x6))))))))))<=0
 linear_combination (2:ℚ)*h
theorem uhR (z:Site74) (h:4*z.x6+z.x6<=2*z.x10+4*(z.x17+z.x15-z.x19)+z.x14-5*(524288+(z.x18-z.x19)/2)+4*((z.x18-z.x19)/2)+10*(z.x4+z.x5)):xMf z:=by
 change 5242880+((-4)*z.x10+((-2)*z.x14+((-8)*z.x15+((-8)*z.x17+(z.x18+(7*z.x19+((-20)*z.x4+((-20)*z.x5+(10*z.x6)))))))))<=0
 linear_combination (2:ℚ)*h
theorem yIQ (z:Site74) (h: 40*524288-40*z.x14+28*((524288+(z.x18-z.x19)/2)-524288)-12*z.x10-50*(z.x17+z.x15-z.x19)+ 15*(z.x15-2*z.x19)-72*(z.x4+z.x5)+120*z.x6<=0):Z_d z:=by
 change 20971520+((-12)*z.x10+((-40)*z.x14+((-35)*z.x15+((-50)*z.x17+(14*z.x18+(6*z.x19+((-72)*z.x4+((-72)*z.x5+(120*z.x6)))))))))<=0
 linear_combination (1:ℚ)*h
theorem yIV (z:Site74) (h: 44*(524288-z.x14)+16*z.x18-22*z.x19<=12*z.x10+60*z.x17+27*z.x15+4*(-13*z.x6+28*z.x5+30*z.x4)):Z_e z:=by
 change 23068672+((-12)*z.x10+((-44)*z.x14+((-27)*z.x15+((-60)*z.x17+(16*z.x18+((-22)*z.x19+((-120)*z.x4+((-112)*z.x5+(52*z.x6)))))))))<=0
 linear_combination (1:ℚ)*h
theorem u3r (z:Site74) (h: 80*524288-80*z.x14+60*((524288+(z.x18-z.x19)/2)-524288)-40*z.x10-60*(z.x17+z.x15-z.x19)+ 15*(z.x15-2*z.x19)-200*(z.x4+z.x5)+176*z.x6+16*z.x5<=0):xMh z:=by
 change 41943040+((-40)*z.x10+((-80)*z.x14+((-45)*z.x15+((-60)*z.x17+(30*z.x18+((-200)*z.x4+((-184)*z.x5+(176*z.x6))))))))<=0
 linear_combination (1:ℚ)*h
theorem ury (z:Site74) (h: 4*(111*524288-57*z.x14+66*((524288+(z.x18-z.x19)/2)-524288)-52*z.x10-95*(z.x17+z.x15-z.x19)- 260*(z.x4+z.x5)+260*z.x6)+127*(z.x15-2*z.x19)<=0):Z_f z:=by
 change 232783872+((-208)*z.x10+((-228)*z.x14+((-253)*z.x15+((-380)*z.x17+(132*z.x18+((-6)*z.x19+((-1040)*z.x4+((-1040)*z.x5+(1040*z.x6)))))))))<=0
 linear_combination (1:ℚ)*h
theorem ugM (z:Site74) (h:0< -0x60cfddcb4a800+3601720800*z.x1-80038240*z.back+8753350682*z.x4+34526071400*z.x5+12915231162*z.x6-7225152160*z.db-6883288640*z.dt-3521682560*z.du+8003824000*z.ix-10525441118*z.j):xo4 z:=by
 change 851567164675072+(40019120*z.back+(3612576080*z.db+(3441644320*z.dt+(1760841280*z.du+((-4001912000)*z.ix+(5262720559*z.j+((-1800860400)*z.x1+((-4376675341)*z.x4+((-17263035700)*z.x5+((-6457615581)*z.x6))))))))))<0
 linear_combination (1/2:ℚ)*h
theorem yID (z:Site74) (h:z.JB+z.cash<=4*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):xwr z:=by
 change z.JB+(z.cash+((-1)*z.x15+((-2)*z.x18+(4*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yIE (z:Site74) (h:z.JB+2*z.cash<=8*((z.x18-z.x19)/2)+2*(z.x15-2*z.x19)):xo6 z:=by
 change z.JB+(2*z.cash+((-2)*z.x15+((-4)*z.x18+(8*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem unh (z:Site74) (h:0<=z.back):xhW z:=by
 change (-1)*z.back<=0
 linear_combination (1:ℚ)*h
theorem uft (z:Site74) (h:0<=z.boost):x9P z:=by
 change (-1)*z.boost<=0
 linear_combination (1:ℚ)*h
theorem u3s (z:Site74) (h:z.boost<=50*z.dt):xc4 z:=by
 change z.boost+((-50)*z.dt)<=0
 linear_combination (1:ℚ)*h
theorem yIF (z:Site74) (h:2*z.mix+5*z.cash<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):xwt z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 5*z.cash+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yJ1 (z:Site74) (h:4*z.sr+21*z.cash<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):xMk z:=by
 rw[max_eq_right e] at h
 change 21*z.cash+(4*z.sr+((-24)*z.x10+(48*z.x14+(27*z.x15+(48*z.x17+((-90)*z.x18+(84*z.x19)))))))<=0
 linear_combination (1:ℚ)*h
theorem yIG (z:Site74) (h:4*z.sr+21*z.cash<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+12*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):xwu z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 21*z.cash+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem uej (z:Site74) (h:4*z.cr<=4*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):x8E z:=by
 change 4*z.cr+((-1)*z.x15+((-2)*z.x18+(4*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem udW (z:Site74) (h:0<=z.db):x8f z:=by
 change (-1)*z.db<=0
 linear_combination (1:ℚ)*h
theorem uiY (z:Site74) (h:z.du<=z.db):x9Y z:=by
 change (-1)*z.db+(z.du)<=0
 linear_combination (1:ℚ)*h
theorem uid (z:Site74) (h:z.g<=z.db):x9Z z:=by
 change (-1)*z.db+(z.g)<=0
 linear_combination (1:ℚ)*h
theorem ujr (z:Site74) (h:z.x8-z.x27-(2*z.dt+z.du)<=z.x20):xeL z:=by
 change (-2)*z.dt+((-1)*z.du+((-1)*z.x20+((-1)*z.x27+(z.x8))))<=0
 linear_combination (1:ℚ)*h
theorem uf5 (z:Site74) (h:0<=z.dt):xbe z:=by
 change (-1)*z.dt<=0
 linear_combination (1:ℚ)*h
theorem ulq (z:Site74) (h:z.j<=z.dt):xot z:=by
 change (-1)*z.dt+(z.j)<=0
 linear_combination (1:ℚ)*h
theorem ui6 (z:Site74) (h:z.dt=0):xf9 z:=by
 change z.dt<=0
 linear_combination (1:ℚ)*h
theorem ugu (z:Site74) (h:z.x27+4*z.dt<=z.x8):xbB z:=by
 change 4*z.dt+(z.x27+((-1)*z.x8))<=0
 linear_combination (1:ℚ)*h
theorem udy (z:Site74) (h:0<=z.du):x9Q z:=by
 change (-1)*z.du<=0
 linear_combination (1:ℚ)*h
theorem uiE (z:Site74) (h:0<=z.g):xbi z:=by
 change (-1)*z.g<=0
 linear_combination (1:ℚ)*h
theorem ujs (z:Site74) (h:0<=z.ix):xgG z:=by
 change (-1)*z.ix<=0
 linear_combination (1:ℚ)*h
theorem ufd (z:Site74) (h:z.x8+4*z.ix+z.sl<=z.x1):xav z:=by
 change 4*z.ix+(z.sl+((-1)*z.x1+(z.x8)))<=0
 linear_combination (1:ℚ)*h
theorem ug3 (z:Site74) (h:0<=z.j):x9I z:=by
 change (-1)*z.j<=0
 linear_combination (1:ℚ)*h
theorem ueb (z:Site74) (h:z.joint<=(z.x15-2*z.x19)):xa6 z:=by
 change z.joint+((-1)*z.x15+(2*z.x19))<=0
 linear_combination (1:ℚ)*h
theorem umJ (z:Site74) (h:0<=z.l):xdU z:=by
 change (-1)*z.l<=0
 linear_combination (1:ℚ)*h
theorem uge (z:Site74) (h:z.l<=z.x4):x9R z:=by
 change z.l+((-1)*z.x4)<=0
 linear_combination (1:ℚ)*h
theorem ufe (z:Site74) (h:0<=z.sl):xaw z:=by
 change (-1)*z.sl<=0
 linear_combination (1:ℚ)*h
theorem ukz (z:Site74) (h:4*z.sr<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+8*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):xDj z:=by
 rw[max_eq_right e] at h
 change z.sr+((-4)*z.x10+(8*z.x14+(2*z.x15+(8*z.x17+((-20)*z.x18+(24*z.x19))))))<=0
 linear_combination (1/4:ℚ)*h
theorem urz (z:Site74) (h:4*z.sr<=24*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))+8*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):Z_g z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change z.sr+((-6)*z.x15+((-12)*z.x18+(24*z.x19)))<=0
 linear_combination (1/4:ℚ)*h
theorem uer (z:Site74) (h:2*z.sr<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):xne z:=by
 rw[max_eq_right e] at h
 change 2*z.sr+((-4)*z.x10+(8*z.x14+(3*z.x15+(8*z.x17+((-12)*z.x18+(14*z.x19))))))<=0
 linear_combination (1:ℚ)*h
theorem um6 (z:Site74) (h:2*z.sr<=36*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))):xhY z:=by
 change 2*z.sr+((-5)*z.x15+((-8)*z.x18+(18*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem ues (z:Site74) (h:2*z.sr<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))+2*max 0 (8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)) (e:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):xhZ z:=by
 rw[max_eq_left (le_of_lt e)] at h
 change 2*z.sr+((-5)*z.x15+((-4)*z.x18+(14*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem yJ2 (z:Site74) (h:4*z.trial<=3*(4*((z.x18-z.x19)/2)+(z.x15-2*z.x19))):xMl z:=by
 change 4*z.trial+((-3)*z.x15+((-6)*z.x18+(12*z.x19)))<=0
 linear_combination (1:ℚ)*h
theorem udX (z:Site74) (h:z.x8<=z.x1):x8g z:=by
 change (-1)*z.x1+(z.x8)<=0
 linear_combination (1:ℚ)*h
theorem ubz (z:Site74) (h:0<=(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)):xbj z:=by
 change (-1)*z.x10+(2*z.x14+(2*z.x15+(2*z.x17+((-2)*z.x18))))<=0
 linear_combination (1/2:ℚ)*h
theorem u6I (z:Site74) (h:(8*((z.x18-z.x19)/2)+2*z.x10-4*(z.x17+z.x15-z.x19)-4*z.x14)<0):xMp z:=by
 change z.x10+((-2)*z.x14+((-2)*z.x15+((-2)*z.x17+(2*z.x18))))<0
 linear_combination (1/2:ℚ)*h
theorem udY (z:Site74) (h:z.x11=2*z.x15+2*z.x16+z.x17-z.x18+2*z.x14):x99 z:=by
 change (-1)*z.x11+(2*z.x14+(2*z.x15+(2*z.x16+(z.x17+((-1)*z.x18)))))<=0
 linear_combination (-1:ℚ)*h
theorem uiN (z:Site74) (h:z.x11=2*z.x15+2*z.x16+z.x17-z.x18+2*z.x14):xaq z:=by
 change z.x11+((-2)*z.x14+((-2)*z.x15+((-2)*z.x16+((-1)*z.x17+(z.x18)))))<=0
 linear_combination (1:ℚ)*h
theorem ud3 (z:Site74) (h:0<=z.x12):x94 z:=by
 change (-1)*z.x12<=0
 linear_combination (1:ℚ)*h
theorem ujf (z:Site74) (h:z.x13=z.x15+2*z.x16):xaZ z:=by
 change (-1)*z.x13+(z.x15+(2*z.x16))<=0
 linear_combination (-1:ℚ)*h
theorem uhS (z:Site74) (h:z.x13=z.x15+2*z.x16):xou z:=by
 change z.x13+((-1)*z.x15+((-2)*z.x16))<=0
 linear_combination (1:ℚ)*h
theorem ueI (z:Site74) (h:4*z.xr<=8*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):x9e z:=by
 change (-1)*z.x15+((-4)*z.x18+(6*z.x19+(4*z.xr)))<=0
 linear_combination (1:ℚ)*h
theorem ueC (z:Site74) (h:z.x19<=z.x18):x6E z:=by
 change (-1)*z.x18+(z.x19)<=0
 linear_combination (1:ℚ)*h
theorem uuE (z:Site74) (h:z.x20=z.x8-z.x27):xMs z:=by
 change (-1)*z.x20+((-1)*z.x27+(z.x8))<=0
 linear_combination (-1:ℚ)*h
theorem ug5 (z:Site74) (h:z.x20=z.x8-z.x27):xdV z:=by
 change z.x20+(z.x27+((-1)*z.x8))<=0
 linear_combination (1:ℚ)*h
theorem uqA (z:Site74) (h:z.x27<=z.x8):xh0 z:=by
 change z.x27+((-1)*z.x8)<=0
 linear_combination (1:ℚ)*h
theorem udh (z:Site74) (h:0<=z.x4):x8u z:=by
 change (-1)*z.x4<=0
 linear_combination (1:ℚ)*h
theorem ueh (z:Site74) (h:0<=z.x5):x9i z:=by
 change (-1)*z.x5<=0
 linear_combination (1:ℚ)*h
theorem udt (z:Site74) (h:0<=z.x6):x8U z:=by
 change (-1)*z.x6<=0
 linear_combination (1:ℚ)*h
theorem Jos (z:Site74) (h:1000000*z.x1+2299761*z.x4+1149761*z.x5-1088114*z.x6-91745*z.x27<=287311432531):xbk z:=by
 change (-287311432531)+(1000000*z.x1+((-91745)*z.x27+(2299761*z.x4+(1149761*z.x5+((-1088114)*z.x6)))))<=0
 linear_combination (1:ℚ)*h
theorem JjU (z:Site74) (h:1000000*z.x1+2349902*z.x4+1174834*z.x5-1111694*z.x6-87947*z.x27<=288537220689):xdm z:=by
 change (-288537220689)+(1000000*z.x1+((-87947)*z.x27+(2349902*z.x4+(1174834*z.x5+((-1111694)*z.x6)))))<=0
 linear_combination (1:ℚ)*h
theorem JrL (z:Site74) (h:1000000*z.x1+2159187*z.x4+1079440*z.x5-1059328*z.x6-120508*z.x27<=279713205503):xng z:=by
 change (-279713205503)+(1000000*z.x1+((-120508)*z.x27+(2159187*z.x4+(1079440*z.x5+((-1059328)*z.x6)))))<=0
 linear_combination (1:ℚ)*h
theorem yIH (z:Site74) (h:1000*z.x1+1300*(2*z.x4+z.x5)<=317102000+1197*z.x6):Q_X z:=by
 change (-317102000)+(1000*z.x1+(2600*z.x4+(1300*z.x5+((-1197)*z.x6))))<=0
 linear_combination (1:ℚ)*h
theorem JrK (z:Site74) (h:1000000*z.x1+2533044*z.x4+1266429*z.x5-1198065*z.x6<=316263486080):xxE z:=by
 change (-316263486080)+(1000000*z.x1+(2533044*z.x4+(1266429*z.x5+((-1198065)*z.x6))))<=0
 linear_combination (1:ℚ)*h
theorem yII (z:Site74) (h:z.JB+2048<=4*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):J0E z:=by
 change 2048+(z.JB+((-1)*z.x15+((-2)*z.x18+(4*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yIJ (z:Site74) (h:z.JB+4096<=8*((z.x18-z.x19)/2)+2*(z.x15-2*z.x19)):J0G z:=by
 change 4096+(z.JB+((-2)*z.x15+((-4)*z.x18+(8*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yzu (z:Site74) (h:z.JB+512<=4*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):xPQ z:=by
 change 512+(z.JB+((-1)*z.x15+((-2)*z.x18+(4*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yzv (z:Site74) (h:z.JB+1024<=8*((z.x18-z.x19)/2)+2*(z.x15-2*z.x19)):J1x z:=by
 change 1024+(z.JB+((-2)*z.x15+((-4)*z.x18+(8*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yAg (z:Site74) (h:z.JB+1024<=4*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):xQJ z:=by
 change 1024+(z.JB+((-1)*z.x15+((-2)*z.x18+(4*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yAh (z:Site74) (h:z.JB+2048<=8*((z.x18-z.x19)/2)+2*(z.x15-2*z.x19)):J28 z:=by
 change 2048+(z.JB+((-2)*z.x15+((-4)*z.x18+(8*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yIK (z:Site74) (h:z.JB+128<=4*((z.x18-z.x19)/2)+(z.x15-2*z.x19)):J2t z:=by
 change 128+(z.JB+((-1)*z.x15+((-2)*z.x18+(4*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem yIL (z:Site74) (h:z.JB+256<=8*((z.x18-z.x19)/2)+2*(z.x15-2*z.x19)):J2v z:=by
 change 256+(z.JB+((-2)*z.x15+((-4)*z.x18+(8*z.x19))))<=0
 linear_combination (1:ℚ)*h
theorem wle (z:Site74) (h:367100<z.x1+4*(z.x4+z.x5)+z.x6):J2K z:=by
 change 367100+((-1)*z.x1+((-4)*z.x4+((-4)*z.x5+((-1)*z.x6))))<0
 linear_combination (1:ℚ)*h
theorem JXL (z:Site74) (h:1000000*z.x1+2546147*z.x4+1272982*z.x5-1212220*z.x6<=316149223844):J2L z:=by
 change (-316149223844)+(1000000*z.x1+(2546147*z.x4+(1272982*z.x5+((-1212220)*z.x6))))<=0
 linear_combination (1:ℚ)*h
theorem yIM (z:Site74) (h:110000+z.x27<z.x1+(z.x4+z.x5)):J48 z:=by
 change 110000+((-1)*z.x1+(z.x27+((-1)*z.x4+((-1)*z.x5))))<0
 linear_combination (1:ℚ)*h
theorem JXC (z:Site74) (h:21400<z.x6):xTV z:=by
 change 21400+((-1)*z.x6)<0
 linear_combination (1:ℚ)*h
theorem yAx (z:Site74) (h:1000*z.x1+1240*(2*z.x4+z.x5)<=317195000+1170*z.x6):xUb z:=by
 change (-31719500)+(100*z.x1+(248*z.x4+(124*z.x5+((-117)*z.x6))))<=0
 linear_combination (1/10:ℚ)*h
theorem yAi (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVw z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)
 ·exact (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
theorem yzw (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVx z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)
 ·exact (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
theorem JQD (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):xcF z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v1.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change z.x10+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)))
  ·exact (Or.inl (by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v2.2))
theorem JXV (z:Site74) (h:z.dt=0/\0<343612128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6/\(16500<z.x4+z.x5+z.x6\/237000000+90*z.back<343612128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6+8000*(z.x4+z.x5+z.x6)\/283000000<343612128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6+8000*(z.x4+z.x5+z.x6))):xfp z:=by
 rcases h.2.2 with v1|v1
 ·exact (Or.inl ⟨(by change (-1374448512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+((-5387)*z.x6)))))<0;linear_combination (1/250:ℚ)*h.2.1),⟨(by change 16500+((-1)*z.x4+((-1)*z.x5+((-1)*z.x6)))<0;linear_combination (1:ℚ)*v1),(by change z.dt<=0;linear_combination (1:ℚ)*h.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(by change (-34337512800)+(2009*z.back+(110000*z.x1+(142500*z.x4+(139500*z.x5+((-135475)*z.x6)))))<0;linear_combination (1/10:ℚ)*v2),⟨(by change (-1374448512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+((-5387)*z.x6)))))<0;linear_combination (1/250:ℚ)*h.2.1),(by change z.dt<=0;linear_combination (1:ℚ)*h.1)⟩⟩))
  ·exact (Or.inr (Or.inr ⟨(by change (-1374448512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+((-5387)*z.x6)))))<0;linear_combination (1/250:ℚ)*h.2.1),⟨(by change (-1373316512)+(80*z.back+(4400*z.x1+(5700*z.x4+(5580*z.x5+((-5419)*z.x6)))))<0;linear_combination (1/250:ℚ)*v2),(by change z.dt<=0;linear_combination (1:ℚ)*h.1)⟩⟩))
theorem yIW (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVy z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem wlS (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xfq z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v3))
   ·exact (Or.inr (Or.inr (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v3)))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3)))
   ·rcases v3 with v4|v4
    ·exact (Or.inl (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v4))
    ·exact (Or.inr (Or.inr (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4)))
    ·rcases v4 with v5|v5
     ·exact (Or.inl (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v5))
     ·exact (Or.inr (Or.inr (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5)))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inr (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5)))
     ·rcases v5 with v6|v6
      ·exact (Or.inl (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v6))
      ·exact (Or.inr (Or.inr (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6)))
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6)))
      ·rcases v6 with v7|v7
       ·exact (Or.inl (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v7))
       ·exact (Or.inr (Or.inr (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v7)))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v7)))
       ·rcases v7 with v8|v8
        ·exact (Or.inl (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v8))
        ·exact (Or.inr (Or.inr (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8)))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v8)))
        ·rcases v8 with v9|v9
         ·exact (Or.inl (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v9))
         ·exact (Or.inr (Or.inr (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v9)))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v8)))
        ·rcases v8 with v9|v9
         ·exact (Or.inl (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v9))
         ·exact (Or.inr (Or.inr (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v9)))
theorem wlR (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xfr z:=by
 have h:=band.shape73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change (-4608)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 12032+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (by change (-449688)+(500*z.joint+((-123)*z.x15+(69*z.x18+(177*z.x19))))<=0;linear_combination (1/2:ℚ)*v3))))
   ·exact (Or.inr (Or.inr (Or.inl ⟨(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v3.2),(by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v3.1)⟩)))
theorem yJ4 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVz z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change (-2816)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.2.2)⟩,⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yIX (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVA z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2)⟩,⟨(by change 256+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),⟨(by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v4.2.1),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8)))))
theorem wlB (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):xn1 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v1.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change z.x10+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)))
  ·exact (Or.inl (by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v2.2))
theorem yJ5 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xAN z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yIY (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xAO z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1),(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2)⟩,⟨(by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v4.2.1),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8)))))
theorem yAy (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):xuG z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)*z.x10+(z.x11)<=0;linear_combination (-1:ℚ)*v1.1),(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(by change (-1)*z.x10+(z.x11)<=0;linear_combination (1:ℚ)*v2.2),(by change z.x10+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)⟩))
  ·exact (Or.inr (Or.inr (by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v2.2)))
theorem yzx (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):xn2 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*v1.2))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*v2.1))
  ·exact (Or.inr (Or.inr (by change (-1)*z.x15+((-4)*z.x16+(2*z.x17))<=0;linear_combination (-1:ℚ)*v2.1)))
theorem wlC (z:Site74) (band:Band53 2048 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVB z:=by
 have h:=band.eleven73 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr ⟨(by change 8192+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v2.2)⟩))
  ·exact (Or.inr (Or.inl (by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
theorem Joo (z:Site74) (h:z.dt=0/\0<343612128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6/\(16500<z.x4+z.x5+z.x6\/237000000+90*z.back<343612128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6+8000*(z.x4+z.x5+z.x6)\/283000000<343612128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6+8000*(z.x4+z.x5+z.x6))):xej z:=by
 rcases h.2.2 with v1|v1
 ·exact (Or.inl ⟨(by change (-1374448512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+((-5387)*z.x6)))))<0;linear_combination (1/250:ℚ)*h.2.1),(by change 16500+((-1)*z.x4+((-1)*z.x5+((-1)*z.x6)))<0;linear_combination (1:ℚ)*v1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(by change (-34337512800)+(2009*z.back+(110000*z.x1+(142500*z.x4+(139500*z.x5+((-135475)*z.x6)))))<0;linear_combination (1/10:ℚ)*v2),(by change (-1374448512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+((-5387)*z.x6)))))<0;linear_combination (1/250:ℚ)*h.2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(by change (-1374448512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+((-5387)*z.x6)))))<0;linear_combination (1/250:ℚ)*h.2.1),(by change (-1373316512)+(80*z.back+(4400*z.x1+(5700*z.x4+(5580*z.x5+((-5419)*z.x6)))))<0;linear_combination (1/250:ℚ)*v2)⟩))
theorem JXD (z:Site74) (band:Band53 2048 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xuH z:=by
 have h:=band.mass2048x69 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change z.cr<=0;linear_combination (1:ℚ)*v1))
 ·exact (Or.inr (by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
theorem yAz (z:Site74) (band:Band53 2048 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xAP z:=by
 have h:=band.eleven73 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.2.2),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr ⟨(by change 8192+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v2.2)⟩))
  ·exact (Or.inr (Or.inl (by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
theorem yAA (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVC z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6))))
theorem JR6 (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xuI z:=by
 have h:5120<(z.x15-2*z.x19)\/((z.x18-z.x19)/2)=0\/1024*z.joint<=30783+139*(z.x15-2*z.x19):=by
  rcases lt_or_ge 5120 (z.x15-2*z.x19) with h|h
  ·exact .inl h
  ·exact .inr (band.pole256x73 rfl h)
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2)⟩)
  ·exact (Or.inr (Or.inr (by change (-30783)+(1024*z.joint+((-139)*z.x15+(278*z.x19)))<=0;linear_combination (1:ℚ)*v2)))
theorem yzy (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xAQ z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6))))
theorem yAB (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xAR z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-3584)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6))))
theorem JQO (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xuJ z:=by
 have h:5120<(z.x15-2*z.x19)\/((z.x18-z.x19)/2)=0\/1024*z.joint<=30783+139*(z.x15-2*z.x19):=by
  rcases lt_or_ge 5120 (z.x15-2*z.x19) with h|h
  ·exact .inl h
  ·exact .inr (band.pole256x73 rfl h)
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2))
  ·exact (Or.inr (Or.inr (by change (-30783)+(1024*z.joint+((-139)*z.x15+(278*z.x19)))<=0;linear_combination (1:ℚ)*v2)))
theorem yAC (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):xAT z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)*z.x10+(z.x11)<=0;linear_combination (-1:ℚ)*v1.1),(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(by change (-1)*z.x10+(z.x11)<=0;linear_combination (1:ℚ)*v2.2),(by change z.x10+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v2.2),(by change z.x11+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)⟩))
theorem wlT (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVD z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-7040)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*v2.1))))
   ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-24576)+(128*z.joint+((-65)*z.x15+(130*z.x19)))<=0;linear_combination (1:ℚ)*v3),(by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*v2.1)⟩)))
theorem JQR (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xcG z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-7040)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr ⟨(by change (-15744)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3),(by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*v2.1)⟩)))
   ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-24576)+(128*z.joint+((-65)*z.x15+(130*z.x19)))<=0;linear_combination (1:ℚ)*v3),(by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*v2.1)⟩)))
theorem wlD (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xAU z:=by
 have h:=band.tight32x74 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (by change (-20928)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-2097152)+(7552*z.joint+((-3771)*z.x15+(7542*z.x19)))<=0;linear_combination (1:ℚ)*v2.1),(by change 25088+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v3)⟩))
   ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-2097152)+(320*z.joint+((-69)*z.x15+(138*z.x19)))<=0;linear_combination (1/2:ℚ)*v3),(by change (-2097152)+(7552*z.joint+((-3771)*z.x15+(7542*z.x19)))<=0;linear_combination (1:ℚ)*v2.1)⟩)))
theorem yAD (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVE z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))))
theorem JXE (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVF z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-1024)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))))
theorem yAE (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVG z:=by
 have h:=band.low6471 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change 2304+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change (-8)+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v2))
  ·exact (Or.inr (Or.inr ⟨(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-8768)+(256*z.joint+((-129)*z.x15+(258*z.x19)))<=0;linear_combination (1:ℚ)*v2.2)⟩))
theorem JQQ (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xfs z:=by
 have h:=band.price64 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (by change (-2304)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·rcases v2.2.1 with v3|v3
   ·exact (Or.inr (Or.inl (by change (-4629)+(128*z.joint+((-66)*z.x15+(132*z.x19)))<=0;linear_combination (1/2:ℚ)*v2.2.2.2)))
   ·exact (Or.inr (Or.inl (by change (-4629)+(128*z.joint+((-66)*z.x15+(132*z.x19)))<=0;linear_combination (1/2:ℚ)*v2.2.2.2)))
theorem yAF (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVH z:=by
 have h:=band.narrow64x74 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (by change (-12416)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change 14976+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v3))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inl (by change (-8656)+(4*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1/2:ℚ)*v4)))
    ·rcases v4 with v5|v5
     ·rcases v5.1 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v5.2),(by change 2048+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v6)⟩))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v5.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v6)⟩)))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v5))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inl (by change (-12416)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl (by change 14976+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (by change (-8656)+(4*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1/2:ℚ)*v5)))
     ·rcases v5 with v6|v6
      ·rcases v6.1 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v6.2),(by change 2048+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v7)⟩))))
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v6.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v7)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v6))))))
  ·rcases h.2 with v3|v3
   ·exact (Or.inl (by change (-12416)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl (by change 14976+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (by change (-8656)+(4*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1/2:ℚ)*v5)))
     ·rcases v5 with v6|v6
      ·rcases v6.1 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v6.2),(by change 2048+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v7)⟩))))
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v6.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v7)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v6))))))
theorem JQL (z:Site74) (h:2*(z.x17+z.x14)<=2*z.x16+z.x1-4\/4*(z.x17+z.x14)<=4*z.x16+2*(z.x9+z.x1-z.x13)-z.x12-7):xhz z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change 4+((-1)*z.x1+(2*z.x14+((-2)*z.x16+(2*z.x17))))<=0;linear_combination (1:ℚ)*v1))
 ·exact (Or.inr (by change 7+((-2)*z.x1+(z.x12+(2*z.x13+(4*z.x14+((-4)*z.x16+(4*z.x17+((-2)*z.x9)))))))<=0;linear_combination (1:ℚ)*v1))
theorem JR7 (z:Site74) (h:z.x11+4<=z.x1+z.x13\/z.x11+2<=2*z.x12+2*z.x13):xhG z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change 4+((-1)*z.x1+(z.x11+((-1)*z.x13)))<=0;linear_combination (1:ℚ)*v1))
 ·exact (Or.inr (by change 2+(z.x11+((-2)*z.x12+((-2)*z.x13)))<=0;linear_combination (1:ℚ)*v1))
theorem yAG (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVI z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)
 ·exact (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
theorem JXF (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):xn3 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*v1.2),(by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*v2.1),(by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*v2.2)⟩)
  ·exact (Or.inr (Or.inr (by change (-1)*z.x15+((-4)*z.x16+(2*z.x17))<=0;linear_combination (-1:ℚ)*v2.1)))
theorem J_8 (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xAV z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)
 ·exact (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
theorem yAH (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVJ z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-256)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1.1),(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yAI (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVK z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1)⟩,⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),⟨(by change 256+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨⟨(by change (-1024)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1)⟩,⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-1280)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1),(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2)⟩,⟨(by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v4.2.1),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1792)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6.1),(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2)⟩,⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v7.1)⟩,⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),⟨(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8)))))
theorem JR2 (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):xAW z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (1:ℚ)*v1.2))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1))
  ·exact (Or.inr (Or.inr (by change (-1)*z.x11+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1)))
theorem yAJ (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVL z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yAK (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVM z:=by
 have h:=band.middle128 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 8192+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inr ⟨(by change 2000+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v2.2),(by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1)⟩))
theorem yzz (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):xVN z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (1:ℚ)*v1.2),(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1)))
  ·exact (Or.inr (Or.inr ⟨(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v2.2),(by change (-1)*z.x11+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1)⟩))
theorem yzA (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVO z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6))))
theorem yAL (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVP z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),⟨(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6))))
theorem wlU (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):xAX z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change (-1)*z.x10+(z.x11)<=0;linear_combination (-1:ℚ)*v1.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change (-1)*z.x10+(z.x11)<=0;linear_combination (1:ℚ)*v2.2))
  ·exact (Or.inr (by change z.x11+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1))
theorem JY5 (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xeZ z:=by
 have h:=band.band66 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-5504)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 7424+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inr (by change 5568+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1)))
theorem wlE (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xAY z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-7040)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*v2.1))))
   ·exact (Or.inr (Or.inr (Or.inl (by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*v2.1))))
theorem yAM (z:Site74) (h:(z.x15-2*z.x19)<2048\/2048<(z.x15-2*z.x19)\/((z.x18-z.x19)/2)<0\/0<((z.x18-z.x19)/2)\/z.joint<=1800\/z.cr<=0):xAZ z:=by
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-2048)+(z.x15+((-2)*z.x19))<0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 2048+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change z.x18+((-1)*z.x19)<0;linear_combination (2:ℚ)*v3)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl (by change (-1)*z.x18+(z.x19)<0;linear_combination (2:ℚ)*v4))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl (by change (-1800)+(z.joint)<=0;linear_combination (1:ℚ)*v5))
     ·exact (Or.inr (Or.inl (by change z.cr<=0;linear_combination (1:ℚ)*v5)))
theorem yAN (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xB0 z:=by
 have h:=band.uAA3 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl (by change (-1408)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (by change 7104+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨⟨(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.2)⟩⟩))
   ·exact (Or.inl (by change (-4352)+(32*z.joint+((-17)*z.x15+(34*z.x19)))<=0;linear_combination (1/4:ℚ)*v3))
theorem wlV (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xB1 z:=by
 have h:=band.medium68 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-2432)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (by change 7040+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inl ⟨(by change (-7040)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.2.1),⟨(by change 4*z.joint+((-3)*z.x15+(6*z.x19))<=0;linear_combination (1:ℚ)*v2.2.2),(by change 2496+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1)⟩⟩))
theorem wlF (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):xuK z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)*z.x10+(z.x11)<=0;linear_combination (-1:ℚ)*v1.1),⟨(by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (1:ℚ)*v1.2),(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v1.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(by change (-1)*z.x10+(z.x11)<=0;linear_combination (1:ℚ)*v2.2),⟨(by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1),(by change z.x10+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)⟩⟩))
  ·exact (Or.inr (Or.inr ⟨(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v2.2),⟨(by change (-1)*z.x11+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1),(by change z.x11+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)⟩⟩))
theorem wlG (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xB2 z:=by
 have h:=band.band66 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-5504)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 7424+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inr ⟨(by change 5568+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-2097152)+(640*z.joint+((-261)*z.x15+(522*z.x19)))<=0;linear_combination (1:ℚ)*v2.2)⟩))
theorem JZS (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xn4 z:=by
 have h:=band.uAA3 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl (by change (-1408)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (by change 7104+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl (by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1)))
   ·exact (Or.inl (by change (-4352)+(32*z.joint+((-17)*z.x15+(34*z.x19)))<=0;linear_combination (1/4:ℚ)*v3))
theorem JZT (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xhH z:=by
 have h:=band.medium68 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-2432)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (by change 7040+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inl ⟨(by change (-7040)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.2.1),(by change 4*z.joint+((-3)*z.x15+(6*z.x19))<=0;linear_combination (1:ℚ)*v2.2.2)⟩))
theorem yAO (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xB3 z:=by
 have h:=band.medium68 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-2432)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (by change 7040+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inl ⟨(by change (-7040)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2496+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1)⟩))
theorem yAP (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xB4 z:=by
 have h:=band.even32x75 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-13440)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 15808+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inr (by change (-20320)+(128*z.joint+((-65)*z.x15+(130*z.x19)))<=0;linear_combination (1:ℚ)*v2)))
theorem wlW (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVQ z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))))
theorem yAQ (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVR z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))))
theorem yAR (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVS z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))))
theorem yAS (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVT z:=by
 have h:=band.joint512x75 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-4095)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 4097+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inr (by change (-1218)+(2*z.joint+(0*z.x15+(0*z.x18+(0*z.x19))))<=0;linear_combination (2:ℚ)*v2)))
theorem yAT (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xB5 z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),⟨(by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v4.2.1),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8)))))
theorem yzB (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xuM z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yAU (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVU z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),⟨(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yzC (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVV z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),⟨(by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v4.2.1),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8)))))
theorem yAV (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xB6 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yAW (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xB7 z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v6.2.1),(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2)⟩,⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v7.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8)))))
theorem yAX (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVW z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem JXG (z:Site74) (h:(z.x15-2*z.x19)<512\/512<(z.x15-2*z.x19)\/z.joint<=64):xf0 z:=by
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 512+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2))
  ·exact (Or.inr (Or.inr (by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2)))
theorem yAY (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVX z:=by
 have h:=band.shape73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change (-4608)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 12032+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (by change (-449688)+(500*z.joint+((-123)*z.x15+(69*z.x18+(177*z.x19))))<=0;linear_combination (1/2:ℚ)*v3))))
   ·exact (Or.inr (Or.inr (Or.inl (by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v3.1))))
theorem wlX (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xB8 z:=by
 have h:=band.joint128x75 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-4608)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inr (by change (-2224736)+(2000*z.joint+((-388)*z.x15+(68*z.x18+(708*z.x19))))<=0;linear_combination (2:ℚ)*v2)))
theorem JR8 (z:Site74) (band:Band53 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xVY z:=by
 have h:=band.upper16x74 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change 34559+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1.2 with v2|v2
  ·exact (Or.inr (Or.inr (by change (-2097152)+(320*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1:ℚ)*v1.1)))
  ·exact (Or.inr (Or.inl ⟨(by change (-2097152)+(320*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1:ℚ)*v1.1),(by change (-2097152)+(576*z.joint+((-265)*z.x15+(530*z.x19)))<=0;linear_combination (1:ℚ)*v2)⟩))
theorem JY6 (z:Site74) (band:Band53 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xB9 z:=by
 have h:=band.upper16x74 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change 34559+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1.2 with v2|v2
  ·exact (Or.inr (Or.inr ⟨(by change (-2097152)+(320*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1:ℚ)*v1.1),(by change (-17248)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2)⟩))
  ·exact (Or.inr (Or.inl ⟨(by change (-2097152)+(320*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1:ℚ)*v1.1),(by change (-2097152)+(576*z.joint+((-265)*z.x15+(530*z.x19)))<=0;linear_combination (1:ℚ)*v2)⟩))
theorem JR3 (z:Site74) (h:z.dt=0/\0<343612128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6/\(16500<z.x4+z.x5+z.x6\/237000000+90*z.back<343612128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6+8000*(z.x4+z.x5+z.x6)\/283000000<343612128000-1100000*z.x1-20000*z.back-1433000*z.x4-1403000*z.x5+1346750*z.x6+8000*(z.x4+z.x5+z.x6))):xVZ z:=by
 rcases h.2.2 with v1|v1
 ·exact (Or.inl (by change (-1374448512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+((-5387)*z.x6)))))<0;linear_combination (1/250:ℚ)*h.2.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change (-1374448512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+((-5387)*z.x6)))))<0;linear_combination (1/250:ℚ)*h.2.1))
  ·exact (Or.inl (by change (-1374448512)+(80*z.back+(4400*z.x1+(5732*z.x4+(5612*z.x5+((-5387)*z.x6)))))<0;linear_combination (1/250:ℚ)*h.2.1))
theorem wlH (z:Site74) (band:Band53 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xuN z:=by
 have h:=band.pair1671 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (by change 32767+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
  ·exact (Or.inl (by change 32767+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1.2 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (by change (-2097152)+(320*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1:ℚ)*v1.1)))
   ·exact (Or.inr (Or.inr (by change (-2097152)+(320*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1:ℚ)*v1.1)))
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-2097152)+(320*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1:ℚ)*v1.1),(by change (-2097152)+(576*z.joint+((-265)*z.x15+(530*z.x19)))<=0;linear_combination (1:ℚ)*v2)⟩))
   ·exact (Or.inr (Or.inl ⟨(by change (-2097152)+(320*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1:ℚ)*v1.1),(by change (-2097152)+(576*z.joint+((-265)*z.x15+(530*z.x19)))<=0;linear_combination (1:ℚ)*v2)⟩))
theorem wlI (z:Site74) (band:Band53 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xuW z:=by
 have h:=band.pair1671 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (by change 13520+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·exact (Or.inr (by change (-2097152)+(448*z.joint+((-199)*z.x15+(398*z.x19)))<=0;linear_combination (1:ℚ)*v2))
 ·rcases v1.2 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inl (by change 13520+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v3))
   ·exact (Or.inr (by change (-2097152)+(448*z.joint+((-199)*z.x15+(398*z.x19)))<=0;linear_combination (1:ℚ)*v3))
  ·rcases h.2 with v3|v3
   ·exact (Or.inl (by change 13520+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v3))
   ·exact (Or.inr (by change (-2097152)+(448*z.joint+((-199)*z.x15+(398*z.x19)))<=0;linear_combination (1:ℚ)*v3))
theorem yzD (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xW0 z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6))))
theorem JrF (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):xdN z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (1:ℚ)*v1.2),(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1),(by change z.x10+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v2.2),(by change (-1)*z.x11+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1)⟩))
theorem Jsv (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):xf1 z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*v1.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*v2.2))
  ·exact (Or.inr (Or.inr (by change z.x15+(4*z.x16+((-2)*z.x17))<=0;linear_combination (1:ℚ)*v2.1)))
theorem yzE (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xW1 z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6))))
theorem yGe (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBa z:=by
 have h:=band.tight32x74 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (by change (-20928)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-2097152)+(7552*z.joint+((-3771)*z.x15+(7542*z.x19)))<=0;linear_combination (1:ℚ)*v2.1),(by change 25088+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v3)⟩))
   ·exact (Or.inr (Or.inr (Or.inl (by change (-2097152)+(7552*z.joint+((-3771)*z.x15+(7542*z.x19)))<=0;linear_combination (1:ℚ)*v2.1))))
theorem JsF (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):xf2 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*v1.2),(by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*v2.1),(by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*v2.2)⟩)
  ·exact (Or.inr (Or.inr (by change z.x15+(4*z.x16+((-2)*z.x17))<=0;linear_combination (1:ℚ)*v2.1)))
theorem yzF (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBb z:=by
 have h:=band.uAA3 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl (by change (-1408)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (by change 7104+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.2)⟩))
   ·exact (Or.inl (by change (-4352)+(32*z.joint+((-17)*z.x15+(34*z.x19)))<=0;linear_combination (1/4:ℚ)*v3))
theorem yzG (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBc z:=by
 have h:=band.tight32x74 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (by change (-20928)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inl (by change (-2097152)+(7552*z.joint+((-3771)*z.x15+(7542*z.x19)))<=0;linear_combination (1:ℚ)*v2.1)))
   ·exact (Or.inr (Or.inl (by change (-2097152)+(7552*z.joint+((-3771)*z.x15+(7542*z.x19)))<=0;linear_combination (1:ℚ)*v2.1)))
theorem yGf (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xW2 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),⟨(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))))
theorem yGg (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xW3 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-1024)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))))
theorem JY7 (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xhI z:=by
 have h:=band.low6471 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change 2304+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change (-8)+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v2))
  ·exact (Or.inr (Or.inr (by change (-8768)+(256*z.joint+((-129)*z.x15+(258*z.x19)))<=0;linear_combination (1:ℚ)*v2.2)))
theorem wlY (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xW4 z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)
 ·exact (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
theorem JZU (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):xW5 z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*v1.2),(by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*v2.1),(by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*v2.2)⟩)
  ·exact (Or.inr (Or.inr (by change z.x15+(4*z.x16+((-2)*z.x17))<=0;linear_combination (1:ℚ)*v2.1)))
theorem yzH (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xW6 z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)
 ·exact (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
theorem yGh (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xW7 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yGi (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xW8 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yzI (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xW9 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yGj (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWa z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1),(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2)⟩,⟨(by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v4.2.1),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v6.2.1),(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2)⟩,⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v7.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8)))))
theorem yzJ (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBd z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yGk (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBe z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yGl (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBf z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1))))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1))))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl (by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)))
         ·exact (Or.inr (Or.inl (by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8)))))
theorem wlZ (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBg z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl ⟨(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2),⟨(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inl ⟨(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2),⟨(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)
      ·exact (Or.inl ⟨(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2),⟨(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2),⟨(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl ⟨(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2),⟨(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))
       ·exact (Or.inr (Or.inl ⟨(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2),⟨(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),⟨(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),⟨(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))
        ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),⟨(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),⟨(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),⟨(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),⟨(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),⟨(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),⟨(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),⟨(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
theorem yzK (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWb z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yzL (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWc z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2)⟩,⟨(by change 256+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),⟨(by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v4.2.1),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),⟨(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8)))))
theorem yGm (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBh z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),⟨(by change (-2816)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩⟩))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))))
theorem yGn (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBi z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1)⟩,⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩)))))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1024)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1)⟩,⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inl ⟨⟨(by change (-1280)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1),(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1)⟩,⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1)⟩,⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1792)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6.1),(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v6.2.1)⟩,⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·exact (Or.inl ⟨⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v7.1)⟩,⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v7.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),⟨(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩⟩))))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))))))))
theorem yGo (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xuX z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v3)))
   ·exact (Or.inr (Or.inl (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v3)))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v4)))
    ·exact (Or.inr (Or.inl (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v5)))
     ·exact (Or.inr (Or.inl (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5)))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v6)))
      ·exact (Or.inr (Or.inl (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6)))
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v7)))
       ·exact (Or.inr (Or.inl (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v7)))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v7))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v8)))
        ·exact (Or.inr (Or.inl (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8)))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v8))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v9)))
         ·exact (Or.inr (Or.inl (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v9)))
       ·rcases h.2 with v8|v8
        ·exact (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v8))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v9)))
         ·exact (Or.inr (Or.inl (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v9)))
theorem JXM (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xhJ z:=by
 have h:=band.shape73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (by change (-4608)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl (by change 12032+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (by change (-449688)+(500*z.joint+((-123)*z.x15+(69*z.x18+(177*z.x19))))<=0;linear_combination (1/2:ℚ)*v3))
   ·exact (Or.inr (Or.inl ⟨(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v3.2),(by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v3.1)⟩))
theorem yGp (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBj z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))))
theorem yGq (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBx z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2)⟩,⟨(by change 256+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩)))))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1024)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inl ⟨⟨(by change (-1280)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1),(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2)⟩,⟨(by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v4.2.1),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1792)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6.1),(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2)⟩,⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·exact (Or.inl ⟨⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v7.1)⟩,⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),⟨(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩⟩))))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))))))))
theorem yGr (z:Site74) (h:(z.x15-2*z.x19)<=4608\/12032<=(z.x15-2*z.x19)\/1000*z.joint<=899376+194*(z.x15-2*z.x19)-68*((z.x18-z.x19)/2)+52*z.cash\/(4096<=z.cash/\10752<=(z.x15-2*z.x19))\/(4096<=z.cash/\10240<=(z.x15-2*z.x19)/\4*((z.x18-z.x19)/2)+8192<=(z.x15-2*z.x19))):xBA z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change (-4608)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 12032+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change (-449688)+((-26)*z.cash+(500*z.joint+((-97)*z.x15+(17*z.x18+(177*z.x19)))))<=0;linear_combination (1/2:ℚ)*v3))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change 4096+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v4.1),(by change 10752+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.2)⟩))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change 4096+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v4.1),(by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1)⟩))))
theorem yGs (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBB z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),⟨(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change (-2816)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.2.2)⟩,⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yGt (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBC z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1)⟩,⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v6.2.1),⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v7.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),⟨(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8)))))
theorem yGu (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWd z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),⟨(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yzM (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBD z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1)⟩,⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩⟩)))
         ·exact (Or.inr (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),⟨(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8)))))
theorem yGv (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWe z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))))
theorem yGw (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWf z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩)))))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1024)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1)⟩,⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inl ⟨⟨(by change (-1280)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1),(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1)⟩,⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1)⟩,⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1792)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6.1),(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v6.2.1)⟩,⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·exact (Or.inl ⟨⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v7.1)⟩,⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v7.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩))))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))))))))
theorem yGx (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBE z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))))
theorem yGy (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBF z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1)⟩,⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩)))))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1024)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1)⟩,⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inl ⟨⟨(by change (-1280)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1),(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1)⟩,⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1)⟩,⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-1792)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6.1),⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·exact (Or.inl ⟨⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v7.1)⟩,⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩)
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),⟨(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩⟩))))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))))))))
theorem yGz (z:Site74) (h:(z.x15-2*z.x19)<=4608\/12032<=(z.x15-2*z.x19)\/1000*z.joint<=899376+194*(z.x15-2*z.x19)-68*((z.x18-z.x19)/2)+52*z.cash\/(4096<=z.cash/\10752<=(z.x15-2*z.x19))\/(4096<=z.cash/\10240<=(z.x15-2*z.x19)/\4*((z.x18-z.x19)/2)+8192<=(z.x15-2*z.x19))):xBG z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change (-4608)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 12032+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change (-449688)+((-26)*z.cash+(500*z.joint+((-97)*z.x15+(17*z.x18+(177*z.x19)))))<=0;linear_combination (1/2:ℚ)*v3))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change 4096+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v4.1),(by change 10752+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.2)⟩))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change 4096+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v4.1),⟨(by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v4.2.2),(by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1)⟩⟩))))
theorem yGA (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBH z:=by
 have h:=band.joint128v75 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-4608)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 6145+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change (-1484)+(z.joint)<=0;linear_combination (1:ℚ)*v3))))
   ·exact (Or.inr (Or.inr (Or.inr (by change 2048+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v3))))
theorem yGB (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWg z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yGC (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWh z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yGD (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWi z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1),⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v6.2.1),⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v7.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8)))))
theorem yGE (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWj z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yGF (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWk z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v6.2.1),⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v7.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩)))
         ·exact (Or.inr (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8)))))
theorem yGG (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBI z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(by change (-1024)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-1280)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1))))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-1792)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6.1)))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v7.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩)))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9))))
         ·exact (Or.inr (Or.inl (by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8)))))
theorem yGH (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBJ z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl ⟨⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1),(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2)⟩,⟨(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inl ⟨⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1),(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2)⟩,⟨(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩⟩)
      ·exact (Or.inl ⟨⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1),(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2)⟩,⟨(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl ⟨⟨(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2)⟩,⟨(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩⟩))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl ⟨⟨(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2)⟩,⟨(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩⟩))
       ·exact (Or.inr (Or.inl ⟨⟨(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2)⟩,⟨(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩⟩))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))
        ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
theorem yGI (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBK z:=by
 have h:=band.wedge73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (by change (-28735)+(512*z.joint+((-176)*z.x15+(352*z.x19)))<=0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inl (by change 8448+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
theorem yGJ (z:Site74):xWl z:=Or.inr (Or.inl (show xTg z from le_refl 0))
theorem yGK (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):xWm z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-3)*z.x15+((-4)*z.x16+(2*z.x18+(z.x8+(z.x9))))<=0;linear_combination (1:ℚ)*v1.1),(by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*v1.2)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*v2.1)))
  ·exact (Or.inr (Or.inr (by change (-3)*z.x15+((-4)*z.x16+(2*z.x18+(z.x8+(z.x9))))<=0;linear_combination (1:ℚ)*v2.2)))
theorem wts (z:Site74) (band:Band53 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBL z:=by
 have h:=band.pair1671 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (by change 32767+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
  ·exact (Or.inl (by change 32767+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1.2 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr ⟨(by change (-2097152)+(320*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1:ℚ)*v1.1),(by change (-17248)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2)⟩))
   ·exact (Or.inr (Or.inr ⟨(by change (-2097152)+(320*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1:ℚ)*v1.1),(by change (-17248)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2)⟩))
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-2097152)+(320*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1:ℚ)*v1.1),(by change (-2097152)+(576*z.joint+((-265)*z.x15+(530*z.x19)))<=0;linear_combination (1:ℚ)*v2)⟩))
   ·exact (Or.inr (Or.inl ⟨(by change (-2097152)+(320*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1:ℚ)*v1.1),(by change (-2097152)+(576*z.joint+((-265)*z.x15+(530*z.x19)))<=0;linear_combination (1:ℚ)*v2)⟩))
theorem JXv (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):xWn z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*v1.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*v2.2))
  ·exact (Or.inr (Or.inr (by change z.x15+(4*z.x16+((-2)*z.x17))<=0;linear_combination (1:ℚ)*v2.1)))
theorem yGL (z:Site74) (band:Band53 2048 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWo z:=by
 have h:=band.eleven73 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.2.2),⟨(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr ⟨(by change 8192+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v2.2)⟩))
  ·exact (Or.inr (Or.inl (by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
theorem JY8 (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWp z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6))))
theorem yGM (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWq z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-3584)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6))))
theorem yzN (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBM z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6))))
theorem wlJ (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBN z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6))))
theorem yGN (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWr z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6))))
theorem v4h (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):xBO z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (1:ℚ)*v1.2),(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1),(by change z.x10+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v2.2),⟨(by change (-1)*z.x11+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1),(by change z.x11+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)⟩⟩))
theorem yGO (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):xWs z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)*z.x10+(z.x11)<=0;linear_combination (-1:ℚ)*v1.1),⟨(by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (1:ℚ)*v1.2),(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v1.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(by change (-1)*z.x10+(z.x11)<=0;linear_combination (1:ℚ)*v2.2),(by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v2.2),⟨(by change (-1)*z.x11+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1),(by change z.x11+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)⟩⟩))
theorem yzO (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWu z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1.1),(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6))))
theorem yGP (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWv z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1.1),(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1024)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-3584)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩))
      ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6))))
theorem JZN (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xek z:=by
 have h:=band.band66 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-5504)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 7424+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inr (by change (-2097152)+(640*z.joint+((-261)*z.x15+(522*z.x19)))<=0;linear_combination (1:ℚ)*v2.2)))
theorem yzP (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWw z:=by
 have h:=band.uAA3 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl (by change (-1408)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (by change 7104+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.2)⟩))
   ·exact (Or.inl (by change (-4352)+(32*z.joint+((-17)*z.x15+(34*z.x19)))<=0;linear_combination (1/4:ℚ)*v3))
theorem yGQ (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWx z:=by
 have h:=band.uAA3 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl (by change (-1408)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (by change 7104+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.2)⟩))
   ·exact (Or.inl (by change (-4352)+(32*z.joint+((-17)*z.x15+(34*z.x19)))<=0;linear_combination (1/4:ℚ)*v3))
theorem v4i (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xel z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-7040)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-15744)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3),(by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*v2.1)⟩)))
   ·exact (Or.inr (Or.inr (Or.inr ⟨(by change (-24576)+(128*z.joint+((-65)*z.x15+(130*z.x19)))<=0;linear_combination (1:ℚ)*v3),(by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*v2.1)⟩)))
theorem yGR (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBP z:=by
 have h:=band.medium68 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change (-2432)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (by change 7040+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inl ⟨(by change (-7040)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.2.1),(by change 4*z.joint+((-3)*z.x15+(6*z.x19))<=0;linear_combination (1:ℚ)*v2.2.2)⟩)
theorem v4n (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xf3 z:=by
 have h:=band.tight32x74 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-20928)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inr (by change (-2097152)+(7552*z.joint+((-3771)*z.x15+(7542*z.x19)))<=0;linear_combination (1:ℚ)*v2.1)))
   ·exact (Or.inr (Or.inr (by change (-2097152)+(7552*z.joint+((-3771)*z.x15+(7542*z.x19)))<=0;linear_combination (1:ℚ)*v2.1)))
theorem yzQ (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xuY z:=by
 have h:=band.uAA3 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl (by change (-1408)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (by change 7104+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl ⟨(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.2)⟩)
   ·exact (Or.inr (Or.inl (by change (-4352)+(32*z.joint+((-17)*z.x15+(34*z.x19)))<=0;linear_combination (1/4:ℚ)*v3)))
theorem wlK (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xn5 z:=by
 have h:=band.moderate32x75 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-20928)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 25088+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inr (by change (-2097152)+(320*z.joint+((-69)*z.x15+(138*z.x19)))<=0;linear_combination (1:ℚ)*v2)))
theorem yGS (z:Site74) (h:(z.x15-2*z.x19)<=19072\/26112<=(z.x15-2*z.x19)\/10*z.joint<=37500+3*(z.x15-2*z.x19)\/(((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)<=8192\/16384<=(z.x15-2*z.x19)-4*((z.x18-z.x19)/2))/\2*z.mix+20480<=28*((z.x18-z.x19)/2)+5*((z.x15-2*z.x19)-4*((z.x18-z.x19)/2))/\4*z.sr+86016<=21*(8*((z.x18-z.x19)/2)+((z.x15-2*z.x19)-4*((z.x18-z.x19)/2)))/\z.JB+8192<=8*((z.x18-z.x19)/2)+2*(z.x15-2*z.x19))):xBQ z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change (-19072)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 26112+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change (-37500)+(10*z.joint+((-3)*z.x15+(6*z.x19)))<=0;linear_combination (1:ℚ)*v3))))
   ·rcases v3.1 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change 20480+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0;linear_combination (1:ℚ)*v3.2.1),(by change 86016+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0;linear_combination (1:ℚ)*v3.2.2.1)⟩,⟨(by change (-8192)+(z.x15+((-2)*z.x18))<=0;linear_combination (1:ℚ)*v4),(by change 8192+(z.JB+((-2)*z.x15+((-4)*z.x18+(8*z.x19))))<=0;linear_combination (1:ℚ)*v3.2.2.2)⟩⟩))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change 20480+(2*z.mix+((-5)*z.x15+((-4)*z.x18+(14*z.x19))))<=0;linear_combination (1:ℚ)*v3.2.1),(by change 86016+(4*z.sr+((-21)*z.x15+((-42)*z.x18+(84*z.x19))))<=0;linear_combination (1:ℚ)*v3.2.2.1)⟩,⟨(by change 8192+(z.JB+((-2)*z.x15+((-4)*z.x18+(8*z.x19))))<=0;linear_combination (1:ℚ)*v3.2.2.2),(by change 16384+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v4)⟩⟩)))))
theorem wwn (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xn6 z:=by
 have h:=band.joint32x75 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-19072)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 26112+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change (-37500)+(10*z.joint+((-3)*z.x15+(6*z.x19)))<=0;linear_combination (1:ℚ)*v3))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v3)))))
theorem yGT (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWy z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))))
theorem yGU (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWz z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))))
theorem yzR (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xuZ z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))))
theorem yzS (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWA z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))))
theorem yGV (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWB z:=by
 have h:=band.low6471 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change 2304+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (by change (-8)+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inl (by change (-8768)+(256*z.joint+((-129)*z.x15+(258*z.x19)))<=0;linear_combination (1:ℚ)*v2.2))
theorem yGW (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWC z:=by
 have h:=band.price64 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change (-2304)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·rcases v2.2.1 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change (-4629)+(128*z.joint+((-66)*z.x15+(132*z.x19)))<=0;linear_combination (1/2:ℚ)*v2.2.2.2))))
   ·exact (Or.inr (Or.inr (Or.inl (by change (-4629)+(128*z.joint+((-66)*z.x15+(132*z.x19)))<=0;linear_combination (1/2:ℚ)*v2.2.2.2))))
theorem yzT (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBR z:=by
 have h:=band.narrow64x74 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (by change (-9856)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (by change (-9856)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
   ·rcases v3 with v4|v4
    ·exact (Or.inl (by change (-9856)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
    ·rcases v4 with v5|v5
     ·rcases v5.1 with v6|v6
      ·exact (Or.inl (by change (-9856)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
      ·exact (Or.inl (by change (-9856)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
     ·exact (Or.inl (by change (-9856)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inl (by change 17280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inl (by change 17280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (by change 17280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
     ·rcases v5 with v6|v6
      ·rcases v6.1 with v7|v7
       ·exact (Or.inr (Or.inl (by change 17280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
       ·exact (Or.inr (Or.inl (by change 17280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
      ·exact (Or.inr (Or.inl (by change 17280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (by change (-2097152)+(640*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1/2:ℚ)*v2.2)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (by change (-2097152)+(640*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1/2:ℚ)*v2.2)))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (by change (-2097152)+(640*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1/2:ℚ)*v2.2)))
     ·rcases v5 with v6|v6
      ·rcases v6.1 with v7|v7
       ·exact (Or.inr (Or.inr (by change (-2097152)+(640*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1/2:ℚ)*v2.2)))
       ·exact (Or.inr (Or.inr (by change (-2097152)+(640*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1/2:ℚ)*v2.2)))
      ·exact (Or.inr (Or.inr (by change (-2097152)+(640*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1/2:ℚ)*v2.2)))
theorem yGX (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWD z:=by
 have h:=band.narrow64x74 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (by change (-12416)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 14976+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v3)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-8656)+(4*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1/2:ℚ)*v4))))))
    ·rcases v4 with v5|v5
     ·rcases v5.1 with v6|v6
      ·exact (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v5.2),(by change 2048+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v6)⟩))
      ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v5.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v6)⟩)))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v5))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inl (by change (-12416)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 14976+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-8656)+(4*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1/2:ℚ)*v5))))))
     ·rcases v5 with v6|v6
      ·rcases v6.1 with v7|v7
       ·exact (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v6.2),(by change 2048+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v7)⟩))
       ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v6.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v7)⟩)))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v6))))))
  ·rcases h.2 with v3|v3
   ·exact (Or.inl (by change (-12416)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 14976+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-8656)+(4*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1/2:ℚ)*v5))))))
     ·rcases v5 with v6|v6
      ·rcases v6.1 with v7|v7
       ·exact (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v6.2),(by change 2048+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v7)⟩))
       ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v6.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v7)⟩)))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v6))))))
theorem yGY (z:Site74) (h:kRQ ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash):xWE z:=by
 have h:=h.1
 rcases h with v1|v1
 ·exact (Or.inl (by change (-7000)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 13568+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change (-20480)+(11*z.joint+((-3)*z.x15+(6*z.x19)))<=0;linear_combination (1:ℚ)*v3))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change 4096+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v4.2),(by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v5.1))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v6.1))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v7.1))))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v8.1))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v8.1))))))
theorem yzU (z:Site74) (h:(z.x15-2*z.x19)<=6272\/16384<=(z.x15-2*z.x19)\/1408*z.joint<=2097152+395*(z.x15-2*z.x19)\/(4*((z.x18-z.x19)/2)+4096<=(z.x15-2*z.x19)/\4096<=z.cash)):xvh z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change (-6272)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 16384+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change (-2097152)+(1408*z.joint+((-395)*z.x15+(790*z.x19)))<=0;linear_combination (1:ℚ)*v3))))
   ·exact (Or.inr (Or.inr (Or.inr ⟨(by change 4096+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v3.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v3.1)⟩)))
theorem yGZ (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xvi z:=by
 have h:=band.low6471 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change 2304+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (by change (-8)+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inl (by change (-8768)+(256*z.joint+((-129)*z.x15+(258*z.x19)))<=0;linear_combination (1:ℚ)*v2.2)))
theorem yH0 (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xvj z:=by
 have h:=band.price64 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change (-2304)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·rcases v2.2.1 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (by change (-4629)+(128*z.joint+((-66)*z.x15+(132*z.x19)))<=0;linear_combination (1/2:ℚ)*v2.2.2.2))))
   ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-4629)+(128*z.joint+((-66)*z.x15+(132*z.x19)))<=0;linear_combination (1/2:ℚ)*v2.2.2.2),(by change 25*z.joint+((-13)*z.x15+(26*z.x19))<=0;linear_combination (1:ℚ)*v3)⟩)))
theorem yH1 (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBS z:=by
 have h:=band.narrow64x74 rfl
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inl (by change (-12416)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (by change 14976+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v3))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-8656)+(4*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1/2:ℚ)*v4))))))
    ·rcases v4 with v5|v5
     ·rcases v5.1 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v5.2),(by change (-2048)+(z.x15+((-2)*z.x18))<=0;linear_combination (1:ℚ)*v6)⟩)))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v5.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v6)⟩))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v5))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inl (by change (-12416)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3)))
   ·rcases v3 with v4|v4
    ·exact (Or.inl (by change 14976+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-8656)+(4*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1/2:ℚ)*v5))))))
     ·rcases v5 with v6|v6
      ·rcases v6.1 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v6.2),(by change (-2048)+(z.x15+((-2)*z.x18))<=0;linear_combination (1:ℚ)*v7)⟩)))
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v6.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v7)⟩))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v6))))))
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inl (by change (-12416)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3)))
   ·rcases v3 with v4|v4
    ·exact (Or.inl (by change 14976+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-8656)+(4*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1/2:ℚ)*v5))))))
     ·rcases v5 with v6|v6
      ·rcases v6.1 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v6.2),(by change (-2048)+(z.x15+((-2)*z.x18))<=0;linear_combination (1:ℚ)*v7)⟩)))
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-25794)+(7*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v6.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v7)⟩))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (-1:ℚ)*v6))))))
theorem yH2 (z:Site74) (h:kRQ ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cash):xBT z:=by
 have h:=h.1
 rcases h with v1|v1
 ·exact (Or.inl (by change (-7000)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 13568+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change (-20480)+(11*z.joint+((-3)*z.x15+(6*z.x19)))<=0;linear_combination (1:ℚ)*v3))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change 4096+((-1)*z.cash)<=0;linear_combination (1:ℚ)*v4.2),(by change 8192+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-8448)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v5.1)⟩)))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v6.2.2.1),⟨(by change (-8960)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6.2.1),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v6.1)⟩⟩))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v7.1)⟩)))))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-61439)+(15*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.2),(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v8.1)⟩)))))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-53247)+(13*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.2),⟨(by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v8.1),(by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.2.1)⟩⟩))))))))
theorem yH3 (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWF z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)
 ·exact (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
theorem y1g (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBU z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)
 ·exact (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
theorem yH4 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWG z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),⟨(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yH5 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBV z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩)
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)))))
     ·exact (Or.inr (Or.inr (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))))
theorem yH6 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBW z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2)⟩,⟨(by change 256+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1))))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)))))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1))))))))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl (by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)))
         ·exact (Or.inr (Or.inl (by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8)))))
theorem yH7 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBX z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))))))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3))))))))
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3))))))))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inl ⟨⟨(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inl ⟨⟨(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)
      ·exact (Or.inl ⟨⟨(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inl ⟨⟨(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl ⟨⟨(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))
       ·exact (Or.inr (Or.inl ⟨⟨(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))
        ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
theorem yH8 (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWH z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-1024)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))))
theorem JZV (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):xBY z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (1:ℚ)*v1.2),(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1),(by change z.x10+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v2.2),(by change z.x11+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)⟩))
theorem yH9 (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWI z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))))
theorem yHa (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):xWJ z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change (-1)*z.x10+(z.x11)<=0;linear_combination (-1:ℚ)*v1.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change (-1)*z.x10+(z.x11)<=0;linear_combination (1:ℚ)*v2.2))
  ·exact (Or.inr (Or.inr ⟨(by change (-1)*z.x11+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1),(by change z.x11+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)⟩))
theorem yHb (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWK z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-1024)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩)))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4)))))
theorem yzV (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWL z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1)))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem JZW (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xBZ z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inr (Or.inr (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v3)))
   ·exact (Or.inl (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v3))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3)))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inl (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v4)))
    ·exact (Or.inl (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inr (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4)))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v5)))
     ·exact (Or.inl (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inr (Or.inr (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5)))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inl (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v6)))
      ·exact (Or.inl (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6))
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inr (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6)))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inl (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v7)))
       ·exact (Or.inl (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v7))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v7)))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inl (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v8)))
        ·exact (Or.inl (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v8)))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inl (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v9)))
         ·exact (Or.inl (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v9))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v8)))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inl (by change (-400)+(5*z.joint+((-2)*z.x15+(4*z.x19)))<=0;linear_combination (1:ℚ)*v9)))
         ·exact (Or.inl (by change 8704+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v9))
theorem yHc (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWM z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change (-2816)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.2.2)⟩,⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHd (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWN z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1),⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1),(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2)⟩,⟨(by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v4.2.1),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v6.2.1),(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2)⟩,⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v7.2.1)⟩,⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yHe (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):xWO z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)*z.x10+(z.x11)<=0;linear_combination (-1:ℚ)*v1.1),(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(by change (-1)*z.x10+(z.x11)<=0;linear_combination (1:ℚ)*v2.2),(by change z.x10+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v2.2),⟨(by change (-1)*z.x11+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1),(by change z.x11+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)⟩⟩))
theorem yHf (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWP z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHg (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWQ z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2)⟩,⟨(by change 256+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),⟨(by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v4.2.1),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),⟨(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yHh (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWR z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem y1n (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWS z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),⟨(by change 256+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),⟨(by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v4.2.1),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem y1p (z:Site74) (band:Band53 2048 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xCa z:=by
 have h:=band.eleven73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.1)⟩⟩))
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(by change 8192+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v2.2)⟩)
  ·exact (Or.inr (Or.inl (by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
theorem yzW (z:Site74) (band:Band53 2048 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWT z:=by
 have h:=band.eleven73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.2.2),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.1)⟩⟩))
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(by change 8192+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v2.2)⟩)
  ·exact (Or.inr (Or.inl (by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
theorem yHi (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWU z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6)))))))
theorem JZO (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWV z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-7040)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*v2.1))))
   ·exact (Or.inr (Or.inl ⟨(by change (-24576)+(128*z.joint+((-65)*z.x15+(130*z.x19)))<=0;linear_combination (1:ℚ)*v3),(by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*v2.1)⟩))
theorem JZP (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWW z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-7040)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-15744)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3),(by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*v2.1)⟩)))
   ·exact (Or.inr (Or.inl ⟨(by change (-24576)+(128*z.joint+((-65)*z.x15+(130*z.x19)))<=0;linear_combination (1:ℚ)*v3),(by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*v2.1)⟩))
theorem JZX (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWX z:=by
 have h:=band.band66 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change (-5504)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 7424+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2))
  ·exact (Or.inr (Or.inr (by change (-2097152)+(640*z.joint+((-261)*z.x15+(522*z.x19)))<=0;linear_combination (1:ℚ)*v2.2)))
theorem wlL (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWY z:=by
 have h:=band.medium68 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-2432)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 7040+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inr ⟨(by change (-7040)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.2.1),(by change 4*z.joint+((-3)*z.x15+(6*z.x19))<=0;linear_combination (1:ℚ)*v2.2.2)⟩))
theorem y5p (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xWZ z:=by
 have h:=band.band66 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change (-5504)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 7424+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2))
  ·exact (Or.inr (Or.inr ⟨(by change 5568+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-2097152)+(640*z.joint+((-261)*z.x15+(522*z.x19)))<=0;linear_combination (1:ℚ)*v2.2)⟩))
theorem v4q (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xX0 z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-7040)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inl (by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*v2.1)))
   ·exact (Or.inr (Or.inl (by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*v2.1)))
theorem yHj (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xX1 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)))))
    ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
theorem wlM (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xX2 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
theorem JZY (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xX3 z:=by
 have h:=band.low6471 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (by change 2304+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change (-8)+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v2))
  ·exact (Or.inr (Or.inl (by change (-8768)+(256*z.joint+((-129)*z.x15+(258*z.x19)))<=0;linear_combination (1:ℚ)*v2.2)))
theorem y68 (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xX4 z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩)
 ·exact (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
theorem yHk (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xX5 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),⟨(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHl (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xX6 z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
   ·exact (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3)))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3)))
     ·exact (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3)))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))
      ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))))
theorem yzX (z:Site74) (h:(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(z.x15-2*z.x19+4*z.x16)/\(2*(z.x17-z.x19))<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))=(2*(z.x17-z.x19))/\(z.x15-2*z.x19+4*z.x16)<=(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))\/(z.x15-2*z.x19+4*z.x16)=(2*(z.x17-z.x19))/\(z.x8+z.x9-2*z.x15+4*((z.x18-z.x19)/2))<=(z.x15-2*z.x19+4*z.x16)):xCb z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*v1.2),(by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*v1.1)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(by change 2*z.x15+(2*z.x17+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (-1:ℚ)*v2.1),(by change 3*z.x15+(4*z.x16+((-2)*z.x18+((-1)*z.x8+((-1)*z.x9))))<=0;linear_combination (1:ℚ)*v2.2)⟩)
  ·exact (Or.inr (Or.inr ⟨(by change (-1)*z.x15+((-4)*z.x16+(2*z.x17))<=0;linear_combination (-1:ℚ)*v2.1),(by change z.x15+(4*z.x16+((-2)*z.x17))<=0;linear_combination (1:ℚ)*v2.1)⟩))
theorem yHm (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xX7 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHn (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xX8 z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),(by change 256+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v2.2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1024)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1280)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1),⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v4.2.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2)⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1792)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6.1),(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v6.2.1)⟩,⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v7.2.1)⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yHo (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xX9 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHp (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXa z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1),⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),⟨(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9),(by change 2304+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8.1)⟩⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yzY (z:Site74) (band:Band53 2048 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXb z:=by
 have h:=band.eleven73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.2.2),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.1)⟩))
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(by change 8192+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v2.2)⟩)
  ·exact (Or.inr (Or.inl (by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
theorem yzZ (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXc z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6)))))))
theorem yA0 (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXd z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6)))))))
theorem yA1 (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXe z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6)))))))
theorem yHq (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):xXf z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)*z.x10+(z.x11)<=0;linear_combination (-1:ℚ)*v1.1),⟨(by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (1:ℚ)*v1.2),(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v1.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(by change (-1)*z.x10+(z.x11)<=0;linear_combination (1:ℚ)*v2.2),(by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1)⟩))
  ·exact (Or.inr (Or.inr ⟨(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v2.2),(by change (-1)*z.x11+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1)⟩))
theorem yHr (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXg z:=by
 have h:=band.medium68 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-2432)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 7040+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inr ⟨(by change (-7040)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.2.1),⟨(by change 4*z.joint+((-3)*z.x15+(6*z.x19))<=0;linear_combination (1:ℚ)*v2.2.2),(by change 2496+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1)⟩⟩))
theorem yHs (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):xXh z:=by
 rcases h with v1|v1
 ·exact (Or.inl (by change (-1)*z.x10+(z.x11)<=0;linear_combination (-1:ℚ)*v1.1))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change (-1)*z.x10+(z.x11)<=0;linear_combination (1:ℚ)*v2.2))
  ·exact (Or.inr (Or.inr (by change (-1)*z.x11+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1)))
theorem yHt (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXi z:=by
 have h:=band.band66 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change (-5504)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 7424+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v2))
  ·exact (Or.inr (Or.inr (by change 5568+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1)))
theorem yHu (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXj z:=by
 have h:=band.uAA3 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change (-1408)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (by change 7104+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1))))
   ·exact (Or.inl (by change (-4352)+(32*z.joint+((-17)*z.x15+(34*z.x19)))<=0;linear_combination (1/4:ℚ)*v3))
theorem yHv (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXk z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1024)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
theorem v74 (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xvk z:=by
 have h:=band.low6471 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (by change 2304+((-1)*z.x15+(2*z.x19))<0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change (-8)+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v2))
  ·exact (Or.inr (Or.inl ⟨(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-8768)+(256*z.joint+((-129)*z.x15+(258*z.x19)))<=0;linear_combination (1:ℚ)*v2.2)⟩))
theorem vt0 (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xCc z:=by
 have h:=band.price64 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (by change (-2304)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·rcases v2.2.1 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-4629)+(128*z.joint+((-66)*z.x15+(132*z.x19)))<=0;linear_combination (1/2:ℚ)*v2.2.2.2),(by change 2432+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.2.2.1)⟩))
   ·exact (Or.inr (Or.inl ⟨(by change (-4629)+(128*z.joint+((-66)*z.x15+(132*z.x19)))<=0;linear_combination (1/2:ℚ)*v2.2.2.2),(by change 2432+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.2.2.1)⟩))
theorem yHw (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xCd z:=by
 have h:=band.p64 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.1)⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change 384+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v3.1))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inl (by change 3200+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 9472+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1))))))
     ·exact (Or.inl (by change 11008+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yA2 (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXl z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩)
 ·exact (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
theorem yHx (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXm z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHy (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXn z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHz (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXo z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yA3 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXp z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1),(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2)⟩,⟨(by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v4.2.1),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v6.2.1),(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2)⟩,⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v7.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yHA (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xCe z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHB (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xCo z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1024)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-1280)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1)))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (-1792)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6.1))))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v7.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl (by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9)))
         ·exact (Or.inl (by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9))
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yHC (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xCp z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
   ·exact (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3)))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3)))
     ·exact (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3)))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1),(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2)⟩,⟨(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩⟩)))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1),(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2)⟩,⟨(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩⟩)))
      ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1),(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2)⟩,⟨(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩⟩)))
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2)⟩,⟨(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩⟩))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2)⟩,⟨(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩⟩))))
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2)⟩,⟨(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩⟩))))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))))
theorem wlN (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xvl z:=by
 have h:=band.wedge73 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-176)*z.x15+(352*z.x19)))<=0;linear_combination (1:ℚ)*v2)))
  ·exact (Or.inr (Or.inr (by change 8448+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
theorem yHD (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xCq z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHE (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xCr z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yA4 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xCs z:=by
 have h:=band.shape73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (by change (-4608)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl (by change 12032+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (by change (-449688)+(500*z.joint+((-123)*z.x15+(69*z.x18+(177*z.x19))))<=0;linear_combination (1/2:ℚ)*v3))
   ·exact (Or.inr (Or.inl (by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v3.1)))
theorem yHF (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXq z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1)))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHG (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXr z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),⟨(by change 256+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),⟨(by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v4.2.1),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yHH (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXs z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
theorem yHI (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xCt z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-1024)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
theorem yHJ (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXt z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)))))
    ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
theorem yHK (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXu z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1024)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
theorem yA5 (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXv z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-1024)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
theorem yHL (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):xCu z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)*z.x10+(z.x11)<=0;linear_combination (-1:ℚ)*v1.1),⟨(by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (1:ℚ)*v1.2),(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v1.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨(by change (-1)*z.x10+(z.x11)<=0;linear_combination (1:ℚ)*v2.2),⟨(by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1),(by change z.x10+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)⟩⟩))
  ·exact (Or.inr (Or.inr ⟨(by change z.x10+((-1)*z.x11)<=0;linear_combination (1:ℚ)*v2.2),(by change z.x11+((-4)*z.x14+((-2)*z.x8))<=0;linear_combination (1:ℚ)*v2.1)⟩))
theorem yHM (z:Site74) (band:Band53 1024 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXw z:=by
 have h:=band.p1024 rfl
 rcases h with v1|v1
 ·exact (Or.inr ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)
 ·exact (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
theorem yA6 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXx z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1)))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yfU (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXy z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1)))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHN (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXz z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),⟨(by change (-2816)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.2.2),(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1)⟩⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHO (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXA z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yA7 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXB z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yA8 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXC z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1)⟩,⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v6.2.1),⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v7.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yHP (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXD z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHQ (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXE z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2)⟩,⟨(by change 256+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),⟨(by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v4.2.1),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yfV (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXF z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1),⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yHR (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXG z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),⟨(by change (-2816)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.2.2),(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1)⟩⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHS (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXH z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1),⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v6.2.1),⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v7.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yHT (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXI z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHU (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXJ z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1)⟩,⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1024)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1)⟩,⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1280)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1),(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1)⟩,⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1)⟩,⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1792)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6.1),⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v7.1)⟩,⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yHV (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXK z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHW (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXL z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHX (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXM z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-2816)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.2.2),(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yzn (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXN z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1),⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yHY (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXO z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1)))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yHZ (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXP z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),⟨(by change (-2816)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.2.2),(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1)⟩⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yI0 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXQ z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v6.2.1),⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-768)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v7.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yI1 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXR z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yI2 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXS z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1024)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1)⟩,⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1280)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1),(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1)⟩,⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1)⟩,⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1792)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6.1),⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v7.1)⟩,⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yI3 (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXT z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),⟨(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1)))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yI4 (z:Site74) (band:Band53 16 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXU z:=by
 have h:=band.upper16x74 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change 34559+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1.2 with v2|v2
  ·exact (Or.inr (Or.inl (by change (-2097152)+(320*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1:ℚ)*v1.1)))
  ·exact (Or.inr (Or.inl (by change (-2097152)+(320*z.joint+((-133)*z.x15+(266*z.x19)))<=0;linear_combination (1:ℚ)*v1.1)))
theorem yzo (z:Site74) (band:Band53 2048 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXV z:=by
 have h:=band.eleven73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.2.2),⟨(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.1)⟩⟩))
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(by change 8192+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v2.2)⟩)
  ·exact (Or.inr (Or.inl (by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
theorem yI5 (z:Site74) (band:Band53 2048 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXW z:=by
 have h:=band.eleven73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.2.2),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.1)⟩⟩))
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(by change 8192+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v2.2)⟩)
  ·exact (Or.inr (Or.inl (by change 10240+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
theorem wlO (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXX z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6)))))))
theorem yA9 (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXY z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6)))))))
theorem yI6 (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xXZ z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6)))))))
theorem yzp (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xY0 z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6)))))))
theorem yAa (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xY1 z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6)))))))
theorem yI7 (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xY2 z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-3584)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6)))))))
theorem yAb (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xY3 z:=by
 have h:=band.uAA3 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inl (by change (-1408)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (by change 7104+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.2)⟩)))
   ·exact (Or.inl (by change (-4352)+(32*z.joint+((-17)*z.x15+(34*z.x19)))<=0;linear_combination (1/4:ℚ)*v3))
theorem yI8 (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xYs z:=by
 have h:=band.tight32x74 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl (by change (-20928)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inl (by change (-2097152)+(7552*z.joint+((-3771)*z.x15+(7542*z.x19)))<=0;linear_combination (1:ℚ)*v2.1))
   ·exact (Or.inl (by change (-2097152)+(7552*z.joint+((-3771)*z.x15+(7542*z.x19)))<=0;linear_combination (1:ℚ)*v2.1))
theorem yzq (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_0 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
theorem yI9 (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_1 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-1024)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
theorem yAc (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_2 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
theorem yzr (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_3 z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-1024)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
theorem yIa (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_4 z:=by
 have h:=band.price64 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (by change (-2304)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·rcases v2.2.1 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-4629)+(128*z.joint+((-66)*z.x15+(132*z.x19)))<=0;linear_combination (1/2:ℚ)*v2.2.2.2),(by change 2432+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.2.2.1)⟩))
   ·exact (Or.inr (Or.inl ⟨(by change (-4629)+(128*z.joint+((-66)*z.x15+(132*z.x19)))<=0;linear_combination (1/2:ℚ)*v2.2.2.2),(by change 2432+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2.2.2.1)⟩))
theorem yIb (z:Site74) (band:Band53 64 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_5 z:=by
 have h:=band.joint64x75 rfl
 rcases h with v1|v1
 ·exact (Or.inl (by change (-6272)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl (by change 16384+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inl (by change (-2097152)+(1408*z.joint+((-395)*z.x15+(790*z.x19)))<=0;linear_combination (1:ℚ)*v3))))
   ·exact (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x18))<=0;linear_combination (1:ℚ)*v3))))
theorem yIc (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_6 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yId (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_7 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yIe (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_8 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yIf (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_9 z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1)⟩,⟨(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1),⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yIg (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_a z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1024)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1280)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1),(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2)⟩,⟨(by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v4.2.1),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1792)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6.1),(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2)⟩,⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v7.1),⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yIh (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_b z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yIi (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_c z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2)⟩,⟨(by change 256+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v2.2.1),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1024)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1280)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.1),(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2)⟩,⟨(by change 512+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v4.2.1),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1536)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1792)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v6.1),(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2)⟩,⟨(by change 768+((-1)*z.x18+(z.x19))<=0;linear_combination (-2:ℚ)*v6.2.1),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-2048)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v7.1),⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yIj (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_d z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 160+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v4.2.2)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-240)+(4*z.joint+((-2)*z.x15+(z.x18+(3*z.x19))))<=0;linear_combination (2:ℚ)*v5.2.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yIk (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xCy z:=by
 have h:=band.p128 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 256+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩)))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3.1),⟨(by change (-278)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v4.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl ⟨(by change (-6144)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v5.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩))
     ·exact (Or.inl (by change 6400+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5))
theorem yIl (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xCZ z:=by
 have h:=band.unp rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change (-512)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))))))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v2.1),(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v2.2.1)⟩,⟨(by change (-161)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.2),(by change 768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩⟩))))))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-256)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v3.2.1),⟨(by change (-210)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2.2),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩⟩)))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-249)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 1280+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-512)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v5.2.1),⟨(by change (-316)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1)⟩⟩)))))))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-350)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 1792+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1)⟩)))))))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4400)+(8*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v7.2.2.2),⟨(by change (-550)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1)⟩⟩))))
       ·rcases v7 with v8|v8
        ·rcases v8.2.2 with v9|v9
         ·exact (Or.inr (Or.inl ⟨(by change (-3840)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v9),(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1)⟩))
         ·exact (Or.inl ⟨(by change 1370+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v8.2.1),(by change 1460+(2*z.joint+((-1)*z.x15+(2*z.x19)))<=0;linear_combination (1:ℚ)*v9)⟩)
        ·exact (Or.inr (Or.inr (Or.inl (by change 7936+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v8))))
theorem yIm (z:Site74) (band:Band53 128 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):xD0 z:=by
 have h:=(band.envelope128 rfl).2
 rcases h.1 with v1|v1
 ·rcases h.2 with v2|v2
  ·exact (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
  ·rcases v2 with v3|v3
   ·exact (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
   ·exact (Or.inl (by change (-768)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))
 ·rcases v1 with v2|v2
  ·rcases h.2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))))))))
  ·rcases v2 with v3|v3
   ·rcases h.2 with v4|v4
    ·exact (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3)))
    ·rcases v4 with v5|v5
     ·exact (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3)))
     ·exact (Or.inr (Or.inl (by change (-28735)+(512*z.joint+((-148)*z.x15+(296*z.x19)))<=0;linear_combination (1:ℚ)*v3)))
   ·rcases v3.2 with v4|v4
    ·rcases h.2 with v5|v5
     ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2),⟨(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2),⟨(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))
      ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-532)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2),⟨(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))
    ·rcases v4 with v5|v5
     ·rcases h.2 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2),⟨(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))
      ·rcases v6 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2),⟨(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))
       ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-834)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2),⟨(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v5.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))
     ·rcases v5 with v6|v6
      ·rcases h.2 with v7|v7
       ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),⟨(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
       ·rcases v7 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),⟨(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-560)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2),⟨(by change 2560+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v6.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))
      ·rcases v6 with v7|v7
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),⟨(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),⟨(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-1048)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),⟨(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩))))))
       ·rcases h.2 with v8|v8
        ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),⟨(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))))
        ·rcases v8 with v9|v9
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),⟨(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))))
         ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-596)+(z.joint)<=0;linear_combination (1:ℚ)*v7.2),⟨(by change 3584+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v7.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v3.1)⟩⟩)))))))
theorem yIn (z:Site74) (band:Band53 256 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_e z:=by
 have h:=band.p256 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 512+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩))))
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inr (Or.inl ⟨⟨(by change (-64)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩)))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-172)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 1536+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-266)+(z.joint)<=0;linear_combination (1:ℚ)*v4.2.2),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4.1)⟩))))))
    ·rcases v4 with v5|v5
     ·exact (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v5.2.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v5.1)⟩)
     ·rcases v5 with v6|v6
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-698)+(z.joint)<=0;linear_combination (1:ℚ)*v6.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6.1)⟩)))))
      ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v6)))))))
theorem yIo (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_f z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),⟨(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-1024)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
theorem yIp (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_g z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change 1024+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v1.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1),⟨(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change z.x18+((-1)*z.x19)<=0;linear_combination (2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
theorem yIq (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_h z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨(by change (-4096)+(4*z.joint+(z.x18+((-1)*z.x19)))<=0;linear_combination (2:ℚ)*v4.2.1),⟨(by change (-1024)+(z.x18+((-1)*z.x19))<=0;linear_combination (2:ℚ)*v4.2.2),(by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)⟩⟩))))
    ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
theorem yIr (z:Site74) (band:Band53 512 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_i z:=by
 have h:=band.p512 rfl
 rcases h with v1|v1
 ·exact (Or.inl ⟨⟨(by change (-1)+(z.joint)<=0;linear_combination (1:ℚ)*v1.2.1),(by change z.cr<=0;linear_combination (1:ℚ)*v1.2.2.2.1)⟩,⟨(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v1.2.2.1),(by change z.xr<=0;linear_combination (1:ℚ)*v1.2.2.2.2)⟩⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inr (Or.inl ⟨⟨(by change (-128)+(z.joint)<=0;linear_combination (1:ℚ)*v2.2.1),(by change 2048+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v2.1)⟩,⟨(by change z.cr<=0;linear_combination (1:ℚ)*v2.2.2.2),(by change (-1)*z.x18+(z.x19)<=0;linear_combination (-2:ℚ)*v2.2.2.1)⟩⟩))
  ·rcases v2 with v3|v3
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨(by change (-205)+(z.joint)<=0;linear_combination (1:ℚ)*v3.2),(by change 3072+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v3.1)⟩))))
   ·rcases v3 with v4|v4
    ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by change 4096+((-1)*z.x15+(2*z.x19))<=0;linear_combination (-1:ℚ)*v4.1)))))
    ·exact (Or.inr (Or.inr (Or.inl (by change 5120+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v4))))
theorem w4w (z:Site74) (h:z.x10=z.x11/\(2*z.x8+4*z.x14)<=z.x10\/z.x10=(2*z.x8+4*z.x14)/\z.x11<=z.x10\/z.x11=(2*z.x8+4*z.x14)/\z.x10<=z.x11):x_j z:=by
 rcases h with v1|v1
 ·exact (Or.inl ⟨(by change (-1)*z.x10+(z.x11)<=0;linear_combination (-1:ℚ)*v1.1),(by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (1:ℚ)*v1.2)⟩)
 ·rcases v1 with v2|v2
  ·exact (Or.inl ⟨(by change (-1)*z.x10+(z.x11)<=0;linear_combination (1:ℚ)*v2.2),(by change (-1)*z.x10+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1)⟩)
  ·exact (Or.inr (Or.inr (by change (-1)*z.x11+(4*z.x14+(2*z.x8))<=0;linear_combination (-1:ℚ)*v2.1)))
theorem yIs (z:Site74) (band:Band53 32 ((z.x18-z.x19)/2) (z.x15-2*z.x19) z.joint z.cr z.xr):x_k z:=by
 have h:=band.price32x73 rfl
 rcases h with v1|v1
 ·exact (Or.inr (Or.inr (Or.inr (by change (-7040)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v1))))
 ·rcases v1 with v2|v2
  ·exact (Or.inl (by change 32768+((-1)*z.x15+(2*z.x19))<=0;linear_combination (1:ℚ)*v2))
  ·rcases v2.2 with v3|v3
   ·exact (Or.inr (Or.inl ⟨(by change (-15744)+(z.x15+((-2)*z.x19))<=0;linear_combination (1:ℚ)*v3),(by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*v2.1)⟩))
   ·exact (Or.inr (Or.inr (Or.inl ⟨(by change (-24576)+(128*z.joint+((-65)*z.x15+(130*z.x19)))<=0;linear_combination (1:ℚ)*v3),(by change 20*z.joint+((-11)*z.x15+(22*z.x19))<=0;linear_combination (1:ℚ)*v2.1)⟩)))
end ProximityPrize.SubmissionBinaryLower.uga.Frame
