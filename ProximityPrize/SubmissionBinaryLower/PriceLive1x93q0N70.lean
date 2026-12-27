import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x236
set_option linter.all false
set_option Elab.async false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
private theorem XF {p : Prop} (h : False) : p := False.elim h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f13 → j0
private def qA0:Int:=1573317203
private def qA1:Int:=2095931998
private def qA2:Int:=139567346
private def qA3:Int:=203489416
private def qA4:Int:=674416943
private def qA5:Int:=7353265362
private def qA6:Int:=209351012
private def qA7:Int:=1348833986
private def qA8:Int:=5698783
private def qA9:Int:=22059796086
private def qB0:Int:=691467279
private def qB1:Int:=2074401837
private def qB2:Int:=10406978821
private def qB3:Int:=17096349
private def qB4:Int:=6293268812
private def qB5:Int:=4719951609
private def qB6:Int:=418702038
private def qB7:Int:=1348834086
private def qB8:Int:=10084998224
private def qB9:Int:=13488416163
private def qC0:Int:=3146634406
private def qC1:Int:=6287570828
private def qC2:Int:=4412184209
private def qC3:Int:=4672775271
private def qC4:Int:=4191863996
private def qC5:Int:=1348833886
private def qC6:Int:=2023250829
private def qC7:Int:=29413061448
private def qC8:Int:=31220936463
private def qC9:Int:=558269384
private def qD0:Int:=279134692
private def qD1:Int:=697836730
private def qD2:Int:=406978832
private def qD3:Int:=2765869116
private def qD4:Int:=1405729690
private def qD5:Int:=7866586015
private def qD6:Int:=6682324126
private def qD7:Int:=6287795994
private def qD8:Int:=2162791649
private def qD9:Int:=11397566
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay72PriceProofE3263x48tr7
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[⟨[X1,X45q,X45r],[1,1,1]⟩,⟨[Xhw,X3d,Xl6],[1,1,1]⟩]
private theorem Ke:FQ.allOk 2 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[⟨[Xw,X2m,Xi7,Xhd],[3,1,1,2]⟩,⟨[X1,X2m,X1fa,Xi],[2,1,1,3]⟩]
private theorem Ka:FQ.allOk 3 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[⟨[X1,X8g,X45s,X2h9,Xlj,X2ha],[4,1,3,2,2,1]⟩]
private theorem Kf:FQ.allOk 5 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[⟨[Xw,X7,X1n9,X26k,X45t,X45u,X45v],[4,2,4,-2,2,4,1]⟩]
private theorem Kj:FQ.allOk 6 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[⟨[Xw,X7,X1n9,Xxg,X2hb,X2hc,X2pa,Xyu],[80,24,34,7,-3,3,51,12]⟩,⟨[X1,X1y,X1n9,Xrx,X15w,X1ag,X45w,X1ah],[6,4,2,2,2,3,3,3]⟩,⟨[X1,X1y,Xba,Xoe,X1d0,X45x,X37r,X37s],[10,4,6,2,8,2,10,5]⟩,⟨[X1,X1y,Xba,Xoe,X1d0,X45y,X45z,X37s],[10,4,6,2,8,2,10,5]⟩,⟨[X1,X8g,X37t,X2h9,Xlj,X2h,X1sh,X1xy],[8,3,9,6,6,4,1,3]⟩,⟨[X19j,X37u,Xo,X460,X2hd,X461,Xeo,X462],[2,8,2,5,2,10,6,2]⟩]
private theorem K8:FQ.allOk 7 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[⟨[X1,X37v,X26l,Xz3,X463,X464,X10v,X465,X37r],[12,6,8,6,2,4,9,9,16]⟩,⟨[X1,X37v,X26l,X466,X2fv,X467,X468,X469,X46a],[2,2,4,-2,3,3,2,4,1]⟩,⟨[X1,Xba,Xe6,X37w,X46b,X1d0,X17,X46c,X46d],[5,5,1,1,3,6,1,6,3]⟩,⟨[X1,X8g,X37t,X2h9,X2h,X46e,X1sh,X37x,X186],[8,6,12,12,4,3,4,6,6]⟩,⟨[Xw,Xi3,Xn6,Xvc,X1d0,X4b,Xx9,X46f,X46g],[11,8,8,2,24,5,5,18,8]⟩,⟨[Xw,Xgc,X26l,Xuh,Xw8,X4b,Xx9,X46h,X46i],[29,10,12,-10,2,5,5,10,18]⟩,⟨[Xw,Xgc,X26l,Xuh,Xw8,X4b,Xx9,X2he,X46j],[11,10,12,-10,2,5,5,10,18]⟩]
private theorem K7:FQ.allOk 8 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[⟨[Xw,X7,X22,X1f,Xg,Xd6,X1n3,Xhl,X1n4,X46k],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[X1,Xi3,Xqv,X1c9,X26m,X26n,X46l,X1n5,Xw0,X37y],[5,1,5,1,1,6,3,6,1,3]⟩,⟨[X1,Xi3,Xqv,X1c9,X26m,X26n,X46m,X46n,X46o,X37y],[5,1,5,1,1,6,3,6,1,3]⟩,⟨[X1,X7,Xpq,X1ri,X37z,X26n,X1bl,X380,X2hf,Xo],[7,1,1,3,2,4,2,1,5,3]⟩,⟨[Xp5,Xx5,Xzb,X46p,X4b,X46q,X181,X381,X382,X2h],[6,-6,12,36,8,27,8,54,6,44]⟩,⟨[Xw,Xgc,Xn6,Xvc,X1d0,X4b,X46r,Xx9,X2he,X381],[22,2,-2,4,12,10,9,10,2,18]⟩]
private theorem K9:FQ.allOk 9 C6=true:=by decide +kernel
@[reducible] private noncomputable def C7:List FQ.C:=[⟨[Xw,X7,X22,X1f,X4f,X46s,X46t,X46u,X2d,X46v,X46w,X46x],[10,20,6,2,2,6,12,-6,9,9,10,2]⟩]
private theorem Kk:FQ.allOk 11 C7=true:=by decide +kernel
@[reducible] private noncomputable def C8:List FQ.C:=[⟨[X1a0,X3,X1,X5,X7,Xe,X4,Xk,X1z,X20,Xf,Xi8,X2e,X2d],[4,qB4,7592735492,7592739492,1928466662,2765870710,qC9,qD3,797,22794335,25241460652,22794335,-9519685388,qC7]⟩,⟨[X1a0,X3,X1,X5,X7,Xe,X4,X8,Xk,X1z,Xm,X2e,X4b],[2,qC0,16439892407,3796369746,964233331,1382935355,qD0,14706530724,26624395210,qD9,12620730326,-4759842694,12643524661]⟩,⟨[X1a0,X3,X5,Xe,X4,X8,Xk,X20,Xl,Xf,X4i,Xp7,X92,Xvi],[1,qA0,13821344326,qA6,qA2,qA5,qB0,qA8,2379921347,8696364086,3349853461,qA8,4283804003,4765920270]⟩,⟨[X1a0,X3,Xc,X1,X7,Xe,X4,X8,Xk,X20,Xl,X2e,Xp7,X9y],[3,qB5,5711648577,12615030137,7762413544,8390466580,qB6,qA9,qB1,qB3,6903382169,5475266705,qB3,6316064743]⟩,⟨[X1a0,X3,X1,X7,Xe,X4,X8,Xk,X20,Xf,Xi8,X2e,Xe8,Xlu],[8,12586537624,7592731492,60563578,1735371674,1116538768,58826122896,5531738232,1943773543,50482921304,9536513035,-19039370776,7592739492,1898183279]⟩,⟨[X1a0,X3,Xc,X1,X5,X7,Xe,X4,X8,Xk,Xf,X2e,Xgw],[1,qA0,22794335,1898183873,1898184873,493513833,702864845,qA2,qA5,qB0,qC1,-2357127012,qA8]⟩,⟨[X1a0,X3,X7,Xe,X4,X8,Xk,X20,Xf,Xi8,X2e,Xe8,Xwh,Xlu],[496,780365332688,22736770566,126574872518,54039940632,3647219619552,342967770384,186950360221,3091977463388,657700208725,-838768070972,1078168367864,7592731492,184123763853]⟩,⟨[X1a0,X3,Xc,X1,X7,Xe,X4,X8,Xk,Xf,Xi8,X2e,Xe8,Xgw],[2,qC0,1943773543,1898182873,987027666,qD4,qD0,14706530724,1382934558,10676956783,1898184873,-2816069151,1898184873,qD9]⟩,⟨[X1a0,X3,X5,X7,Xe,X4,X8,Xk,X20,Xl,Xf,X2e,Xe8,Xvk],[47,73945908541,174900732793,60623126069,70462623633,2763299110,345603472014,32498962113,267842801,47186696640,239909550641,20748631751,132604972519,1898183076]⟩,⟨[X1a0,X3,X9,X5,X7,Xe,X4,X8,X8j,Xk,X20,Xf,Xi8,X383],[1,qA0,220719852,2604485849,570403889,779754901,95423535,qA5,44143811,qB0,qA8,6486941204,49842594,1278248694]⟩,⟨[X1a0,X3,Xc,X1,X7,Xe,X4,X8,Xk,X1z,Xl,X2i,X384],[3,qB5,12050508452,6287567828,7768112327,8396165363,qB6,qA9,qB1,qB3,6880587037,qC1,5895665724]⟩]
private theorem K6:FQ.allOk 13 C8=true:=by decide +kernel
@[reducible] private noncomputable def C9:List FQ.C:=[⟨[Xig,X3,X9,X1,Xg,X7,Xe,X4,X8,Xk,X1z,Xn4,X16,Xi],[1,qA0,qC2,1898183873,1178563506,1672077339,1881428351,qA2,qA5,qB0,qA8,200,2751880310,5962702759]⟩,⟨[Xig,X3,X1,X6,X4,X8,Xk,X1z,Xn4,Xh,X186,X1j,X15x,Xel],[1,qA0,14497182433,qA6,qA2,qA5,qB0,qA8,200,qC2,5503760620,9076231954,3930443816,4633308661]⟩,⟨[Xig,X3,X1,X7,Xe,X4,X8,Xk,Xr,X1z,Xn4,Xh,X16,Xyh],[1,qA0,8667495094,493513833,702864845,qA2,qA5,6956239853,6264772574,qA8,200,qC2,3930443816,2357127012]⟩,⟨[Xig,Xc,X5,X6,Xk,X1z,X11t,Xn4,Xh,X1p,Xu,X180,Xnb,X2d,Xsz],[1,19048257928,56788432578,qA6,2087140739,qA8,qA0,177643943,5987371169,qD1,16072369393,18170907698,qC3,4841053134,qA2]⟩,⟨[Xig,Xc,X5,Xd,X6,X8,Xk,X1z,X11t,X1p,Xu,X180,Xnb,Xll,Xp8],[2,15463839583,62368247687,6671183190,418702024,14706530724,1382934558,qD9,qC0,1573317403,20624063220,24643495887,6554203622,177643943,qA2]⟩,⟨[Xig,X3,Xd,X6,Xr,X20,X64,X1p,Xiw,X2d,Xsz,Xdn,X124,Xzj,Xnb],[1,qA0,5981672386,qA6,7506743777,qA8,5355556870,16770206123,12118184566,9637995392,qA2,4796942258,10465577809,8378437070,qC3]⟩,⟨[Xig,X3,X9,X1,X5,X7,Xe,X4,X6z,X20,Xn4,X1p,X2d,Xdn,Xui],[5,qD5,22060921045,3203348537,3231847452,15042710821,16089465881,qD1,6316064743,28493915,12575142656,-6287570828,47969092122,11202765312,qD6]⟩,⟨[Xig,X3,X9,X1,X7,Xe,X4,Xr,Xeh,Xn4,X1p,X2d,Xdn,Xgw,Xui],[5,qD5,22060921045,3203348537,15042710821,16089465881,qD1,3084217291,qC1,12575142656,-6287570828,40037103653,3270776843,6316064743,qD6]⟩,⟨[Xig,X3,X9,X6,Xr,X20,Xh,X1p,X6f,Xiw,X2d,Xsz,Xdn,Xyd,Xnb],[1,qA0,6681210180,qA6,7506743777,qA8,5981672386,703535513,3213334122,14260407314,9637995392,qA2,4796942258,1126193383,qC3]⟩,⟨[Xig,X3,X9,X1,X6,Xr,X20,X1p,Xiw,X2d,Xsz,Xdn,X385,X2hg,Xui],[4,qB4,20440083756,40339992896,837404048,53953664652,4197076610,6988423530,13976846260,50515326340,qC9,31151113804,60092400962,4174281478,11355099397]⟩,⟨[Xig,X3,X9,X1,X7,Xe,Xr,X20,X1p,Xiw,X2d,Xsz,Xdn,X385,Xui],[2,qC0,10220041878,8065854038,3755579454,4174281478,10279706414,qD9,1407071026,2814141652,16909100214,qD0,7226993946,19610496786,4633979329]⟩,⟨[Xig,X3,X9,X6,Xr,X20,Xh,X1p,X6f,Xiw,X2d,Xsz,Xdn,X386,Xnb],[1,qA0,6681210180,qA6,7506743777,qA8,5981672386,703535513,3213334122,14260407314,9637995392,qA2,4796942258,1126193383,qC3]⟩,⟨[Xig,X3,X9,X1,X6,Xr,X20,X1p,Xiw,X2d,Xsz,Xdn,X387,X2hh,X2hi],[1,qA0,5110020939,qB8,qA6,qB9,6726818851,7424655581,14849310962,12628831585,qA2,7787778451,9345550542,11355099397,6721120068]⟩,⟨[Xig,X3,X9,X1,Xe,Xr,X20,X1p,Xiw,X2d,Xsz,Xdn,X387,X388,Xui],[2,qC0,10220041878,19332592400,418702024,25302024230,qD9,1407071026,2814141652,24420259122,qD0,14738152854,27121655694,3755579454,4633979329]⟩,⟨[Xig,X3,X9,X1,X6,Xr,X1p,Xiw,X2d,Xsz,Xdn,X2hh,X388,X389,Xnb],[1,qA0,5110020939,qB8,qA6,qB9,qD1,1395673260,12628831585,qA2,7787778451,13973831088,16072369393,qA8,qC3]⟩,⟨[Xig,X3,X5,X7,Xe,X20,Xh,X1p,X6f,Xiw,X2d,Xdn,X46y,X80,X46z],[12,18879806436,225313025866,72000261001,74512473145,68385396,89124127242,8442426156,13901937987,72492601860,94062796170,12522844434,63368722264,1674808152,36878339786]⟩]
private theorem K3:FQ.allOk 14 C9=true:=by decide +kernel
@[reducible] private noncomputable def Ca:List FQ.C:=[⟨[Xig,X3,X9,X1,X7,Xe,Xr,X20,X1p,X6f,Xiw,X2d,Xdn,X80,X470],[4,qB4,29708042414,33660679850,2877179579,3714583627,39095330144,22795132,2814142052,4633979329,24164200620,50901930462,23721946550,qC9,29953034914]⟩,⟨[Xig,X3,X9,X5,X7,Xe,X4,Xk,X1z,Xn4,Xh,X9a,X1p,X52,Xui],[5,qD5,25264269582,5000,21330281649,9801895053,qD1,76989990015,28493915,12575142656,3084222291,qC1,-6287570828,36766326810,qD6]⟩,⟨[Xig,X3,X1,X6,Xk,X20,Xh,X64,X1p,Xu,X6f,Xiw,Xsz,X52,Xnb],[12,18879806436,62155428032,2512212144,141230964084,68385396,133935496664,8561119014,34125783198,6981374323,32027063191,162115340704,1674808152,58092637608,56073303252]⟩,⟨[Xig,X3,X5,X0,X7,Xe,X4,Xk,X2,X1z,Xn4,Xh,X7k,X1p,X38a],[1,qA0,10532479306,2099656485,4692826803,4902177815,qA2,15397998003,qA5,qA8,4199313170,qC2,4210711597,-2099656485,3020749464]⟩,⟨[Xig,X3,X1,X7,Xe,X4,Xk,X2,X6z,X1z,Xn4,Xh,X1p,X38b,X38c],[1,qA0,12632136291,482114706,691465718,qA2,34329105249,qA5,6310369082,qA8,12620738364,qC2,-6310369082,12632137291,1189962633]⟩,⟨[Xig,X3,X5,Xd,X7,Xe,X4,Xk,X2,X1z,Xn4,X9a,X1p,Xui,X32],[5,qD5,5000,3084222291,21330281649,9801895053,qD1,76989990015,36766326810,28493915,12575142656,qC1,-6287570828,qD6,28348491873]⟩,⟨[Xig,X3,X9,X1,X6,X4,X8,Xk,X1z,X1p,Xiw,Xt4,X1ou,Xi,Xui],[4,qB4,17648736836,40339992896,837404048,qC9,qC7,qD3,22795132,qD4,2811458580,qD4,32178931762,53953664652,8563752477]⟩,⟨[Xig,X3,X9,X1,X6,Xk,X1z,X1p,Xzl,Xiw,Xt4,Xi,Xnb,X2d,Xsz],[1,qA0,35156221420,qB8,qA6,2087140739,qA8,16770206123,30046200481,33540412046,16072369393,qB9,qC3,4841053134,qA2]⟩,⟨[Xig,X3,X5,X6,X8,Xk,X1z,Xh,X1p,Xzl,Xiw,Xt4,Xnb,Xp8,X471],[1,qA0,618746200207,qA6,qA5,qB0,qA8,632234616370,620129131643,627822432161,1240258263086,467195890073,307747911491,15293324157,30447080968]⟩,⟨[Xig,X3,X9,X1,X6,X8,Xk,X1z,X1p,Xzl,Xiw,Xi,Xnb,Xkc,X472],[2,qC0,7418638728,20169996448,418702024,14706530724,1382934558,qD9,8396165363,6990435673,16792330326,26976832326,3762856702,8396165363,qD0]⟩,⟨[Xig,X3,X1,X6,X4,X8,Xk,X1z,Xh,X1p,Xiw,Xt4,X1ou,X1j,Xui],[4,qB4,57988729732,837404048,qC9,qC7,qD3,22795132,17648736836,qD4,2811458580,qD4,32178931762,36304927816,8563752477]⟩,⟨[Xig,X3,X1,X6,X8,X8j,Xk,X1z,Xh,X1p,Xzl,Xiw,Xt4,X1j,Xnb],[1,qA0,29190974854,qA6,qA5,qA2,qB0,qA8,23432564356,10070973515,18880812801,20141946830,9931406169,-9944148193,2439697735]⟩,⟨[Xig,X3,X5,X7,Xe,X4,X8,Xk,Xn4,Xh,X1p,Xry,Xgu,Xui,X26o],[4,qB4,12654936045,14560595615,15397999663,qC9,qC7,qD3,25218675874,5016602045,-12609337537,12609337537,22795132,7872286259,12632134791]⟩,⟨[Xig,X3,X9,X1,X7,Xe,X4,X8,Xk,X20,Xh,X1p,Xiw,X1wf,Xlu],[1,qA0,5131805576,10612766942,1672077339,1881428351,qA2,qA5,qB0,2751880310,5962702759,2751880310,5503760420,qD6,2746181527]⟩,⟨[Xig,X3,X9,X1,X7,Xe,X4,X8,Xk,Xn4,Xh,Xui,X1wf,Xgw],[3,qB5,12643536418,12575138656,7768112327,8396165363,qB6,qA9,qB1,600,6880587037,2751880310,qC1,qB3]⟩,⟨[Xig,X3,X1,X6,X8,Xk,X1p,Xiw,Xry,Xll,Xvl,Xgu,Xnb,Xkc,Xi],[3,qB5,17699411758,628053036,qA9,qB1,14681724048,29363447496,6292598943,1881420058,209351019,qB3,9831305433,16999392743,38583828431]⟩]
private theorem K4:FQ.allOk 14 Ca=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[⟨[Xig,X3,X1,X6,X8,Xk,Xh,X1p,Xiw,Xry,Xll,Xvl,Xgu,Xnb,X34],[4,qB4,36460491821,837404048,qC7,qD3,38583828431,19575632064,39151263328,8390131924,25174417068,qD0,22795132,13108407244,9804580847]⟩,⟨[Xig,X3,X9,X5,X6,X8,Xk,Xh,X1p,Xiw,Xry,Xll,Xgu,Xnb,Xqp],[3,qB5,51446886021,28211101080,628053036,qA9,qB1,38630149088,20264417888,40528835176,11875292783,30046200481,qB3,14018325813,qB6]⟩,⟨[Xig,X3,Xc,X5,X7,Xe,X4,X8,X8j,Xk,X20,Xn4,X1p,X15i,Xui],[7,11013220421,60395440923,64877747122,49808463502,51273920586,659657646,51472857534,317313776,4840270953,39891481,90883635048,-45441816824,45799022081,36834667025]⟩,⟨[Xig,X3,X1,X6,X8,Xk,X1p,Xiw,Xry,Xax,Xi,Xgu,Xnb,Xkc,Xll],[3,qB5,17699411758,628053036,qA9,qB1,14681724048,29363447496,6292598943,209351019,38583828431,qB3,9831305433,16999392743,6068440438]⟩,⟨[Xig,X3,X8,Xk,X64,X6f,Xiw,Xax,Xi,Xgu,Xnb,X2m,X25,X124,X1iv],[25,39332930075,183831634050,17286681975,35361052149,62915928715,110219501264,1744591825,372102240575,142469575,81927545275,5233775300,166793252772,201713841804,88637238197]⟩,⟨[Xig,X3,X1,X6,X8,Xk,X20,X1p,X6f,Xiw,Xax,Xi,X1wg,X32,X38d],[5,qD5,16121554050,1046755060,36766326810,3457336395,28493915,-3460689735,6721120068,19963099802,348918365,74420448115,32771018110,10853475654,10692950927]⟩,⟨[Xig,X3,X1,X6,X8,Xk,X20,X1p,Xiw,Xax,Xi,Xnb,X38e,X32,X386],[1,qA0,9945430878,qA6,qA5,qB0,13281022473,12583185743,25166371286,69783673,14884089623,3277101811,13275323690,24688670470,23067833181]⟩,⟨[Xig,X3,X6,X8,X8j,Xk,Xeh,Xn4,X1p,Xi,X2hj,X1wg,X32,X38f,X38g],[31,48772833293,6489881372,227951226222,qB8,21435485649,131928756520,243687522792,-121843758296,418140901053,132105418793,197328543554,146862708703,5758410498,305816319683]⟩,⟨[Xig,X3,X6,X8,X8j,Xk,X20,X1p,Xiw,Xi,Xnb,X32,X38f,X1wf,X38h],[31,48772833293,6489881372,227951226222,qB8,21435485649,371216106717,381301104941,762602203682,418140901053,98664271777,847336115494,5758410498,700473406791,371039444444]⟩,⟨[Xig,X3,X8,X8j,Xk,Xeh,X1p,X6f,Xiw,Xi,Xnb,X32,X38i,X2m,X25],[1,qA0,qA5,qA2,qB0,557934276,-418366930,2097868089,7554738296,qB9,2439697735,8747487733,563633059,qA6,4521578935]⟩,⟨[Xig,X3,X1,X6,X8,Xk,Xn4,Xi,X2hj,X1wg,X32,X38j,X473,X38g],[1,qA0,qB8,qA6,qA5,qB0,200,qB9,qA8,3762856702,qC2,qA2,3930443816,4633308661]⟩,⟨[Xig,X3,X1,X6,X8,Xk,X20,X1p,X6f,Xiw,Xi,Xnb,X32,X38j,X1wf],[1,qA0,1694531644,qA6,qA5,qB0,qA8,qA8,1678093316,6723770630,qB9,1881428351,8754996878,qA2,986626037]⟩,⟨[Xig,X3,X9,X6,X8,Xk,X20,Xh,X64,X1p,X6f,Xiw,Xi,Xnb,Xqp],[3,qB5,21400685540,628053036,qA9,qB1,qB3,26737759956,5630966915,19003507284,6261422217,40528835176,13727488533,14018325813,qB6]⟩,⟨[Xig,X9,X1,X7,Xe,X4,X8,Xk,X1z,Xh,X64,X9a,X1p,X2hk,Xke],[3,457451672,20046969378,6784077276,3876439794,qB6,qA9,qB1,qB3,17888108277,3341162063,1767845259,8255640930,-1573318601,-4719951609]⟩,⟨[Xig,X9,X1,X7,Xe,X4,X8,Xk,X1z,Xh,X64,X9a,X1p,X38k,Xfk],[3,457451672,20046969378,6784077276,3876439794,qB6,qA9,qB1,qB3,17888108277,3341162063,1767845259,8255640930,-1398,qA0]⟩,⟨[Xig,X9,X1,X7,Xe,X4,X8,Xk,X1z,X11t,Xh,X64,X1p,Xu,X13w],[3,11064523226,9439897824,5016232017,5644285053,qB6,qA9,qB1,qB3,3146633008,3745346205,1573316804,4719950412,3535690518,1573318601]⟩]
private theorem K1:FQ.allOk 14 Cb=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE3263x48tr7:EvenRules53 32 ⟨10294349236,10084998224,-13488416163,3762856702,3930443816,-6310365163,-4633308661,5698783,1573317203,10722549372,139567346,7341867796,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.pay.pos
  have t:=h.pay.pole.1
  have x:=h.q.hi
  have d:=h.q.hv.1
  have u1:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with l|l|l;rcases h.zeros60 with ⟨y,m⟩|⟨y,m⟩|⟨y,m,u0,o⟩|⟨y,m,u0,o⟩|⟨y,m,u0,o⟩|⟨y,m,u0,o⟩|⟨y,m,u0,o⟩;exact j0 K6 0 ζ n x d h.b0 h.so s un yn ay erz az l y;rcases step53 w 0 with j|j;exact j0 K6 1 ζ n x d h.b0 h.so s t un yn ezr l j;rcases splitGap53 h.q.hp (by decide) 0 with u2|u2;exact j0 K6 2 ζ n d h.so s t un ay ez erz kz m j u2;exact j0 K6 3 ζ n u1 x h.b0 h.so s t un ay ez l m u2;rcases splitGap53 (remAeps73 a) (by decide) 1 with j|j;exact j0 K6 4 ζ n x h.b0 h.so s t un ay erz az l m j;exact j0 K6 5 ζ n u1 x d h.b0 h.so s t un erz l j;rcases splitGap53 (remAeps73 a) (by decide) 1 with j|j;exact j0 K6 4 ζ n x h.b0 h.so s t un ay erz az l m j;exact j0 K6 5 ζ n u1 x d h.b0 h.so s t un erz l j;rcases splitGap53 (remAeps73 a) (by decide) 1 with j|j;exact j0 K6 4 ζ n x h.b0 h.so s t un ay erz az l m j;exact j0 K6 5 ζ n u1 x d h.b0 h.so s t un erz l j;rcases splitGap53 (remAeps73 a) (by decide) 1 with j|j;exact j0 K6 6 ζ n h.b0 h.so s t un ay erz az l m o j;exact j0 K6 7 ζ n u1 x h.b0 h.so s t un erz az l m j;exact j0 K6 8 ζ n d h.b0 h.so s t un ay ez erz l m o;exact j0 K6 9 ζ n h.q.he.1 d h.b0 h.so s t h.pay.floor un ay erz az l;exact j0 K6 10 ζ n u1 x h.b0 h.so s t un yn ez kwz l
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine LB fun ζ=>?_
  rcases step53 k 2 with j|j;rcases h.vCases with l|⟨l,t,m,n,x,y⟩;exact q0 K3 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.pay.pos s un yn hg hw l;exact q0 K3 1 ζ h.q.hc h.q.hi h.bi h.pay.pos s un yn hg ie j l m n;exact q0 K3 2 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos s un uv yn hg ie hw j
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have t:=h.q.hc
  have u2:=h.q.hi
  have u4:=h.pay.pole.1
  have u5:=h.q.he.1
  have u7:=h.q.hv.1
  have u8:=high.w5
  have v1:=h.q.he.2
  have v2:=h.pay.pos
  have v9:=h.q.hp
  have y0:=h.q.hv.2
  have y6:=high.w2
  have y7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases splitGap53 v9 (by decide) 10 with v0|v0
  ·rcases splitMultiple53 hb0 (by decide) 2 with m|m;exact FQ.f9 K9 0 v1 u7 y0 h.q.ha h.b0 h.so hg j v0 m;rcases h.mains60 high.toHigh53 with ⟨x,u0⟩|⟨x,u0,v4,v3⟩|⟨x,u0,v4,v3⟩|⟨x,u0,v4,v3,w3⟩|⟨x,u0,v4,v3,w3⟩;exact q0 K3 3 ζ v1 u7 h.bi un yn cm hg ie j y6 v0 m x u0;exact q0 K3 4 ζ v1 u7 y0 h.bi u4 un yn cm j y6 v0 m v4 v3;exact FQ.f7 K8 0 v1 h.q.ha hg lm j y6 v0 u0;exact FQ.f7 K8 1 u7 y0 hg ie lm j v0 u0;exact FQ.f7 K8 1 u7 y0 hg ie lm j v0 u0
  ·rcases h.bucket hg with m|⟨m,y3⟩|⟨m,y3⟩|⟨m,y3⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨x,u0⟩|x|⟨x,u0,v4,v3⟩|⟨x,u0,v4,v3⟩
    ·rcases splitGap53 h.modT (by decide) 0 with l|l;rcases splitGap53 v9 (by decide) 11 with y|y;rcases step53 r 22 with n|n;exact FQ.f8 K7 0 u7 av hg ie lm v0 x l n;rcases splitMultiple53 hb0 (by decide) 2 with s|s;exact FQ.f11 Kk 0 v1 u7 y0 h.b0 h.so av hg j x l y s;exact q0 K3 5 ζ t y0 h.bi uv ay lm j m x u0 l y n s;rcases step53 k 22 with n|n;rcases splitGap53 (remAeps73 a) (by decide) 1 with s|s;rcases splitMultiple53 hb0 (by decide) 2 with u1|u1;exact q0 K3 6 ζ t u5 u2 u7 h.b0 h.so v2 av ay hg j x l u1;exact FQ.f9 K9 1 u7 ay ie j u8 m y n s u1;rcases splitMultiple53 hb0 (by decide) 2 with u1|u1;exact q0 K3 7 ζ t u5 u2 h.b0 h.so v2 uv ya hg j x l s u1;exact FQ.f7 K8 2 u7 y0 ie u8 m y n u1;rcases splitGap53 v9 (by decide) 12 with s|s;rcases splitMultiple53 hb0 (by decide) 2 with u1|u1;exact FQ.f6 Kj 0 v1 h.q.ha hg j n s u1;exact q0 K3 8 ζ t u5 h.bi uv ay ie j u8 m x u0 l y u1;rcases step53 k 23 with u1|u1;rcases h.cash67 with u9|⟨u9,w7⟩;exact FQ.f1 Y2c 0 x u9;rcases splitGap53 (remAeps73 a) (by decide) 3 with u3|u3;rcases splitMultiple53 hb0 (by decide) 2 with o|o;exact q0 K3 9 ζ t u5 u2 h.bi uv ay j m x u0 l n u3 o;exact FQ.f9 K9 2 u7 ay ie j u8 m s u1 u3 o;rcases splitMultiple53 hb0 (by decide) 2 with o|o;exact q0 K3 10 ζ t u5 u2 h.b0 h.so uv ay j m x u0 l n o;exact FQ.f7 K8 3 u7 y0 ie u8 m s u1 o;rcases step53 r 27 with u9|u9;rcases splitGap53 v9 (by decide) 13 with u3|u3;rcases splitMultiple53 hb0 (by decide) 2 with o|o;exact FQ.f8 K7 1 u7 av hg j x l u1 u9 o;exact q0 K3 11 ζ t u5 h.bi uv ay ie j u8 m x u0 l s o;exact FQ.f2 Ke 0 u5 u9 u3;rcases step53 w 48 with u3|u3;rcases splitGap53 (remAeps73 a) (by decide) 5 with o|o;exact q0 K3 12 ζ t u5 u2 h.bi uv ay j m x u0 l u1 u9 o;rcases splitMultiple53 hb0 (by decide) 2 with u6|u6;exact q0 K3 13 ζ t u5 u2 h.so uv ay j m x u0 l u1 u3 u6;exact q0 K3 14 ζ t u5 u2 h.bi uv j m x u0 l u9 u3 o u6;rcases h.cash67 with o|⟨o,w1⟩;exact FQ.f1 Y2c 0 x o;rcases step53 k 24 with u6|u6;exact q0 K3 15 ζ t u7 h.b0 h.so ay ie j u8 m x l u3 w1 u6;exact q0 K4 0 ζ t u5 u2 h.b0 h.so uv ay j u8 m x l w1 u6;rcases splitMultiple53 hb0 (by decide) 2 with y|y;exact q0 K4 1 ζ t u5 u7 h.b0 h.so v2 un yn hg ie la j l y;exact q0 K4 2 ζ t u2 h.bi un ay ie lm j y6 u8 m u0 l y
    ·rcases step53 k 21 with l|l;rcases splitMultiple53 hb0 (by decide) 2 with y|y;rcases step53 w 38 with n|n;rcases splitMultiple53 hb0 (by decide) 1 with s|s;exact q0 K4 3 ζ t u7 h.q.ha h.b0 h.so v2 un ut yn hg ie hw j s;exact q0 K4 4 ζ t u2 h.b0 h.so v2 un ut av yn hg ie j n s;rcases step53 e 0 with s|s;exact FQ.f9 K9 3 u7 h.b0 h.so ie j m x y n s;exact q0 K4 5 ζ t u7 y0 h.b0 h.so v2 un ut yn hg la j y s;exact FQ.f8 K7 2 u7 ie j u8 v0 m x l y;rcases h.vCases with y|⟨y,w8,w9,k0,k1,k2⟩;rcases splitMultiple53 hb0 (by decide) 2 with n|n;exact q0 K4 6 ζ t u5 u2 h.bi v2 u4 un yn j m x l y n;rcases h.mains60 high.toHigh53 with ⟨s,d⟩|⟨s,d,v8,v5⟩|⟨s,d,v8,v5⟩|⟨s,d,v8,v5,y5⟩|⟨s,d,v8,v5,y5⟩;exact q0 K4 7 ζ t u5 u2 h.bi un yn j v0 m x y n s d;rcases step53 p 79 with u1|u1;exact q0 K4 8 ζ t u7 h.bi u4 un yn ie j v0 m x n v5 u1;exact q0 K4 9 ζ t u5 u2 h.bi u4 un yn j v0 m y n d u1;exact FQ.f7 K8 4 u2 j v0 m x y d v8;exact FQ.f5 Kf 0 u5 j v0 m x d;exact FQ.f5 Kf 0 u5 j v0 m x d;rcases splitMultiple53 hb0 (by decide) 2 with n|n;exact q0 K4 10 ζ t u2 h.bi v2 u4 un yn ie j m x l y n;exact q0 K4 11 ζ t u2 h.bi u4 y7 un yn ie j v0 m x y n
    ·rcases splitGap53 (remAeps73 a) (by decide) 0 with l|l;exact FQ.f2 Ke 1 ay u0 l;rcases splitMultiple53 hb0 (by decide) 2 with y|y;rcases splitGap53 v9 (by decide) 13 with n|n;exact q0 K4 12 ζ t u7 h.b0 h.so v2 u4 un hg ie j u0 l y n;rcases splitGap53 (remAeps73 a) (by decide) 1 with s|s;exact q0 K4 13 ζ t u5 u2 h.b0 h.so v2 u4 un ay ie j m n s;exact q0 K4 14 ζ t u5 u2 h.b0 h.so v2 u4 un hg ie y n s;rcases h.mains60 high.toHigh53 with ⟨n,y2⟩|⟨n,y2,y8,y4⟩|⟨n,y2,y8,y4⟩|⟨n,y2,y8,y4,w4⟩|⟨n,y2,y8,y4,w4⟩;exact FQ.f1 Y2c 1 x n;rcases h.vCases with s|⟨s,d,v8,v5,y5,k3⟩;exact q0 K4 15 ζ t u2 h.bi u4 un j m u0 v4 v3 l y y2 s;exact FQ.f1 Y2c 2 u0 d;exact q0 K1 0 ζ t u2 h.bi u4 un ie j m u0 v4 v3 l y y2;exact q0 K1 1 ζ t u5 u7 h.bi u4 un ie j m u0 v4 l y y4;exact q0 K1 1 ζ t u5 u7 h.bi u4 un ie j m u0 v4 l y y4
    ·rcases h.vCases with l|⟨l,w6,k4,k5,k6,k7⟩;rcases splitGap53 (remAeps73 a) (by decide) 0 with y|y;exact FQ.f2 Ke 1 ay u0 y;rcases splitMultiple53 hb0 (by decide) 2 with n|n;exact q0 K1 2 ζ t v1 u7 h.b0 h.so v2 u4 y7 un ay hg j v4 n;rcases h.mains60 high.toHigh53 with ⟨s,d⟩|⟨s,d,v8,v5⟩|⟨s,d,v8,v5⟩|⟨s,d,v8,v5,y5⟩|⟨s,d,v8,v5,y5⟩;exact FQ.f1 Y2c 1 x s;exact q0 K1 3 ζ t u2 h.bi u4 un j m u0 v3 l y n d v8;rcases splitGap53 (remAeps73 a) (by decide) 4 with u1|u1;rcases step53 k 27 with u9|u9;rcases splitGap53 (remAeps73 a) (by decide) 3 with u3|u3;rcases step53 b 0 with o|o;rcases step53 i 0 with u6|u6;rcases splitGap53 v9 (by decide) 11 with v6|v6;rcases step53 a 2 with v7|v7;exact FQ.f8 K7 3 u2 j v0 m l n d u9 v7;exact q0 K1 4 ζ t u4 un lm u8 m v3 l y n o u6 v6 v7;exact FQ.f7 K8 5 u8 m l n d u9 u6 v6;exact FQ.f3 Ka 0 v1 l d u6;exact FQ.f4 Yc 0 v1 h.bi l d o;rcases step53 b 0 with o|o;rcases step53 i 0 with u6|u6;exact FQ.f9 K9 4 ya j u8 m l n d u9 u3 u6;exact FQ.f3 Ka 0 v1 l d u6;exact FQ.f4 Yc 0 v1 h.bi l d o;rcases step53 e 0 with u3|u3;exact FQ.f3 Ka 1 u2 l d u3;rcases splitGap53 v9 (by decide) 12 with o|o;exact q0 K1 5 ζ t u2 h.bi u4 un ay j u8 m v3 l u9 u3 o;exact q0 K1 6 ζ t u2 h.bi u4 un ay j m v3 l n u1 u3 o;rcases step53 k 27 with u9|u9;exact FQ.f9 K9 5 v1 ya j u8 m l n d u1 u9;rcases step53 e 0 with u3|u3;exact FQ.f3 Ka 1 u2 l d u3;rcases step53 p 12 with o|o;rcases step53 w 47 with u6|u6;exact q0 K1 7 ζ t h.bi u4 y7 un ya hg j l u1 u9 u3 o u6;rcases splitGap53 (remAeps73 a) (by decide) 5 with v6|v6;exact FQ.f8 K7 4 v1 ay j u8 m l d u6 v6;rcases splitGap53 v9 (by decide) 13 with v7|v7;exact FQ.f8 K7 5 v1 ya hg j u8 l d v6 v7;rcases splitGap53 (remAeps73 a) (by decide) 6 with y1|y1;exact q0 K1 8 ζ t h.bi u4 y7 un ay j m l n u3 o v7 y1;rcases step53 b 0 with y9|y9;rcases step53 i 0 with w0|w0;exact q0 K1 9 ζ t u4 y7 un ya j u8 m l n u3 y1 y9 w0;exact FQ.f3 Ka 0 v1 l d w0;exact FQ.f4 Yc 0 v1 h.bi l d y9;rcases step53 r 26 with u6|u6;exact FQ.f8 K7 6 v1 ya hg j u8 l d u1 u6;rcases step53 w 47 with v6|v6;exact q0 K1 10 ζ t u2 h.bi u4 un hg l u1 u9 u3 o u6 v6;rcases splitGap53 (remAeps73 a) (by decide) 5 with v7|v7;exact FQ.f8 K7 4 v1 ay j u8 m l d v6 v7;rcases splitGap53 v9 (by decide) 13 with y1|y1;exact FQ.f8 K7 5 v1 ya hg j u8 l d v7 y1;exact q0 K1 11 ζ t u2 h.bi u4 un ay j u8 m l n u3 o y1;exact q0 K1 12 ζ t u5 h.bi u4 un ay ie lm j u8 m l n v5;exact q0 K1 12 ζ t u5 h.bi u4 un ay ie lm j u8 m l n v5;exact FQ.f1 Y2c 2 u0 w6
   ·exact q0 K1 13 ζ u5 u2 h.b0 h.so v2 u4 un yn ie lm la j m y3
   ·exact q0 K1 14 ζ u5 u2 h.b0 h.so v2 u4 un yn ie lm la j m y3
   ·exact q0 K1 15 ζ u5 u2 h.b0 h.so v2 u4 un yn cm ie lm j y6 y3
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE3263x48tr7

section ProofsLocalPay71PriceProofE3263x90p0r1
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cc:List FQ.C:=[⟨[X3d,X187],[1,1]⟩,⟨[X3d,X25],[1,1]⟩,⟨[X25,X3d],[1,1]⟩]
private theorem Kc:FQ.allOk 1 Cc=true:=by decide +kernel
@[reducible] private noncomputable def Cd:List FQ.C:=[⟨[Xw,X1ni,X1nj,X1nk,X1wh],[1,2,2,1,1]⟩,⟨[X6p,X474,X1v7,X37u,Xj8,X475],[1,1,1,2,1,1]⟩]
private theorem Kd:FQ.allOk 5 Cd=true:=by decide +kernel
@[reducible] private noncomputable def Ce:List FQ.C:=[⟨[X1,X7,Xpq,X1ri,X2hf,X2hl,Xo],[7,1,1,3,1,2,3]⟩]
private theorem Kl:FQ.allOk 6 Ce=true:=by decide +kernel
@[reducible] private noncomputable def Cf:List FQ.C:=[⟨[X1,Xba,Xki,Xkj,X17,X2hm],[3,3,1,2,1,2]⟩]
private theorem Kg:FQ.allOk 7 Cf=true:=by decide +kernel
@[reducible] private noncomputable def Cg:List FQ.C:=[⟨[X1,X1y,X5,X1f,X3k,X1rj,X1rk,X38l,X476],[14,6,1,2,2,5,-1,2,-2]⟩,⟨[X1,X1y,X5,X1f,X3k,X1rj,X1rk,X38l,X477],[14,6,1,2,2,5,-1,2,2]⟩,⟨[X1,X1y,X5,Xnk,X2hn,X2ho,X2hp,X10v,X478],[14,6,2,2,5,-1,2,1,-2]⟩,⟨[X1,X1y,X5,Xnk,X2hn,X2ho,X2hp,X10v,X479],[14,6,2,2,5,-1,2,1,-2]⟩,⟨[X1,X1y,X5,Xnk,X2hn,X2ho,X2hp,X10v,X47a],[14,6,2,2,5,-1,2,1,2]⟩]
private theorem Kb:FQ.allOk 8 Cg=true:=by decide +kernel
@[reducible] private noncomputable def Ch:List FQ.C:=[⟨[X1,X7,Xpq,X1ri,X37z,X380,X2hf,X1bl,X26n,Xo],[7,1,1,3,2,1,5,2,4,3]⟩,⟨[Xw,Xgc,Xn6,Xvc,X47b,X1d0,X82,X1rl,X2he,X37x],[22,2,-2,4,9,12,10,10,2,18]⟩]
private theorem Kh:FQ.allOk 9 Ch=true:=by decide +kernel
@[reducible] private noncomputable def Ci:List FQ.C:=[⟨[X11u,X3,X5,X6,Xe,X4,X1z,X20,Xl,Xm,Xf,Xi8,X2e,X2d],[1,qA1,11411754534,9686049111,720929710,qA3,360464905,313952038,1441859019,100,8965119702,313952038,-4062498078,qB7]⟩,⟨[X11u,X3,X9,X5,Xe,X4,X8,Xk,X1z,Xl,Xm,X2e,Xjp],[1,qA1,9872099777,60121076088,qB2,qA3,qB7,18116290070,qA4,11220933463,9058145135,-4155523411,19465123555]⟩,⟨[X11u,X3,X1,X6,X4,X8,X1e,Xk,X1z,Xm,X2e,Xj9,Xeo],[2,qC4,19186048358,20813957642,qD2,2697668172,9969894713,21688125458,qC5,10844062929,12502910820,23511625816,23511625014]⟩,⟨[X11u,X3,X5,X6,X4,X8,X2,X20,Xl,Xf,X2e,Xp7,Xj8,X1en],[1,qA1,9562917392,qB2,qA3,qA7,100,1755811408,406977321,10000001500,-7260168906,1755811408,2162789130,1081394465]⟩,⟨[X11u,X3,X5,X6,X4,X8,X2,Xl,Xf,X2e,Xj8,Xgu,Xvi],[1,qA1,14830351616,qB2,qA3,qA7,100,2162788729,11755812908,-5504357498,2162789130,qA4,3511622816]⟩,⟨[X11u,X3,X5,X6,Xe,X4,X8,X2,X20,Xl,Xf,X2e,Xp7,X9y],[1,qA1,10644311657,9686049111,720929710,qA3,qA7,100,qA4,767442076,8918606835,-4736915021,qA4,720929910]⟩,⟨[X11u,X3,X5,X6,Xe,X4,X8,X2,X20,Xl,X2e,Xe8,Xmv,X8n],[1,qA1,39562921892,406977321,10000001500,qA3,qA7,100,qA4,qB2,14902623424,19325586457,10000001700,18918608535]⟩,⟨[X11u,X3,X1,X6,Xe,X4,X8,X2,X20,Xl,Xi8,X2e,X9y,Xlu],[6,12575591988,19555455210,51597809596,10844063330,1220936496,8093003916,600,19001343729,21688124254,19001343729,-11338018328,40753748672,14954842071]⟩,⟨[X11u,X3,Xc,X1,X6,Xe,X4,X8,X2,X2e,Xn0,X9y,Xgw],[4,8383727992,36179187099,16683970858,30783852355,10844062929,813957664,5395335944,400,14161758711,14491062845,5448728185,2697667772]⟩,⟨[X11u,X3,Xc,X1,X5,X6,Xe,X4,X8,X2,Xf,Xn0,Xgw],[1,qA1,5504357097,1992735083,4356515263,9058145135,1348833686,qA3,qA7,100,4902621724,2806690126,qA4]⟩,⟨[X11u,X3,X6,Xe,X4,X8,X2,X20,Xl,Xf,Xi8,X2e,X9y,Xlu],[2,qC4,19372098222,1441859420,qD2,2697667972,200,6333781243,2883718038,6518485070,6333781243,-8124996156,11411754534,4984947357]⟩,⟨[X11u,X3,Xc,X6,X8,X2,X20,Xl,Xf,X2e,Xe8,Xwh,Xn0,Xlu],[3,qD7,13326386428,qC8,4046501958,300,5075591769,204570043,16163809372,10753420760,19343138151,305234124,20132720063,3052340940]⟩,⟨[X11u,X3,X5,X6,Xe,X8,X2,X20,Xl,Xf,X2e,Xe8,Xvk,Xn0],[1,qA1,12767875094,8372084861,2034893960,qA7,100,qA4,4324148379,5574106902,3398303142,6447712617,101744708,2454948423]⟩,⟨[X11u,X3,X5,X6,X4,X8,X8j,X2,X20,Xl,Xf,Xi8,X16,X383],[1,qA1,7807101484,qB2,203489316,qA7,100,100,qA4,2162793029,8244185692,674417043,2162794330,2752179149]⟩,⟨[X11u,X3,Xc,X5,X6,Xe,X4,X8,X1w,X1z,Xl,X2i,X384],[1,qA1,9593023778,5644309058,6488374585,3918604236,qA3,qB7,200,qA4,813955043,2569770550,2451310862]⟩]
private theorem K0:FQ.allOk 13 Ci=true:=by decide +kernel
@[reducible] private noncomputable def Cj:List FQ.C:=[⟨[Xnu,X3,X9,X1,X5,Xg,X6,Xe,X4,X8,X30,X1z,Xn4,X16],[1,qA1,qD8,589389920,164652067,1403344963,7654800072,2752178749,qA3,qB7,100,qA4,200,3499276661]⟩,⟨[Xnu,X5,X0,Xe,X4,X8,X6z,X1z,X11t,Xn4,Xh,X9a,X7k,X1p,X38a],[6,143331013540,9563,26209305670,1220936496,8093004516,400,4046501658,12575591988,48808180370,31093033522,18116283628,44325596855,-18116293591,27812516804]⟩,⟨[Xnu,X1,X0,X6,X4,X8,Xk,X6z,X1z,X11t,Xn4,Xh,X1p,X38b,X38c],[1,11755815828,1725707942,qB2,qA3,qB7,26043813640,8681271280,qA4,qA1,22909890642,qD8,-10406979222,22162792130,2752178749]⟩,⟨[Xnu,X5,X6,Xe,X4,Xk,X1z,X11t,Xn4,X9a,X1p,Xui,X52,X2hl,X32],[8,66735883432,31093020238,24581383102,1627915328,21581343776,5395335544,16767455984,44348884812,13790713614,-13790713614,12715130089,10790672688,7279073270,31093046806]⟩,⟨[Xnu,X7,X6,Xe,X4,Xk,X20,X11t,Xn4,Xh,X1p,Xui,X38m,X52,X38n],[2,14830360376,31303682378,4340635640,qD2,5395335944,qC5,qC4,1494196624,4325583298,qC5,5577038667,4340636040,2697668172,13481521050]⟩,⟨[Xnu,X5,X6,Xe,X4,X17,X20,X11t,Xn4,Xh,X1p,Xui,X2d,Xli,X47c],[1,14830360376,4529070907,5877907914,qA3,200,qA4,qA1,13851753866,qD8,-5877910834,3125729165,qB7,6552327777,7226747440]⟩,⟨[Xnu,X9,X1,X5,X6,Xe,X4,X17,X20,X11t,Xn4,X1p,Xui,X2d,X2hh],[1,qD8,2205426869,3931131691,6713180166,3693798655,qA3,200,qA4,qA1,747098312,qA4,941619906,qB7,3693798855]⟩,⟨[Xnu,X3,X5,Xd,Xe,X4,Xk,X2,X1z,Xn4,X9a,X1p,Xui,X32,X38d],[4,8383727992,51228401942,5953486742,2697668174,813957664,10790671888,5395336344,2697667772,38930247910,19465123555,-19465123555,11154076733,5953500026,22162790125]⟩,⟨[Xnu,X5,X0,Xe,X4,X8,X6z,X1z,Xh,X9a,X7k,X1p,Xui,X2hk,Xke],[6,143331013540,9563,26209305670,1220936496,8093004516,400,4046501658,31093033522,18116283628,44325596855,-18116293591,27812516804,-48808180370,-12575591988]⟩,⟨[Xnu,X5,X6,Xe,X4,X8,X2,X11t,Xn4,X1p,Xry,Xgu,X26o,X47d,X2hl],[2,16683970858,11220933463,9593024179,qD2,2697667972,200,qC4,32453517888,-14130826746,14130826746,qC5,4325583298,17040713387,8177333362]⟩,⟨[Xnu,X1,X6,X4,X8,X2,X11t,Xn4,Xui,X38m,Xgu,X26o,X38n,Xi],[2,19186048358,20813957642,qD2,2697667972,200,qC4,4191864396,7065413373,1627915926,qC5,4325583298,25139541742,21688125858]⟩,⟨[Xnu,X5,X6,Xe,X4,X8,X2,X11t,Xn4,Xh,Xui,Xgu,X26o,X47e],[2,25614210934,9732560117,11081397525,qD2,2697667972,200,qC4,4191864396,2976746692,5577040027,qC5,1348836606,9732566759]⟩,⟨[Xnu,X3,X9,X5,X7,X6,Xe,X4,X8,X2,X20,X1p,X1wf,Xlu,Xiw],[1,qA1,10564690034,164652067,4088666681,11743466753,2752178749,qA3,qA7,100,3499276661,3499276661,8401898385,2824859718,6998553122]⟩,⟨[Xnu,X9,X5,X7,X6,Xe,X4,X8,X2,Xeh,X11t,Xn4,X1p,Xui,Xgw],[1,qD8,6886170775,727907327,6702327722,4432558426,qA3,qA7,100,1541862370,qA1,5179656938,-1541862370,1680379677,2216279313]⟩,⟨[Xnu,Xc,X1,X5,X7,Xe,X8,X8j,X2,X20,X11t,Xn4,X1p,Xui,X15i],[1,21831406225,372051563,27080382534,2098843456,12505822277,qA7,qA3,100,qA4,qA1,24537806770,-11220937286,8939685864,12098843645]⟩,⟨[Xnu,X3,X9,X6,Xk,X20,Xh,X64,X1p,X6f,Xnb,Xiw,Xi,Xsz,X80],[7,14671523986,45754204634,72848851747,14244257720,4720918601,33226618014,28230636105,96534956476,14244257720,47753769483,137124398012,42681822489,267438211,1156987701]⟩]
private theorem K5:FQ.allOk 14 Cj=true:=by decide +kernel
@[reducible] private noncomputable def Ck:List FQ.C:=[⟨[Xnu,X3,X6,X4,X8j,Xk,X1z,Xh,X64,X1p,Xnb,Xiw,Xi,Xt4,Xsz],[10,20959319980,104069788210,673254521,612287369,7493520700,6744169430,77455114489,51468149280,169866713708,44957982366,133860828296,30985514801,11103217149,749352270]⟩,⟨[Xnu,X3,Xc,X5,Xd,X6,X8,X2,X1z,X1p,Xnb,Xiw,Xkc,Xp8,X47f],[5,10479659990,86511665545,88035620716,142255935361,52034894105,6744169930,500,3372084715,142616351470,104342349105,285232701940,97325623790,4529072768,8040698456]⟩,⟨[Xnu,X3,X1,X0,X6,X8,X2,X1z,X1p,Xnb,Xiw,Xi,Xkc,Xp8,X2h],[3,qD7,15959239329,8040698456,qC8,4046501958,300,qC6,21244223234,14361218727,42488445868,32532188787,26232580450,305234124,19744205503]⟩,⟨[Xnu,X3,X5,Xd,X6,X8,X2,X1z,X1p,Xu,Xnb,Xiw,Xll,X47g,X32],[3,qD7,23293406138,6488366187,qC8,4046501958,300,qC6,13104646594,9058145536,8256536247,26209292588,13104646594,610468248,32697668135]⟩,⟨[Xnu,X3,Xc,X6,X8,X2,X1z,X64,X1p,Xnb,Xiw,Xi,Xt4,X34,X10w],[3,qD7,20058293707,qC8,4046501958,300,qC6,16168631465,53581486164,14361218727,42488445868,48805516320,8127933009,10168645053,305234124]⟩,⟨[Xnu,X3,X1,X6,X8,X2,X20,X1p,Xnb,Xiw,Xi,Xry,Xll,Xvl,Xkc],[9,18863387982,8389306981,93662809389,12139505874,900,6069752487,63732669702,43083656181,127465337604,77852360858,30191847855,19744205503,915702372,58953535847]⟩,⟨[Xnu,X3,X1,X6,X8,X2,X20,X1p,Xnb,Xiw,Xi,Xry,Xll,Xvl,X34],[9,18863387982,8389306981,93662809389,12139505874,900,6069752487,63732669702,43083656181,127465337604,77852360858,30191847855,78697741350,915702372,58953535847]⟩,⟨[Xnu,X3,X9,X5,X6,X8,X2,X20,Xh,X1p,Xnb,Xiw,Xry,Xll,Xqp],[1,qA1,15622114732,26347924358,qB2,qA7,100,qA4,23021409377,9794599958,6821967069,19589199716,6067841975,14170577910,qA3]⟩,⟨[Xnu,X3,X1,X6,X8,X2,X20,X1p,Xnb,Xiw,Xi,Xry,Xax,Xkc,Xll],[9,18863387982,8389306981,93662809389,12139505874,900,6069752487,63732669702,43083656181,127465337604,77852360858,30191847855,915702372,58953535847,38058252943]⟩,⟨[Xnu,X3,X1,X8,X2,X20,X64,X1p,Xnb,Xiw,Xi,Xax,X34,X2m,X124],[9,18863387982,14883234835,12139505874,900,6069752487,54610576575,160744458492,43083656181,103046608884,116183784953,915702372,273171152,93662809389,36628093080]⟩,⟨[Xnu,X3,X8,X2,X20,X1p,X6f,Xnb,Xiw,Xi,Xax,X34,X2m,X47h,Xyd],[6,12575591988,8093003916,600,4046501658,-2058180822,31623980780,53171812829,122379560276,96944153732,610468248,19670411198,62441872926,48898750750,7205252060]⟩,⟨[Xnu,X3,X1,X8,X2,X20,X1p,X6f,Xiw,Xi,Xax,X34,X2m,X38e,X1wg],[27,56590163946,355101242456,36418517622,2700,53367940140,25896868980,39566913882,210061388088,356946813952,2747107116,9214972549,280988428167,35158682679,258501937086]⟩,⟨[Xnu,X3,X1,X8,X8j,X2,X20,X1p,X6f,Xiw,Xi,X34,X2m,X2hj,X1wg],[27,56590163946,280624116200,36418517622,5494214232,2700,5751416796,11245631028,35904104394,166107674232,338022298264,45232599181,280988428167,12457840665,192571366302]⟩,⟨[Xnu,X3,X9,X5,X6,X8,X2,X20,Xh,X64,X1p,X6f,Xnb,Xiw,Xqp],[1,qA1,1451536822,6109504473,qB2,qA7,100,qA4,16953567402,4032948015,13790708068,2034893960,6821967069,19589199716,qA3]⟩,⟨[Xnu,X3,Xd,X6,X8,X8j,X1z,Xh,X1p,Xu,Xnb,Xiw,X1j,Xr4,Xo],[3,qD7,9279180406,qC8,4046502258,610468248,qC6,7098843195,16360477250,26232580450,10698409239,32720953900,-88776156614,15750009002,600]⟩,⟨[Xnu,X9,X1,X5,X6,Xe,X4,X8,X6z,X1z,X64,X1p,Xu,X2hk,Xke],[3,8584306745,1768169860,17334095557,22964400216,8256536247,610468248,4046502258,200,qC6,2095931798,6287795194,4210034789,-2095933398,-6287795994]⟩]
private theorem K2:FQ.allOk 14 Ck=true:=by decide +kernel
@[reducible] private noncomputable def Cl:List FQ.C:=[⟨[Xnu,X9,X1,X5,X6,Xe,X4,X8,X6z,X1z,X64,X1p,Xu,X38k,Xfk],[3,8584306745,1768169860,17334095557,22964400216,8256536247,610468248,4046502258,200,qC6,2095931798,6287795194,4210034789,-1400,qA1]⟩,⟨[Xnu,X9,X1,X5,X6,Xe,X4,X8,X2,X1z,X11t,X64,X1p,Xu,X13w],[1,2861435515,589390020,5778032319,7654800072,2752178749,qA3,qA7,100,qA4,1397287532,698643866,2095931598,1403345063,698644466]⟩]
private theorem Ki:FQ.allOk 14 Cl=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE3263x90p0r1:EvenRules53 32 ⟨20000003000,9593024179,-10844062929,5504357498,4902621724,-10406978821,-6251455410,674416943,2095931998,12569770470,203489416,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.pay.pole.1
  have x:=h.pay.pos
  have o:=h.q.hv.1
  have u1:=h.q.he.2
  have u3:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with j|j|j;rcases h.zeros60 with ⟨u0,t⟩|⟨u0,t⟩|⟨u0,t,d,u2⟩|⟨u0,t,d,u2⟩|⟨u0,t,d,u2⟩|⟨u0,t,d,u2⟩|⟨u0,t,d,u2⟩;exact j0 K0 0 ζ n o h.bi h.so x yn ay ez ezr erz az j u0;rcases step53 k (-1) with l|l;exact j0 K0 1 ζ n h.q.he.1 o h.so x s un yn ez ezr j l;rcases step53 r 0 with m|m;exact j0 K0 2 ζ n u3 h.bi x s re un yn ezr j l m;rcases splitGap53 (remAeps73 a) (by decide) 0 with y|y;exact j0 K0 3 ζ n o h.bi x s ut ay ez erz j t m y;rcases splitGap53 h.q.hp (by decide) 0 with u4|u4;exact j0 K0 4 ζ n o h.bi x s ut ez erz j m y u4;exact j0 K0 5 ζ n o h.bi h.so x s ut ay ez erz j t u4;rcases step53 k 0 with l|l;exact j0 K0 6 ζ n o h.bi h.so x s ut ay ez j t d l;rcases splitGap53 h.q.hp (by decide) 0 with m|m;exact FQ.f5 Kd 0 u1 j t d m;rcases splitGap53 (remAeps73 a) (by decide) 1 with y|y;exact j0 K0 7 ζ n u3 h.bi h.so x s ut ay ez az j m y;exact j0 K0 8 ζ n u1 u3 h.bi h.so x s ut j l m y;rcases step53 k 0 with l|l;exact j0 K0 6 ζ n o h.bi h.so x s ut ay ez j t d l;rcases splitGap53 h.q.hp (by decide) 0 with m|m;exact FQ.f5 Kd 0 u1 j t d m;rcases splitGap53 (remAeps73 a) (by decide) 1 with y|y;exact j0 K0 7 ζ n u3 h.bi h.so x s ut ay ez az j m y;exact j0 K0 9 ζ n u1 u3 o h.bi h.so x s ut erz l y;rcases step53 k 0 with l|l;exact j0 K0 6 ζ n o h.bi h.so x s ut ay ez j t d l;rcases splitGap53 h.q.hp (by decide) 0 with m|m;exact FQ.f5 Kd 0 u1 j t d m;rcases splitGap53 (remAeps73 a) (by decide) 1 with y|y;exact j0 K0 10 ζ n h.bi h.so x s ut ay ez erz az j m y;exact j0 K0 9 ζ n u1 u3 o h.bi h.so x s ut erz l y;rcases step53 k 0 with l|l;exact j0 K0 6 ζ n o h.bi h.so x s ut ay ez j t d l;rcases splitGap53 (remAeps73 a) (by decide) 1 with m|m;exact j0 K0 11 ζ n u1 h.bi s ut ay ez erz j t u2 l m;exact j0 K0 9 ζ n u1 u3 o h.bi h.so x s ut erz l m;rcases step53 k 0 with l|l;exact j0 K0 6 ζ n o h.bi h.so x s ut ay ez j t d l;exact j0 K0 12 ζ n o h.bi h.so s ut ay ez erz j t u2 l;exact j0 K0 13 ζ n o h.bi x s h.pay.floor ut ay ez erz az hz.hw j;exact j0 K0 14 ζ n u1 o h.bi h.so x s uk yn ez kwz j
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact LB fun ζ=>q0 K5 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.so h.pay.pos h.pay.pole.1 ur yn hg hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have y:=h.q.hv.1
  have d:=h.pay.pole.1
  have u1:=h.q.hc
  have u3:=h.pay.pos
  have u6:=h.q.hi
  have u9:=h.q.he.1
  have v2:=h.q.hv.2
  have v4:=high.w5
  have v6:=h.q.ha
  have v8:=h.q.he.2
  have v9:=high.w2
  have y3:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases splitMultiple53 hb0 (by decide) 2 with m|m
  ·rcases step53 w 38 with n|n;rcases splitMultiple53 hb0 (by decide) 1 with t|t;exact q0 K5 1 ζ y v6 h.so u3 d av yn cm hg ie la hw j t;exact q0 K5 2 ζ u6 v6 h.bi u3 d un av yn cm hg ie j n t;rcases h.highCash64 high.toHigh53 with ⟨t,u7⟩|t|⟨t,u7,v7,y1⟩|⟨t,u7,v7,y1⟩;rcases h.uCases with x|⟨x,u4,v1,v0,y6⟩;rcases splitGap53 h.modT (by decide) 0 with l|l;exact FQ.f2 Y27 0 t x l;rcases step53 k 19 with o|o;rcases step53 e 0 with u0|u0;exact FQ.f6 Kl 0 y h.b0 h.so ie n o u0;exact q0 K5 3 ζ y h.bi h.so u3 un yn cm hg la j m l o u0;exact q0 K5 4 ζ h.b0 h.bi h.so u3 un ay cm hg ie j m n l o;rcases step53 r 27 with l|l;exact q0 K5 5 ζ y h.bi h.so u3 um ay cm hg ie j m t v1 l;exact q0 K5 6 ζ u9 u6 y h.bi h.so u3 um ay cm hg j m t l;rcases h.bucket hg with x|⟨x,u4⟩|⟨x,u4⟩|⟨x,u4⟩;rcases step53 e 0 with l|l;exact FQ.f9 Kh 0 y h.b0 h.so ie j m n t x l;rcases splitGap53 h.q.hp (by decide) 12 with o|o;exact q0 K5 7 ζ u1 y v2 h.so u3 un ut yn hg la j m l o;exact FQ.f5 Kd 1 j n t x l o;exact q0 K5 8 ζ y v6 h.so u3 d av yn ie la hw j m x u4;exact FQ.f8 Kb 0 y v2 v6 h.b0 h.so hw j m x;exact FQ.f8 Kb 1 y v2 v6 h.b0 h.so hw j m x;rcases splitGap53 (remAeps73 a) (by decide) 0 with x|x;exact FQ.f2 Y27 1 ay u7 x;rcases splitGap53 h.q.hp (by decide) 13 with l|l;rcases step53 w 39 with o|o;rcases step53 k 19 with u0|u0;exact q0 K5 9 ζ y h.bi h.so u3 d ut cm hg j u7 x l o u0;rcases h.vCases with u8|⟨u8,y4,y7,y8,y9,w0⟩;exact q0 K5 10 ζ u6 h.bi u3 d ut cm hg m n x l u0 u8;exact FQ.f1 Kc 0 u7 y4;exact q0 K5 11 ζ y h.bi h.so u3 d ut cm hg ie m x l o;rcases splitGap53 (remAeps73 a) (by decide) 1 with o|o;rcases h.bucket hg with u0|⟨u0,y2⟩|⟨u0,y2⟩|⟨u0,y2⟩;exact q0 K5 12 ζ u1 u9 y h.b0 h.bi h.so u3 d ut ay j l o u0;exact FQ.f8 Kb 2 y v2 h.b0 h.so hw j m u7 u0;exact FQ.f8 Kb 3 y v2 h.b0 h.so hw j m u7 u0;exact FQ.f8 Kb 4 y v2 h.b0 h.so hw j m u7 u0;exact q0 K5 13 ζ u9 y h.b0 h.bi h.so u3 d ut ya cm hg j m o;exact q0 K5 14 ζ v8 u6 y h.b0 h.so d y3 ut ay cm hg j m v7
  ·rcases h.bucket hg with n|⟨n,v3⟩|⟨n,v3⟩|⟨n,v3⟩;rcases h.vCases with t|⟨t,u7,v7,y1,w1,y5⟩;rcases h.highCash64 high.toHigh53 with ⟨x,u4⟩|x|⟨x,u4,v1,v0⟩|⟨x,u4,v1,v0⟩;rcases h.cash67 with l|⟨l,s⟩;exact FQ.f1 Kc 1 x l;exact q0 K5 15 ζ u1 u9 h.bi un ay ie lm j v4 m n t u4 s;rcases h.mains60 high.toHigh53 with ⟨l,s⟩|⟨l,s,u5,u2⟩|⟨l,s,u5,u2⟩|⟨l,s,u5,u2,v5⟩|⟨l,s,u5,u2,v5⟩;exact q0 K2 0 ζ u1 h.bi u3 y3 un yn ie lm j m n t x s;rcases step53 p 53 with o|o;exact q0 K2 1 ζ u1 v8 y v2 h.bi d ut yn j m n s u2 o;rcases step53 e 0 with u0|u0;exact q0 K2 2 ζ u1 u6 v6 h.bi d ut yn j m n t s u2 u0;exact q0 K2 3 ζ u1 y v2 h.bi d ut yn j v9 m n u5 o u0;exact q0 K2 4 ζ u1 v8 h.bi d ut yn lm j m n t x s u2;exact FQ.f7 Kg 0 y ie lm j x s;exact FQ.f7 Kg 0 y ie lm j x s;rcases h.mains60 high.toHigh53 with ⟨l,s⟩|⟨l,s,u5,u2⟩|⟨l,s,u5,u2⟩|⟨l,s,u5,u2,v5⟩|⟨l,s,u5,u2,v5⟩;exact FQ.f1 Kc 2 x l;exact q0 K2 5 ζ u1 u6 h.bi d ut ay j m n t u4 v1 v0 s;exact q0 K2 6 ζ u1 u6 h.bi d ut ay j m n t u4 v1 v0 s;exact q0 K2 7 ζ u1 u9 y h.bi d ut ay ie j m n u4 v1 u2;exact q0 K2 7 ζ u1 u9 y h.bi d ut ay ie j m n u4 v1 u2;rcases h.mains60 high.toHigh53 with ⟨l,s⟩|⟨l,s,u5,u2⟩|⟨l,s,u5,u2⟩|⟨l,s,u5,u2,v5⟩|⟨l,s,u5,u2,v5⟩;exact FQ.f1 Kc 2 x l;exact q0 K2 8 ζ u1 u6 h.bi d ut ay j m n t u4 v0 s u5;rcases step53 b 0 with o|o;rcases splitGap53 (remAeps73 a) (by decide) 4 with u0|u0;rcases step53 k 27 with u8|u8;rcases splitGap53 h.q.hp (by decide) 11 with y0|y0;exact q0 K2 9 ζ u1 u6 d ut ay lm j m n t v0 s o y0;exact q0 K2 10 ζ u1 d ut ay j v4 m n t v0 s o u8 y0;exact q0 K2 11 ζ u1 u6 d ut ay j v4 n t v0 s o u0 u8;rcases step53 k 27 with u8|u8;exact FQ.f9 Kh 1 v8 ya j v4 m n t s u0 u8;exact q0 K2 12 ζ u1 u6 d y3 ut ay j v4 n t s o u0 u8;exact FQ.f4 Yc 0 v8 h.bi t s o;exact q0 K2 13 ζ u1 u9 y h.bi d ut ay ie lm j v4 m n u2;exact q0 K2 13 ζ u1 u9 y h.bi d ut ay ie lm j v4 m n u2;exact q0 K2 14 ζ u1 v2 h.bi d y3 yn ie j v9 m n t u7 y5;exact q0 K2 15 ζ u9 u6 y h.bi h.so u3 d av yn lm j v9 n v3;exact q0 Ki 0 ζ u9 u6 y h.bi h.so u3 d av yn lm j v9 n v3;exact q0 Ki 1 ζ u9 u6 y h.bi h.so u3 d ut yn cm lm j v9 v3
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE3263x90p0r1
