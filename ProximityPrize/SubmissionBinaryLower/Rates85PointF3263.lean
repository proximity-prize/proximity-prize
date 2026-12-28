import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → w0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → f0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → g0
private def qE0:Int:=6432764107
private def qF5:Int:=243242487
private def qG8:Int:=2313461578
private def qL2:Int:=486484974
private def qL3:Int:=266047344
private def qL4:Int:=486502974
private def qL5:Int:=106419189
private def qM7:Int:=3831090840
private def qM8:Int:=4626923156
private def qM9:Int:=532094688
private def qN0:Int:=212838378
private def qQ1:Int:=1915545420
private def qS1:Int:=529269320
private def qS2:Int:=973005948
private def qS3:Int:=264634660
private def qT4:Int:=-268381060
open ProximityPrize.SubmissionBinaryLower.LPR



section ProofsLocalPay72PriceProofF3263x34
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cw:List FQ.C:=[⟨[X1,Xdx,Xdy,X1oq,X1cv],[4,4,4,1,4]⟩,⟨[Xw,X7,X1n9,Xxg,Xo,Xrw,X1jk],[7,6,8,2,3,3,12]⟩]
private theorem Kz:FQ.allOk 6 Cw=true:=by decide +kernel
@[reducible] private noncomputable def Cx:List FQ.C:=[⟨[X209,X3,X1,Xg,X7,Xe,X4,Xk,X2,X1r,X1z,Xm,X2i,Xj,X18],[6,qM7,14548045683,4845723864,qS1,qM8,600,4477727111,qS2,3222794239,qL2,4260247991,536762120,qM9,qN0]⟩,⟨[X209,X3,X5w,X9,X1,X5,Xg,X6,X4,X2,X30,X1z,Xf,X7u,Xx],[2,1277030280,177364896,2132575746,3525722217,244450110,1535274501,1365884612,200,324335316,1210927185,162161658,qM8,177368902,70946126]⟩,⟨[X209,X3,X5w,Xc,X1,X6,X4,X2,X1w,X1z,X4i,X2i,X2s,Xi,Xrv],[1,638515140,88682448,753194128,1489203435,682942306,100,162167658,1210927185,81080829,1102534393,879121266,35473063,2299629315,493979577]⟩,⟨[X209,X3,X5w,X1,X6,X4,X8,X1z,X4i,X2i,Xja,X2s,X1j,Xo,X3z],[4,2554060560,354729792,3980895432,2731769224,400,648670632,324323316,9253846312,5492403372,493979577,141892252,-488900220,6141050004,4988694820]⟩]
private theorem Ku:FQ.allOk 15 Cx=true:=by decide +kernel
@[reducible] private noncomputable def Cy:List FQ.C:=[⟨[Xmh,Xe5,Xc,X1,X5,X7,Xe,Xj,Xk,X2,X6z,X1z,Xts,Xg0,Xxv,X1se,X20a],[5,443412240,6235843525,7835611774,4451512559,2091332892,5506044422,500,8797840203,810838290,4950825376,405404145,3192575700,10939443762,177365315,2469897885,4950825376]⟩,⟨[Xmh,Xe5,Xc,X1,Xd,X7,Xe,Xj,X2,Xr,X1z,Xts,Xg0,Xja,Xxv,X2pd],[6,qM9,7483012230,6697006700,1254932872,qS1,qM8,600,qS2,7265563110,qL2,qM7,21048653116,3957351419,qN0,12865528214]⟩,⟨[Xmh,Xe5,Xc,X1,X5,X0,X7,Xe,Xj,X2,X6z,X1z,Xts,Xg0,Xja,Xxv,X20a],[20,1773648960,24943374100,35294283712,13979269864,17658208528,10341249876,24000095996,2000,3243353160,8072847900,1621616580,12770302800,35854101816,2469897885,709461260,25731056428]⟩,⟨[Xmh,Xe5,X1,X7,Xe,Xj,Xk,X2,Xr,X1z,Xts,Xh,X1jl,X1a9,Xmo,X18y],[3,qL3,9503857357,qS3,qG8,300,277410100,qL4,3910191655,qF5,qQ1,350056336,2341201656,4091562451,67095265,qL5]⟩,⟨[Xmh,X3,X1,X7,Xe,Xj,X17,X2,Xr,X6z,X20,Xh,Xv,Xly,X13y,Xxw,Xec],[3,qQ1,11845059013,qS3,qG8,300,1577306582,qL4,1325747512,qF5,qF5,2691257992,qT4,4256747076,qL3,qL5,qE0]⟩,⟨[Xmh,X3,X1,X7,Xe,Xj,Xk,X2,X1r,X1z,Xh,Xv,X3o,Xly,X1xu,X1tw],[3,qQ1,5412294906,qS3,qG8,300,1230992553,qL4,4863774108,qF5,1122267993,qT4,1568989999,4256747076,qL3,qL5]⟩,⟨[Xmh,X3,Xc,X5,X7,Xe,Xj,X2,X6z,X1z,Xg0,X9a,X7k,Xfl,Xvf,X18,X13t],[2,1277030280,476572626,3413478436,3555777634,886132678,200,324335316,807284790,162161658,2812267764,2017764784,1259719656,-2825049574,636064695,177364896,70946126]⟩,⟨[Xmh,X3,Xe5,Xc,X1,X5,X7,Xe,Xj,X2,X6z,X1z,Xg0,X9a,Xfl,Xuo,X18z],[10,6385151400,886824480,3642582786,8818037592,6989634932,13999729202,3170943734,1000,1621676580,4036423950,810808290,11541899508,8829104264,-12865528214,1920603819,354730630]⟩,⟨[Xmh,X3,Xc,X1,X5,X7,Xe,Xj,X2,X6z,X1z,Xg0,X9a,Xfl,X13v,X18,Xp3],[10,6385151400,3642582786,8818037592,6989634932,13999729202,3170943734,1000,1621676580,4036423950,810808290,11541899508,8829104264,-12865528214,1920603819,886824480,354730630]⟩,⟨[Xmh,X3,Xe5,X5,X0,X7,Xe,Xj,X8,X1z,Xg0,X9a,Xfl,Xgz,Xww,Xo,X1na],[1,638515140,88682448,985381739,556929597,1936746359,125351255,100,162167658,81080829,2189280912,1247168705,-1804098302,278317962,35473063,1535262501,862575801]⟩,⟨[Xmh,X3,Xe5,Xc,X1,X7,Xe,Xj,X8,X1z,Xg0,X9a,Xfl,Xgz,Xww,Xo,Xzj],[8,5108121120,709459584,1456853658,7369144092,12066353736,488900220,800,1297341264,648646632,5689666428,8520495982,-8520495982,1241161957,283784504,12282100008,2953210982]⟩,⟨[Xmh,X3,Xe5,Xc,X1,X5,X7,Xe,Xj,X17,X20,Xg0,Xfl,Xgz,Xww,X2d,Xli],[10,6385151400,886824480,12471687050,17647141856,2953210982,5170624938,12000047998,1000,15352625010,810808290,11541899508,-12865528214,1920603819,354730630,1621676580,13676336504]⟩,⟨[Xmh,X3,Xc,X1,X6,Xj,X6z,X20,Xqm,X294,Xly,Xfe,X18,Xrk,Xi,X2d,Xdn],[60,38310908400,949112842,87025687302,40976538360,6000,59938644498,4864849740,18357931586,27761538936,122749370920,-24476521080,5320946880,2128383780,210343241562,53580151197,43850091717]⟩,⟨[Xmh,X3,Xc,X5,X0,X6,Xj,X6z,X1z,Xg0,Xqm,Xu,Xfe,X18,Xrk,X52,X2ln],[1,638515140,457727138,5152790606,1964682306,682942306,100,403642395,81080829,1738850576,789441567,qG8,-407942018,88682448,35473063,162167658,5677010137]⟩,⟨[Xmh,X3,Xc,X1,X6,Xj,X1z,Xqm,Xfl,Xly,Xfe,X18,Xrk,Xi,X52,X1f9,Xo],[3,qQ1,1428044537,7104974103,2048826918,300,qF5,qG8,6940384734,8883670232,-1223826054,qL3,qL5,13514094303,qL4,4119302529,3632781555]⟩,⟨[Xmh,X3,Xc,X1,X6,Xj,X17,X20,Xqm,X294,Xly,Xfe,X18,Xrk,Xi,X52,Xli],[30,19155454200,474556421,43512843651,20488269180,3000,36327815550,2432424870,9178965793,13880769468,61374685460,-12238260540,2660473440,1064191890,135140943030,4865029740,29969322249]⟩]
private theorem Kb:FQ.allOk 16 Cy=true:=by decide +kernel
@[reducible] private noncomputable def Cz:List FQ.C:=[⟨[Xmh,X3,Xc,X0,X6,Xj,X2,X1z,Xg0,Xqm,Xfl,Xfe,X18,Xrk,Xi,Xb,X180],[6,qM7,18300731026,14209948206,4097653836,600,4605787503,qL2,1179257144,9363572558,13880769468,-2447652108,qM9,qN0,27028188606,3632781555,20181291354]⟩,⟨[Xmh,X3,X9,X1,X6,Xj,X2,X1z,Xfl,Xly,Xfe,X18,Xrk,Xi,Xb,Xkc,Xzl],[2,1277030280,251864276,9363572558,1365884612,200,1535262501,162161658,qG8,7464754540,-815884036,177364896,70946126,9009396202,1210927185,qG8,5059663264]⟩,⟨[Xmh,X3,X1,X6,Xj,X2,X20,Xqm,Xfl,Xly,Xfe,X18,Xrk,Xi,Xb,X34,Xzl],[18,11493272520,56475948088,12292961508,1800,13817362509,1459454922,13394284494,41642308404,55247961288,-7342956324,1596284064,638515134,87277890092,10898344665,6193324274,27634725018]⟩,⟨[Xmh,X3,X9,X6,Xj,X2,X20,Xh,Xqm,Xfl,Xly,Xfe,X18,Xrk,Xi,Xb,X13x],[6,qM7,8607657446,4097653836,600,4605787503,qL2,3726716832,10605811502,23092344474,12274937092,-2447652108,qM9,qN0,23301471774,3632781555,9211575006]⟩,⟨[Xmh,X3,Xc,X1,X6,Xj,X8,X1z,Xfl,Xu,Xly,Xfe,X18,Xrk,X1j,Xr4,Xo],[3,qQ1,3741506115,8045334838,2048826918,300,qL4,qF5,940360735,6000023999,6137468546,-1223826054,qL3,qL5,-10486001693,940360735,4605787503]⟩,⟨[Xmh,X3,Xe5,Xc,X1,X6,Xj,X2,Xr,X6z,X20,Xqm,Xfl,Xu,Xly,Xzk,X204],[15,9577727100,1330236720,10951020703,32470164318,10244134590,1500,2432514870,5351151879,4270918632,1216212435,7756509872,20214823419,14487100251,30687342730,6119130270,532095945]⟩,⟨[Xmh,X3,Xe5,Xc,X1,X6,Xj,X2,Xr,X6z,X20,Xqm,Xfl,Xu,Xly,X18y,X17z],[15,9577727100,1330236720,10951020703,32470164318,10244134590,1500,2432514870,5351151879,4270918632,1216212435,7756509872,20214823419,14487100251,30687342730,532095945,6119130270]⟩,⟨[Xmh,Xe5,Xc,X1,X7,Xe,Xj,X2,X6z,X1z,Xqm,X9a,Xfl,Xu,X295,X1nb,Xfd],[4,354729792,1782391658,5901217654,2876407317,918895747,400,648670632,1614569580,324323316,861642765,2344640397,-1374281682,837519562,-3073532216,-2554060560,141892252]⟩,⟨[Xmh,Xe5,Xc,X1,X7,Xe,Xj,X2,X6z,X1z,Xqm,X9a,Xfl,Xu,X1ad,X1ae,Xfd],[4,354729792,1782391658,5901217654,2876407317,918895747,400,648670632,1614569580,324323316,861642765,2344640397,-1374281682,837519562,-2222178696,851353520,141892252]⟩,⟨[Xmh,Xe5,Xc,X1,X7,Xe,Xj,X2,X6z,X1z,Xqm,X9a,Xfl,Xu,X1jm,X13w,Xfd],[4,354729792,1782391658,5901217654,2876407317,918895747,400,648670632,1614569580,324323316,861642765,2344640397,-1374281682,837519562,519471656,2554060560,141892252]⟩]
private theorem Ki:FQ.allOk 16 Cz=true:=by decide +kernel
@[reducible] private noncomputable def C10:List FQ.C:=[⟨[Xmh,X3,Xc,X1,X5,X0,X7,Xe,Xj,X2,X6z,X1z,Xg0,Xv,X18,X120,X1gb,X15u],[20,12770302800,24943374100,35294283712,13979269864,17658208528,10341249876,24000095996,2000,3243353160,8072847900,1621616580,23083799016,15364830552,1773648960,qE0,709461260,qE0]⟩,⟨[Xmh,X3,Xc,X1,X7,Xe,Xj,Xk,X2,Xr,X1z,Xg0,Xv,X18,X120,X1gb,Xxh],[6,qM7,7483012230,5442073828,qS1,qM8,600,1254932872,qS2,8520495982,qL2,17217562276,-536762120,qM9,qE0,qN0,qE0]⟩,⟨[Xmh,X3,Xc,X1,X5,X0,X7,Xe,Xj,X2,X6z,X1z,Xg0,Xv,X121,X13y,Xp3,X15u],[20,12770302800,24943374100,35294283712,13979269864,17658208528,10341249876,24000095996,2000,3243353160,8072847900,1621616580,23083799016,15364830552,qE0,1773648960,709461260,qE0]⟩,⟨[Xmh,X3,Xc,X1,X7,Xe,Xj,Xk,X2,Xr,X1z,Xg0,Xv,X121,X13y,Xp3,Xxh],[6,qM7,7483012230,5442073828,qS1,qM8,600,1254932872,qS2,8520495982,qL2,17217562276,-536762120,qE0,qM9,qN0,qE0]⟩,⟨[Xmh,X3,Xc,X1,X5,X0,X7,Xe,Xj,X2,X6z,X1z,Xg0,Xv,Xye,X13y,Xxw,X15u],[20,12770302800,24943374100,35294283712,13979269864,17658208528,10341249876,24000095996,2000,3243353160,8072847900,1621616580,23083799016,15364830552,qE0,1773648960,709461260,qE0]⟩,⟨[Xmh,X3,Xc,X7,Xe,Xj,X2,Xr,X6z,X20,Xg0,Xh,Xv,Xye,X13y,Xxw,Xxh,X1tv],[6,qM7,17380891698,qS1,qM8,600,qS2,5806108188,qL2,qL2,32557515572,2227902820,-536762120,10267752431,qM9,qN0,10267752431,7669976648]⟩,⟨[Xmh,Xc,X1,X5,X0,X7,Xe,Xj,X2,X6z,X1r,X1z,Xts,Xv,X15v,Xw9,Xwx,X15u],[3,2629697268,4849419018,836840453,2352248920,1328825712,3377652630,300,qL4,840324236,1111808847,qF5,qQ1,1860001044,qL3,4043944656,qL5,798143289]⟩,⟨[Xmh,Xc,X1,X7,Xe,Xj,X2,Xr,X6z,X1r,X20,Xv,X3o,X15v,Xw9,Xwx,Xxh,X1nb],[3,888504899,4704513227,qS3,qG8,300,qL4,50052878,qF5,2853001216,qF5,qT4,1983476313,qL3,851371500,qL5,798143289,-1915545420]⟩,⟨[Xmh,Xc,X1,X7,Xe,Xj,Xk,X2,Xr,X1z,Xv,X15v,Xwx,Xxh,X1ad,X1ae,X296],[6,7483012230,5442073828,qS1,qM8,600,1254932872,qS2,8520495982,qL2,-536762120,qM9,qN0,qE0,-425712720,1277030280,4836477529]⟩,⟨[Xmh,X1,X7,Xe,Xj,Xk,X2,X1r,X1z,Xh,Xv,X3o,Xwx,X1ad,X1ae,X1af,X1xv],[3,5412294906,qS3,qG8,300,1230992553,qL4,4863774108,qF5,1122267993,qT4,1568989999,qL5,-212856360,638515140,qL3,532095945]⟩,⟨[Xmh,Xc,X1,X7,Xe,Xj,X2,Xr,X6z,X1r,X20,Xts,Xv,X3o,X15v,Xwx,Xxh,X13w],[3,888504899,4704513227,qS3,qG8,300,qL4,50052878,qF5,2853001216,qF5,1064173920,qT4,1983476313,qL3,qL5,798143289,851371500]⟩]
private theorem Kj:FQ.allOk 17 C10=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCg2:Rules53 .f 32 ⟨5364728585,4681786279,-4504698101,1631768072,2054794349,-1247173705,-681693506,81080829,638515140,5000,0,6000,-1418915692,100,88682448,0,35473063⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact j0 Ku 0 ζ h.q.hc h.q.hi h.q.hr h.b0 h.so h.cz un ut ue yn ezr kwz l0 y0
  ·exact j0 Ku 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ur yn erz t0 y0
  ·have tf:4*(k-r+w)≤ -32:=by clear ζ;omega
   rcases h.vCases with j|⟨j,n,s,t,x,m⟩
   ·obtain l|l:=h.byR74 3;exact FQ.f6 Kz 0 h.q.hv.1 ez kwz tf l;exact j0 Ku 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut uk yn kz kwz y0 j l
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
    exact j0 Ku 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 yn kz kwz tf y0 j m ve
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,l⟩|⟨m,l⟩;rcases hf with n|n;rcases more (by clear ζ;omega) with j|j;exact q0 Kb 0 ζ h.q.hL s h.q.hi h.q.hv.1 h.b0 h.so h.cz un ut av yn cm hg l n j;exact q0 Kb 1 ζ h.q.hL s h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv yn cm hg m l j;rcases more (by clear ζ;omega) with j|j;exact q0 Kb 2 ζ h.q.hL s h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn cm hg m l j;exact q0 Kb 1 ζ h.q.hL s h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv yn cm hg m l j;exact q0 Kb 3 ζ h.q.hL h.q.hi h.b0 h.so h.cz un ut uv yn cm ie gr her m l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have n:=h.q.he.2
  have s:=h.q.hc
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact w0 Kj 0 ζ s n l d h.q.ha h.b0 h.so h.cz ut av yn hg hk hL wax0 wax1 j;exact w0 Kj 1 ζ s n l h.b0 h.so h.cz un ut uv yn hg hk hL wax0 wax1 j;rcases nu with j|j;exact w0 Kj 2 ζ s n l d h.q.ha h.b0 h.so h.cz ut av yn hg hk wax0 wax1 wax3 j;exact w0 Kj 3 ζ s n l h.b0 h.so h.cz un ut uv yn hg hk wax0 wax1 wax3 j;rcases nu with j|j;exact w0 Kj 4 ζ s n l d h.q.ha h.b0 h.so h.cz ut av yn hg hk wax0 wax1 wax3 j;obtain m|m:=h.byR74 7;exact w0 Kj 5 ζ s n h.b0 h.so h.cz ut uv av ay hg ie hk wax0 wax1 wax3 j m;exact q0 Kb 4 ζ s l h.b0 h.so h.cz um ut uv av ay ie hk g0x0 wax1 wax3 m;exact q0 Kb 5 ζ s l h.b0 h.so h.cz un ut ue yn ie hk rv g0x0 wax0 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;exact w0 Kj 6 ζ n l d h.q.ha h.b0 h.so h.cz ut av ue yn cm hk lmu g0x0 y j;rcases h.bucket hg with m|⟨m,x⟩|⟨m,x⟩|⟨m,x⟩;exact f0 Y6 0 g0x0 m;exact w0 Kj 7 ζ n l h.b0 h.so h.cz ut uv av ue ay hk rv lmu g0x0 y j x;rcases uca nuq with o|⟨o,u0⟩;exact w0 Kj 8 ζ n l h.b0 h.so h.cz un ut uv yn hk lmu y j m x o;exact w0 Kj 9 ζ l h.b0 h.so h.cz un ut ue yn ie hk rv y m x o u0;exact w0 Kj 10 ζ n l h.b0 h.so h.cz ut uv av ue ay cm hk rv lmu y j x
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.hc
  have m:=h.q.he.2
  have t:=h.q.hi
  have d:=h.q.hL
  have u0:=h.q.hv.1
  have u2:=high.w2
  have u3:=h.q.ha
  have v2:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Y2 0 u0 h.q.hv.2 u3 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Y2 1 u0 h.q.hv.2 u3 h.b0 h.so hg hw j wax0
   ·exact q0 Kb 6 ζ l m u0 h.b0 h.so h.cz ut av yn hg la hw j wax0 wax1 wax2
   ·exact q0 Kb 7 ζ l d m t u0 h.b0 h.so h.cz ut av yn hg la j wax0 wax1
   ·exact q0 Kb 8 ζ l m t u0 h.b0 h.so h.cz ut av yn hg la j wax0 wax1 wax3
   ·rcases h.uCases with n|⟨n,u4,u8,v0,v1⟩;obtain s|s:=step53 r 22;exact q0 Kb 9 ζ l d u0 u3 h.b0 h.so h.cz v2 yn hg la j wax0 wax2 n s;exact q0 Kb 10 ζ l d m t h.b0 h.so h.cz v2 yn hg la j wax0 wax2 n s;exact q0 Kb 11 ζ l d m t u0 h.b0 h.so h.cz um ay hg j wax0 wax2 u4 u8
   ·rcases h.vCases with n|⟨n,u4,u8,v0,v1,v3⟩;rcases h.ubv high with ⟨s,o⟩|⟨s,o,u5,u6⟩|⟨s,o,u5,u6⟩|⟨s,o,u5,u6,v4⟩|⟨s,o,u5,u6,v4⟩;obtain x|x:=h.byT74 0;exact q0 Kb 12 ζ l m t h.bi h.cz av ay lm high.w5 g0x0 wax0 wax1 wax2 n s x;rcases h.cash67 with u1|⟨u1,v6⟩;exact f0 Y6 1 s u1;obtain u7|u7:=step53 r 21;exact q0 Kb 13 ζ l m u0 u3 h.bi h.cz av yn hg lm u2 wax0 wax1 wax2 x u7;rcases h.uCases with u9|⟨u9,v7,v5,v8,v9⟩;exact q0 Kb 14 ζ l m t h.bi h.cz yn lm j g0x0 wax0 wax1 wax2 n x u7 u9;exact q0 Kb 15 ζ l m t h.bi h.cz um ay lm high.w5 g0x0 wax0 wax1 wax2 n x v5;obtain x|x:=h.byR74 10;exact q0 Ki 0 ζ l m u3 h.bi h.cz ut yn hg lm j wax0 wax1 wax2 n s x;exact q0 Ki 1 ζ l h.q.he.1 t h.bi h.cz ut yn j g0x0 wax0 wax1 wax2 n s o x;obtain x|x:=step53 r 21;exact FQ.f6 Kz 1 m u3 hg lm n o x;obtain u1|u1:=h.byR74 10;exact FQ.f2 Y7 0 m x u1;exact q0 Ki 2 ζ l t h.bi h.cz ut ay lm j g0x0 wax0 wax1 wax2 n s o u1;exact q0 Ki 3 ζ l h.q.he.1 h.bi h.cz ut ay ie lm j g0x0 wax0 wax1 wax2 n s o;exact q0 Ki 3 ζ l h.q.he.1 h.bi h.cz ut ay ie lm j g0x0 wax0 wax1 wax2 n s o;exact q0 Ki 4 ζ l m t h.bi h.cz v2 yn j u2 g0x0 wax0 wax1 wax2 n u4 v3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact q0 Ki 5 ζ l d m t h.bi h.cz ut uv av ay lm j u2 g0x0 wax0 y7
    ·exact q0 Ki 6 ζ l d m t h.bi h.cz ut uv av ay lm j u2 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 Ki 7 ζ d m t h.b0 h.so h.cz ut av yn lm la j u2 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 Ki 8 ζ d m t h.b0 h.so h.cz ut av yn lm la j u2 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 Ki 9 ζ d m t h.b0 h.so h.cz ut av yn lm la j u2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofF3263x34
