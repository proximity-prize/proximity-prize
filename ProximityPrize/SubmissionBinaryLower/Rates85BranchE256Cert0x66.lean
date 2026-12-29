import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18 → w0
private def qA4:Int:=120180148
private def qA5:Int:=83740404
private def qA6:Int:=125610606
private def qA8:Int:=30368460
private def qA9:Int:=72870360
private def qB0:Int:=251221212
private def qB1:Int:=83445440
private def qB3:Int:=360540444
private def qB4:Int:=218611080
private def qB5:Int:=297144680
private def qB9:Int:=41870202
private def qC0:Int:=250336320
private def qC1:Int:=91105380
private def qC2:Int:=15352307540
private def qC6:Int:=-491588661
private def qC7:Int:=89143404
private def qC9:Int:=2560439952
private def qD2:Int:=29714468
private def qD3:Int:=1802702220
private def qD4:Int:=1093055400
private def qD5:Int:=20935101
private def qD6:Int:=1621116361
private def qE1:Int:=769145656
private def qE3:Int:=126501492
private def qE4:Int:=125168160
private def qE5:Int:=180270222
private def qE6:Int:=109305540
private def qE7:Int:=455526900
private def qF0:Int:=59428936
private def qF4:Int:=853479984
private def qF5:Int:=417227200
private def qF6:Int:=151842300
private def qF7:Int:=364351800
private def qF8:Int:=45552690
private def qG0:Int:=518381248
private def qG1:Int:=600900740
private def qG2:Int:=1251681600
private def qG3:Int:=1112670608
private def qG4:Int:=6697666856
private def qG5:Int:=421671640
private def qG6:Int:=6830754748
private def qH2:Int:=-1474765983
private def qH3:Int:=891434040
private def qI1:Int:=19190153
private def qI2:Int:=1265014920
private def qI3:Int:=1785285792
private def qI4:Int:=3639532164
private def qI5:Int:=2844933280
private def qI6:Int:=8331060796
private def qK2:Int:=457721337
private def qK3:Int:=583331943
private def qK9:Int:=1256106060
private def qL7:Int:=14857234
private def qL8:Int:=21083582
private def qL9:Int:=98460827
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay72PriceProofG25663x799
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C6:List FQ.C:=[⟨[Xoa,X0,X5j,X51,X9,X1,X5,Xg,X6,X3,X2,X4e,Xf,Xes,Xjf,Xb,X6w,Xit],[20,qF5,qG1,qF6,1345580770,2066221800,3754024120,5563353040,418702020,2000,4267399920,95950765,11275097900,-2457943305,qF7,3845728280,44571702,104000638]⟩,⟨[Xoa,X0,X5j,X51,X9,X1,X5,Xg,X6,X3,X1g,Xq,X4e,Xm,Xf,Xu6,X10k,X28],[4,qB1,qA4,qA8,694443642,650832850,3626852700,599489734,qA5,400,38345354,143763264,200061070,532417178,3088744708,-481970509,qA9,qL8]⟩,⟨[Xoa,X0,X5j,X51,X9,X5,X12,X6,X3,Xq,X4e,Xl,Xm,Xf,Xu6,X10k,X4v,Xb4],[108,2253026880,3244863996,819948420,22207396228,94089990116,2412800752,2260990908,10800,5610105608,2259111418,14049634788,13996293696,73968494700,-11441935007,1967499720,492693260,qE3]⟩,⟨[Xoa,X0,X5j,X51,Xc,X1,X6,X3,X2k,X8,Xk,X4e,Xl,Xm,Xu6,X10k,X4v,Xh2],[6,qE4,qE5,qF8,487304330,2029272180,qA6,600,3382529370,qE3,777571872,1945924576,2300839680,1669005912,-1545872249,qE6,qD2,3828246390]⟩,⟨[Xoa,X0,X5j,X51,X9,X1,X5,Xg,X6,X3,X2k,X2,X4e,Xf,Xu6,X10k,Xb,Xj1],[4,qB1,qA4,qA8,224544452,413244360,1939383544,qG0,qA5,400,qB5,qF4,219297374,3146453620,qC6,qA9,qE1,qD2]⟩,⟨[Xoa,X0,X5j,X51,Xc,X1,X5,X6,X3,X2k,X8,Xk,X4e,Xm,Xf,Xu6,X10k,X7g],[4,qB1,qA4,qA8,445653020,1007533720,1193277960,qA5,400,qH3,84334328,1706959968,219297374,1706959968,769296180,qC6,qA9,qD2]⟩,⟨[Xoa,X0,X5j,X51,X5,X12,X6,X3,X2,X1r,X4e,Xm,Xf,Xu6,X10k,Xb,X96,Xj2],[4,qB1,qA4,qA8,1258351280,128000,qA5,400,393276576,413116360,219297374,253645228,2255147580,qC6,qA9,308942248,445653020,qD2]⟩,⟨[Xoa,X0,X5j,X51,Xc,X1,X6,X3,X2k,X8,Xk,X4e,Xl,Xm,Xu6,X10k,X4v,X6h],[60,qG2,qD3,qE7,4235002235,31777460970,qK9,6000,29997047310,qI2,7775718720,2870178070,23008396800,16690059120,-7164188645,qD4,41928254,382824639]⟩,⟨[Xoa,X0,X5j,X51,Xc,X1,X6,X3,X2k,X8,Xk,X4e,Xl,Xm,Xf,Xu6,X10k,X6w],[4,qB1,qA4,qA8,450352260,1597123840,qA5,400,2080012760,84334328,qG0,219297374,1183879480,qG3,175006820,qC6,qA9,qD2]⟩,⟨[Xoa,X0,X5j,X51,X9,X1,X5,Xg,X6,X3,X1g,Xq,X4e,Xm,Xf,X253,X1ly,X28],[4,qB1,qA4,qA8,694443642,650832850,3626852700,599489734,qA5,400,38345354,143763264,390550139,532417178,3088744708,481970509,qA9,qL8]⟩,⟨[Xoa,X0,X5j,X51,X9,X5,X12,X6,X3,X8,Xq,X4e,Xl,Xm,Xf,X253,X1ly,X4v],[12,qC0,qB3,qC1,1731905720,9250336552,221236568,qB0,1200,253002984,670197472,366779745,1434569040,1555143744,7656492780,1177621303,qB4,qF0]⟩,⟨[Xhv,X0,X6s,X5m,Xc,X1,Xd,X7,Xe,X4,Xa,X8,Xr,X6a,Xbb,Xw5,Xtb,X2g],[12,qC0,qB3,qC1,9211384524,2127294880,702480944,1112364328,1363585540,1200,178286808,253002984,5120879904,6021480213,9286025204,qL9,qB4,6484465444]⟩,⟨[Xhv,X6s,X5m,Xc,X1,X7,Xe,X4,Xa,X8,Xr,Xqr,X6a,Xh,X46,X1ap,X2fe,X33e],[12,qB3,qC1,6861969388,8611760324,1112364328,1363585540,1200,178286808,253002984,5120879904,qC0,94387182,702480944,3432569364,3051896080,557372413,qB4]⟩,⟨[Xhv,X0,X1,X6,X4,Xa,X8,Xk,X1w,X1r,X6a,Xv,X8h,X14f,X12m,X17e,Xi,X4b],[1,20861360,211431522,qD5,100,qL7,qL8,340896385,21000,767615377,5996,-194422981,306908807,30045037,7592115,18217590,939808584,340875385]⟩,⟨[Xhv,X0,Xc,X5,X7,Xe,X4,Xa,X8,X1e,X6a,X1d,X8h,X14f,X12m,X17e,X92,Xo],[6,qE4,3999886000,2361172496,qK2,qK3,600,qC7,qE3,605806262,35976,1416674057,1841452842,qE5,qF8,qE6,3954639690,qC9]⟩,⟨[Xhv,X0,Xc,X1,X6,X4,Xa,X1w,X30,X6a,Xv,X8h,X14f,X12m,X17e,Xi,X41,X2d],[1,20861360,767615377,211431522,qD5,100,qL7,340896385,426739992,5996,146452404,306908807,30045037,7592115,18217590,939808584,767636377,qL8]⟩]
private theorem K3:FQ.allOk 17 C6=true:=by decide +kernel
@[reducible] private noncomputable def C8:List FQ.C:=[⟨[Xoa,X0,X5j,X51,Xc,X6,X3,X2k,X8,X169,Xk,Xre,X4e,Xl,Xm,Xes,Xjf,X4v,Xh2],[6,qE4,qE5,qF8,487304330,qA6,600,1353257190,qE3,2029272180,777571872,2029272180,837274487,2300839680,1669005912,-1545872249,qE6,qD2,3828246390]⟩,⟨[Xoa,X0,X5j,X51,X9,X5,X6,X3,X2k,X169,X2,Xux,X4e,Xm,Xf,Xes,Xjf,Xb,Xkx],[4,qB1,qA4,qA8,478253680,1555367960,qA5,400,qB5,206622180,154053736,206622180,qI1,699426248,1957874900,qC6,qA9,69719408,qD2]⟩,⟨[Xoa,X0,X5j,X51,X9,X5,X6,X3,X2k,X169,X2,Xux,X4e,Xm,Xf,Xes,Xjf,Xb,Xic],[12,qC0,qB3,qC1,1731905720,4666103880,qB0,1200,594289360,619866540,462161208,619866540,57570459,2098278744,5873624700,qH2,qB4,209158224,qL7]⟩,⟨[Xoa,X0,X5j,X51,X9,X5,X6,X3,X2k,X169,X2,Xux,X4e,Xm,Xf,Xes,Xjf,Xb,Xhy],[12,qC0,qB3,qC1,2326195080,5854682600,qB0,1200,qB5,619866540,462161208,619866540,57570459,2098278744,6467914060,qH2,qB4,209158224,7428617]⟩,⟨[Xhv,X0,X6s,X5m,Xc,Xd,X1,X4a,X7,Xe,X4,X5y,X2f,X1w,X6a,Xbb,X1r1,X2g,Xbi],[2,41722720,60090074,15184230,1463349122,1234898832,893022827,582327648,101338974,143209176,200,19172677,71881632,532417178,276826956,804507650,36435180,709162632,10541791]⟩,⟨[Xhv,X0,X6s,X5m,Xc,Xd,X1,X4a,X6,X4,X5y,X2f,X1w,X6a,Xbb,X8z,X1r1,X2g,Xb],[2,41722720,60090074,15184230,1515063591,1859450005,1002516267,283577111,qB9,200,20167163,20167163,831167715,22232156,549912850,3182435,36435180,581865232,34211276]⟩,⟨[Xhv,X0,X6s,X5m,Xc,X1,X5,X3i,X7,Xe,X4,Xa,X8,X2f,X6a,Xbb,Xb3,X1r1,X9v],[20,qF5,qG1,qF6,qC2,qG4,qI3,qI4,4015429028,4434131048,2000,qB5,qG5,qI5,1553947808,qG6,151790219,qF7,6484465444]⟩,⟨[Xhv,X0,X6s,X5m,Xc,X1,X5,X3i,X7,Xe,X4,Xa,X8,X2f,X6a,Xbb,Xw5,Xtb,X9v],[20,qF5,qG1,qF6,qC2,qG4,qI3,qI4,4015429028,4434131048,2000,qB5,qG5,qI5,309102189,qG6,1244845619,qF7,6484465444]⟩,⟨[Xhv,X6s,X5m,Xc,X1,Xd,X6,X4,X8,X5y,Xr,X2f,Xqr,X6a,X46,X1ap,X4r,X33f,Xha],[4,qA4,qA8,2685978136,4245106820,2171132240,qA5,400,84334328,qF0,1528673160,qF0,qB1,1335719753,1144189788,325054436,2076732772,313301853,qA9]⟩,⟨[Xhv,X6s,X5m,Xc,X1,X6,X4,X8,X5y,Xr,X2f,Xqr,X6a,Xh,X46,X1ap,X4r,Xzw,Xtb],[4,qA4,qA8,4857110376,4245106820,qA5,400,84334328,qF0,1528673160,qF0,qB1,1379360579,2171132240,1144189788,325054436,2076732772,313301853,qA9]⟩,⟨[Xhv,X0,Xc,X1,X7,Xe,X4,Xa,X8,Xr,X6a,Xbb,Xh,X1d,Xwq,Xu3,X1da,X33g,X8v],[6,qE4,4956932734,1063647440,qK2,qK3,600,qC7,qE3,qC9,2429815851,4643012602,351240472,qL9,qE5,qF8,1395293449,qE6,qD6]⟩,⟨[Xhv,X0,Xc,X1,Xd,X7,Xe,X4,Xa,X8,Xr,X6a,Xbb,X1d,X1db,X1fp,X18,X33h,X8v],[6,qE4,4605692262,1063647440,351240472,qK2,qK3,600,qC7,qE3,qC9,1979931404,4643012602,qL9,qD6,qE5,qF8,qE6,qD6]⟩,⟨[Xhv,X0,Xc,X1,X7,Xe,X4,Xa,X8,Xr,X6a,Xbb,Xh,X1d,Xwq,Xu3,X1fq,X17e,X8v],[6,qE4,4956932734,1063647440,qK2,qK3,600,qC7,qE3,qC9,1169506513,4643012602,351240472,qL9,qE5,qF8,1395293449,qE6,qD6]⟩,⟨[Xhv,Xc,X1,X7,Xe,X4,Xa,X2,Xr,X1r,Xqr,X6a,X1d,X3o,Xwq,Xu3,X1k5,X33i,X8v],[6,3383937642,1625406006,qK2,qK3,600,qC7,qE3,1085682348,1221754620,qE4,272886510,qL9,912999038,qE5,qF8,498673446,qE6,553739532]⟩,⟨[Xhv,X0,X5m,Xc,X5,X7,Xe,X4,Xa,X2,X2f,X6a,Xbb,X8r,X7k,X29,X1k6,Xj,X2a1],[84,1752354240,637737660,46346763828,19647217008,38330154076,3822846880,8400,1248007656,1771020888,10768039184,3184493382,32021594260,18132927840,qI6,-28900967024,6894563759,2523783108,1530277560]⟩,⟨[Xhv,X0,X6s,X5m,Xc,X1,X3i,X7,X4,Xa,X8,X2f,X6a,Xbb,X8r,X29,X1fr,Xoi,Xo],[20,qF5,qG1,qF6,10918176492,2263535808,990686908,8449560076,2000,qB5,qG5,1059647488,5521751,qG6,4434131048,-6484465444,1244845619,qF7,5355857376]⟩]
private theorem K4:FQ.allOk 18 C8=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChD {P:ℤ} (hp0:2048≤P):Rules53 .g P ⟨1000003000,979067899,-939808584,194443981,573192396,-767620377,-146452404,0,20861360,5000,14857234,21083582,-306908807,100,30045037,7592115,18217590⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hL
  have x:=h.q.hX
  have y:=h.q.hv.1
  have d:=h.q.hi
  have u3:=h.q.he.1
  have u4:=h.q.hr
  have u5:=h.limit
  have u7:=h.pay.pole.1
  have u8:=h.q.ha
  have v0:=h.pay.pos
  have v1:=h.q.he.2
  have v6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,m,v4,v5⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩;linarith only[ζ,s,d,h.bi,h.cz,v0,u7,un,ue,ezr,erz,kwz,l,m,v4,v5];rcases h.noGPay with u1|⟨u1,v3⟩|u1;linarith only[u3,y,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,l,u1];rcases h.cash67 with j|⟨j,o⟩;exact FQ.f1 Y8 0 u1 j;linarith only[ζ,s,t,x,u3,d,y,u4,u8,h.bi,h.cz,v6,hmin,ezr,erz,l,m,o];rcases h.ucJ with ⟨j,o⟩|⟨j,o⟩|⟨j,o,u6,u2⟩|⟨j,o,u6,u2⟩|⟨j,o,u6,u2⟩|⟨j,o,u6,u2⟩|⟨j,o,u6,u2⟩;rcases h.cash67 with n|⟨n,u9⟩;exact FQ.f1 Y8 0 j n;linarith only[ζ,s,t,x,u3,d,y,u4,h.bi,h.cz,av,ur,hmin,erz,l,m,u1,u9];linarith only[ζ,s,t,x,v1,h.bi,h.cz,u5,u7,h.oddLimit,un,ay,hmin,ez,ezr,l,m,u1,o];linarith only[ζ,s,t,x,u3,d,y,u4,h.bi,h.cz,u5,ut,hmin,erz,l,m,j,u2];rcases h.zero66 with n|n|n|n;exact FQ.f1 Y8 1 j n;exact FQ.f3 Y1 0 o n;rcases h.zero67 with u0|u0|u0|⟨u0,v2⟩|u0|u0|u0;exact FQ.f1 Y8 1 j u0;exact FQ.f3 Y1 0 o u0;linarith only[ζ,s,t,x,u3,d,h.bi,h.cz,u5,ut,hmin,ezr,erz,hz.hw,l,m,j,u0];linarith only[ζ,s,t,x,u3,y,h.bi,h.cz,u5,h.oddLimit,ut,yn,hmin,ezr,erz,l,m,j,v2];linarith only[ζ,v0,s,t,x,u3,y,u8,h.bi,h.cz,ut,hmin,erz,l,m,j,u2,u0];linarith only[ζ,s,t,x,u3,y,h.bi,h.cz,u5,h.oddLimit,ut,yn,hmin,ezr,erz,l,m,j,u0];linarith only[ζ,s,t,x,u3,y,h.bi,h.cz,u5,h.oddLimit,ut,yn,hmin,ezr,erz,l,m,j,u0];rcases h.zero67 with u0|u0|u0|⟨u0,v2⟩|u0|u0|u0;exact FQ.f1 Y8 1 j u0;exact FQ.f3 Y1 0 o u0;linarith only[ζ,s,t,x,u3,d,y,h.bi,h.cz,ut,hmin,ezr,erz,l,m,j,n,u0];linarith only[ζ,s,t,x,d,y,u4,h.bi,h.cz,ut,ue,hmin,erz,l,m,j,n,v2];linarith only[ζ,s,t,x,d,y,u4,u8,h.bi,h.cz,ut,hmin,erz,l,m,j,u2,u0];linarith only[ζ,s,t,x,d,y,u4,h.bi,h.cz,ut,ue,hmin,erz,l,m,j,n,u0];linarith only[ζ,v0,s,t,x,d,y,u4,h.bi,h.cz,ut,hmin,erz,l,m,j,n,u0];linarith only[ζ,s,t,x,y,u8,h.bi,h.cz,re,ut,ue,hmin,erz,l,m,j,u6,u2];rcases h.zero67 with n|n|n|⟨n,u9⟩|n|n|n;exact FQ.f1 Y8 1 j n;exact FQ.f3 Y1 0 o n;linarith only[ζ,s,t,x,u3,d,y,u4,h.bi,h.cz,u5,ut,hmin,erz,l,m,j,n];linarith only[ζ,s,t,x,d,y,u4,h.bi,h.cz,u5,ut,ue,hmin,erz,l,m,j,u9];linarith only[ζ,s,t,x,u3,d,y,u4,h.bi,h.cz,ut,hmin,erz,l,m,j,u2,n];linarith only[ζ,s,t,x,d,y,u4,h.bi,h.cz,u5,ut,ue,hmin,erz,l,m,j,n];linarith only[ζ,v0,s,t,x,d,y,u4,h.bi,h.cz,u5,ut,hmin,erz,l,m,j,n];rcases h.zero67 with n|n|n|⟨n,u9⟩|n|n|n;exact FQ.f1 Y8 1 j n;exact FQ.f3 Y1 0 o n;linarith only[ζ,s,t,x,u3,d,y,u4,h.bi,h.cz,u5,ut,hmin,erz,l,m,j,n];linarith only[ζ,s,t,x,d,y,u4,h.bi,h.cz,u5,ut,ue,hmin,erz,l,m,j,u9];linarith only[ζ,s,t,x,u3,d,y,u4,h.bi,h.cz,ut,hmin,erz,l,m,j,u2,n];linarith only[ζ,s,t,x,d,y,u4,h.bi,h.cz,u5,ut,ue,hmin,erz,l,m,j,n];linarith only[ζ,v0,s,t,x,d,y,u4,h.bi,h.cz,u5,ut,hmin,erz,l,m,j,n];rcases h.noGPay with u1|⟨u1,v3⟩|u1;linarith only[u3,y,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,l,u1];rcases h.cash67 with j|⟨j,o⟩;exact FQ.f1 Y8 0 u1 j;linarith only[ζ,s,t,x,u3,d,y,u4,h.bi,h.cz,v6,av,hmin,ezr,erz,l,m,o];rcases h.ucJ with ⟨j,o⟩|⟨j,o⟩|⟨j,o,u6,u2⟩|⟨j,o,u6,u2⟩|⟨j,o,u6,u2⟩|⟨j,o,u6,u2⟩|⟨j,o,u6,u2⟩;linarith only[ζ,s,t,x,u3,y,u8,h.bi,h.cz,av,hmin,ez,ezr,erz,l,m,u1,o];linarith only[ζ,s,t,x,v1,d,h.bi,h.cz,u5,u7,un,hmin,ez,ezr,l,m,u1,o];linarith only[ζ,s,t,x,u3,d,y,u4,h.bi,h.cz,u5,ut,hmin,erz,l,m,j,u2];linarith only[ζ,s,t,x,v1,d,y,h.bi,h.cz,u5,u7,un,hmin,ezr,erz,l,m,u2];linarith only[ζ,s,t,x,y,u8,h.bi,h.cz,ut,ue,hmin,ezr,erz,l,m,j,u6,u2];linarith only[ζ,s,t,x,v1,d,h.bi,h.cz,u5,u7,un,hmin,ez,ezr,l,m,u1,u2];linarith only[ζ,s,t,x,v1,d,h.bi,h.cz,u5,u7,un,hmin,ez,ezr,erz,l,m,u2];rcases h.noGPay with u1|⟨u1,v3⟩|u1;linarith only[u3,y,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,l,u1];rcases h.cash67 with j|⟨j,o⟩;exact FQ.f1 Y8 0 u1 j;linarith only[ζ,s,t,x,u3,d,y,u4,h.bi,h.cz,v6,av,hmin,ezr,erz,l,m,o];linarith only[ζ,s,t,x,u3,y,u8,h.bi,h.cz,u7,av,hmin,ez,ezr,erz,l,m,u1];linarith only[ζ,s,t,x,d,h.bi,h.cz,v0,ut,uv,uk,hmin,ez,kz,kwz,l,m]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hL
  have s:=h.q.hX
  have t:=h.q.he.2
  have x:=h.q.hi
  have y:=h.pay.pole.1
  have d:=h.q.hv.2
  have u0:=h.pay.floor
  have u1:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j,l⟩|⟨j,l⟩|⟨j,l,o⟩|⟨j,l,o⟩|⟨j,l⟩
  ·rcases hf with m|m
   ·by_cases tt:0<T
    ·exact LB fun ζ=>w0 K4 4 ζ h.q.hc n s t d x h.q.hK h.b0 h.so h.cz u0 av uk hmin hg l m (h.pay.fixed67 tt)
    ·exact LB fun ζ=>w0 K4 5 ζ h.q.hc n s t d x h.q.hK h.bi h.cz u0 av uk hmin hg lf l m (le_of_not_gt tt)
   ·exact LB fun ζ=>w0 K4 6 ζ h.q.hc n s t x h.q.hv.1 h.q.ha h.b0 h.so h.cz u1 y av hmin hg j l m
  ·rcases hf with m|m;exact LB fun ζ=>q0 K3 11 ζ h.q.hc n s t x d h.b0 h.so h.cz u1 y uv hmin hg j l m;exact LB fun ζ=>w0 K4 7 ζ h.q.hc n s t x h.q.hv.1 h.q.ha h.b0 h.so h.cz u1 y av hmin hg j l m
  ·exact LB fun ζ=>q0 K3 12 ζ n s t x h.b0 h.so h.cz u1 y uv cm hmin ie gr her j o
  ·exact LB fun ζ=>w0 K4 8 ζ n s t x d h.bi h.cz y u0 uv av cm hmin gr her hw j o
  ·exact LB fun ζ=>w0 K4 9 ζ n s t x h.bi h.cz y u0 uv av cm hmin ie gr her hw j l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have m:=h.pay.pos
  have n:=h.q.hi
  have s:=h.q.hc
  have x:=h.pay.pole.1
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;linarith only[ζ,s,l,n,d,h.q.ha,h.b0,h.so,h.cz,m,x,av,hmin,hg,hs,hX,lmu,wax0,wax1,j];linarith only[ζ,s,l,n,h.b0,h.so,h.cz,m,x,uv,hmin,hg,ie,hs,lmu,xmu,wax0,wax1,j]
   ·rcases nu with j|j;linarith only[ζ,s,l,n,d,h.q.ha,h.b0,h.so,h.cz,m,x,av,hmin,hg,hs,wax0,wax1,wax2,wax3,j];linarith only[ζ,s,l,n,h.q.hv.2,h.b0,h.so,h.cz,m,x,uv,hmin,hg,hs,wax0,wax1,wax2,wax3,j]
   ·rcases nu with j|j;linarith only[ζ,s,l,n,d,h.q.ha,h.b0,h.so,h.cz,m,x,av,hmin,hg,hs,lmu,xmu,wax0,wax3,j];linarith only[ζ,s,l,n,h.b0,h.so,h.cz,m,x,uv,hmin,hg,ie,hs,lmu,xmu,wax0,wax3,j]
   ·rcases h.vCases with j|⟨j,u3,u4,u5,u6,u1⟩
    ·obtain o|o:=step53 w 0;linarith only[ζ,s,n,h.bi,h.cz,m,x,un,uk,ue,hmin,hk,g0x0,wax0,wax1,wax2,j,o];rcases h.uCases with u0|⟨u0,u2,u7,u8,u9⟩;linarith only[ζ,s,l,d,h.b0,h.so,h.cz,m,x,re,hmin,hs,g0x0,wax0,wax1,wax2,o,u0];linarith only[ζ,s,l,n,h.bi,h.cz,m,uk,ur,hmin,hk,g0x0,wax0,wax1,wax2,j,u0,u2]
    ·have vr:=hv j
     obtain o|o:=h.byR74 0;exact FQ.f2 Y23 0 l vr o;linarith only[ζ,s,l,n,h.b0,h.so,h.cz,m,x,hmin,hs,g0x0,wax0,wax1,wax2,j,u1,o]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,l,n,d,h.q.ha,h.b0,h.so,h.cz,m,x,av,cm,hmin,hs,hL,hX,lmu,g0x0,y,j];linarith only[ζ,l,n,h.b0,h.so,h.cz,m,ut,uv,ue,cm,hmin,hs,rv,lmu,xmu,g0x0,y,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.he.2
  have s:=h.q.hX
  have o:=h.q.hL
  have d:=h.q.hc
  have u1:=h.q.hi
  have u2:=h.q.hv.1
  have u4:=high.w2
  have u5:=h.q.ha
  have u7:=h.pay.pos
  have v4:=h.q.hv.2
  have v5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=l;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[u2,v4,u5,h.b0,h.so,hmin,hg,hw,l,wax0]
   ·linarith only[u2,v4,u5,h.b0,h.so,hmin,hg,hw,l,wax0]
   ·linarith only[ζ,d,s,m,u2,h.b0,h.so,h.cz,u7,ut,av,hmin,hg,la,hw,l,wax0,wax1,wax2]
   ·rcases h.uCases with j|⟨j,n,u0,t,v1⟩;linarith only[ζ,d,o,s,m,u1,u5,h.b0,h.cz,u7,h.pay.pole.1,av,hmin,hg,la,l,wax0,wax1,j];linarith only[ζ,d,o,s,m,u1,h.b0,h.so,h.cz,u7,um,uv,hmin,hg,l,wax0,wax1,n,u0]
   ·linarith only[ζ,d,m,u1,u2,h.b0,h.so,h.cz,u7,ut,av,hmin,hg,la,l,wax0,wax1,wax2,wax3]
   ·linarith only[ζ,d,o,m,u1,u2,h.b0,h.so,h.cz,u7,ut,av,hmin,hg,la,l,wax0,wax1,wax2]
   ·rcases h.ubv high with ⟨j,n⟩|⟨j,n,u0,t⟩|⟨j,n,u0,t⟩|⟨j,n,u0,t,v1⟩|⟨j,n,u0,t,v1⟩;rcases h.cash67 with x|⟨x,u3⟩;exact FQ.f1 Y8 0 j x;linarith only[ζ,d,s,m,u1,h.bi,h.cz,v5,uv,av,hmin,lm,l,u4,g0x0,wax0,wax1,wax2,u3];linarith only[ζ,d,s,m,u2,u5,h.bi,h.cz,ut,hmin,l,u4,g0x0,wax0,wax1,wax2,j,u0,t];rcases h.vCases with x|⟨x,u3,v2,u8,v9,y2⟩;obtain u6|u6:=step53 r 1365;linarith only[m,u5,hmin,hg,lm,n,x,u6];obtain u9|u9:=ubV hkpe (by decide) 427;linarith only[u1,u5,lm,l,u4,g0x0,wax0,n,u6,u9];obtain v3|v3:=ubV hgap (by decide) 342;linarith only[ζ,d,s,m,u1,h.bi,h.cz,ut,lm,l,g0x0,wax0,wax1,wax2,j,t,x,u9,v3];obtain v6|v6:=ubV hwke (by decide) 2226;obtain v0|v0:=ubV htri (by decide) (-1);linarith only[m,u5,lm,n,x,v0];linarith only[m,l,g0x0,wax0,v3,v6,v0];obtain v0|v0:=ubV hgre (by decide) 1;obtain v7|v7:=h.byH74 128;linarith only[l,g0x0,wax0,v3,v6,v7];linarith only[ζ,d,s,m,u1,h.bi,h.cz,ut,lm,l,g0x0,wax0,wax1,wax2,j,t,x,v0,v7];linarith only[m,u5,lm,l,u4,n,v0];linarith only[m,u1,u4,u0,x,u3];linarith only[ζ,d,s,u2,v4,h.bi,h.cz,ut,hmin,ie,lm,l,g0x0,wax0,wax1,wax2,j,n,t];linarith only[ζ,d,s,m,u2,h.bi,h.cz,ut,hmin,ie,lm,l,g0x0,wax0,wax1,wax2,j,n,t]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.ubv high with ⟨j,n⟩|⟨j,n,u0,t⟩|⟨j,n,u0,t⟩|⟨j,n,u0,t,v1⟩|⟨j,n,u0,t,v1⟩;rcases h.cash67 with x|⟨x,u3⟩;exact FQ.f1 Y8 0 j x;linarith only[ζ,d,o,s,m,u1,h.bi,h.cz,v5,uv,av,hmin,lm,l,u4,g0x0,wax0,y7,u3];linarith only[ζ,d,o,s,m,u2,u5,h.bi,h.cz,ut,hmin,l,u4,g0x0,wax0,y7,j,u0,t];linarith only[ζ,d,o,s,m,u1,h.bi,h.cz,ut,uv,hmin,l,u4,high.w5,g0x0,wax0,y7,j,t];linarith only[ζ,d,o,s,u2,v4,h.bi,h.cz,ut,hmin,ie,lm,l,g0x0,wax0,y7,j,n,t];linarith only[ζ,d,o,s,m,u2,h.bi,h.cz,ut,hmin,ie,lm,l,g0x0,wax0,y7,j,n,t]
    ·rcases h.ubv high with ⟨j,n⟩|⟨j,n,u0,t⟩|⟨j,n,u0,t⟩|⟨j,n,u0,t,v1⟩|⟨j,n,u0,t,v1⟩;rcases h.cash67 with x|⟨x,u3⟩;exact FQ.f1 Y8 0 j x;linarith only[ζ,d,o,s,m,u1,h.bi,h.cz,v5,uv,av,hmin,lm,l,u4,g0x0,wax1,ge8,u3];linarith only[ζ,d,o,s,m,u2,u5,h.bi,h.cz,ut,hmin,l,u4,g0x0,wax1,ge8,j,u0,t];linarith only[ζ,d,o,s,m,u1,h.bi,h.cz,ut,uv,hmin,l,u4,high.w5,g0x0,wax1,ge8,j,t];linarith only[ζ,d,o,s,m,u2,h.bi,h.cz,ut,hmin,ie,lm,l,g0x0,wax1,ge8,j,n,t];linarith only[ζ,d,o,s,m,u2,h.bi,h.cz,ut,hmin,ie,lm,l,g0x0,wax1,ge8,j,n,t]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with j|⟨j,n⟩|j;linarith only[ζ,o,s,m,u1,u2,h.b0,h.so,h.cz,u7,ut,av,hmin,la,l,g0x0,g0x1,y,j];linarith only[ζ,s,m,u1,u2,h.b0,h.so,h.cz,u7,ut,av,hmin,la,l,g0x0,g0x1,y,j,n];rcases h.ubv high with ⟨x,u3⟩|⟨x,u3,v2,u8⟩|⟨x,u3,v2,u8⟩|⟨x,u3,v2,u8,v9⟩|⟨x,u3,v2,u8,v9⟩;rcases h.cash67 with u6|⟨u6,v8⟩;exact FQ.f1 Y8 0 x u6;linarith only[ζ,o,s,m,u1,h.bi,h.cz,v5,uv,av,hmin,lm,l,u4,g0x0,g0x1,y,j,v8];linarith only[ζ,o,s,m,u2,u5,h.bi,h.cz,ut,hmin,l,u4,g0x0,g0x1,y,j,x,v2,u8];rcases h.vCases with u6|⟨u6,v8,y3,y4,y5,y6⟩;obtain u9|u9:=ubV hgre (by decide) 1;linarith only[ζ,o,s,m,u1,h.bi,h.cz,ut,hmin,lm,l,g0x0,g0x1,y,j,x,u8,u6,u9];linarith only[m,u5,lm,l,u4,u3,u9];linarith only[m,u1,u4,v2,u6,v8];linarith only[ζ,o,s,m,u2,h.bi,h.cz,ut,hmin,ie,lm,l,g0x0,g0x1,y,j,x,u3,u8];linarith only[ζ,o,s,m,u2,h.bi,h.cz,ut,hmin,ie,lm,l,g0x0,g0x1,y,j,x,u3,u8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with j|⟨j,n,u0⟩|j;linarith only[ζ,o,s,m,u1,u2,h.b0,h.so,h.cz,u7,ut,av,cm,hmin,la,l,g0x0,y,j];linarith only[ζ,m,u1,h.b0,h.so,h.cz,u7,ut,av,cm,hmin,lm,la,l,g0x0,y,j,n,u0];linarith only[ζ,o,s,m,v4,h.bi,h.cz,v5,ut,uv,av,cm,hmin,lm,l,u4,g0x0,y,j]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,o,s,m,u1,h.b0,h.so,h.cz,u7,ut,av,hmin,lm,la,l,u4,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofG25663x799

section ProofsLocalPay72PriceProofG25663x789
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChC:Rules53 .g 1024 ⟨1000003000,979067899,-939808584,195510764,572125613,-767620377,-146989300,0,20948713,5000,13957234,980190533,-306042111,100,29892114,7951991,18069298⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have t:=h.q.hX
  have y:=h.pay.pole.1
  have o:=h.q.hi
  have d:=h.q.hv.1
  have u1:=h.q.hr
  have u4:=h.limit
  have u6:=h.q.he.1
  have u9:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,l,v0,v1⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩;linarith only[ζ,n,o,h.bi,h.cz,h.pay.pos,y,un,ue,ezr,erz,kwz,j,l,v0,v1];rcases h.ucJ with ⟨u2,u0⟩|⟨u2,u0⟩|⟨u2,u0,u5,u3⟩|⟨u2,u0,u5,u3⟩|⟨u2,u0,u5,u3⟩|⟨u2,u0,u5,u3⟩|⟨u2,u0,u5,u3⟩;linarith only[ζ,n,s,t,u6,d,h.q.hv.2,u1,h.bi,h.cz,av,ezr,erz,j,l,u2,u0];linarith only[ζ,n,s,t,o,h.bi,h.cz,u4,y,ut,uv,rb,ez,ezr,j,l,u0];linarith only[ζ,n,s,t,u6,o,d,u1,h.bi,h.cz,u4,y,ut,erz,j,l,u3];rcases h.zero66 with x|x|x|x;exact FQ.f1 Ym 0 u2 x;exact FQ.f3 Y1 0 u0 x;rcases h.zero67 with m|m|m|⟨m,u7⟩|m|m|m;exact FQ.f1 Ym 0 u2 m;exact FQ.f3 Y1 0 u0 m;linarith only[ζ,n,s,t,u6,o,u1,h.bi,h.cz,u4,y,ut,erz,hz.hw,j,l,m];linarith only[ζ,n,s,t,o,d,u1,h.bi,h.cz,u4,y,ut,erz,j,l,x,u7];linarith only[ζ,n,s,t,o,d,u1,h.bi,h.cz,y,ut,erz,j,l,u3,x,m];linarith only[ζ,n,s,t,o,d,u1,h.bi,h.cz,u4,y,ut,erz,j,l,x,m];linarith only[ζ,n,s,t,o,d,u1,h.bi,h.cz,u4,y,ut,erz,j,l,x,m];rcases h.zero67 with m|m|m|⟨m,u7⟩|m|m|m;exact FQ.f1 Ym 0 u2 m;exact FQ.f3 Y1 0 u0 m;linarith only[ζ,n,s,t,o,d,h.bi,h.cz,y,un,ezr,erz,j,l,u3,x,m];linarith only[ζ,n,s,t,o,d,u1,h.bi,h.cz,y,ut,ue,erz,j,l,x,u7];linarith only[ζ,n,s,t,o,d,u1,h.q.ha,h.bi,h.cz,y,ut,erz,j,l,u3,m];linarith only[ζ,n,s,t,o,d,u1,h.bi,h.cz,y,ut,ue,erz,j,l,x,m];linarith only[ζ,n,s,t,o,d,u1,h.bi,h.cz,y,ut,ue,erz,j,l,x,m];linarith only[ζ,n,s,t,d,h.q.ha,h.bi,h.cz,y,re,ut,ue,erz,j,l,u5,u3];rcases h.noGPay with x|⟨x,u8⟩|x;linarith only[u6,d,h.q.hv.2,h.b0,h.so,az,hz.hw,j,x];exact FQ.f1 Ym 0 u2 x;rcases h.zero67 with m|m|m|⟨m,u7⟩|m|m|m;exact FQ.f1 Ym 0 u2 m;exact FQ.f3 Y1 0 u0 m;linarith only[ζ,n,s,t,u6,o,d,u1,h.bi,h.cz,u4,y,ut,erz,j,l,m];linarith only[ζ,n,s,t,o,d,u1,h.bi,h.cz,u4,y,ut,ue,erz,j,l,u7];linarith only[ζ,n,s,t,u6,o,d,u1,h.bi,h.cz,y,ut,erz,j,l,u3,m];linarith only[ζ,n,s,t,o,d,u1,h.bi,h.cz,u4,y,ut,ue,erz,j,l,m];linarith only[ζ,n,s,t,o,d,u1,h.bi,h.cz,u4,y,ut,ue,erz,j,l,m];rcases h.zero67 with x|x|x|⟨x,u8⟩|x|x|x;exact FQ.f1 Ym 0 u2 x;exact FQ.f3 Y1 0 u0 x;linarith only[ζ,n,s,t,u6,o,d,u1,h.bi,h.cz,u4,y,ut,erz,j,l,x];linarith only[ζ,n,s,t,o,d,u1,h.bi,h.cz,u4,y,ut,ue,erz,j,l,u8];linarith only[ζ,n,s,t,u6,o,d,u1,h.bi,h.cz,y,ut,erz,j,l,u3,x];linarith only[ζ,n,s,t,o,d,u1,h.bi,h.cz,u4,y,ut,ue,erz,j,l,x];linarith only[ζ,n,s,t,o,d,u1,h.bi,h.cz,u4,y,ut,ue,erz,j,l,x];rcases h.ucJ with ⟨u2,u0⟩|⟨u2,u0⟩|⟨u2,u0,u5,u3⟩|⟨u2,u0,u5,u3⟩|⟨u2,u0,u5,u3⟩|⟨u2,u0,u5,u3⟩|⟨u2,u0,u5,u3⟩;linarith only[ζ,n,s,t,u6,d,h.q.hv.2,u1,h.bi,h.cz,av,ezr,erz,j,l,u2,u0];linarith only[ζ,n,s,t,o,h.bi,h.cz,u4,y,ut,uv,rb,ez,ezr,j,l,u0];linarith only[ζ,n,s,t,u6,o,d,u1,h.bi,h.cz,u4,y,ut,erz,j,l,u3];linarith only[ζ,n,s,t,u9,o,d,h.bi,h.cz,u4,y,un,ezr,erz,j,l,u3];linarith only[ζ,n,s,t,d,h.q.ha,h.bi,h.cz,y,re,ut,ue,erz,j,l,u5,u3];linarith only[ζ,n,s,t,u9,o,h.bi,h.cz,u4,y,un,rb,ez,ezr,j,l,u3];linarith only[ζ,n,s,t,u9,o,h.bi,h.cz,u4,y,un,ez,ezr,erz,j,l,u3];linarith only[ζ,n,s,t,u6,d,u1,h.bi,h.cz,y,ut,rb,ez,erz,j,l];linarith only[ζ,n,s,t,u9,o,h.bi,h.cz,h.pay.pos,y,ut,ez,kz,kwz,j,l]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hL
  have s:=h.q.hX
  have t:=h.q.he.2
  have x:=h.pay.pole.1
  have y:=h.q.hi
  have d:=h.pay.floor
  have u1:=h.q.hv.2
  have u5:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,j⟩|⟨l,j⟩|⟨l,j,u3⟩|⟨l,j,u3⟩|⟨l,j⟩;rcases hf with m|m;obtain u2|u2:=h.byR74 1023;linarith only[ζ,n,s,t,h.q.ha,h.bi,h.cz,x,d,un,uk,cm,hg,ie,lf,j,m,u2];rcases h.bucket hg with o|⟨o,u0⟩|⟨o,u0⟩|⟨o,u0⟩;obtain u4|u4:=ubV hb0 (by decide) (-49);linarith only[ζ,h.q.hc,n,s,t,y,u1,h.q.hK,h.bi,h.cz,x,ut,lf,j,u2,o,u4];linarith only[ζ,h.q.hc,n,s,t,y,u1,h.bi,h.cz,x,d,un,av,uk,j,u2,o,u4];linarith only[ζ,n,s,t,y,u1,h.q.hK,h.bi,h.cz,x,d,ut,av,lf,j,m,o,u0];linarith only[ζ,n,s,t,y,u1,h.q.hK,h.bi,h.cz,x,d,ut,av,lf,j,m,o,u0];linarith only[ζ,n,s,t,y,u1,h.bi,h.cz,x,d,un,av,uk,lf,j,m,o,u0];linarith only[ζ,n,s,t,y,h.q.ha,h.b0,h.so,h.cz,u5,x,ut,av,cm,hg,l,j,m];rcases hf with m|m;linarith only[ζ,n,s,t,y,h.b0,h.so,h.cz,u5,x,ut,cm,hg,ie,l,j,m];linarith only[ζ,n,s,t,y,h.q.ha,h.b0,h.so,h.cz,u5,x,ut,av,cm,hg,l,j,m];linarith only[ζ,n,s,t,y,u1,h.b0,h.so,h.cz,u5,x,ut,cm,gr,her,l,u3];linarith only[ζ,n,s,t,y,u1,h.bi,h.cz,x,d,ut,av,cm,gr,her,hw,l,u3];linarith only[ζ,n,s,t,y,h.bi,h.cz,x,d,ut,av,cm,ie,gr,her,hw,l,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have m:=h.pay.pos
  have n:=h.pay.pole.1
  have s:=h.q.hc
  have x:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;linarith only[ζ,s,l,x,h.q.ha,h.b0,h.so,h.cz,m,n,ut,av,hg,hs,hL,hX,wax0,wax1,j];linarith only[ζ,s,l,x,h.b0,h.so,h.cz,m,n,un,uv,hg,hs,hL,hX,wax0,wax1,j]
   ·rcases nu with j|j;linarith only[ζ,s,l,x,h.q.ha,h.b0,h.so,h.cz,m,n,ut,av,hg,hs,wax0,wax1,wax2,wax3,j];linarith only[ζ,s,l,x,h.b0,h.so,h.cz,m,n,un,uv,hg,hs,wax0,wax1,wax2,wax3,j]
   ·rcases nu with j|j;linarith only[ζ,s,l,x,h.q.ha,h.b0,h.so,h.cz,m,n,ut,av,hg,hs,wax0,wax1,wax2,wax3,j];linarith only[ζ,s,l,x,h.b0,h.so,h.cz,m,n,un,uv,hg,hs,wax0,wax1,wax2,wax3,j]
   ·rcases h.vCases with j|⟨j,u1,u2,u3,u4,u0⟩
    ·obtain o|o:=step53 w 0;linarith only[ζ,s,x,h.bi,h.cz,m,n,un,uk,ue,hk,g0x0,wax0,wax1,wax2,j,o];obtain d|d:=step53 i 0;linarith only[ζ,s,l,h.q.hv.1,h.b0,h.so,h.cz,m,n,ut,hs,g0x0,wax0,wax1,wax2,o,d];linarith only[ζ,s,l,h.b0,h.so,h.cz,m,n,re,ut,hs,g0x0,wax0,wax1,wax2,j,d]
    ·have vr:=hv j
     obtain o|o:=h.byR74 0;exact FQ.f2 Y23 0 l vr o;linarith only[ζ,s,l,x,h.b0,h.so,h.cz,m,n,hs,g0x0,wax0,wax1,wax2,j,u0,o]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,l,x,h.q.ha,h.b0,h.so,h.cz,m,n,ut,av,cm,hs,hL,hX,lmu,g0x0,y,j];linarith only[ζ,l,x,h.b0,h.so,h.cz,m,n,ut,ue,cm,hs,rv,lmu,xmu,g0x0,y,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.he.2
  have n:=h.q.hX
  have t:=h.pay.pole.1
  have o:=h.q.hc
  have d:=h.q.hL
  have u1:=h.q.hv.1
  have u2:=h.q.ha
  have u3:=h.q.hi
  have u6:=high.w2
  have u8:=h.pay.pos
  have v1:=h.q.hv.2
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
   ·linarith only[u1,v1,u2,h.b0,h.so,hg,hw,l,wax0]
   ·linarith only[u1,v1,u2,h.b0,h.so,hg,hw,l,wax0]
   ·linarith only[ζ,o,n,m,u1,u2,h.b0,h.cz,u8,t,ut,hg,la,hw,l,wax0,wax1,wax2]
   ·obtain j|j:=h.byR74 460;linarith only[ζ,o,d,n,m,u1,u2,h.b0,h.cz,u8,t,ut,hg,la,l,wax0,wax1,j];linarith only[ζ,o,d,n,m,u3,h.b0,h.cz,u8,t,ut,av,hg,la,l,wax0,wax1,j]
   ·linarith only[ζ,o,m,u3,u2,h.b0,h.cz,u8,t,ut,av,hg,la,l,wax0,wax1,wax2,wax3]
   ·linarith only[ζ,o,d,m,u3,u2,h.b0,h.cz,u8,t,ut,av,hg,la,l,wax0,wax1,wax2]
   ·rcases h.ubv high with ⟨j,s⟩|⟨j,s,u0,x⟩|⟨j,s,u0,x⟩|⟨j,s,u0,x,v3⟩|⟨j,s,u0,x,v3⟩;linarith only[ζ,o,n,m,h.bi,h.cz,uv,av,ie,lm,l,u6,g0x0,wax0,wax1,wax2,j,s];obtain u4|u4:=h.byR74 340;linarith only[m,u1,v1,u2,hg,lm,u4];rcases h.vCases with u5|⟨u5,v4,v8,v9,y0,v6⟩;obtain v0|v0:=step53 k 853;obtain v5|v5:=step53 a 0;linarith only[ζ,o,n,h.bi,h.cz,t,ut,lm,l,g0x0,wax0,wax1,wax2,x,u4,u5,v0,v5];linarith only[ζ,o,n,m,h.bi,h.cz,t,ut,l,g0x0,wax0,wax1,wax2,s,u0,x,u5,v5];linarith only[ζ,o,n,m,u3,u2,h.bi,h.cz,t,ut,l,g0x0,wax1,wax2,u0,x,u5,v0];linarith only[ζ,o,n,m,u3,h.bi,h.cz,t,l,u6,g0x0,wax0,wax1,wax2,x,u5,v4,v6];rcases h.vCases with u4|⟨u4,u7,v2,u9,v7,y1⟩;obtain u5|u5:=step53 k 853;linarith only[m,lm,l,g0x0,wax0,s,u4,u5];linarith only[ζ,o,n,m,u3,u2,h.bi,h.cz,t,ut,l,g0x0,wax0,wax1,wax2,x,u4,u5];linarith only[m,u3,u6,u0,u4,u7];linarith only[ζ,o,n,m,u1,h.bi,h.cz,t,ut,ie,lm,l,g0x0,wax0,wax1,wax2,s,x];linarith only[ζ,o,n,u1,v1,h.bi,h.cz,t,ut,ie,lm,l,g0x0,wax0,wax1,wax2,s,x]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨j,s⟩|⟨j,s,u0,x⟩|⟨j,s,u0,x⟩|⟨j,s,u0,x,v3⟩|⟨j,s,u0,x,v3⟩;linarith only[ζ,o,d,n,m,h.bi,h.cz,uv,av,ie,lm,l,u6,g0x0,wax0,y7,j,s];linarith only[ζ,o,d,n,m,u1,u2,h.bi,h.cz,t,ut,l,u6,g0x0,wax0,y7,u0,x];linarith only[ζ,o,d,n,m,u3,h.bi,h.cz,t,ut,uv,l,u6,high.w5,g0x0,wax0,y7,x];linarith only[ζ,o,d,n,m,u1,h.bi,h.cz,t,ut,ie,lm,l,g0x0,wax0,y7,s,x];linarith only[ζ,o,d,n,u1,v1,h.bi,h.cz,t,ut,ie,lm,l,g0x0,wax0,y7,s,x]
    ·rcases h.ubv high with ⟨j,s⟩|⟨j,s,u0,x⟩|⟨j,s,u0,x⟩|⟨j,s,u0,x,v3⟩|⟨j,s,u0,x,v3⟩;linarith only[ζ,o,d,n,m,h.bi,h.cz,uv,av,ie,lm,l,u6,g0x0,wax1,ge8,j,s];linarith only[ζ,o,d,n,m,u1,u2,h.bi,h.cz,t,ut,l,u6,g0x0,wax1,ge8,u0,x];linarith only[ζ,o,d,n,m,u3,h.bi,h.cz,t,ut,uv,l,u6,high.w5,g0x0,wax1,ge8,x];linarith only[ζ,o,d,n,u1,v1,h.bi,h.cz,t,ut,ie,lm,l,g0x0,wax1,ge8,s,x];linarith only[ζ,o,d,n,m,u1,h.bi,h.cz,t,ut,ie,lm,l,g0x0,wax1,ge8,s,x]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with j|⟨j,s⟩|j;linarith only[ζ,d,n,m,u3,h.b0,h.cz,u8,t,ut,av,yn,ya,la,l,g0x0,g0x1,y,j];linarith only[ζ,n,m,u3,u2,h.b0,h.cz,u8,t,ut,av,la,l,g0x0,g0x1,y,j,s];rcases h.ubv high with ⟨u4,u7⟩|⟨u4,u7,v2,u9⟩|⟨u4,u7,v2,u9⟩|⟨u4,u7,v2,u9,v7⟩|⟨u4,u7,v2,u9,v7⟩;linarith only[ζ,d,n,m,h.bi,h.cz,uv,av,ie,lm,l,u6,g0x0,g0x1,y,j,u4,u7];linarith only[ζ,d,n,m,u1,u2,h.bi,h.cz,t,ut,l,u6,g0x0,g0x1,y,j,v2,u9];rcases h.vCases with u5|⟨u5,v4,v8,v9,y0,v6⟩;obtain v0|v0:=step53 r 1365;linarith only[m,u2,lm,g0x0,u7,u5,v0];linarith only[ζ,d,n,m,u3,h.bi,h.cz,t,ut,lm,l,g0x0,g0x1,y,j,u9,u5,v0];linarith only[m,u3,u6,v2,u5,v4];linarith only[ζ,d,n,u1,v1,h.bi,h.cz,t,ut,ie,lm,l,g0x0,g0x1,y,j,u7,u9];linarith only[ζ,d,n,u1,v1,h.bi,h.cz,t,ut,ie,lm,l,g0x0,g0x1,y,j,u7,u9]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with j|⟨j,s,u0⟩|j;linarith only[ζ,d,n,m,u3,h.b0,h.cz,u8,t,ut,av,yn,ya,la,l,g0x0,g0x1,y,j];linarith only[ζ,m,u3,u2,h.b0,h.cz,u8,t,ut,av,la,l,g0x0,g0x1,y,j,s,u0];linarith only[ζ,d,n,m,u1,u2,h.bi,h.cz,t,h.pay.floor,ut,lm,l,u6,g0x0,g0x1,y,j]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,d,n,m,u3,h.b0,h.cz,u8,t,ut,av,lm,la,l,u6,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofG25663x789
