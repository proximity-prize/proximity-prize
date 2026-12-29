import ProximityPrize.SubmissionBinaryLower.Projection68Part0
import ProximityPrize.SubmissionBinaryLower.Projection68Part1
import ProximityPrize.SubmissionBinaryLower.Projection68Part2
import ProximityPrize.SubmissionBinaryLower.Projection68Part3
import ProximityPrize.SubmissionBinaryLower.Projection68Part4
import ProximityPrize.SubmissionBinaryLower.Projection68Part5
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "G" =>FractionRing L[X]
open ProximityPrize.SubmissionBinaryLower.uhf
open ProximityPrize.SubmissionBinaryLower.uhf.NativeCuts77
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
private theorem zEN (k l s a d o idx tag R H f:ℤ)
 (factor:o=2*d+f) (shift:l%2=f) (source:f=0\/f=1)
 (paidOrders:(0<=tag)/\(tag<=idx)) (heightNonneg:0<=H) (heightCap:H+idx<=1)
 (paid0:0<=8*k-2*l-6*s+3*a+4*d-3*o-4*(a%2)+30*idx-16*tag+2*R+4*H)
 (paid1:0<=8*k-10*s+3*a+o-4*(a%2)+29*idx-15*tag+2*R+2*H):
  0<=16*k-2*l-16*s+6*a+4*d-2*o-10*(a%2)+60*idx-32*tag+4*R+8*H:=by
 let c0:ℤ:=8*k-2*l-6*s+3*a+4*d-3*o-4*(a%2)+30*idx-16*tag+2*R+4*H
 let c1:ℤ:=8*k-10*s+3*a+o-4*(a%2)+29*idx-15*tag+2*R+2*H
 change 0<=c0 at paid0
 change 0<=c1 at paid1
 have mm:(c0+c1)%4=(2*a+3*idx+tag+2*H)%4:=by dsimp only[c0,c1];omega
 have rr:2*(a%2)-2*H-idx+tag<=c0+c1:=by clear*-mm paid0 paid1 paidOrders heightNonneg heightCap;omega
 dsimp only[c0,c1] at rr
 clear * - rr;omega
private theorem qn4 {flag active deeper top:Bool} {tier:wdb}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1->zi=0->za=1->∀ j:ℤ,zh=4*j->2*j<zm->zm<=1)
 (pair:ze=1->zi=0->∀ j:ℤ,zo=2*j->zm<=za\/2*zm<=zh)
 (gd:Tag.nq.zero=false->zd+2*min zg zg1<=zP)
 (red2:zg1=0\/zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0<=zexc) (exc1:ze=1->zi=0->zH=0->0<za->1<=zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false->uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq\/Tag.nq=.nr)->uwk true true false zR zT zPay)
 (g:wil Tag.nq flag active true true false true deeper top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 (extra1:0<=ufq .nq5_g8_2 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec):0<=4*zk-1*zl-4*zs+1*za+1*zd-1*(za%2)+14*zi-4*zb+1*zP+1*zw:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have new:=pick.new
 simp only [Tag.extra] at new
 have bound:=ubP.Trace75.B76gF.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zPay:=zPay)
  (h0:=by have a:=cell.data.site;clear*-a;omega)
  (h1:=by have a:=cell.data.site;clear*-a;omega)
  (h2:=by have a:=cell.data.site;clear*-a;omega)
  (h3:=by have a:=cell.data.site;clear*-a;omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h14:=by have a:=cell.data.source;clear*-a;omega)
  (h15:=by have a:=cell.data.source;clear*-a;omega)
  (h16:=by have a:=cell.data.second_source;clear*-a;omega)
  (h17:=by have a:=cell.data.second_source;clear*-a;omega)
  (h18:=cell.data.denominator)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth;clear*-a;omega)
  (h25:=by intro t;have q:=cell.data.second_companion t;clear*-q;omega)
  (h27:=cell.bs.2)
  (h28:=cell.g0)
  (h29:=cell.g1)
  (h30:=cell.node)
  (h33:=fun h=>cell.boost h.1 h.2)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h36:=cell.hh)
  (h37:=cell.tp)
  (h38:=cell.ro)
  (h39:=fun h=>cell.one h.1 h.2.1 h.2.2)
  (h40:=cell.sharp)
  (h41:=cell.sharper)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h53:=cg.2.2)
  (h57:=red2)
  (h58:=non.1)
  (h59:=non.2.1)
  (h63:=by have a:=(prior.1 rfl);clear*-a;omega)
  (h67:=pol.2.2)
  (h73:=tr.2.1.2.2)
  (h75:=(tr.2.2 rfl).2.1)
  (h77:=sdef)
  (h80:=by have a:=j0.1.2.2;clear*-a;omega)
  (h81:=by have a:=j0.2.1.1;clear*-a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear*-a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear*-a;omega)
  (h85:=by have a:=j0.2.2.1.2.1;clear*-a;omega)
  (h86:=by have a:=j0.2.2.1.2.2;clear*-a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear*-a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear*-a;omega)
  (h90:=new.2.1)
  (h96:=d0.1.2)
  (h100:=by have a:=g.g60;simp only [grade,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h101:=by have a:=g.g62;simp only [ufS,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h102:=by have a:=g.g63;simp only [ufP,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h104:=by have a:=g.g65;simp only [ufK,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h106:=by have a:=g.g67;simp only [ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h108:=by have a:=extra1;simp only [ufq,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h109:=by have a:=g.g68;simp only [ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h111:=by have a:=g.g70;simp only [ufL,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
 clear * - bound;omega
private theorem xfB {flag active top:Bool} {tier:wdb}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1->zi=0->za=1->∀ j:ℤ,zh=4*j->2*j<zm->zm<=1)
 (pair:ze=1->zi=0->∀ j:ℤ,zo=2*j->zm<=za\/2*zm<=zh)
 (gd:Tag.nr.zero=false->zd+2*min zg zg1<=zP)
 (red2:zg1=0\/zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nr.zero=false))
 (exc0:0<=zexc) (exc1:ze=1->zi=0->zH=0->0<za->1<=zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nr.zero=false->uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nr=.nq\/Tag.nr=.nr)->uwk true true true zR zT zPay)
 (layer:true=true->if false then (zR-zT)%32=0/\(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64<=zPay) else zR-zT-(zR-zT)%32<=zPay)
 (more:if true then (zg1-zzd)%2=0/\zg1%2=0 else zg1-(zg1-zzd)%2<=zsec/\zg1-zg1%2<=zsec)
 (site:true=true->utv tier zg1 zzd zsec)
 (contract:(Tag.nr=.nq\/Tag.nr=.nr)->true=true->wn8 true true true tier zg1 zzd zsec zR zT zoPhi2)
 (g:wil Tag.nr flag active true true true true false top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec):0<=8*zP+3*zPay-2*zR+6*zT+12*za-34*zb+24*zd+132*zi+30*zk+4*zo-44*zs+12*zv+24*zyy-12*(za%2):=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have ps:=site rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have bound:=ubP.Trace75.Mixed76gL.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zv:=zv) (zPay:=zPay)
  (h0:=by have a:=cell.data.site;clear*-a;omega)
  (h1:=by have a:=cell.data.site;clear*-a;omega)
  (h2:=by have a:=cell.data.site;clear*-a;omega)
  (h3:=by have a:=cell.data.site;clear*-a;omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h14:=by have a:=cell.data.source;clear*-a;omega)
  (h15:=by have a:=cell.data.source;clear*-a;omega)
  (h16:=by have a:=cell.data.second_source;clear*-a;omega)
  (h17:=by have a:=cell.data.second_source;clear*-a;omega)
  (h18:=cell.data.denominator)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth;clear*-a;omega)
  (h25:=by intro t;have q:=cell.data.second_companion t;clear*-q;omega)
  (h26:=cell.bs.1)
  (h27:=cell.bs.2)
  (h28:=cell.g0)
  (h29:=cell.g1)
  (h30:=cell.node)
  (h32:=cell.s0)
  (h33:=fun h=>cell.boost h.1 h.2)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h36:=cell.hh)
  (h37:=cell.tp)
  (h38:=cell.ro)
  (h39:=fun h=>cell.one h.1 h.2.1 h.2.2)
  (h40:=cell.sharp)
  (h41:=cell.sharper)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h57:=red2)
  (h58:=non.1)
  (h59:=non.2.1)
  (h61:=non.2.2.2)
  (h62:=gd rfl)
  (h63:=by have a:=(prior.1 rfl);clear*-a;omega)
  (h65:=pol.1)
  (h66:=pol.2.1)
  (h67:=pol.2.2)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h71:=tr.2.1.1)
  (h72:=tr.2.1.2.1)
  (h73:=tr.2.1.2.2)
  (h74:=(tr.2.2 rfl).1)
  (h75:=(tr.2.2 rfl).2.1)
  (h76:=(tr.2.2 rfl).2.2)
  (h77:=sdef)
  (h78:=by have a:=j0.1.1;clear*-a;omega)
  (h79:=by have a:=j0.1.2.1;clear*-a;omega)
  (h80:=by have a:=j0.1.2.2;clear*-a;omega)
  (h81:=by have a:=j0.2.1.1;clear*-a;omega)
  (h83:=by have a:=j0.2.1.2.2;clear*-a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear*-a;omega)
  (h85:=by have a:=j0.2.2.1.2.1;clear*-a;omega)
  (h86:=by have a:=j0.2.2.1.2.2;clear*-a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear*-a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear*-a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear*-a;omega)
  (h90:=new.2.1)
  (h91:=pick.quo rfl)
  (h92:=new.2.2.a)
  (h93:=new.2.2.b)
  (h94:=d0.2 rfl rfl)
  (h95:=layer rfl)
  (h96:=more.2)
  (h99:=by have a:=g.g61;simp only [ue7,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h100:=by have a:=g.g62;simp only [ufS,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h102:=by have a:=g.g65;simp only [ufK,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h103:=by have a:=g.g66;simp only [ufb,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h104:=by have a:=g.g67;simp only [ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h105:=by have a:=g.g68;simp only [ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h106:=by have a:=g.g70;simp only [ufL,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h107:=by have a:=g.g71 false;simp only [ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h108:=by have a:=g.g71 true;simp only [ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
 clear * - bound;omega
private theorem zRW {flag active flat pure fine even deeper top:Bool} {tier:wdb}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.lg zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.lg zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.lg flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1->zi=0->za=1->∀ j:ℤ,zh=4*j->2*j<zm->zm<=1)
 (pair:ze=1->zi=0->∀ j:ℤ,zo=2*j->zm<=za\/2*zm<=zh)
 (gd:Tag.lg.zero=false->zd+2*min zg zg1<=zP)
 (red2:zg1=0\/zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.lg.zero=false))
 (exc0:0<=zexc) (exc1:ze=1->zi=0->zH=0->0<za->1<=zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.lg.zero=false->uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.lg=.nq\/Tag.lg=.nr)->uwk flat pure fine zR zT zPay)
 (layer:fine=true->if deeper then (zR-zT)%32=0/\(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64<=zPay) else zR-zT-(zR-zT)%32<=zPay)
 (more:if even then (zg1-zzd)%2=0/\zg1%2=0 else zg1-(zg1-zzd)%2<=zsec/\zg1-zg1%2<=zsec)
 (site:even=true->utv tier zg1 zzd zsec)
 (contract:(Tag.lg=.nq\/Tag.lg=.nr)->flat=true->wn8 even pure fine tier zg1 zzd zsec zR zT zoPhi2)
 (g:wil Tag.lg flag active flat pure fine even deeper top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 (extra0:0<=ufq .logarithm0_0 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec):0<=1*zk-1*zl+5*zi-1*zb+1*zv:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 simp only[Tag.route,Route.point] at old
 have bound:=ubP.Trace75.Extra76f4.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zv:=zv)
  (h0:=by have a:=cell.data.site;clear*-a;omega)
  (h1:=by have a:=cell.data.site;clear*-a;omega)
  (h3:=by have a:=cell.data.site;clear*-a;omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h19:=cell.data.second_factor)
  (h23:=cell.data.quartic)
  (h27:=cell.bs.2)
  (h28:=cell.g0)
  (h30:=cell.node)
  (h33:=fun h=>cell.boost h.1 h.2)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h38:=cell.ro)
  (h39:=fun h=>cell.one h.1 h.2.1 h.2.2)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h48:=cf.1)
  (h58:=zer.1)
  (h59:=zer.2.1)
  (h60:=zer.2.2.1)
  (h63:=zer.2.2.2.2.2)
  (h64:=by have a:=(prior.2 rfl).1;clear*-a;omega)
  (h74:=tr.2.1.2.2)
  (h76:=by have a:=old.2.1;clear*-a;omega)
  (h77:=by have a:=old.2.2;clear*-a;omega)
  (h78:=by first | (have a:=g.g60;simp only[grade,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega) | (have a:=g.g61;simp only[ue7,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega))
  (h79:=by have a:=extra0;simp only[ufq,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
 clear * - bound;omega
private theorem zRO {flag active:Bool} {tier:wdb} (lv:utO tier)
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1->zi=0->za=1->∀ j:ℤ,zh=4*j->2*j<zm->zm<=1)
 (pair:ze=1->zi=0->∀ j:ℤ,zo=2*j->zm<=za\/2*zm<=zh)
 (gd:Tag.nq.zero=false->zd+2*min zg zg1<=zP)
 (red2:zg1=0\/zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0<=zexc) (exc1:ze=1->zi=0->zH=0->0<za->1<=zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false->uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq\/Tag.nq=.nr)->uwk true true true zR zT zPay)
 (layer:true=true->if true then (zR-zT)%32=0/\(if false then (zR-zT)%64=0 else zR-zT-(zR-zT)%64<=zPay) else zR-zT-(zR-zT)%32<=zPay)
 (more:if true then (zg1-zzd)%2=0/\zg1%2=0 else zg1-(zg1-zzd)%2<=zsec/\zg1-zg1%2<=zsec)
 (site:true=true->utv tier zg1 zzd zsec)
 (contract:(Tag.nq=.nq\/Tag.nq=.nr)->true=true->wn8 true true true tier zg1 zzd zsec zR zT zoPhi2)
 (g:wil Tag.nq flag active true true true true true false tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec):0<=3*zk-1*zl-2*zs+1*zd+1*zo+12*zi+3*zP-2*zR+2*zH+2*zT+2*zw:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have new:=pick.new
 simp only[Tag.extra] at new
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have bound:=ubP.Trace75.Extra76f8.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zPay:=zPay)
  (h0:=by have a:=cell.data.site;clear*-a;omega)
  (h1:=by have a:=cell.data.site;clear*-a;omega)
  (h2:=by have a:=cell.data.site;clear*-a;omega)
  (h3:=by have a:=cell.data.site;clear*-a;omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h14:=by have a:=cell.data.source;clear*-a;omega)
  (h15:=by have a:=cell.data.source;clear*-a;omega)
  (h16:=by have a:=cell.data.second_source;clear*-a;omega)
  (h17:=by have a:=cell.data.second_source;clear*-a;omega)
  (h18:=cell.data.denominator)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth;clear*-a;omega)
  (h25:=by intro t;have q:=cell.data.second_companion t;clear*-q;omega)
  (h26:=cell.bs.1)
  (h28:=cell.g0)
  (h29:=cell.g1)
  (h30:=cell.node)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h36:=cell.hh)
  (h37:=cell.tp)
  (h38:=cell.ro)
  (h40:=cell.sharp)
  (h41:=cell.sharper)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h57:=red2)
  (h58:=non.1)
  (h59:=non.2.1)
  (h60:=non.2.2.1)
  (h63:=by have a:=(prior.1 rfl);clear*-a;omega)
  (h65:=pol.1)
  (h66:=pol.2.1)
  (h67:=pol.2.2)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h71:=tr.2.1.1)
  (h72:=tr.2.1.2.1)
  (h73:=tr.2.1.2.2)
  (h74:=(tr.2.2 rfl).1)
  (h75:=(tr.2.2 rfl).2.1)
  (h76:=(tr.2.2 rfl).2.2)
  (h77:=sdef)
  (h78:=by have a:=j0.1.1;clear*-a;omega)
  (h79:=by have a:=j0.1.2.1;clear*-a;omega)
  (h80:=by have a:=j0.1.2.2;clear*-a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear*-a;omega)
  (h83:=by have a:=j0.2.1.2.2;clear*-a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear*-a;omega)
  (h86:=by have a:=j0.2.2.1.2.2;clear*-a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear*-a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear*-a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear*-a;omega)
  (h90:=new.2.1)
  (h92:=new.2.2.x₀)
  (h93:=new.2.2.y₀)
  (h95:=new.2.2.g₀)
  (h96:=by clear*-d0 layer more site sb sdef lv;cases tier<;>simp only [uwk,u0s,wn8,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at *<;>omega)
  (h98:=by clear*-d0 layer more site sb sdef lv;cases tier<;>simp only [uwk,u0s,wn8,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at *<;>omega)
  (h100:=by first | (have a:=g.g60;simp only[grade,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega) | (have a:=g.g61;simp only[ue7,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega))
  (h101:=by have a:=g.g62;simp only[ufS,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h102:=by have a:=g.g63;simp only[ufP,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h104:=by have a:=g.g65;simp only[ufK,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h106:=by have a:=g.g67;simp only[ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h108:=by have a:=g.g68;simp only[ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h109:=by have a:=g.g70;simp only[ufL,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h110:=by have a:=g.g71 false;simp only[ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
 clear * - bound;omega
private theorem zOl {flag active:Bool}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1->zi=0->za=1->∀ j:ℤ,zh=4*j->2*j<zm->zm<=1)
 (pair:ze=1->zi=0->∀ j:ℤ,zo=2*j->zm<=za\/2*zm<=zh)
 (gd:Tag.nq.zero=false->zd+2*min zg zg1<=zP)
 (red2:zg1=0\/zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0<=zexc) (exc1:ze=1->zi=0->zH=0->0<za->1<=zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false->uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq\/Tag.nq=.nr)->uwk true true true zR zT zPay)
 (layer:true=true->if true then (zR-zT)%32=0/\(if false then (zR-zT)%64=0 else zR-zT-(zR-zT)%64<=zPay) else zR-zT-(zR-zT)%32<=zPay)
 (more:if true then (zg1-zzd)%2=0/\zg1%2=0 else zg1-(zg1-zzd)%2<=zsec/\zg1-zg1%2<=zsec)
 (site:true=true->utv .two zg1 zzd zsec)
 (contract:(Tag.nq=.nq\/Tag.nq=.nr)->true=true->wn8 true true true .two zg1 zzd zsec zR zT zoPhi2)
 (g:wil Tag.nq flag active true true true true true false .two zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 (extra0:0<=ufq .nq2_low_s2_0 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec):0<=1*zk-4*zl+2*za+11*zd-2*zo-2*(za%2)+12*zi+6*zP-1*zR+3*zT+2*zw+24*zsec:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have new:=pick.new
 simp only[Tag.extra] at new
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have bound:=ubP.Trace75.Extra76f9.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zPay:=zPay) (zsec:=zsec)
  (h0:=by have a:=cell.data.site;clear*-a;omega)
  (h1:=by have a:=cell.data.site;clear*-a;omega)
  (h2:=by have a:=cell.data.site;clear*-a;omega)
  (h3:=by have a:=cell.data.site;clear*-a;omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h14:=by have a:=cell.data.source;clear*-a;omega)
  (h15:=by have a:=cell.data.source;clear*-a;omega)
  (h18:=cell.data.denominator)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth;clear*-a;omega)
  (h25:=by intro t;have q:=cell.data.second_companion t;clear*-q;omega)
  (h26:=cell.bs.1)
  (h28:=cell.g0)
  (h29:=cell.g1)
  (h30:=cell.node)
  (h31:=cell.par)
  (h32:=cell.s0)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h36:=cell.hh)
  (h37:=cell.tp)
  (h38:=cell.ro)
  (h40:=cell.sharp)
  (h41:=cell.sharper)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h57:=red2)
  (h58:=non.1)
  (h59:=non.2.1)
  (h61:=non.2.2.2)
  (h63:=by have a:=(prior.1 rfl);clear*-a;omega)
  (h65:=pol.1)
  (h66:=pol.2.1)
  (h67:=pol.2.2)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h71:=tr.2.1.1)
  (h72:=tr.2.1.2.1)
  (h73:=tr.2.1.2.2)
  (h74:=(tr.2.2 rfl).1)
  (h75:=(tr.2.2 rfl).2.1)
  (h76:=(tr.2.2 rfl).2.2)
  (h77:=sdef)
  (h78:=by have a:=j0.1.1;clear*-a;omega)
  (h79:=by have a:=j0.1.2.1;clear*-a;omega)
  (h80:=by have a:=j0.1.2.2;clear*-a;omega)
  (h81:=by have a:=j0.2.1.1;clear*-a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear*-a;omega)
  (h83:=by have a:=j0.2.1.2.2;clear*-a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear*-a;omega)
  (h85:=by have a:=j0.2.2.1.2.1;clear*-a;omega)
  (h86:=by have a:=j0.2.2.1.2.2;clear*-a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear*-a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear*-a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear*-a;omega)
  (h90:=new.2.1)
  (h92:=new.2.2.x₀)
  (h93:=new.2.2.y₀)
  (h94:=new.2.2.u₁)
  (h95:=new.2.2.g₀)
  (h96:=by clear*-d0 layer more site sb sdef;simp only [uwk,u0s,wn8,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at *<;>omega)
  (h100:=by clear*-d0 layer more site sb sdef;simp only [uwk,u0s,wn8,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at *<;>omega)
  (h102:=by clear*-d0 layer more site sb sdef;simp only [uwk,u0s,wn8,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at *<;>omega)
  (h103:=by clear*-d0 layer more site sb sdef;simp only [uwk,u0s,wn8,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at *<;>omega)
  (h104:=by clear*-d0 layer more site sb sdef;simp only [uwk,u0s,wn8,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at *<;>omega)
  (h105:=by clear*-d0 layer more site sb sdef;simp only [uwk,u0s,wn8,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at *<;>omega)
  (h106:=by first | (have a:=g.g60;simp only[grade,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega) | (have a:=g.g61;simp only[ue7,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega))
  (h107:=by have a:=g.g62;simp only[ufS,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h108:=by have a:=g.g63;simp only[ufP,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h110:=by have a:=g.g65;simp only[ufK,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h112:=by have a:=g.g67;simp only[ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h113:=by have a:=extra0;simp only[ufq,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h114:=by have a:=g.g68;simp only[ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h115:=by have a:=g.g70;simp only[ufL,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h116:=by have a:=g.g71 false;simp only[ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
 clear * - bound;omega
private theorem zOq {flag active:Bool} {tier:wdb} (lv:utO tier)
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1->zi=0->za=1->∀ j:ℤ,zh=4*j->2*j<zm->zm<=1)
 (pair:ze=1->zi=0->∀ j:ℤ,zo=2*j->zm<=za\/2*zm<=zh)
 (gd:Tag.nq.zero=false->zd+2*min zg zg1<=zP)
 (red2:zg1=0\/zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0<=zexc) (exc1:ze=1->zi=0->zH=0->0<za->1<=zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false->uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq\/Tag.nq=.nr)->uwk true true true zR zT zPay)
 (layer:true=true->if true then (zR-zT)%32=0/\(if true then (zR-zT)%64=0 else zR-zT-(zR-zT)%64<=zPay) else zR-zT-(zR-zT)%32<=zPay)
 (more:if true then (zg1-zzd)%2=0/\zg1%2=0 else zg1-(zg1-zzd)%2<=zsec/\zg1-zg1%2<=zsec)
 (site:true=true->utv tier zg1 zzd zsec)
 (contract:(Tag.nq=.nq\/Tag.nq=.nr)->true=true->wn8 true true true tier zg1 zzd zsec zR zT zoPhi2)
 (g:wil Tag.nq flag active true true true true true true tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec):0<=3*zk-1*zl-2*zs+1*zd+1*zo+12*zi+3*zP-2*zR+2*zH+2*zT+2*zw:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have new:=pick.new
 simp only[Tag.extra] at new
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have bound:=ubP.Trace75.Extra76f8.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zPay:=zPay)
  (h0:=by have a:=cell.data.site;clear*-a;omega)
  (h1:=by have a:=cell.data.site;clear*-a;omega)
  (h2:=by have a:=cell.data.site;clear*-a;omega)
  (h3:=by have a:=cell.data.site;clear*-a;omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h14:=by have a:=cell.data.source;clear*-a;omega)
  (h15:=by have a:=cell.data.source;clear*-a;omega)
  (h16:=by have a:=cell.data.second_source;clear*-a;omega)
  (h17:=by have a:=cell.data.second_source;clear*-a;omega)
  (h18:=cell.data.denominator)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth;clear*-a;omega)
  (h25:=by intro t;have q:=cell.data.second_companion t;clear*-q;omega)
  (h26:=cell.bs.1)
  (h28:=cell.g0)
  (h29:=cell.g1)
  (h30:=cell.node)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h36:=cell.hh)
  (h37:=cell.tp)
  (h38:=cell.ro)
  (h40:=cell.sharp)
  (h41:=cell.sharper)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h57:=red2)
  (h58:=non.1)
  (h59:=non.2.1)
  (h60:=non.2.2.1)
  (h63:=by have a:=(prior.1 rfl);clear*-a;omega)
  (h65:=pol.1)
  (h66:=pol.2.1)
  (h67:=pol.2.2)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h71:=tr.2.1.1)
  (h72:=tr.2.1.2.1)
  (h73:=tr.2.1.2.2)
  (h74:=(tr.2.2 rfl).1)
  (h75:=(tr.2.2 rfl).2.1)
  (h76:=(tr.2.2 rfl).2.2)
  (h77:=sdef)
  (h78:=by have a:=j0.1.1;clear*-a;omega)
  (h79:=by have a:=j0.1.2.1;clear*-a;omega)
  (h80:=by have a:=j0.1.2.2;clear*-a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear*-a;omega)
  (h83:=by have a:=j0.2.1.2.2;clear*-a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear*-a;omega)
  (h86:=by have a:=j0.2.2.1.2.2;clear*-a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear*-a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear*-a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear*-a;omega)
  (h90:=new.2.1)
  (h92:=new.2.2.x₀)
  (h93:=new.2.2.y₀)
  (h95:=new.2.2.g₀)
  (h96:=by clear*-d0 layer more site sb sdef lv;cases tier<;>simp only [uwk,u0s,wn8,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at *<;>omega)
  (h98:=by clear*-d0 layer more site sb sdef lv;cases tier<;>simp only [uwk,u0s,wn8,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at *<;>omega)
  (h100:=by first | (have a:=g.g60;simp only[grade,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega) | (have a:=g.g61;simp only[ue7,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega))
  (h101:=by have a:=g.g62;simp only[ufS,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h102:=by have a:=g.g63;simp only[ufP,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h104:=by have a:=g.g65;simp only[ufK,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h106:=by have a:=g.g67;simp only[ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h108:=by have a:=g.g68;simp only[ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h109:=by have a:=g.g70;simp only[ufL,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h110:=by have a:=g.g71 false;simp only[ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
 clear * - bound;omega
private theorem zQL {flag active top:Bool} {tier:wdb} (lv:utO tier)
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1->zi=0->za=1->∀ j:ℤ,zh=4*j->2*j<zm->zm<=1)
 (pair:ze=1->zi=0->∀ j:ℤ,zo=2*j->zm<=za\/2*zm<=zh)
 (gd:Tag.nq.zero=false->zd+2*min zg zg1<=zP)
 (red2:zg1=0\/zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0<=zexc) (exc1:ze=1->zi=0->zH=0->0<za->1<=zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false->uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq\/Tag.nq=.nr)->uwk true true true zR zT zPay)
 (layer:true=true->if false then (zR-zT)%32=0/\(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64<=zPay) else zR-zT-(zR-zT)%32<=zPay)
 (more:if true then (zg1-zzd)%2=0/\zg1%2=0 else zg1-(zg1-zzd)%2<=zsec/\zg1-zg1%2<=zsec)
 (site:true=true->utv tier zg1 zzd zsec)
 (contract:(Tag.nq=.nq\/Tag.nq=.nr)->true=true->wn8 true true true tier zg1 zzd zsec zR zT zoPhi2)
 (g:wil Tag.nq flag active true true true true false top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec):0<=-2*zs+1*za+3*zd-1*(za%2)+4*zi+3*zP+2*zH+2*zexc:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have bound:=ubP.Trace75.Extra76gC.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zPay:=zPay)
  (h0:=by have a:=cell.data.site;clear*-a;omega)
  (h1:=by have a:=cell.data.site;clear*-a;omega)
  (h2:=by have a:=cell.data.site;clear*-a;omega)
  (h3:=by have a:=cell.data.site;clear*-a;omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h14:=by have a:=cell.data.source;clear*-a;omega)
  (h15:=by have a:=cell.data.source;clear*-a;omega)
  (h16:=by have a:=cell.data.second_source;clear*-a;omega)
  (h17:=by have a:=cell.data.second_source;clear*-a;omega)
  (h18:=cell.data.denominator)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth;clear*-a;omega)
  (h25:=by intro t;have q:=cell.data.second_companion t;clear*-q;omega)
  (h28:=cell.g0)
  (h29:=cell.g1)
  (h30:=cell.node)
  (h34:=cell.h0)
  (h38:=cell.ro)
  (h40:=cell.sharp)
  (h41:=cell.sharper)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h55:=exc0)
  (h56:=fun h=>exc1 h.1 h.2.1 h.2.2.1 h.2.2.2)
  (h57:=red2)
  (h58:=non.1)
  (h59:=non.2.1)
  (h60:=non.2.2.1)
  (h61:=non.2.2.2)
  (h62:=gd rfl)
  (h65:=pol.1)
  (h67:=pol.2.2)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h71:=tr.2.1.1)
  (h72:=tr.2.1.2.1)
  (h73:=tr.2.1.2.2)
  (h74:=(tr.2.2 rfl).1)
  (h76:=(tr.2.2 rfl).2.2)
  (h77:=sdef)
  (h79:=by have a:=j0.1.2.1;clear*-a;omega)
  (h81:=by have a:=j0.2.1.1;clear*-a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear*-a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear*-a;omega)
 clear * - bound;omega
private theorem zPX {flag active top:Bool}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1->zi=0->za=1->∀ j:ℤ,zh=4*j->2*j<zm->zm<=1)
 (pair:ze=1->zi=0->∀ j:ℤ,zo=2*j->zm<=za\/2*zm<=zh)
 (gd:Tag.nq.zero=false->zd+2*min zg zg1<=zP)
 (red2:zg1=0\/zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0<=zexc) (exc1:ze=1->zi=0->zH=0->0<za->1<=zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false->uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq\/Tag.nq=.nr)->uwk true true true zR zT zPay)
 (layer:true=true->if false then (zR-zT)%32=0/\(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64<=zPay) else zR-zT-(zR-zT)%32<=zPay)
 (more:if true then (zg1-zzd)%2=0/\zg1%2=0 else zg1-(zg1-zzd)%2<=zsec/\zg1-zg1%2<=zsec)
 (site:true=true->utv .two zg1 zzd zsec)
 (contract:(Tag.nq=.nq\/Tag.nq=.nr)->true=true->wn8 true true true .two zg1 zzd zsec zR zT zoPhi2)
 (g:wil Tag.nq flag active true true true true false top .two zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 (extra0:0<=ufq .nq3_s2_1 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec):0<=2*zk-2*zl+6*zi-2*zR+2*zw+3*zsec:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have new:=pick.new
 simp only[Tag.extra] at new
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have bound:=ubP.Trace75.Extra76gD.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zPay:=zPay) (zsec:=zsec)
  (h0:=by have a:=cell.data.site;clear*-a;omega)
  (h1:=by have a:=cell.data.site;clear*-a;omega)
  (h2:=by have a:=cell.data.site;clear*-a;omega)
  (h3:=by have a:=cell.data.site;clear*-a;omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h14:=by have a:=cell.data.source;clear*-a;omega)
  (h15:=by have a:=cell.data.source;clear*-a;omega)
  (h18:=cell.data.denominator)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth;clear*-a;omega)
  (h26:=cell.bs.1)
  (h28:=cell.g0)
  (h29:=cell.g1)
  (h30:=cell.node)
  (h31:=cell.par)
  (h32:=cell.s0)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h36:=cell.hh)
  (h37:=cell.tp)
  (h38:=cell.ro)
  (h40:=cell.sharp)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h57:=red2)
  (h65:=pol.1)
  (h66:=pol.2.1)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h75:=(tr.2.2 rfl).2.1)
  (h78:=by have a:=j0.1.1;clear*-a;omega)
  (h80:=by have a:=j0.1.2.2;clear*-a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear*-a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear*-a;omega)
  (h90:=new.2.1)
  (h92:=new.2.2.x₀)
  (h93:=new.2.2.y₀)
  (h95:=new.2.2.g₀)
  (h96:=by clear*-d0 layer more site sb sdef;simp only [uwk,u0s,wn8,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at *<;>omega)
  (h98:=by clear*-d0 layer more site sb sdef;simp only [uwk,u0s,wn8,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at *<;>omega)
  (h100:=by clear*-d0 layer more site sb sdef;simp only [uwk,u0s,wn8,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at *<;>omega)
  (h102:=by clear*-d0 layer more site sb sdef;simp only [uwk,u0s,wn8,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at *<;>omega)
  (h108:=by have a:=g.g63;simp only[ufP,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h112:=by have a:=g.g67;simp only[ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h113:=by have a:=extra0;simp only[ufq,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h114:=by have a:=g.g68;simp only[ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
 clear * - bound;omega
private theorem zPS {flag active:Bool}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1->zi=0->za=1->∀ j:ℤ,zh=4*j->2*j<zm->zm<=1)
 (pair:ze=1->zi=0->∀ j:ℤ,zo=2*j->zm<=za\/2*zm<=zh)
 (gd:Tag.nr.zero=false->zd+2*min zg zg1<=zP)
 (red2:zg1=0\/zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nr.zero=false))
 (exc0:0<=zexc) (exc1:ze=1->zi=0->zH=0->0<za->1<=zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nr.zero=false->uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nr=.nq\/Tag.nr=.nr)->uwk true true true zR zT zPay)
 (layer:true=true->if true then (zR-zT)%32=0/\(if false then (zR-zT)%64=0 else zR-zT-(zR-zT)%64<=zPay) else zR-zT-(zR-zT)%32<=zPay)
 (more:if true then (zg1-zzd)%2=0/\zg1%2=0 else zg1-(zg1-zzd)%2<=zsec/\zg1-zg1%2<=zsec)
 (site:true=true->utv .eight zg1 zzd zsec)
 (contract:(Tag.nr=.nq\/Tag.nr=.nr)->true=true->wn8 true true true .eight zg1 zzd zsec zR zT zoPhi2)
 (g:wil Tag.nr flag active true true true true true false .eight zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec):0<=1*zk-2*zs+1*za-1*zd+1*zo-1*(za%2)+4*zi+1*zP:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have bound:=ubP.Trace75.Extra76gN.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zv:=zv) (zPay:=zPay) (zsec:=zsec)
  (h0:=by have a:=cell.data.site;clear*-a;omega)
  (h1:=by have a:=cell.data.site;clear*-a;omega)
  (h2:=by have a:=cell.data.site;clear*-a;omega)
  (h3:=by have a:=cell.data.site;clear*-a;omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h14:=by have a:=cell.data.source;clear*-a;omega)
  (h15:=by have a:=cell.data.source;clear*-a;omega)
  (h16:=by have a:=cell.data.second_source;clear*-a;omega)
  (h17:=by have a:=cell.data.second_source;clear*-a;omega)
  (h18:=cell.data.denominator)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth;clear*-a;omega)
  (h26:=cell.bs.1)
  (h28:=cell.g0)
  (h29:=cell.g1)
  (h30:=cell.node)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h37:=cell.tp)
  (h38:=cell.ro)
  (h40:=cell.sharp)
  (h41:=cell.sharper)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h49:=cf.2.1)
  (h57:=red2)
  (h59:=non.2.1)
  (h61:=non.2.2.2)
  (h63:=by have a:=(prior.1 rfl);clear*-a;omega)
  (h67:=pol.2.2)
  (h68:=tr.1.1)
  (h72:=tr.2.1.2.1)
  (h75:=(tr.2.2 rfl).2.1)
  (h77:=sdef)
  (h80:=by have a:=j0.1.2.2;clear*-a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear*-a;omega)
  (h83:=by have a:=j0.2.1.2.2;clear*-a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear*-a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear*-a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear*-a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear*-a;omega)
  (h99:=by clear*-d0 layer more site sb sdef;simp only [uwk,u0s,wn8,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at *<;>omega)
 clear * - bound;omega
private theorem zPd {flag active flat pure fine even deeper top:Bool} {tier:wdb}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.pb zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.pb zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.pb flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1->zi=0->za=1->∀ j:ℤ,zh=4*j->2*j<zm->zm<=1)
 (pair:ze=1->zi=0->∀ j:ℤ,zo=2*j->zm<=za\/2*zm<=zh)
 (gd:Tag.pb.zero=false->zd+2*min zg zg1<=zP)
 (red2:zg1=0\/zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.pb.zero=false))
 (exc0:0<=zexc) (exc1:ze=1->zi=0->zH=0->0<za->1<=zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.pb.zero=false->uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.pb=.nq\/Tag.pb=.nr)->uwk flat pure fine zR zT zPay)
 (layer:fine=true->if deeper then (zR-zT)%32=0/\(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64<=zPay) else zR-zT-(zR-zT)%32<=zPay)
 (more:if even then (zg1-zzd)%2=0/\zg1%2=0 else zg1-(zg1-zzd)%2<=zsec/\zg1-zg1%2<=zsec)
 (site:even=true->utv tier zg1 zzd zsec)
 (contract:(Tag.pb=.nq\/Tag.pb=.nr)->flat=true->wn8 even pure fine tier zg1 zzd zsec zR zT zoPhi2)
 (g:wil Tag.pb flag active flat pure fine even deeper top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 (extra0:0<=ufq .product3_0 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec):0<=1*zk-1*zd+2*zo+4*zi+1*zyy-2*zT+2*zv:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 simp only[Tag.route,Route.point] at old
 have bound:=ubP.Trace75.Extra76gZ.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zv:=zv)
  (h1:=by have a:=cell.data.site;clear*-a;omega)
  (h3:=by have a:=cell.data.site;clear*-a;omega)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h17:=by have a:=cell.data.second_source;clear*-a;omega)
  (h19:=cell.data.second_factor)
  (h22:=cell.data.polar_lower)
  (h26:=cell.bs.1)
  (h28:=cell.g0)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h36:=cell.hh)
  (h37:=cell.tp)
  (h42:=cell.yr)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h52:=cg.2.1)
  (h59:=zer.2.1)
  (h71:=tr.1.2.2)
  (h75:=old)
  (h82:=by have a:=g.g66b;simp only[ufp,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h86:=by have a:=extra0;simp only[ufq,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
  (h87:=by have a:=g.g71 false;simp only[ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a;clear * - a;omega)
 clear * - bound;omega
theorem uBcB {n:qRU} {c:Tag} {flag active flat pure fine even deeper top:Bool} {tier:wdb}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (gate:wep n c flag active flat pure fine even deeper top tier)
 (cell:Cell c zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior c zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN c flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1->zi=0->za=1->∀ j:ℤ,zh=4*j->2*j<zm->zm<=1)
 (pair:ze=1->zi=0->∀ j:ℤ,zo=2*j->zm<=za\/2*zm<=zh)
 (gd:c.zero=false->zd+2*min zg zg1<=zP)
 (red2:zg1=0\/zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (c.zero=false))
 (exc0:0<=zexc) (exc1:ze=1->zi=0->zH=0->0<za->1<=zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:c.zero=false->uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(c=.nq\/c=.nr)->uwk flat pure fine zR zT zPay)
 (layer:fine=true->if deeper then (zR-zT)%32=0/\(if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64<=zPay) else zR-zT-(zR-zT)%32<=zPay)
 (more:if even then (zg1-zzd)%2=0/\zg1%2=0 else zg1-(zg1-zzd)%2<=zsec/\zg1-zg1%2<=zsec)
 (site:even=true->utv tier zg1 zzd zsec)
 (contract:(c=.nq\/c=.nr)->flat=true->wn8 even pure fine tier zg1 zzd zsec zR zT zoPhi2)
 (g:wil c flag active flat pure fine even deeper top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec):
  0<=ufq n zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec:=by
 cases gate with
 | @c75gN flag active =>
  exact xnU cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gS flag active deeper top =>
  exact xmf cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gW active flat pure fine even deeper top tier =>
  exact xjP cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75f8 flag active tier lv =>
  exact xeT lv cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gA flag active tier lv =>
  exact xiy lv cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gB flag active =>
  exact xli cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gC flag active top tier lv =>
  exact xhX lv cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gE flag active deeper top tier =>
  exact xkW cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gG flag active deeper top =>
  exact xdx cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gJ flag active fine deeper top tier =>
  exact qWL cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gO flag active =>
  exact xmI cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gP flag active tier =>
  exact qWm cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gQ flag active deeper top tier lv =>
  exact xnK lv cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @fourth2_0 active flat pure fine even deeper top tier =>
  exact uDNu (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bactive:=active) (bflat:=flat) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g63 g.g64 g.g66 g.g67
 | @eighth520Parity flag flat pure fine even deeper top tier =>
  have paid0:=uDNo (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) (bdeeper:=deeper) (btop:=top) (tier:=tier) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g60 g.g62 g.g63 g.g65 g.g67 g.g70 (g.g71 true)
  have paid1:=uDNp (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) (bdeeper:=deeper) (btop:=top) (tier:=tier) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g60 g.g68 g.g63 g.g65 g.g67 g.g70 (g.g71 true)
  have rows:=zEN zk zl zs za zd zo zi zb zR zH zF cell.data.second_factor cell.par cell.data.second_source cell.bs cell.h0 cell.hc
   (by clear * - paid0;omega) (by clear * - paid1;omega)
  simp only[ufq]
  clear * - rows;omega
 | @eighth521_0 flat pure fine even deeper top tier =>
  exact uDNq (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) (bdeeper:=deeper) (btop:=top) (tier:=tier) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g68 g.g63 g.g64 g.g65 g.g67b g.g67 (g.g71 true)
 | @b76gF flag active deeper top tier lv =>
  have d:(zg1%8=0/\zzd%8=0):=by
   have p:=site rfl
   clear*-p lv
   cases tier<;>simp only [utv,utO,uzm] at *<;>omega
  obtain ⟨sg,sz⟩:=d
  have extra1:=uDN6 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 sg sz ((deep (Or.inl rfl)).2 rfl rfl)
  have q:=qn4 cell prior small pair gd red2 tr exc0 exc1 sdef joint pol deep g extra1
  simp only[ufq]
  clear * - q;omega
 | @b76gH flag active deeper top =>
  have extra1:=uDOA (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl rfl) g.g60
  have q:=qn4 cell prior small pair gd red2 tr exc0 exc1 sdef joint pol deep g extra1
  simp only[ufq]
  clear * - q;omega
 | @b76gL flag active top tier =>
  have q:=xfB cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
  simp only[ufq]
  clear * - q;omega
 | @extra76f4 flag active flat pure fine even deeper top tier =>
  have extra0:=uDNv cell
  have q:=zRW cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g extra0
  simp only[ufq]
  clear * - q;omega
 | @extra76f8 flag active tier lv =>
  have q:=zRO lv cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
  simp only[ufq]
  clear * - q;omega
 | @extra76f9 flag active =>
  have extra0:=uDNy (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).1 (site rfl).1 (site rfl).2.1 (layer rfl).2 (site rfl).2.2 (contract (Or.inl rfl) rfl)
  have q:=zOl cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g extra0
  simp only[ufq]
  clear * - q;omega
 | @extra76gA flag active tier lv =>
  have q:=zOq lv cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
  simp only[ufq]
  clear * - q;omega
 | @extra76gC flag active top tier lv =>
  have q:=zQL lv cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
  simp only[ufq]
  clear * - q;omega
 | @extra76gD flag active top =>
  have extra0:=uDN2 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).1 (site rfl).2.1 (layer rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl)
  have q:=zPX cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g extra0
  simp only[ufq]
  clear * - q;omega
 | @extra76gN flag active =>
  have q:=zPS cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
  simp only[ufq]
  clear * - q;omega
 | @extra76gZ flag active flat pure fine even deeper top tier =>
  have extra0:=uDOI cell
  have q:=zPd cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g extra0
  simp only[ufq]
  clear * - q;omega
 | @root410_0 active flat pure fine even deeper top tier =>
  exact uDOJ (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bactive:=active) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) (bdeeper:=deeper) (btop:=top) (tier:=tier) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 (g.g71 false) (g.g71 true)
 | @even1_0 flag active flat pure fine even deeper top tier =>
  exact uDNs (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflag:=flag) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g60 g.g62 g.g67 g.g69
 | @logarithm0_0 flag active flat pure fine even deeper top tier =>
  exact uDNv cell
 | @nq2_tpl_g4_0 flag active tier lv =>
  have d:(zg1%4=0/\zzd%4=0):=by
   have p:=site rfl
   clear*-p lv
   cases tier<;>simp only [utv,utO,uzm] at *<;>omega
  obtain ⟨sg,sz⟩:=d
  exact uDNz (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflag:=flag) (bactive:=active) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).2 sg sz g.g60 g.g62 g.g68 g.g63 g.g65 g.g67 g.g70
 | @nq3_s2_1 flag active top =>
  exact uDN2 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).1 (site rfl).2.1 (layer rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl)
 | @nq4_1 flag active deeper top tier =>
  exact uDN3 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 (by omega) (by omega) ((deep (Or.inl rfl)).2 rfl rfl) more.2 (contract (Or.inl rfl) rfl)
 | @nq4_2 flag active deeper top tier =>
  exact uDN4 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 (by omega) (by omega) ((deep (Or.inl rfl)).2 rfl rfl) more.2 (contract (Or.inl rfl) rfl)
 | @nq5_s2_1 flag active deeper top =>
  exact uDN7 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflag:=flag) (bactive:=active) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl) g.g60 g.g62 g.g68 g.g63 g.g65 g.g67 g.g69 g.g70
 | @nq5_s2_3 flag active deeper top =>
  exact uDN8 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflag:=flag) (bactive:=active) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl) g.g60 g.g62 g.g68 g.g63 g.g64 g.g66 g.g67 g.g70
 | @nq5_s4_1 flag active deeper top =>
  exact uDN9 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl rfl)
 | @nq5_s4_2 flag active deeper top =>
  exact uDOA (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl rfl) g.g60
 | @nq5_g8_1 flag active deeper top tier lv =>
  have d:(zg1%8=0/\zzd%8=0):=by
   have p:=site rfl
   clear*-p lv
   cases tier<;>simp only [utv,utO,uzm] at *<;>omega
  obtain ⟨sg,sz⟩:=d
  exact uDN5 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 sg sz ((deep (Or.inl rfl)).2 rfl rfl)
 | @nq5_g8_2 flag active deeper top tier lv =>
  have d:(zg1%8=0/\zzd%8=0):=by
   have p:=site rfl
   clear*-p lv
   cases tier<;>simp only [utv,utO,uzm] at *<;>omega
  obtain ⟨sg,sz⟩:=d
  exact uDN6 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 sg sz ((deep (Or.inl rfl)).2 rfl rfl)
 | @nq6_s1_0 flag active fine deeper top tier =>
  exact uDOC (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.1 (by omega) (by omega) (deep (Or.inl rfl)).1.2 more.2 (contract (Or.inl rfl) rfl)
 | @nq6_g2_1 flag active fine deeper top tier =>
  have d:(zg1%2=0/\zzd%2=0):=by
   have p:=site rfl
   clear*-p
   cases tier<;>simp only [utv,utO,uzm] at *<;>omega
  obtain ⟨sg,sz⟩:=d
  exact uDOB (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.1 sg sz (deep (Or.inl rfl)).1.2
 | @nr3_1 flag active =>
  exact uDOD (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflag:=flag) (bactive:=active) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).1 (site rfl).1 (site rfl).2.1 (layer rfl).2 (site rfl).2.2 (contract (Or.inr rfl) rfl rfl rfl) g.g60 g.g61 g.g68 g.g64 g.g65 g.g66 g.g67 g.g70
 | @nr6_g4_0 flag active deeper top tier lv =>
  have d:(zg1%4=0/\zzd%4=0):=by
   have p:=site rfl
   clear*-p lv
   cases tier<;>simp only [utv,utO,uzm] at *<;>omega
  obtain ⟨sg,sz⟩:=d
  exact uDOE (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inr rfl)).1.2 sg sz ((deep (Or.inr rfl)).2 rfl rfl)
theorem uCHX {even pure fine:Bool} {tier:wdb} {R T g z pay cost:G}
 (rn:R≠0) (tn:T≠0) (nz:z*R+g*T≠0)
 (ch:uAnx even tier g z cost)
 (deep:∀ x:L,uwk true pure fine (ord x R) (ord x T) (ord x pay)) (x:L):
 wn8 even pure fine tier (ord x g) (ord x z) (ord x cost) (ord x R) (ord x T) (ord x (z*R+g*T)):=by
 cases even
 ·apply ch R T rn tn nz _ x
  intro y
  have h:(ord y R-ord y T)%4=0:=(deep y).1.1
  omega
 cases tier
 ·exact ch R T rn tn nz (fun y=>(deep y).1.1) x
 ·intro pp
  subst pure
  exact ch R T rn tn nz (fun y=>(deep y).1.2) x
 ·intro pp ff
  subst pure fine
  exact ch R T rn tn nz (fun y=>(deep y).2 rfl rfl) x
 ·exact True.intro
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
theorem uBgj77 (r:ujG.Wall77.Route) (x:ujG.Wall77.Point)
 (h:ujG.Wall77.Native r x) (s:ujG.Wall77.Sites r x)
 (u:ujG.Wall77.Unpaid r x):False:=ujG.Wall77.close r x h s u
end ProximityPrize.SubmissionBinaryLower.ubQ
