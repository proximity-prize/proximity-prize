import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetRank9144
import ProximityPrize.SubmissionBinaryLower.QuarticRange68
import ProximityPrize.SubmissionBinaryLower.JointMain67
import ProximityPrize.SubmissionBinaryLower.CubicLayer67
import ProximityPrize.SubmissionBinaryLower.JointSixteen65
import ProximityPrize.SubmissionBinaryLower.JAffine53
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
section _Merged_JointInject67
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.Fq
private def wE:List BF64:=[iU 10275096747110473863,iU 12645409053282227032,iU 5616909837579967505,iU 4124415116306494523,iU 4525184540263146071,iU 14716065787625654403,iU 11726277219936723220,iU 17630251445883666589,iU 9088316898118220514,iU 13874567287257490196,iU 12606896271053972343,iU 9348824697826686675]
private lemma uc:combine 4 (iU 12399655958283915419) (iU 1) Os Qm=wE ++ List.replicate 1 0:=by decide+kernel
private def wF:List BF64:=[iU 9172013415446396073,iU 14014705829592821282,iU 17949957577052789121,iU 6495126874147682169,iU 3128666794812780334,iU 17565031366689495212,iU 1099018947537017233,iU 6855467061104708207,iU 10905031599049489081,iU 11483605852867288022,iU 10824950339051372551]
private lemma ud:combine 3 (iU 6907510793186970840) (iU 9348824697826686675) wE Qm=wF ++ List.replicate 1 0:=by decide+kernel
private def wK:List BF64:=[iU 6775141024159960442,iU 9902317945759569851,iU 7032083064920685618,iU 13929579843682250099,iU 241076026993652168,iU 1501634453896917886,iU 14550411274046022277,iU 15488437241140081412,iU 16788761471230618789,iU 10761223304778953013]
private lemma uo:combine 2 (iU 16851890254278694235) (iU 10824950339051372551) wF Qm=wK ++ List.replicate 1 0:=by decide+kernel
private def wL:List BF64:=[iU 15371354701145731760,iU 9336387431708212221,iU 7843669013584278563,iU 10769246331367085479,iU 12417426364929086172,iU 6548053383182077516,iU 16244948369587242053,iU 14486714415211379846,iU 15954359989058631312]
private lemma up:combine 1 (iU 6465835359994121592) (iU 10761223304778953013) wK Qm=wL ++ List.replicate 1 0:=by decide+kernel
private def wt:List BF64:=[iU 16823316534797895022,iU 1262231733132222469,iU 4296701556371538515,iU 9670293413118059540,iU 15579162123147554037,iU 7972502840821738262,iU 11315452709696685017,iU 8075266451189469823]
private lemma uq:combine 0 (iU 16505615542411941983) (iU 15954359989058631312) wL Qm=wt ++ List.replicate 1 0:=by decide+kernel
private def wM:List BF64:=[iU 8297407853847637863,iU 10831802876643098192,iU 8514209688079879537,iU 10179762623151527162,iU 701781931114673110,iU 1241063498593667705,iU 3273617859047058228,iU 6143004495652778415]
private lemma ur:combine 1 (iU 9728139194092753445) (iU 16505615542411941983) Qm wt=wM ++ List.replicate 1 0:=by decide+kernel
private def wu:List BF64:=[iU 14166861029959341862,iU 8119635723953693305,iU 2553649848373246016,iU 15527412954551284754,iU 15057583429423862726,iU 5989505653525635361,iU 12252617265674704765]
private lemma us:combine 0 (iU 8075266451189469823) (iU 6143004495652778415) wM wt=wu ++ List.replicate 1 0:=by decide+kernel
private def wN:List BF64:=[iU 12541214886665524411,iU 12720769736464694447,iU 5813827128087852323,iU 636230778699767185,iU 931135885480878533,iU 11764091789161756741,iU 12123952641903740211]
private lemma ut:combine 1 (iU 13757678727653283195) (iU 8075266451189469823) wt wu=wN ++ List.replicate 1 0:=by decide+kernel
private def wv:List BF64:=[iU 5196380881965444253,iU 3309816859066699625,iU 11149905684854034597,iU 380619804356755237,iU 14540807824635571006,iU 11859008974274445134]
private lemma uu:combine 0 (iU 12252617265674704765) (iU 12123952641903740211) wN wu=wv ++ List.replicate 1 0:=by decide+kernel
private def wO:List BF64:=[iU 2268170847104942417,iU 9317801635544051995,iU 13689663270697704526,iU 7295514421985251769,iU 6957148237687444461,iU 11083879253663513837]
private lemma uv:combine 1 (iU 17056129190577404606) (iU 12252617265674704765) wu wv=wO ++ List.replicate 1 0:=by decide+kernel
private def wq:List BF64:=[iU 11804108972662023218,iU 1305803796625504590,iU 4838696898552366201,iU 5737201565419287561,iU 14365728108581119506]
private lemma ue:combine 0 (iU 11859008974274445134) (iU 11083879253663513837) wO wv=wq ++ List.replicate 1 0:=by decide+kernel
private def wG:List BF64:=[iU 17894992402740450509,iU 11290451009846435558,iU 18003127976992989114,iU 13088011074428631907,iU 5415310463767668565]
private lemma uf:combine 1 (iU 8125616804799831273) (iU 11859008974274445134) wv wq=wG ++ List.replicate 1 0:=by decide+kernel
private def wr:List BF64:=[iU 16426793627370218980,iU 17880584037678991473,iU 553421701154069312,iU 9575702035195892961]
private lemma ug:combine 0 (iU 14365728108581119506) (iU 5415310463767668565) wG wq=wr ++ List.replicate 1 0:=by decide+kernel
private def wH:List BF64:=[iU 11325236521670360391,iU 17000857860120840246,iU 7757931876826002489,iU 15333266092405101521]
private lemma uh:combine 1 (iU 15128520672419898859) (iU 14365728108581119506) wq wr=wH ++ List.replicate 1 0:=by decide+kernel
private def ws:List BF64:=[iU 2846905104023575283,iU 9660946385183678875,iU 5036939649224032435]
private lemma ui:combine 0 (iU 9575702035195892961) (iU 15333266092405101521) wH wr=ws ++ List.replicate 1 0:=by decide+kernel
private def wI:List BF64:=[iU 17194973838187696345,iU 5131462666725339716,iU 3783759922713378531]
private lemma uj:combine 1 (iU 17341423500105899630) (iU 9575702035195892961) wr ws=wI ++ List.replicate 1 0:=by decide+kernel
private def wy:List BF64:=[iU 14569499075755143244,iU 17941267446259661569]
private lemma uk:combine 0 (iU 5036939649224032435) (iU 3783759922713378531) wI ws=wy ++ List.replicate 1 0:=by decide+kernel
private def wJ:List BF64:=[iU 16865413961884832742,iU 9700219062744796814]
private lemma ul:combine 1 (iU 1478097002310183751) (iU 5036939649224032435) ws wy=wJ ++ List.replicate 1 0:=by decide+kernel
private def w2:List BF64:=[iU 14083882271925673990]
private lemma um:combine 0 (iU 17941267446259661569) (iU 9700219062744796814) wJ wy=w2 ++ List.replicate 1 0:=by decide+kernel
lemma lXS{E:Type*} [Field E] [CharP E 2](ι:BF64 →+* E)
  (x:E)(d:leval ι Qm x=0)(v:leval ι Os x=0):x=0:=by
 have o:=ag6 ι 4 1 (iU 12399655958283915419) (iU 1) wE uc v d
 have p:=ag6 ι 3 1 (iU 6907510793186970840) (iU 9348824697826686675) wF ud o d
 have q:=ag6 ι 2 1 (iU 16851890254278694235) (iU 10824950339051372551) wK uo p d
 have r:=ag6 ι 1 1 (iU 6465835359994121592) (iU 10761223304778953013) wL up q d
 have e:=ag6 ι 0 1 (iU 16505615542411941983) (iU 15954359989058631312) wt uq r d
 have s:=ag6 ι 1 1 (iU 9728139194092753445) (iU 16505615542411941983) wM ur d e
 have f:=ag6 ι 0 1 (iU 8075266451189469823) (iU 6143004495652778415) wu us s e
 have t:=ag6 ι 1 1 (iU 13757678727653283195) (iU 8075266451189469823) wN ut e f
 have g:=ag6 ι 0 1 (iU 12252617265674704765) (iU 12123952641903740211) wv uu t f
 have u:=ag6 ι 1 1 (iU 17056129190577404606) (iU 12252617265674704765) wO uv f g
 have a:=ag6 ι 0 1 (iU 11859008974274445134) (iU 11083879253663513837) wq ue u g
 have k:=ag6 ι 1 1 (iU 8125616804799831273) (iU 11859008974274445134) wG uf g a
 have b:=ag6 ι 0 1 (iU 14365728108581119506) (iU 5415310463767668565) wr ug k a
 have l:=ag6 ι 1 1 (iU 15128520672419898859) (iU 14365728108581119506) wH uh a b
 have c:=ag6 ι 0 1 (iU 9575702035195892961) (iU 15333266092405101521) ws ui l b
 have m:=ag6 ι 1 1 (iU 17341423500105899630) (iU 9575702035195892961) wI uj b c
 have h:=ag6 ι 0 1 (iU 5036939649224032435) (iU 3783759922713378531) wy uk m c
 have n:=ag6 ι 1 1 (iU 1478097002310183751) (iU 5036939649224032435) wJ ul c h
 have j:=ag6 ι 0 1 (iU 17941267446259661569) (iU 9700219062744796814) w2 um n h
 have w:ι (iU 14083882271925673990)≠0:=(_root_.map_ne_zero ι).mpr (by decide+kernel)
 change ι (iU 14083882271925673990)*x+0=0 at j
 exact(mul_eq_zero.mp (by simpa using j:ι (iU 14083882271925673990)*x=0)).resolve_left w
end ProximityPrize.SubmissionBinaryLower.Fq
end _Merged_JointInject67
section UnitMidRange68
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.DE
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
lemma Frame.mrl{S:Source BinaryIRSProfile.Field}{h l p:Polynomial BinaryIRSProfile.Field}
 (f:Frame S 256 8192 h l p)(c:h.natDegree=8192)(a:S.U.Separable)
 (n:2304<S.U.natDegree)(m:S.U.natDegree<=2560):
 ∃ B:ℕ,Witness S B/\256*B<=8832+129*S.U.natDegree:=by
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have d:S.U.natDegree=2432\/S.U.natDegree=2560:=by omega
 have b:max S.e.natDegree p.natDegree<=10:=by omega
 let M:=(8262+3*S.U.natDegree)/7
 have g:=f.u0e c 10 70 3 7 M b oT oT oQ oQ
    (by unfold M;omega) oQ
 let B:=(8382+134*S.U.natDegree)/256
 have j:=f.ujm a c g 10 190 134 256 B b
    (by unfold M;omega) (by unfold B;omega) oQ oQ
    (by unfold B;omega) oQ
 let T:=(8832+129*S.U.natDegree)/256
 have k:=f.ujm a c j 10 640 129 256 T b
    (by unfold B;omega) (by unfold T;omega) oQ oQ
    (by unfold T;omega) oQ
 exact⟨T,k,by unfold T;omega⟩
end DE
namespace DE.Q68
open Polynomial Fq R67 ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def aj2(a b c d g h i x z:F[X]):F[X]:=
 a*x^6+b*x^5*z+c*x^4*z^2+d*x^3*z^3+g*x^2*z^4+h*x*z^5+i*z^6
variable {l y:F[X]}(s:Basis l y) [PerfectRing F 2]
lemma fQz{a:F[X]}(b:Flat a):Small s (a*l^4):=by
 simpa only[GW,mul_one,zero_mul,add_zero] using
  dw6 s b ay9.zero ay9.zero ay9.zero ay9.zero
lemma fO2{a b c d g h i:F[X]}
 (j:Flat a)(k:Flat b)(m:Flat c)(n:Flat d)(o:Flat g)(t:Flat h)(v:Flat i):
 L3 s (aj2 a b c d g h i l 1):=by
 have f:=fQz s j
 have e:=close3 s
 have r:L3 s (a*l^6):=by
  have p:=e.add (e.add (gbU s f) (e.scale (eDf s f) s.a))
   (e.sc (cVS s f) (show Flat (s.q^128) from ⟨s.q,rfl⟩))
  convert p using 1
  linear_combination a*l^4*s.low
 have u:L3 s (b*l^5):=by
  convert eDf s (fQz s k) using 1
  ring
 convert e.add (e.add r u) (cVS s (dw6 s m n o t v)) using 1
 unfold GW aj2
 ring
variable (r:dRh s)
lemma eLn{n:F[X]}(g:L3 s n):L4 r (n*s.v):=by
 obtain⟨a,b,ha,hb,rfl⟩:=g
 have e:=bnm s
 have c:=close3 s
 have f:=cxk s r
 have d:L2 s b:=hb
 rw[add_mul,mul_assoc,<-_root_.sq,r.mid,mul_add,mul_add,mul_left_comm b (C r.a),mul_left_comm b (C r.b)]
 exact f.add (c.lift (e.times ha s.v) r.w)
  (f.add (f.add (c.times (e.lift d s.v) r.w)
   (c.lift (c.scale (cdR s d) r.a) r.w))
   (c.lift (c.scale (e.times d s.v) r.b) r.w))
lemma jRl{n:F[X]}(c:L3 s n):L4 r (n*l):=by
 obtain⟨a,b,ha,hb,rfl⟩:=c
 rw[add_mul,mul_right_comm b s.v l]
 exact(cxk s r).add ((close3 s).lift (dDG s ha) r.w) (eLn s r (dDG s hb))
lemma jRm{n:F[X]}(c:L3 s n):L4 r (n*s.u):=by
 obtain⟨a,b,ha,hb,rfl⟩:=c
 rw[add_mul,mul_right_comm b s.v s.u]
 exact(cxk s r).add ((close3 s).lift (cdR s ha) r.w) (eLn s r (cdR s hb))
lemma mmK{n u:F[X]}(f:L3 s n)(j:L3 s u):
 ∃b:F[X],L4 r b/\y*n+u=r.t*n+b:=by
 have h:=close3 s
 have a:=cxk s r
 refine⟨_,a.add (a.add (a.add (a.add
  (a.scale (jRl s r f) s.d)
  (a.scale (jRm s r f) s.e))
  (a.scale (eLn s r f) s.g))
  (a.scale (h.times f r.w) r.c))
  (h.lift j r.w),?_⟩
 linear_combination n*s.top+n*r.top
include r in
lemma eLm{n u p e:F[X]}(g:L3 s n)(l:L3 s u)
 (j:n≠0)(f:e≠0)(d:p*n=e*(y*n+u)):
 ∃i:ℕ,p.natDegree=e.natDegree+4*i/\0 < i:=by
 obtain⟨b,hb,ee⟩:=mmK s r g l
 have v:r.t≠0:=by intro z;have:=r.dt;rw[z,natDegree_zero] at this;omega
 have dt:(r.t*n).natDegree=4+n.natDegree:=by rw[natDegree_mul v j,r.dt]
 have x:16∣n.natDegree:=eh3 s g
 have w:8∣b.natDegree:=hSA s r hb
 have o:(r.t*n).natDegree≠b.natDegree:=by omega
 have c:4∣(r.t*n+b).natDegree/\4+n.natDegree<=(r.t*n+b).natDegree:=by
  rcases lt_or_gt_of_ne o with m|k
  ·rw[natDegree_add_eq_right_of_natDegree_lt m];omega
  rw[natDegree_add_eq_left_of_natDegree_lt k];omega
 have a:r.t*n+b≠0:=by intro z;rw[z,natDegree_zero] at c;omega
 rw[ee] at d
 have q:p≠0:=left_ne_zero_of_mul (d.symm ▸ mul_ne_zero f a)
 have h:=congrArg Polynomial.natDegree d
 rw[natDegree_mul q j,natDegree_mul f a] at h
 exact⟨(p.natDegree-e.natDegree)/4,by omega,by omega⟩
end
end ProximityPrize.SubmissionBinaryLower.DE.Q68
end
section
set_option maxHeartbeats 16500000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.DE.Q68
open Fq Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
private lemma wh{x y a r:F[X]}(b:IsCoprime y x)
 (dy:1600<y.natDegree)(c:a.natDegree<=1600)(k:ℕ)(e:a*x^k+r*y=0):
 a=0/\r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have g:y∣a:=(b.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra d
  exact(not_le.mpr dy) ((natDegree_le_of_dvd g d).trans c)
 have f:y≠0:=by intro q;rw[q,natDegree_zero] at dy;lia
 rw[z,zero_mul,zero_add] at e
 exact⟨z,(mul_eq_zero.mp e).resolve_right f⟩
private lemma wS{q p m l k j h g f d c b a x y:F[X]}(e:IsCoprime y x)(dy:1600<y.natDegree)
 (s:q.natDegree<=1600)
 (t:p.natDegree<=1600)
 (u:m.natDegree<=1600)
 (v:l.natDegree<=1600)
 (w:k.natDegree<=1600)
 (A:j.natDegree<=1600)
 (B:h.natDegree<=1600)
 (C:g.natDegree<=1600)
 (D:f.natDegree<=1600)
 (E:d.natDegree<=1600)
 (n:c.natDegree<=1600)
 (o:b.natDegree<=1600)
 (G:a.natDegree<=1600)
 (H:q*x^12+p*x^11*y+m*x^10*y^2+l*x^9*y^3+k*x^8*y^4+j*x^7*y^5+h*x^6*y^6+g*x^5*y^7+f*x^4*y^8+d*x^3*y^9+c*x^2*y^10+b*x*y^11+a*y^12=0):
 q=0/\p=0/\m=0/\l=0/\k=0/\j=0/\h=0/\g=0/\f=0/\d=0/\c=0/\b=0/\a=0:=by
 obtain⟨zb0,z⟩:=wh (r:=p*x^11+m*x^10*y+l*x^9*y^2+k*x^8*y^3+j*x^7*y^4+h*x^6*y^5+g*x^5*y^6+f*x^4*y^7+d*x^3*y^8+c*x^2*y^9+b*x*y^10+a*y^11) e dy s 12 (by linear_combination H)
 obtain⟨zb1,z⟩:=wh (r:=m*x^10+l*x^9*y+k*x^8*y^2+j*x^7*y^3+h*x^6*y^4+g*x^5*y^5+f*x^4*y^6+d*x^3*y^7+c*x^2*y^8+b*x*y^9+a*y^10) e dy t 11 (by linear_combination z)
 obtain⟨zb2,z⟩:=wh (r:=l*x^9+k*x^8*y+j*x^7*y^2+h*x^6*y^3+g*x^5*y^4+f*x^4*y^5+d*x^3*y^6+c*x^2*y^7+b*x*y^8+a*y^9) e dy u 10 (by linear_combination z)
 obtain⟨zb3,z⟩:=wh (r:=k*x^8+j*x^7*y+h*x^6*y^2+g*x^5*y^3+f*x^4*y^4+d*x^3*y^5+c*x^2*y^6+b*x*y^7+a*y^8) e dy v 9 (by linear_combination z)
 obtain⟨zb4,z⟩:=wh (r:=j*x^7+h*x^6*y+g*x^5*y^2+f*x^4*y^3+d*x^3*y^4+c*x^2*y^5+b*x*y^6+a*y^7) e dy w 8 (by linear_combination z)
 obtain⟨zb5,z⟩:=wh (r:=h*x^6+g*x^5*y+f*x^4*y^2+d*x^3*y^3+c*x^2*y^4+b*x*y^5+a*y^6) e dy A 7 (by linear_combination z)
 obtain⟨zb6,z⟩:=wh (r:=g*x^5+f*x^4*y+d*x^3*y^2+c*x^2*y^3+b*x*y^4+a*y^5) e dy B 6 (by linear_combination z)
 obtain⟨zb7,z⟩:=wh (r:=f*x^4+d*x^3*y+c*x^2*y^2+b*x*y^3+a*y^4) e dy C 5 (by linear_combination z)
 obtain⟨zb8,z⟩:=wh (r:=d*x^3+c*x^2*y+b*x*y^2+a*y^3) e dy D 4 (by linear_combination z)
 obtain⟨zb9,z⟩:=wh (r:=c*x^2+b*x*y+a*y^2) e dy E 3 (by linear_combination z)
 obtain⟨zb10,z⟩:=wh (r:=b*x+a*y) e dy n 2 (by linear_combination z)
 obtain⟨zb11,z⟩:=wh (r:=a) e dy o 1 (by linear_combination z)
 exact⟨zb0,zb1,zb2,zb3,zb4,zb5,zb6,zb7,zb8,zb9,zb10,zb11,z⟩
lemma mGu{O P Q R S T U V W i B3 B4 B5 B6 a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 x y:F[X]}(cp:IsCoprime y x)(wd:1600<max x.natDegree y.natDegree)
 (a:O.natDegree<=800)
 (b:P.natDegree<=800)
 (c:Q.natDegree<=800)
 (d:R.natDegree<=800)
 (e:S.natDegree<=800)
 (f:T.natDegree<=800)
 (g:U.natDegree<=800)
 (h:V.natDegree<=800)
 (j:W.natDegree<=800)
 (k:i.natDegree<=800)
 (m:B3.natDegree<=800)
 (n:B4.natDegree<=800)
 (o:B5.natDegree<=800)
 (p:B6.natDegree<=800)
 (q:a0.natDegree<=800)
 (r:a1.natDegree<=800)
 (s:a2.natDegree<=800)
 (t:a3.natDegree<=800)
 (v:a4.natDegree<=800)
 (w:a5.natDegree<=800)
 (A:a6.natDegree<=800)
 (B:b0.natDegree<=800)
 (C:b1.natDegree<=800)
 (D:b2.natDegree<=800)
 (E:b3.natDegree<=800)
 (G:b4.natDegree<=800)
 (H:b5.natDegree<=800)
 (I:b6.natDegree<=800)
 (eq:aj2 O P Q R S T U x y*aj2 b0 b1 b2 b3 b4 b5 b6 x y=aj2 V W i B3 B4 B5 B6 x y*aj2 a0 a1 a2 a3 a4 a5 a6 x y)(l:F[X]):
 aj2 O P Q R S T U l 1*aj2 b0 b1 b2 b3 b4 b5 b6 l 1=aj2 V W i B3 B4 B5 B6 l 1*aj2 a0 a1 a2 a3 a4 a5 a6 l 1:=by
 unfold aj2 at *
 let q0:=(O*b0)-(V*a0)
 have h0:q0.natDegree<=1600:=by
  unfold q0
  exact(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add a B)) (natDegree_mul_le.trans (Nat.add_le_add h q)))
 let q1:=(O*b1+P*b0)-(V*a1+W*a0)
 have h1:q1.natDegree<=1600:=by
  unfold q1
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add a C)) (natDegree_mul_le.trans (Nat.add_le_add b B)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add h r)) (natDegree_mul_le.trans (Nat.add_le_add j q)))))
 let q2:=(O*b2+P*b1+Q*b0)-(V*a2+W*a1+i*a0)
 have h2:q2.natDegree<=1600:=by
  unfold q2
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add a D)) (natDegree_mul_le.trans (Nat.add_le_add b C)))) (natDegree_mul_le.trans (Nat.add_le_add c B)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add h s)) (natDegree_mul_le.trans (Nat.add_le_add j r)))) (natDegree_mul_le.trans (Nat.add_le_add k q)))))
 let q3:=(O*b3+P*b2+Q*b1+R*b0)-(V*a3+W*a2+i*a1+B3*a0)
 have h3:q3.natDegree<=1600:=by
  unfold q3
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add a E)) (natDegree_mul_le.trans (Nat.add_le_add b D)))) (natDegree_mul_le.trans (Nat.add_le_add c C)))) (natDegree_mul_le.trans (Nat.add_le_add d B)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add h t)) (natDegree_mul_le.trans (Nat.add_le_add j s)))) (natDegree_mul_le.trans (Nat.add_le_add k r)))) (natDegree_mul_le.trans (Nat.add_le_add m q)))))
 let q4:=(O*b4+P*b3+Q*b2+R*b1+S*b0)-(V*a4+W*a3+i*a2+B3*a1+B4*a0)
 have h4:q4.natDegree<=1600:=by
  unfold q4
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add a G)) (natDegree_mul_le.trans (Nat.add_le_add b E)))) (natDegree_mul_le.trans (Nat.add_le_add c D)))) (natDegree_mul_le.trans (Nat.add_le_add d C)))) (natDegree_mul_le.trans (Nat.add_le_add e B)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add h v)) (natDegree_mul_le.trans (Nat.add_le_add j t)))) (natDegree_mul_le.trans (Nat.add_le_add k s)))) (natDegree_mul_le.trans (Nat.add_le_add m r)))) (natDegree_mul_le.trans (Nat.add_le_add n q)))))
 let q5:=(O*b5+P*b4+Q*b3+R*b2+S*b1+T*b0)-(V*a5+W*a4+i*a3+B3*a2+B4*a1+B5*a0)
 have h5:q5.natDegree<=1600:=by
  unfold q5
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add a H)) (natDegree_mul_le.trans (Nat.add_le_add b G)))) (natDegree_mul_le.trans (Nat.add_le_add c E)))) (natDegree_mul_le.trans (Nat.add_le_add d D)))) (natDegree_mul_le.trans (Nat.add_le_add e C)))) (natDegree_mul_le.trans (Nat.add_le_add f B)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add h w)) (natDegree_mul_le.trans (Nat.add_le_add j v)))) (natDegree_mul_le.trans (Nat.add_le_add k t)))) (natDegree_mul_le.trans (Nat.add_le_add m s)))) (natDegree_mul_le.trans (Nat.add_le_add n r)))) (natDegree_mul_le.trans (Nat.add_le_add o q)))))
 let q6:=(O*b6+P*b5+Q*b4+R*b3+S*b2+T*b1+U*b0)-(V*a6+W*a5+i*a4+B3*a3+B4*a2+B5*a1+B6*a0)
 have h6:q6.natDegree<=1600:=by
  unfold q6
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add a I)) (natDegree_mul_le.trans (Nat.add_le_add b H)))) (natDegree_mul_le.trans (Nat.add_le_add c G)))) (natDegree_mul_le.trans (Nat.add_le_add d E)))) (natDegree_mul_le.trans (Nat.add_le_add e D)))) (natDegree_mul_le.trans (Nat.add_le_add f C)))) (natDegree_mul_le.trans (Nat.add_le_add g B)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add h A)) (natDegree_mul_le.trans (Nat.add_le_add j w)))) (natDegree_mul_le.trans (Nat.add_le_add k v)))) (natDegree_mul_le.trans (Nat.add_le_add m t)))) (natDegree_mul_le.trans (Nat.add_le_add n s)))) (natDegree_mul_le.trans (Nat.add_le_add o r)))) (natDegree_mul_le.trans (Nat.add_le_add p q)))))
 let q7:=(P*b6+Q*b5+R*b4+S*b3+T*b2+U*b1)-(W*a6+i*a5+B3*a4+B4*a3+B5*a2+B6*a1)
 have h7:q7.natDegree<=1600:=by
  unfold q7
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add b I)) (natDegree_mul_le.trans (Nat.add_le_add c H)))) (natDegree_mul_le.trans (Nat.add_le_add d G)))) (natDegree_mul_le.trans (Nat.add_le_add e E)))) (natDegree_mul_le.trans (Nat.add_le_add f D)))) (natDegree_mul_le.trans (Nat.add_le_add g C)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add j A)) (natDegree_mul_le.trans (Nat.add_le_add k w)))) (natDegree_mul_le.trans (Nat.add_le_add m v)))) (natDegree_mul_le.trans (Nat.add_le_add n t)))) (natDegree_mul_le.trans (Nat.add_le_add o s)))) (natDegree_mul_le.trans (Nat.add_le_add p r)))))
 let q8:=(Q*b6+R*b5+S*b4+T*b3+U*b2)-(i*a6+B3*a5+B4*a4+B5*a3+B6*a2)
 have h8:q8.natDegree<=1600:=by
  unfold q8
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add c I)) (natDegree_mul_le.trans (Nat.add_le_add d H)))) (natDegree_mul_le.trans (Nat.add_le_add e G)))) (natDegree_mul_le.trans (Nat.add_le_add f E)))) (natDegree_mul_le.trans (Nat.add_le_add g D)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add k A)) (natDegree_mul_le.trans (Nat.add_le_add m w)))) (natDegree_mul_le.trans (Nat.add_le_add n v)))) (natDegree_mul_le.trans (Nat.add_le_add o t)))) (natDegree_mul_le.trans (Nat.add_le_add p s)))))
 let q9:=(R*b6+S*b5+T*b4+U*b3)-(B3*a6+B4*a5+B5*a4+B6*a3)
 have h9:q9.natDegree<=1600:=by
  unfold q9
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add d I)) (natDegree_mul_le.trans (Nat.add_le_add e H)))) (natDegree_mul_le.trans (Nat.add_le_add f G)))) (natDegree_mul_le.trans (Nat.add_le_add g E)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add m A)) (natDegree_mul_le.trans (Nat.add_le_add n w)))) (natDegree_mul_le.trans (Nat.add_le_add o v)))) (natDegree_mul_le.trans (Nat.add_le_add p t)))))
 let J:=(S*b6+T*b5+U*b4)-(B4*a6+B5*a5+B6*a4)
 have wa:J.natDegree<=1600:=by
  unfold J
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add e I)) (natDegree_mul_le.trans (Nat.add_le_add f H)))) (natDegree_mul_le.trans (Nat.add_le_add g G)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add n A)) (natDegree_mul_le.trans (Nat.add_le_add o w)))) (natDegree_mul_le.trans (Nat.add_le_add p v)))))
 let M:=(T*b6+U*b5)-(B5*a6+B6*a5)
 have wb:M.natDegree<=1600:=by
  unfold M
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add f I)) (natDegree_mul_le.trans (Nat.add_le_add g H)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add o A)) (natDegree_mul_le.trans (Nat.add_le_add p w)))))
 let N:=(U*b6)-(B6*a6)
 have wc:N.natDegree<=1600:=by
  unfold N
  exact(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add g I)) (natDegree_mul_le.trans (Nat.add_le_add p A)))
 have z:q0=0/\q1=0/\q2=0/\q3=0/\q4=0/\q5=0/\q6=0/\q7=0/\q8=0/\q9=0/\J=0/\M=0/\N=0:=by
  rcases lt_max_iff.mp wd with u|u
  ·obtain⟨z12,z11,z10,z9,z8,z7,z6,z5,z4,z3,z2,z1,z0⟩:=wS cp.symm u wc wb wa h9 h8 h7 h6 h5 h4 h3 h2 h1 h0 (by
    unfold q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 J M N
    linear_combination eq)
   exact⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12⟩
  apply wS cp u h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 wa wb wc
  unfold q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 J M N
  linear_combination eq
 obtain⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12⟩:=z
 unfold q0 at z0
 unfold q1 at z1
 unfold q2 at z2
 unfold q3 at z3
 unfold q4 at z4
 unfold q5 at z5
 unfold q6 at z6
 unfold q7 at z7
 unfold q8 at z8
 unfold q9 at z9
 unfold J at z10
 unfold M at z11
 unfold N at z12
 linear_combination l^12*z0+l^11*z1+l^10*z2+l^9*z3+l^8*z4+l^7*z5+l^6*z6+l^5*z7+l^4*z8+l^3*z9+l^2*z10+l*z11+z12
end
end ProximityPrize.SubmissionBinaryLower.DE.Q68
end
section
set_option maxHeartbeats 16500000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.DE.Q68
open Fq Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open uoI
private lemma w6{c d e f g j k l:F[X]}(a:aj2 c d e f g j k l 1≠0):
 ∃i:ℕ,aj2 (residue 128 i c) (residue 128 i d) (residue 128 i e) (residue 128 i f) (residue 128 i g) (residue 128 i j) (residue 128 i k) l 1≠0:=by
 by_contra! h
 apply a
 have b:=Finset.sum_eq_zero (s:=Finset.range 128) (fun i _=>h i)
 unfold aj2 at b ⊢
 simp only[Finset.sum_add_distrib,<-Finset.sum_mul,hPR] at b
 exact b
private lemma wT{j k l m n o q r s t v w x y:F[X]}{i:ℕ}(p e:F[X])
 (a:residue 128 i j=Polynomial.X^i*r^128)
 (b:residue 128 i k=Polynomial.X^i*s^128)
 (c:residue 128 i l=Polynomial.X^i*t^128)
 (d:residue 128 i m=Polynomial.X^i*v^128)
 (f:residue 128 i n=Polynomial.X^i*w^128)
 (g:residue 128 i o=Polynomial.X^i*x^128)
 (h:residue 128 i q=Polynomial.X^i*y^128):
 residue 128 i (aj2 j k l m n o q (p^128) (e^128))=
  Polynomial.X^i*aj2 (r^128) (s^128) (t^128) (v^128) (w^128) (x^128) (y^128) (p^128) (e^128):=by
 have z (u:F[X]):(u^128)^2=(u^2)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have A (u:F[X]):(u^128)^3=(u^3)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have B (u:F[X]):(u^128)^4=(u^4)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have C (u:F[X]):(u^128)^5=(u^5)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have D (u:F[X]):(u^128)^6=(u^6)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 unfold aj2
 rw[residue_add,residue_add,residue_add,residue_add,residue_add,residue_add,z p,z e,A p,A e,B p,B e,C p,C e,D p,D e,upO,upO,upO,upO,upO,upO,upO,upO,upO,upO,upO,upO,a,b,c,d,f,g,h]
 ring
lemma mgP[PerfectRing F 2](η:BF64 →+* F){a b c d f g j m n o r s t u p e:F[X]}
 (W:e≠0)(V:IsCoprime (e^128) (p^128))
 (top:1600<max (p^128).natDegree (e^128).natDegree)
 (w:a.natDegree<=800)
 (x:b.natDegree<=800)
 (z:c.natDegree<=800)
 (A:d.natDegree<=800)
 (B:f.natDegree<=800)
 (C:g.natDegree<=800)
 (D:j.natDegree<=800)
 (E:m.natDegree<=800)
 (G:n.natDegree<=800)
 (H:o.natDegree<=800)
 (I:r.natDegree<=800)
 (J:s.natDegree<=800)
 (N:t.natDegree<=800)
 (O:u.natDegree<=800)
 (k:aj2 a b c d f g j (linear η Cz) 1≠0)
 (R:aj2 a b c d f g j (p^128) (e^128)*(linear η abF)^128+
  aj2 m n o r s t u (p^128) (e^128)=0)
 (Q:p*aj2 a b c d f g j (linear η Cz) 1=e*(linear η abh*aj2 a b c d f g j (linear η Cz) 1+
  aj2 m n o r s t u (linear η Cz) 1)):
 ∃i:ℕ,p.natDegree=e.natDegree+4*i/\0 < i:=by
 let l:=linear η Cz
 let y:=linear η abh
 let h:=linear η abF
 obtain⟨i,hi⟩:=w6 k
 obtain⟨a0,ea0,da0⟩:=uoY i a
 obtain⟨a1,ea1,da1⟩:=uoY i b
 obtain⟨a2,ea2,da2⟩:=uoY i c
 obtain⟨a3,ea3,da3⟩:=uoY i d
 obtain⟨a4,ea4,da4⟩:=uoY i f
 obtain⟨a5,ea5,da5⟩:=uoY i g
 obtain⟨a6,ea6,da6⟩:=uoY i j
 obtain⟨b0,eb0,db0⟩:=uoY i m
 obtain⟨b1,eb1,db1⟩:=uoY i n
 obtain⟨b2,eb2,db2⟩:=uoY i o
 obtain⟨b3,eb3,db3⟩:=uoY i r
 obtain⟨b4,eb4,db4⟩:=uoY i s
 obtain⟨b5,eb5,db5⟩:=uoY i t
 obtain⟨b6,eb6,db6⟩:=uoY i u
 let M:=aj2 (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) (a5^128) (a6^128)
 let T:=aj2 (b0^128) (b1^128) (b2^128) (b3^128) (b4^128) (b5^128) (b6^128)
 have mn:M l 1≠0:=by
  rw[ea0,ea1,ea2,ea3,ea4,ea5,ea6] at hi
  intro P
  apply hi
  unfold M aj2 at P
  unfold aj2
  unfold l at P
  linear_combination Polynomial.X^i*P
 have U:M (p^128) (e^128)*h^128+T (p^128) (e^128)=0:=by
  have q:=congrArg (residue 128 i) R
  have rz:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,upO,wT _ _ ea0 ea1 ea2 ea3 ea4 ea5 ea6,wT _ _ eb0 eb1 eb2 eb3 eb4 eb5 eb6,
    rz,mul_assoc,<-mul_add] at q
  exact(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
 have S:aj2 a b c d f g j l 1*T l 1=aj2 m n o r s t u l 1*M l 1:=by
  unfold M T
  apply mGu V top w x z A B C D E G H I J N O
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
  unfold M T h at U
  linear_combination aj2 a b c d f g j (p^128) (e^128)*U-
    aj2 (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) (a5^128) (a6^128) (p^128) (e^128)*R
 have v:p*M l 1=e*(y*M l 1+T l 1):=by
  apply mul_left_cancel₀ k
  change aj2 a b c d f g j l 1*_=aj2 a b c d f g j l 1*_
  unfold l at S ⊢
  unfold y
  linear_combination M (linear η Cz) 1*Q-e*S
 exact eLm (basis η) (tail η) (fO2 (basis η) ⟨a0,rfl⟩ ⟨a1,rfl⟩ ⟨a2,rfl⟩ ⟨a3,rfl⟩ ⟨a4,rfl⟩ ⟨a5,rfl⟩ ⟨a6,rfl⟩)
  (fO2 (basis η) ⟨b0,rfl⟩ ⟨b1,rfl⟩ ⟨b2,rfl⟩ ⟨b3,rfl⟩ ⟨b4,rfl⟩ ⟨b5,rfl⟩ ⟨b6,rfl⟩) mn W v
end
end ProximityPrize.SubmissionBinaryLower.DE.Q68
end
section
set_option maxHeartbeats 11500000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.DE.Q68
open Fq Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma wA(a b c d g h i l x z:F[X]):
 aj2 a b c d g h i (l*z+x) z=
 aj2 a b (a*l^2+b*l+c) d (a*l^4+d*l+g) (b*l^4+d*l^2+h)
   (aj2 a b c d g h i l 1) x z:=by
 have e:(l*z+x)^2=(l*z)^2+x^2:=CharTwo.add_sq _ _
 have f:(l*z+x)^4=(l*z)^4+x^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,e,CharTwo.add_sq,pow_mul,pow_mul]
 unfold aj2
 rw[show (l*z+x)^6=(l*z+x)^4*(l*z+x)^2 by rw[<-pow_add],
   pow_succ (l*z+x) 4,f,pow_succ (l*z+x) 2,e]
 ring
private lemma wB(a b c d g h i l:F[X]):
 aj2 a b (a*l^2+b*l+c) d (a*l^4+d*l+g) (b*l^4+d*l^2+h)
   (aj2 a b c d g h i l 1) l 1=i:=by
 have s:=wA a b c d g h i l l 1
 rw[mul_one,CharTwo.add_self_eq_zero] at s
 simpa only[aj2,zero_pow (by decide:(6:ℕ)≠0),zero_pow (by decide:(5:ℕ)≠0),
  zero_pow (by decide:(4:ℕ)≠0),zero_pow (by decide:(3:ℕ)≠0),
  zero_pow (by decide:(2:ℕ)≠0),mul_zero,zero_mul,zero_add,one_pow,mul_one] using s.symm
private lemma wU(a b c d g h i u v w r t m j x z y:F[X]):
 aj2 (y*a+u) (y*b+v) (y*c+w) (y*d+r) (y*g+t) (y*h+m) (y*i+j) x z=
 y*aj2 a b c d g h i x z+aj2 u v w r t m j x z:=by
 unfold aj2
 ring
private lemma wX{a b c d g h i l:F[X]}(e:l.natDegree=64)
 (o:a.natDegree<=286)(db:b.natDegree<=286)(p:c.natDegree<=286)
 (q:d.natDegree<=286)(dg:g.natDegree<=286)(r:h.natDegree<=286)
 (s:i.natDegree<=286):
 a.natDegree<=670/\b.natDegree<=670/\(a*l^2+b*l+c).natDegree<=670/\d.natDegree<=670 /\
 (a*l^4+d*l+g).natDegree<=670/\(b*l^4+d*l^2+h).natDegree<=670 /\
 (aj2 a b c d g h i l 1).natDegree<=670:=by
 have f:(l^2).natDegree=128:=by rw[natDegree_pow,e]
 have j:(l^3).natDegree=192:=by rw[natDegree_pow,e]
 have k:(l^4).natDegree=256:=by rw[natDegree_pow,e]
 have m:(l^5).natDegree=320:=by rw[natDegree_pow,e]
 have n:(l^6).natDegree=384:=by rw[natDegree_pow,e]
 refine⟨by omega,by omega,?_,by omega,?_,?_,?_⟩
 ·refine(natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) oT)
  all_goals apply natDegree_mul_le.trans;omega
 ·refine(natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) oT)
  all_goals apply natDegree_mul_le.trans;omega
 ·refine(natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) oT)
  all_goals apply natDegree_mul_le.trans;omega
 simp only[aj2,one_pow,mul_one]
 apply(natDegree_add_le _ _).trans
 refine max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)) ?_)) oT
 all_goals apply natDegree_mul_le.trans;omega
lemma hTW[PerfectRing F 2](η:BF64 →+* F)
 {a b c d g h i u v w r t m j p e:F[X]}
 (N:e≠0)(z:IsCoprime (e^128) (p^128))
 (top:1600<max (p^128).natDegree (e^128).natDegree)
 (A:a.natDegree<=286)(db:b.natDegree<=286)(B:c.natDegree<=286)
 (C:d.natDegree<=286)(dg:g.natDegree<=286)(D:h.natDegree<=286)
 (E:i.natDegree<=286)
 (du:u.natDegree<=286)(J:v.natDegree<=286)(M:w.natDegree<=286)
 (I:r.natDegree<=286)(dt:t.natDegree<=286)(H:m.natDegree<=286)
 (G:j.natDegree<=286)
 (x:i≠0)
 (q:linear η Kl*aj2 a b c d g h i (linear η Cz*e^128+p^128) (e^128)+
  aj2 u v w r t m j (linear η Cz*e^128+p^128) (e^128)=0)
 (o:p*i=e*j):∃k:ℕ,p.natDegree=e.natDegree+4*k/\0 < k:=by
 let y:=linear η abh
 let s:=basis η
 have l:=wX s.dl A db B C dg D E
 have n:=wX s.dl du J M I dt H G
 have f {a b:F[X]}(ha:a.natDegree<=670)(hb:b.natDegree<=670):
   (y*a+b).natDegree<=800:=by
  have O:y.natDegree=64:=Kt η abh 6 oQ (by decide+kernel)
  exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans oT) oT)
 apply mgP η N z top
   (l.1.trans oQ)
   (l.2.1.trans oQ)
   (l.2.2.1.trans oQ)
   (l.2.2.2.1.trans oQ)
   (l.2.2.2.2.1.trans oQ)
   (l.2.2.2.2.2.1.trans oQ)
   (l.2.2.2.2.2.2.trans oQ)
   (f l.1 n.1)
   (f l.2.1 n.2.1)
   (f l.2.2.1 n.2.2.1)
   (f l.2.2.2.1 n.2.2.2.1)
   (f l.2.2.2.2.1 n.2.2.2.2.1)
   (f l.2.2.2.2.2.1 n.2.2.2.2.2.1)
   (f l.2.2.2.2.2.2 n.2.2.2.2.2.2)
 ·rwa[wB]
 ·rw[ukN.split η,wA,wA u v w r t m j] at q
  rw[wU]
  unfold y
  linear_combination q
 rw[wU,wB,wB]
 unfold y
 rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 exact o
end
end ProximityPrize.SubmissionBinaryLower.DE.Q68
end
section
set_option maxHeartbeats 7200000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.Q68
open Polynomial R67
noncomputable section
variable {F:Type} [Field F]
private def wC(d s n:ℕ)(x:F[X]):Prop:=
 x=0 \/ ∃i c:ℕ,i<=n/\c<=286/\x.natDegree=d+i*s+c
private lemma top{d s n:ℕ}(q:286<s){a b:F[X]}
 (m:a=0\/∃c:ℕ,c<=286/\a.natDegree=d+(n+1)*s+c)
 (g:wC d s n b):wC d s (n+1) (a+b):=by
 rcases m with l|⟨c,o,e⟩
 ·rw[l,zero_add]
  rcases g with h|⟨i,v,j,k,f⟩
  ·exact .inl h
  exact .inr ⟨i,v,by omega,k,f⟩
 have p:b.natDegree<a.natDegree:=by
  rw[e,Nat.succ_mul]
  rcases g with h|⟨i,v,j,k,f⟩
  ·rw[h,natDegree_zero];omega
  have:=Nat.mul_le_mul_right s j
  omega
 exact .inr ⟨n+1,c,le_rfl,o,(natDegree_add_eq_left_of_natDegree_lt p).trans e⟩
private lemma wW{a b c d g h i u v:F[X]}{s:ℕ}(f:286<s)(e:u≠0)(j:v≠0)
 (du:u.natDegree=v.natDegree+s)
 (k:a.natDegree<=286)(db:b.natDegree<=286)(l:c.natDegree<=286)
 (m:d.natDegree<=286)(dg:g.natDegree<=286)(o:h.natDegree<=286)
 (p:i.natDegree<=286):
 wC (6*v.natDegree) s 6 (aj2 a b c d g h i u v):=by
 unfold aj2
 rw[add_assoc,add_assoc,add_assoc,add_assoc,add_assoc]
 apply top (n:=5) f
 ·by_cases z:a=0
  ·left;rw[z,zero_mul]
  right;refine⟨_,k,?_⟩
  rw[natDegree_mul z (pow_ne_zero _ e),natDegree_pow];lia
 apply top (n:=4) f
 ·by_cases z:b=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine⟨_,db,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ e)) j,natDegree_mul z (pow_ne_zero _ e),natDegree_pow];lia
 apply top (n:=3) f
 ·by_cases z:c=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine⟨_,l,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ e)) (pow_ne_zero _ j),natDegree_mul z (pow_ne_zero _ e),natDegree_pow,natDegree_pow];lia
 apply top (n:=2) f
 ·by_cases z:d=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine⟨_,m,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ e)) (pow_ne_zero _ j),natDegree_mul z (pow_ne_zero _ e),natDegree_pow,natDegree_pow];lia
 apply top (n:=1) f
 ·by_cases z:g=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine⟨_,dg,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ e)) (pow_ne_zero _ j),natDegree_mul z (pow_ne_zero _ e),natDegree_pow,natDegree_pow];lia
 apply top (n:=0) f
 ·by_cases z:h=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine⟨_,o,?_⟩
  rw[natDegree_mul (mul_ne_zero z e) (pow_ne_zero _ j),natDegree_mul z e,natDegree_pow];lia
 by_cases z:i=0
 ·left;rw[z,zero_mul]
 right;refine⟨0,_,le_rfl,p,?_⟩
 rw[natDegree_mul z (pow_ne_zero _ j),natDegree_pow];lia
private lemma w9{i m n d a b:ℕ}(g:1<=i)(k:i<=6)(h:m<=6)(j:n<=6)
 (e:a<=286)(f:b<=286)
 (c:16384+(d+m*(512*i)+a)=d+n*(512*i)+b):False:=by
 interval_cases i<;>lia
lemma f8u{a b c d g h i A B C D E e G u v H:F[X]}
 (x:u≠0)(y:v≠0)(I:IsCoprime u v)(j:H.natDegree=16384)
 (du:u.natDegree<=3392)(EV:286<u.natDegree)
 (R:a.natDegree<=286)(db:b.natDegree<=286)(S:c.natDegree<=286)
 (T:d.natDegree<=286)(dg:g.natDegree<=286)(U:h.natDegree<=286)
 (t:i.natDegree<=286)
 (J:A.natDegree<=286)(M:B.natDegree<=286)(N:C.natDegree<=286)
 (O:D.natDegree<=286)(P:E.natDegree<=286)(f:e.natDegree<=286)
 (Q:G.natDegree<=286)
 (o:i≠0)
 (r:H*aj2 a b c d g h i u v+aj2 A B C D E e G u v=0)
 (l:∃k:ℕ,u.natDegree=v.natDegree+512*k/\0 < k):False:=by
 obtain⟨k,dk,pos⟩:=l
 have w:H≠0:=by intro z;rw[z,natDegree_zero] at j;omega
 have s:aj2 a b c d g h i u v≠0:=by
  intro z
  unfold aj2 at z
  have q:u∣i:=(I.pow_right (n:=6)).dvd_of_dvd_mul_right
   ⟨-(a*u^5+b*u^4*v+c*u^3*v^2+d*u^2*v^3+g*u*v^4+h*v^5),by linear_combination z⟩
  exact(not_le.mpr EV) ((natDegree_le_of_dvd q o).trans t)
 have V:aj2 A B C D E e G u v≠0:=by
  intro z
  rw[z,add_zero] at r
  exact mul_ne_zero w s r
 obtain⟨m,aa,hm,ha,ta⟩:=(wW (by omega:286<512*k) x y dk R db S T dg U t).resolve_left s
 obtain⟨n,bb,hn,hb,tb⟩:=(wW (by omega:286<512*k) x y dk J M N O P f Q).resolve_left V
 have p:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left r)
 rw[natDegree_mul w s,natDegree_neg,j,ta,tb] at p
 exact w9 pos oT hm hn ha hb p
end
end ProximityPrize.SubmissionBinaryLower.DE.Q68
end
section
set_option maxHeartbeats 7200000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.Q68
open Polynomial R67 Fq ukN
noncomputable section
variable {F:Type} [Field F]
private lemma wZ{h x y:F[X]}(d:h.natDegree=16384)(dy:y.natDegree<=16383)
 (a:h*x+y=0):x=0/\y=0:=by
 have b:x=0:=by
  by_contra g
  have f:h≠0:=by intro z;rw[z,natDegree_zero] at d;omega
  have e:h*x= -y:=eq_neg_of_add_eq_zero_left a
  have c:=natDegree_mul f g
  rw[e,natDegree_neg] at c
  omega
 exact⟨b,by simpa[b] using a⟩
def aY1(a b c d g h u v:F[X]):F[X]:=a*u^5+b*u^4*v+c*u^3*v^2+d*u^2*v^3+g*u*v^4+h*v^5
private lemma wP{a b c d g u v:F[X]}(k:u≠0)(j:IsCoprime u v)
 (du:297<u.natDegree)
 (db:b.natDegree<=286)(m:c.natDegree<=286)(o:d.natDegree<=286)
 (dg:g.natDegree<=286)
 (f:GW a b c d g u v=0):a=0/\b=0/\c=0/\d=0/\g=0:=by
 unfold GW at f
 have h:u∣g:=(j.pow_right (n:=4)).dvd_of_dvd_mul_right
  ⟨-(a*u^3+b*u^2*v+c*u*v^2+d*v^3),by linear_combination f⟩
 have last:g=0:=by
  by_contra l
  exact(not_le.mpr du) ((natDegree_le_of_dvd h l).trans oT)
 have e:XL a b c d u v=0:=by
  apply mul_right_cancel₀ k
  unfold XL
  rw[last] at f
  linear_combination f
 obtain⟨za,zb,zc,zd⟩:=cMc k j du oT oT oT e
 exact⟨za,zb,zc,zd,last⟩
private lemma w3{a b c d g h u v:F[X]}(l:u≠0)(k:IsCoprime u v)
 (du:297<u.natDegree)
 (db:b.natDegree<=286)(m:c.natDegree<=286)(o:d.natDegree<=286)
 (dg:g.natDegree<=286)(q:h.natDegree<=286)
 (f:aY1 a b c d g h u v=0):a=0/\b=0/\c=0/\d=0/\g=0/\h=0:=by
 unfold aY1 at f
 have j:u∣h:=(k.pow_right (n:=5)).dvd_of_dvd_mul_right
  ⟨-(a*u^4+b*u^3*v+c*u^2*v^2+d*u*v^3+g*v^4),by linear_combination f⟩
 have last:h=0:=by
  by_contra p
  exact(not_le.mpr du) ((natDegree_le_of_dvd j p).trans oT)
 have e:GW a b c d g u v=0:=by
  apply mul_right_cancel₀ l
  unfold GW
  rw[last] at f
  linear_combination f
 obtain⟨za,zb,zc,zd,zg⟩:=wP l k du db m o dg e
 exact⟨za,zb,zc,zd,zg,last⟩
lemma jR0{a b c d g A B C D E u v H:F[X]}
 (k:u≠0)(j:IsCoprime u v)(h:H.natDegree=16384)
 (du:u.natDegree<=3392)(EV:297<u.natDegree)(w:v.natDegree<=3392)
 (t:a.natDegree<=286)(db:b.natDegree<=286)(p:c.natDegree<=286)
 (q:d.natDegree<=286)(dg:g.natDegree<=286)
 (s:A.natDegree<=286)(l:B.natDegree<=286)(m:C.natDegree<=286)
 (n:D.natDegree<=286)(o:E.natDegree<=286)
 (r:H*GW a b c d g u v+GW A B C D E u v=0):
 a=0/\b=0/\c=0/\d=0/\g=0/\A=0/\B=0/\C=0/\D=0/\E=0:=by
 have f:(GW A B C D E u v).natDegree<=16383:=by
  unfold GW
  refine((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_))
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow]
   omega
  ·apply natDegree_mul_le.trans
   have e:(B*u^3).natDegree<=B.natDegree+(u^3).natDegree:=natDegree_mul_le
   rw[natDegree_pow] at e
   omega
  ·apply natDegree_mul_le.trans
   have e:(C*u^2).natDegree<=C.natDegree+(u^2).natDegree:=natDegree_mul_le
   rw[natDegree_pow] at e
   rw[natDegree_pow]
   omega
  ·apply natDegree_mul_le.trans
   have e:(D*u).natDegree<=D.natDegree+(u).natDegree:=natDegree_mul_le
   rw[natDegree_pow]
   omega
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow]
   omega
 obtain⟨za0,zb0⟩:=wZ h f r
 obtain⟨za,zb,zc,zd,zg⟩:=wP k j EV db p q dg za0
 obtain⟨zA,zB,zC,zD,zE⟩:=wP k j EV l m n o zb0
 exact⟨za,zb,zc,zd,zg,zA,zB,zC,zD,zE⟩
lemma jR1{a b c d g h A B C D E e u v H:F[X]}
 (n:u≠0)(m:IsCoprime u v)(l:H.natDegree=16384)
 (du:u.natDegree<=2816)(EV:297<u.natDegree)(G:v.natDegree<=2816)
 (z:a.natDegree<=286)(db:b.natDegree<=286)(s:c.natDegree<=286)
 (t:d.natDegree<=286)(dg:g.natDegree<=286)(w:h.natDegree<=286)
 (y:A.natDegree<=286)(o:B.natDegree<=286)(p:C.natDegree<=286)
 (q:D.natDegree<=286)(r:E.natDegree<=286)(f:e.natDegree<=286)
 (x:H*aY1 a b c d g h u v+aY1 A B C D E e u v=0):
 a=0/\b=0/\c=0/\d=0/\g=0/\h=0/\A=0/\B=0/\C=0/\D=0/\E=0/\e=0:=by
 have k:(aY1 A B C D E e u v).natDegree<=16383:=by
  unfold aY1
  refine((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)) ?_))
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow]
   omega
  ·apply natDegree_mul_le.trans
   have j:(B*u^4).natDegree<=B.natDegree+(u^4).natDegree:=natDegree_mul_le
   rw[natDegree_pow] at j
   omega
  ·apply natDegree_mul_le.trans
   have j:(C*u^3).natDegree<=C.natDegree+(u^3).natDegree:=natDegree_mul_le
   rw[natDegree_pow] at j
   rw[natDegree_pow]
   omega
  ·apply natDegree_mul_le.trans
   have j:(D*u^2).natDegree<=D.natDegree+(u^2).natDegree:=natDegree_mul_le
   rw[natDegree_pow] at j
   rw[natDegree_pow]
   omega
  ·apply natDegree_mul_le.trans
   have j:(E*u).natDegree<=E.natDegree+(u).natDegree:=natDegree_mul_le
   rw[natDegree_pow]
   omega
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow]
   omega
 obtain⟨za0,zb0⟩:=wZ l k x
 obtain⟨za,zb,zc,zd,zg,zh⟩:=w3 n m EV db s t dg w za0
 obtain⟨zA,zB,zC,zD,zE,zF₁⟩:=w3 n m EV o p q r f zb0
 exact⟨za,zb,zc,zd,zg,zh,zA,zB,zC,zD,zE,zF₁⟩
end
end ProximityPrize.SubmissionBinaryLower.DE.Q68
end
section
set_option maxHeartbeats 7200000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.Q68
open Polynomial R67 Fq ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
lemma l6v[PerfectRing F 2](η:BF64 →+* F){S:Source F}
 {p b c d g h i B C D E j G:F[X]}(f:Frame S 128 16384 (linear η Kl) (linear η Cz) p)
 (V:3264<=S.U.natDegree)(P:S.U.natDegree<=3392)
 (db:b.natDegree<=286)(x:c.natDegree<=286)(y:d.natDegree<=286)
 (dg:g.natDegree<=286)(A:h.natDegree<=286)(M:i.natDegree<=286)
 (r:B.natDegree<=286)(s:C.natDegree<=286)(t:D.natDegree<=286)
 (w:E.natDegree<=286)(l:j.natDegree<=286)(J:G.natDegree<=286)
 (o:linear η Kl*aY1 b c d g h i S.U (S.e^S.ℓ)+aY1 B C D E j G S.U (S.e^S.ℓ)=0)
 (n:p*i=S.e*G):
 b=0/\c=0/\d=0/\g=0/\h=0/\i=0/\B=0/\C=0/\D=0/\E=0/\j=0/\G=0:=by
 let H:=linear η Kl
 let u:=S.U
 let v:=S.e^S.ℓ
 have R:v≠0:=pow_ne_zero _ f.en
 have T:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have W:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have q:H.natDegree=16384:=Kt η Kl 14 uhw.1 uhw.2
 change H*aY1 b c d g h i u v+aY1 B C D E j G u v=0 at o
 by_cases z:i=0
 ·have N:G=0:=by rw[z,mul_zero] at n;exact(mul_eq_zero.mp n.symm).resolve_left f.en
  have I:H*GW b c d g h u v+GW B C D E j u v=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold aY1 at o
   unfold GW
   rw[z,N] at o
   linear_combination o
  obtain⟨zb,zc,zd,zg,zh,zB,zC,zD,zE,zF₁⟩:=jR0 (v:=v) f.un f.redU q P oT oT
    db x y dg A r s t w l I
  exact⟨zb,zc,zd,zg,zh,z,zB,zC,zD,zE,zF₁,N⟩
 exfalso
 have O:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:1600<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 have m:H*aj2 0 b c d g h i u v+aj2 0 B C D E j G u v=0:=by
  unfold aY1 at o
  unfold aj2
  linear_combination v*o
 have Q:linear η Kl*aj2 0 b c d g h i (linear η Cz*S.e^128+p^128) (S.e^128)+
   aj2 0 B C D E j G (linear η Cz*S.e^128+p^128) (S.e^128)=0:=by
  unfold u v at m
  rwa[f.eu,f.len] at m
 obtain⟨k,dk,pos⟩:=hTW η f.en O top (by simp) db x y dg A M (by simp) r s t w l J z Q n
 exact f8u (v:=v) f.un R f.redU q oT oT (by simp) db x y dg A M (by simp) r s t w l J
  z m ⟨k,by omega,pos⟩
lemma l6w[PerfectRing F 2](η:BF64 →+* F){S:Source F}
 {p a b c d g h i A B C D E j G:F[X]}(f:Frame S 128 16384 (linear η Kl) (linear η Cz) p)
 (lo:2688<=S.U.natDegree)(T:S.U.natDegree<=2816)
 (y:a.natDegree<=286)(db:b.natDegree<=286)(I:c.natDegree<=286)
 (J:d.natDegree<=286)(dg:g.natDegree<=286)(M:h.natDegree<=286)
 (P:i.natDegree<=286)
 (r:A.natDegree<=286)(s:B.natDegree<=286)(t:C.natDegree<=286)
 (w:D.natDegree<=286)(x:E.natDegree<=286)(l:j.natDegree<=286)
 (O:G.natDegree<=286)
 (q:linear η Kl*aj2 a b c d g h i S.U (S.e^S.ℓ)+aj2 A B C D E j G S.U (S.e^S.ℓ)=0)
 (n:p*i=S.e*G):
 a=0/\b=0/\c=0/\d=0/\g=0/\h=0/\i=0/\A=0/\B=0/\C=0/\D=0/\E=0/\j=0/\G=0:=by
 let H:=linear η Kl
 let u:=S.U
 let v:=S.e^S.ℓ
 have W:v≠0:=pow_ne_zero _ f.en
 have dv:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have tt:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have o:H.natDegree=16384:=Kt η Kl 14 uhw.1 uhw.2
 change H*aj2 a b c d g h i u v+aj2 A B C D E j G u v=0 at q
 by_cases z:i=0
 ·have Q:G=0:=by rw[z,mul_zero] at n;exact(mul_eq_zero.mp n.symm).resolve_left f.en
  have N:H*aY1 a b c d g h u v+aY1 A B C D E j u v=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold aj2 at q
   unfold aY1
   rw[z,Q] at q
   linear_combination q
  obtain⟨za,zb,zc,zd,zg,zh,zA,zB,zC,zD,zE,zF₁⟩:=jR1 (v:=v) f.un f.redU o T oT oT
    y db I J dg M r s t w x l N
  exact⟨za,zb,zc,zd,zg,zh,z,zA,zB,zC,zD,zE,zF₁,Q⟩
 exfalso
 have R:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:1600<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 have m:H*aj2 a b c d g h i u v+aj2 A B C D E j G u v=0:=by
  exact q
 have V:linear η Kl*aj2 a b c d g h i (linear η Cz*S.e^128+p^128) (S.e^128)+
   aj2 A B C D E j G (linear η Cz*S.e^128+p^128) (S.e^128)=0:=by
  unfold u v at m
  rwa[f.eu,f.len] at m
 obtain⟨k,dk,pos⟩:=hTW η f.en R top y db I J dg M P r s t w x l O z V n
 exact f8u (v:=v) f.un W f.redU o oT oT y db I J dg M P r s t w x l O
  z m ⟨k,by omega,pos⟩
end
end ProximityPrize.SubmissionBinaryLower.DE.Q68
end
section
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K}{P D:ℕ}{h l p:K[X]}
open Fq Q68
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK Kl
local notation "loK" => linear ηK Cz
private lemma uI(f:Frame S 128 16384 hiK loK p)
 (A:3264<=S.U.natDegree)(u:S.U.natDegree<=3392)
 (o:max S.e.natDegree p.natDegree<=26)
 {B:ℕ}(d:26+286<=B)(D:¬Witness S B)
 (w:Fin 6->Bool->K[X])(c:∀j i,(w j i).natDegree<=286)
 (g:(∑j:Fin 6,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(5-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 6,(w j true+hiK*w j false)*v^j.val*S.U^(5-j.val))=0 at g
 rw[Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_four] at g
 change (w 0 true+hiK*w 0 false)*v^0*S.U^5+
  (w 1 true+hiK*w 1 false)*v^1*S.U^4+
  (w 2 true+hiK*w 2 false)*v^2*S.U^3+
  (w 3 true+hiK*w 3 false)*v^3*S.U^2+
  (w 4 true+hiK*w 4 false)*v^4*S.U^1+
  (w 5 true+hiK*w 5 false)*v^5*S.U^0=0 at g
 have k:S.U∣w 5 true+hiK*w 5 false:=by
  apply(f.redU.pow_right (n:=5)).dvd_of_dvd_mul_right
  refine⟨-((w 0 true+hiK*w 0 false)*S.U^4+
   (w 1 true+hiK*w 1 false)*v*S.U^3+
   (w 2 true+hiK*w 2 false)*v^2*S.U^2+
   (w 3 true+hiK*w 3 false)*v^3*S.U+
   (w 4 true+hiK*w 4 false)*v^4),?_⟩
  change _*v^5=_
  linear_combination g
 have l:p*w 5 false=S.e*w 5 true:=by
  let a:=w 5 true
  let b:=w 5 false
  have q:=c 5 true
  have r:=c 5 false
  change a.natDegree<=286 at q
  change b.natDegree<=286 at r
  change S.U∣a+hiK*b at k
  have g:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have h:S.e*a-p*b=0:=by
   by_contra C
   apply D
   apply f.witness
   refine⟨1,by decide,_,C,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans o) q).trans d))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans o) r).trans d))))
   intro R _ _ σ x y nil s t _
   rw[pow_one] at nil
   rw[nil,add_zero,g]
   obtain⟨z,hz⟩:=k
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,s,t,zero_mul,zero_mul,mul_zero,sub_zero]
  exact(sub_eq_zero.mp h).symm
 have m:hiK*aY1 (w 0 false) (w 1 false) (w 2 false) (w 3 false) (w 4 false) (w 5 false) S.U v+
   aY1 (w 0 true) (w 1 true) (w 2 true) (w 3 true) (w 4 true) (w 5 true) S.U v=0:=by
  unfold aY1
  linear_combination g
 obtain⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11⟩:=l6v ηK f A u
   (c 0 false) (c 1 false) (c 2 false) (c 3 false) (c 4 false) (c 5 false)
   (c 0 true) (c 1 true) (c 2 true) (c 3 true) (c 4 true) (c 5 true) m l
 intro j i
 fin_cases j<;>cases i
 ·exact z0
 ·exact z6
 ·exact z1
 ·exact z7
 ·exact z2
 ·exact z8
 ·exact z3
 ·exact z9
 ·exact z4
 ·exact z10
 ·exact z5
 ·exact z11
lemma Frame.lON(f:Frame S 128 16384 hiK loK p)
 (F:3264<=S.U.natDegree)(V:S.U.natDegree<=3392)
 (k n c r B:ℕ)(M:k<=286)(N:n=5)(J:c<=26)
 (d:max S.e.natDegree p.natDegree<=c)
 (a:26+286<=B)(m:0<r)(wa:r<=128)
 (high:16384+k+n*S.U.natDegree<(B+1)*r)
 (b:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have Q:(hiK).natDegree=16384:=Kt ηK Kl 14 uhw.1 uhw.2
 by_contra o
 have E:GQ S 1 0 c (1:K[X]):=by
  refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans d),?_⟩
  intro R _ _ σ x y nil h P T
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have G:GQ S 1 0 c hiK:=by
  refine⟨OX S.e*C hiK-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ d
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil h P T
  rw[f.ej,eval₂_add,eval₂_mul] at h
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination h
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have D:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool×Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1*Polynomial.X^i.2.val
 let R (z:Fin (n+1)×I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1)×I):GQ S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:GQ S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact E;exact G
  have p1:GQ S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1)×I):(R z).natDegree<=16384+k+n*S.U.natDegree:=by
  have s:(pick (1:K[X]) hiK z.2.1).natDegree<=16384:=by unfold pick;split;simp;exact Q.le
  have A:(H z.2).natDegree<=16384+k:=natDegree_mul_le.trans
    (Nat.add_le_add s (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add A ((Nat.add_le_add (Nat.mul_le_mul_left _ D) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have l (u:Fin (n+1)×I->K)(ne:u≠0):(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1))(i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have O (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool×Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have q:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[O] at q
  subst n
  have z:=uI f F V (d.trans J) a o w
   (fun _ _=>(arF _).trans M) q
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1)×I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using b
 obtain⟨g,gn,dg,hg⟩:=atq S R 1 (n*S.ℓ) (c+k) r _ pk top l (by rwa[f.len]) nc
 exact o (f.witness ⟨r,m,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.DE
end
section
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K}{P D:ℕ}{h l p:K[X]}
open Fq Q68
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK Kl
local notation "loK" => linear ηK Cz
private lemma uJ(f:Frame S 128 16384 hiK loK p)
 (A:2688<=S.U.natDegree)(u:S.U.natDegree<=2816)
 (o:max S.e.natDegree p.natDegree<=22)
 {B:ℕ}(d:22+286<=B)(D:¬Witness S B)
 (w:Fin 7->Bool->K[X])(c:∀j i,(w j i).natDegree<=286)
 (g:(∑j:Fin 7,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(6-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 7,(w j true+hiK*w j false)*v^j.val*S.U^(6-j.val))=0 at g
 rw[Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_four] at g
 change (w 0 true+hiK*w 0 false)*v^0*S.U^6+
  (w 1 true+hiK*w 1 false)*v^1*S.U^5+
  (w 2 true+hiK*w 2 false)*v^2*S.U^4+
  (w 3 true+hiK*w 3 false)*v^3*S.U^3+
  (w 4 true+hiK*w 4 false)*v^4*S.U^2+
  (w 5 true+hiK*w 5 false)*v^5*S.U^1+
  (w 6 true+hiK*w 6 false)*v^6*S.U^0=0 at g
 have k:S.U∣w 6 true+hiK*w 6 false:=by
  apply(f.redU.pow_right (n:=6)).dvd_of_dvd_mul_right
  refine⟨-((w 0 true+hiK*w 0 false)*S.U^5+
   (w 1 true+hiK*w 1 false)*v*S.U^4+
   (w 2 true+hiK*w 2 false)*v^2*S.U^3+
   (w 3 true+hiK*w 3 false)*v^3*S.U^2+
   (w 4 true+hiK*w 4 false)*v^4*S.U+
   (w 5 true+hiK*w 5 false)*v^5),?_⟩
  change _*v^6=_
  linear_combination g
 have l:p*w 6 false=S.e*w 6 true:=by
  let a:=w 6 true
  let b:=w 6 false
  have q:=c 6 true
  have r:=c 6 false
  change a.natDegree<=286 at q
  change b.natDegree<=286 at r
  change S.U∣a+hiK*b at k
  have g:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have h:S.e*a-p*b=0:=by
   by_contra C
   apply D
   apply f.witness
   refine⟨1,by decide,_,C,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans o) q).trans d))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans o) r).trans d))))
   intro R _ _ σ x y nil s t _
   rw[pow_one] at nil
   rw[nil,add_zero,g]
   obtain⟨z,hz⟩:=k
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,s,t,zero_mul,zero_mul,mul_zero,sub_zero]
  exact(sub_eq_zero.mp h).symm
 have m:hiK*aj2 (w 0 false) (w 1 false) (w 2 false) (w 3 false) (w 4 false) (w 5 false) (w 6 false) S.U v+
   aj2 (w 0 true) (w 1 true) (w 2 true) (w 3 true) (w 4 true) (w 5 true) (w 6 true) S.U v=0:=by
  unfold aj2
  linear_combination g
 obtain⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13⟩:=l6w ηK f A u
   (c 0 false) (c 1 false) (c 2 false) (c 3 false) (c 4 false) (c 5 false) (c 6 false)
   (c 0 true) (c 1 true) (c 2 true) (c 3 true) (c 4 true) (c 5 true) (c 6 true) m l
 intro j i
 fin_cases j<;>cases i
 ·exact z0
 ·exact z7
 ·exact z1
 ·exact z8
 ·exact z2
 ·exact z9
 ·exact z3
 ·exact z10
 ·exact z4
 ·exact z11
 ·exact z5
 ·exact z12
 ·exact z6
 ·exact z13
lemma Frame.mqU(f:Frame S 128 16384 hiK loK p)
 (F:2688<=S.U.natDegree)(V:S.U.natDegree<=2816)
 (k n c r B:ℕ)(M:k<=286)(N:n=6)(J:c<=22)
 (d:max S.e.natDegree p.natDegree<=c)
 (a:22+286<=B)(m:0<r)(wa:r<=128)
 (high:16384+k+n*S.U.natDegree<(B+1)*r)
 (b:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have Q:(hiK).natDegree=16384:=Kt ηK Kl 14 uhw.1 uhw.2
 by_contra o
 have E:GQ S 1 0 c (1:K[X]):=by
  refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans d),?_⟩
  intro R _ _ σ x y nil h P T
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have G:GQ S 1 0 c hiK:=by
  refine⟨OX S.e*C hiK-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ d
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil h P T
  rw[f.ej,eval₂_add,eval₂_mul] at h
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination h
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have D:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool×Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1*Polynomial.X^i.2.val
 let R (z:Fin (n+1)×I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1)×I):GQ S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:GQ S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact E;exact G
  have p1:GQ S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1)×I):(R z).natDegree<=16384+k+n*S.U.natDegree:=by
  have s:(pick (1:K[X]) hiK z.2.1).natDegree<=16384:=by unfold pick;split;simp;exact Q.le
  have A:(H z.2).natDegree<=16384+k:=natDegree_mul_le.trans
    (Nat.add_le_add s (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add A ((Nat.add_le_add (Nat.mul_le_mul_left _ D) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have l (u:Fin (n+1)×I->K)(ne:u≠0):(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1))(i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have O (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool×Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have q:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[O] at q
  subst n
  have z:=uJ f F V (d.trans J) a o w
   (fun _ _=>(arF _).trans M) q
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1)×I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using b
 obtain⟨g,gn,dg,hg⟩:=atq S R 1 (n*S.ℓ) (c+k) r _ pk top l (by rwa[f.len]) nc
 exact o (f.witness ⟨r,m,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.DE
end
section
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K}{P D:ℕ}{h l p:K[X]}
open Fq
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK Kl
local notation "loK" => linear ηK Cz
private lemma uH(f:Frame S 128 16384 hiK loK p)
 (c:S.U.Separable)(j:2496<=S.U.natDegree)(h:S.U.natDegree<=2624):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have g:(hiK).natDegree=16384:=Kt ηK Kl 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have d:max S.e.natDegree p.natDegree<=20:=by omega
 let M:=(16644+6*S.U.natDegree)/13
 have a:=f.u0e g 20 260 6 13 M d oT oT
   oQ oQ (by unfold M;omega) oQ
 let N:=(16444+84*S.U.natDegree)/128
 have b:=f.ujm c g a 20 60 84 128 N d (by unfold M;omega)
    (by unfold N;omega) oQ oQ (by unfold N;omega) oQ
 exact⟨N,b,by unfold N;omega⟩
private lemma uy(f:Frame S 128 16384 hiK loK p)
 (c:S.U.Separable)(j:2688<=S.U.natDegree)(h:S.U.natDegree<=2816):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have g:(hiK).natDegree=16384:=Kt ηK Kl 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have d:max S.e.natDegree p.natDegree<=22:=by omega
 let M:=(16670+6*S.U.natDegree)/13
 have a:=f.mqU oT oT 286 6 22 13 M
   oQ rfl oQ d (by unfold M;omega)
   oQ oQ (by unfold M;omega) oQ
 let N:=(16540+72*S.U.natDegree)/128
 have b:=f.ujm c g a 22 156 72 128 N d (by unfold M;omega)
    (by unfold N;omega) oQ oQ (by unfold N;omega) oQ
 exact⟨N,b,by unfold N;omega⟩
private lemma uz(f:Frame S 128 16384 hiK loK p)
 (c:S.U.Separable)(j:2880<=S.U.natDegree)(h:S.U.natDegree<=3136):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have g:(hiK).natDegree=16384:=Kt ηK Kl 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have d:max S.e.natDegree p.natDegree<=24:=by omega
 let M:=(16648+5*S.U.natDegree)/11
 have a:=f.u0e g 24 264 5 11 M d oT oT
   oQ oQ (by unfold M;omega) oQ
 let N:=(16440+90*S.U.natDegree)/128
 have b:=f.ujm c g a 24 56 90 128 N d (by unfold M;omega)
    (by unfold N;omega) oQ oQ (by unfold N;omega) oQ
 exact⟨N,b,by unfold N;omega⟩
private lemma uA(f:Frame S 128 16384 hiK loK p)
 (c:S.U.Separable)(j:3200<=S.U.natDegree)(h:S.U.natDegree<=3200):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have g:(hiK).natDegree=16384:=Kt ηK Kl 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have d:max S.e.natDegree p.natDegree<=25:=by omega
 let M:=(16659+5*S.U.natDegree)/11
 have a:=f.u0e g 25 275 5 11 M d oT oT
   oQ oQ (by unfold M;omega) oQ
 let N:=(16612+70*S.U.natDegree)/128
 have b:=f.ujm c g a 25 228 70 128 N d (by unfold M;omega)
    (by unfold N;omega) oQ oQ (by unfold N;omega) oQ
 exact⟨N,b,by unfold N;omega⟩
private lemma uB(f:Frame S 128 16384 hiK loK p)
 (c:S.U.Separable)(j:3264<=S.U.natDegree)(h:S.U.natDegree<=3392):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have g:(hiK).natDegree=16384:=Kt ηK Kl 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have d:max S.e.natDegree p.natDegree<=26:=by omega
 let M:=(16670+5*S.U.natDegree)/11
 have a:=f.lON oT oT 286 5 26 11 M
   oQ rfl oQ d (by unfold M;omega)
   oQ oQ (by unfold M;omega) oQ
 let N:=(16621+70*S.U.natDegree)/128
 have b:=f.ujm c g a 26 237 70 128 N d (by unfold M;omega)
    (by unfold N;omega) oQ oQ (by unfold N;omega) oQ
 exact⟨N,b,by unfold N;omega⟩
private lemma uC(f:Frame S 128 16384 hiK loK p)
 (c:S.U.Separable)(j:3456<=S.U.natDegree)(h:S.U.natDegree<=3904):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have g:(hiK).natDegree=16384:=Kt ηK Kl 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have d:max S.e.natDegree p.natDegree<=30:=by omega
 let M:=(16654+4*S.U.natDegree)/9
 have a:=f.u0e g 30 270 4 9 M d oT oT
   oQ oQ (by unfold M;omega) oQ
 let N:=(16452+91*S.U.natDegree)/128
 have b:=f.ujm c g a 30 68 91 128 N d (by unfold M;omega)
    (by unfold N;omega) oQ oQ (by unfold N;omega) oQ
 exact⟨N,b,by unfold N;omega⟩
private lemma uD(f:Frame S 128 16384 hiK loK p)
 (c:S.U.Separable)(j:3968<=S.U.natDegree)(h:S.U.natDegree<=3968):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have g:(hiK).natDegree=16384:=Kt ηK Kl 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have d:max S.e.natDegree p.natDegree<=31:=by omega
 let M:=(16663+4*S.U.natDegree)/9
 have a:=f.u0e g 31 279 4 9 M d oT oT
   oQ oQ (by unfold M;omega) oQ
 let N:=(16714+69*S.U.natDegree)/128
 have b:=f.ujm c g a 31 330 69 128 N d (by unfold M;omega)
    (by unfold N;omega) oQ oQ (by unfold N;omega) oQ
 exact⟨N,b,by unfold N;omega⟩
private lemma uE(f:Frame S 128 16384 hiK loK p)
 (c:S.U.Separable)(j:4032<=S.U.natDegree)(h:S.U.natDegree<=4224):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have g:(hiK).natDegree=16384:=Kt ηK Kl 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have d:max S.e.natDegree p.natDegree<=33:=by omega
 let M:=(16681+4*S.U.natDegree)/9
 have a:=f.lRe oT oT 297 4 33 9 M
   oQ rfl oQ d (by unfold M;omega)
   oQ oQ (by unfold M;omega) oQ
 let N:=(16736+69*S.U.natDegree)/128
 have b:=f.ujm c g a 33 352 69 128 N d (by unfold M;omega)
    (by unfold N;omega) oQ oQ (by unfold N;omega) oQ
 exact⟨N,b,by unfold N;omega⟩
private lemma uF(f:Frame S 128 16384 hiK loK p)
 (c:S.U.Separable)(j:4288<=S.U.natDegree)(h:S.U.natDegree<=4416):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have g:(hiK).natDegree=16384:=Kt ηK Kl 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have d:max S.e.natDegree p.natDegree<=34:=by omega
 let M:=(16622+3*S.U.natDegree)/7
 have a:=f.u0e g 34 238 3 7 M d oT oT
   oQ oQ (by unfold M;omega) oQ
 let N:=(16459+92*S.U.natDegree)/128
 have b:=f.ujm c g a 34 75 92 128 N d (by unfold M;omega)
    (by unfold N;omega) oQ oQ (by unfold N;omega) oQ
 exact⟨N,b,by unfold N;omega⟩
private lemma uG(f:Frame S 128 16384 hiK loK p)
 (c:S.U.Separable)(j:4480<=S.U.natDegree)(h:S.U.natDegree<=7040):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have g:(hiK).natDegree=16384:=Kt ηK Kl 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have d:max S.e.natDegree p.natDegree<=55:=by omega
 let M:=(16769+3*S.U.natDegree)/7
 have a:=f.luc oT oT 385 3 55 7 M
   oQ rfl oQ d (by unfold M;omega)
   oQ oQ (by unfold M;omega) oQ
 let N:=(16544+85*S.U.natDegree)/128
 have b:=f.ujm c g a 55 160 85 128 N d (by unfold M;omega)
    (by unfold N;omega) oQ oQ (by unfold N;omega) oQ
 exact⟨N,b,by unfold N;omega⟩
lemma Frame.hBm(f:Frame S 128 16384 hiK loK p)
 (a:S.U.Separable)(o:2432<S.U.natDegree)(n:S.U.natDegree<=7040):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 by_cases b:S.U.natDegree<=2624
 ·exact uH f a oT b
 by_cases c:S.U.natDegree<=2816
 ·exact uy f a oT c
 by_cases d:S.U.natDegree<=3136
 ·exact uz f a oT d
 by_cases g:S.U.natDegree<=3200
 ·exact uA f a oT g
 by_cases h:S.U.natDegree<=3392
 ·exact uB f a oT h
 by_cases j:S.U.natDegree<=3904
 ·exact uC f a oT j
 by_cases k:S.U.natDegree<=3968
 ·exact uD f a oT k
 by_cases l:S.U.natDegree<=4224
 ·exact uE f a oT l
 by_cases m:S.U.natDegree<=4416
 ·exact uF f a oT m
 exact uG f a oT n
end
end ProximityPrize.SubmissionBinaryLower.DE
end
end UnitMidRange68
section UnitJLayer65
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K}{P D:ℕ}{h l p:K[X]}
open Fq J65
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK Kl
local notation "loK" => linear ηK Cz
private lemma uK(f:Frame S 128 16384 hiK loK p)
 (A:5568<=S.U.natDegree)(u:S.U.natDegree<=8384)
 (o:max S.e.natDegree p.natDegree<=65)
 {B:ℕ}(c:65+325<=B)(D:¬Witness S B)
 (w:Fin 3->Bool->K[X])(d:∀j i,(w j i).natDegree<=325)
 (g:(∑j:Fin 3,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(2-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 3,(w j true+hiK*w j false)*v^j.val*S.U^(2-j.val))=0 at g
 rw[Fin.sum_univ_three] at g
 change (w 0 true+hiK*w 0 false)*v^0*S.U^2+
  (w 1 true+hiK*w 1 false)*v^1*S.U^1+(w 2 true+hiK*w 2 false)*v^2*S.U^0=0 at g
 have k:S.U∣w 2 true+hiK*w 2 false:=by
  apply(f.redU.pow_right (n:=2)).dvd_of_dvd_mul_right
  refine⟨-((w 0 true+hiK*w 0 false)*S.U+(w 1 true+hiK*w 1 false)*v),?_⟩
  change _*v^2=_
  linear_combination g
 have l:p*w 2 false=S.e*w 2 true:=by
  let a:=w 2 true
  let b:=w 2 false
  have q:=d 2 true
  have r:=d 2 false
  change a.natDegree<=325 at q
  change b.natDegree<=325 at r
  change S.U∣a+hiK*b at k
  have g:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have h:S.e*a-p*b=0:=by
   by_contra C
   apply D
   apply f.witness
   refine⟨1,by decide,_,C,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans o) q).trans c))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans o) r).trans c))))
   intro R _ _ σ x y nil s t _
   rw[pow_one] at nil
   rw[nil,add_zero,g]
   obtain⟨z,hz⟩:=k
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,s,t,zero_mul,zero_mul,mul_zero,sub_zero]
  exact(sub_eq_zero.mp h).symm
 have m:hiK*VT (w 0 false) (w 1 false) (w 2 false) S.U v+
   VT (w 0 true) (w 1 true) (w 2 true) S.U v=0:=by
  unfold VT
  linear_combination g
 obtain⟨z0,z1,z2,z3,z4,z5⟩:=lrl ηK f A u (d 0 false) (d 1 false) (d 2 false)
   (d 0 true) (d 1 true) (d 2 true) m l
 intro j i
 fin_cases j<;>cases i
 ·exact z0
 ·exact z3
 ·exact z1
 ·exact z4
 ·exact z2
 ·exact z5
lemma Frame.hJj(f:Frame S 128 16384 hiK loK p)
 (F:5568<=S.U.natDegree)(V:S.U.natDegree<=8384)
 (k n c r B:ℕ)(M:k<=325)(N:n=2)(J:c<=65)
 (d:max S.e.natDegree p.natDegree<=c)
 (a:65+325<=B)(m:0<r)(wa:r<=128)
 (high:16384+k+n*S.U.natDegree<(B+1)*r)
 (b:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have Q:(hiK).natDegree=16384:=Kt ηK Kl 14 uhw.1 uhw.2
 by_contra o
 have E:GQ S 1 0 c (1:K[X]):=by
  refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans d),?_⟩
  intro R _ _ σ x y nil h P T
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have G:GQ S 1 0 c hiK:=by
  refine⟨OX S.e*C hiK-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ d
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil h P T
  rw[f.ej,eval₂_add,eval₂_mul] at h
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination h
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have D:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool×Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1*Polynomial.X^i.2.val
 let R (z:Fin (n+1)×I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1)×I):GQ S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:GQ S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact E;exact G
  have p1:GQ S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1)×I):(R z).natDegree<=16384+k+n*S.U.natDegree:=by
  have s:(pick (1:K[X]) hiK z.2.1).natDegree<=16384:=by unfold pick;split;simp;exact Q.le
  have A:(H z.2).natDegree<=16384+k:=natDegree_mul_le.trans
    (Nat.add_le_add s (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add A ((Nat.add_le_add (Nat.mul_le_mul_left _ D) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have l (u:Fin (n+1)×I->K)(ne:u≠0):(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1))(i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have O (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool×Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have q:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[O] at q
  subst n
  have z:=uK f F V (d.trans J) a o w
   (fun _ _=>(arF _).trans M) q
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1)×I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using b
 obtain⟨g,gn,dg,hg⟩:=atq S R 1 (n*S.ℓ) (c+k) r _ pk top l (by rwa[f.len]) nc
 exact o (f.witness ⟨r,m,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.DE
end UnitJLayer65
section UnitJClose53
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace u1Z
variable {F:Type} [Field F] [CharP F 2]{S:Source F}
variable {a b c P D:ℕ}{p q h l:F[X]}
private lemma wg(k:GQ S a b c p)(e:S.e.natDegree=0)(d:S.e≠0):
  GQ S 0 0 c p:=by
 obtain⟨z,hz⟩:=natDegree_eq_zero.mp e
 have l:z≠0:=by intro h;apply d;rw[<-hz,h,map_zero]
 obtain⟨W,dw,hw⟩:=k
 refine⟨C (C ((z^a)⁻¹*z^b))*W,(natDegree_C_mul_le _ _).trans dw,?_⟩
 intro R _ _ σ x y nil f g j
 have v:=hw R σ x y nil f g j
 rw[<-hz,eval₂_C] at v
 rw[pow_zero,one_mul,one_mul,map_mul,bY4,map_mul,map_pow,mul_assoc,<-v,
  <-map_pow,<-mul_assoc,<-map_mul,inv_mul_cancel₀ (pow_ne_zero _ l),map_one,one_mul]
private lemma wf(b:GQ S 0 0 c p){n:ℕ}(a:p.natDegree=n)(e:0<n):
  abG S 0 0 c 0 n:=by
 have d:p≠0:=by intro z;rw[z,natDegree_zero] at a;omega
 exact⟨⟨1,one_ne_zero,natDegree_one,by simpa using (GQ.const S 1).raise (Nat.zero_le c)⟩,
     ⟨p,d,by omega,b⟩⟩
private lemma wn{n:ℕ}(a:q.coeff n≠0)(p:F[X]):
  ∃ z:F,(p+C z*q).coeff n=0:=by
 exact⟨-p.coeff n/q.coeff n,by rw[coeff_add,coeff_C_mul,div_mul_cancel₀ _ a,add_neg_cancel]⟩
private lemma we{n:ℕ}(b:p.natDegree=n)(a:0<n):p.coeff n≠0:=by
 subst n
 apply leadingCoeff_ne_zero.mpr
 intro z
 rw[z,natDegree_zero] at a
 omega
private lemma wo(p:F[X])(r j:ℕ)(b:p.coeff r≠0):
  (p^(2^j)).coeff (r*2^j)≠0:=by
 have c:p=∑ n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 rw[c,sum_pow_char_pow,finsetSum_coeff,Finset.sum_eq_single r]
 ·rw[monomial_pow,coeff_monomial,Finsupp.single_eq_same]
  exact pow_ne_zero _ b
 ·intro x _ d
  have a:x*2^j≠r*2^j:=fun h=>d (Nat.eq_of_mul_eq_mul_right (by positivity) h)
  rw[monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne a.symm]
 exact fun h=>False.elim (h (mem_support_iff.mpr b))
private lemma wj(f:Frame S P D h l p)(e:S.e.natDegree=0)
  (sp:aa5 h){j:ℕ}(b:p.natDegree<j)(a:S.J.coeff j≠0):∃ k,j=2^k:=by
 obtain⟨z,hz⟩:=natDegree_eq_zero.mp e
 rw[f.ej,<-hz,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt b,add_zero] at a
 exact sp j oT (left_ne_zero_of_mul a)
private lemma wp(f:Frame S P D h l p)(e:S.e.natDegree=0)
  {j:ℕ}(b:p.natDegree<j)(c:h.coeff j≠0):S.J.coeff j≠0:=by
 obtain⟨z,hz⟩:=natDegree_eq_zero.mp e
 have d:z≠0:=by intro a;apply f.en;rw[<-hz,a,map_zero]
 rw[f.ej,<-hz,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt b,add_zero]
 exact mul_ne_zero c d
private lemma wk(f:Frame S P D h l p)(e:S.e.natDegree=0)
  {i:ℕ}(a:P=2^i){j:ℕ}(d:l.natDegree<j)(b:S.U.coeff j≠0):P∣j:=by
 have c:(l*S.e^S.ℓ).natDegree<j:=natDegree_mul_le.trans_lt (by rw[natDegree_pow,e];omega)
 rw[f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt c,zero_add,f.len,a] at b
 obtain⟨k,hk,_⟩:=uiL _ _ _ b
 exact⟨k,by rw[a,hk,Nat.mul_comm]⟩
private lemma w4(f:Frame S P D h l p)(e:S.e.natDegree=0)
  {i:ℕ}(a:P=2^i)(d:l.natDegree<3*P)(c:p.coeff 3≠0):S.U.coeff (3*P)≠0:=by
 have b:(l*S.e^S.ℓ).natDegree<3*P:=natDegree_mul_le.trans_lt (by rw[natDegree_pow,e];omega)
 rw[f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt b,zero_add,f.len,a]
 exact wo p 3 i c
private lemma w1{x y:F[X]}(dy:y.natDegree=4096)
  (q:x.natDegree=4096)(m:GQ S 0 0 8 x)(n:GQ S 0 0 8 y)
  (o:∀ j,2048<j->x.coeff j≠0->j=3072\/j=4096)
  (f:∀ j,2048<j->y.coeff j≠0->j=4096)
  (a:x.coeff 3072≠0):
  ∃ w:F[X],w.natDegree=3072/\GQ S 0 0 8 w /\
   ∀ j,2048<j->w.coeff j≠0->j=3072:=by
 obtain⟨z,cancel⟩:=wn (we dy oQ) x
 let w:=x+C z*y
 have e:∀ j,2048<j->w.coeff j≠0->j=3072:=by
  intro j c d
  have l:j≠4096:=by intro h;subst j;exact d cancel
  by_contra g
  have p:x.coeff j=0:=by by_contra h;rcases o j c h with k|k<;>omega
  have b:y.coeff j=0:=by by_contra h;exact l (f j c h)
  apply d
  rw[show w=x+C z*y from rfl,coeff_add,coeff_C_mul,p,b,mul_zero,add_zero]
 refine⟨w,le_antisymm ?_ ?_,m.add (n.scale z),e⟩
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j r
  by_contra h
  have:=e j oT h
  omega
 apply le_natDegree_of_ne_zero
 have b:y.coeff 3072=0:=by by_contra h;have:=f _ oQ h;omega
 unfold w
 rw[coeff_add,coeff_C_mul,b,mul_zero,add_zero]
 exact a
private lemma w8{x:F[X]}(d:x.natDegree=2048)(g:ℕ)
  (b:∀ j,g<j->x.coeff j≠0->j=2048)
  (i:ℕ)(f:2*g+2048< i)(l:4096<=i):
  (x^3).coeff i=(x^2).coeff 4096*x.coeff (i-4096):=by
 rw[pow_succ,coeff_mul,Finset.sum_eq_single (4096,i-4096)]
 ·rintro⟨j,k⟩ mem ne
  have e:j+k=i:=Finset.mem_antidiagonal.mp mem
  change (x^2).coeff j*x.coeff k=0
  by_contra a
  have m:k<=x.natDegree:=le_natDegree_of_ne_zero (right_ne_zero_of_mul a)
  obtain⟨u,hu,nu⟩:=uiL x 1 j (left_ne_zero_of_mul a)
  have c:=b u oT nu
  exact ne (Prod.ext (by dsimp;omega) (by dsimp;omega))
 exact fun h=>False.elim (h (Finset.mem_antidiagonal.mpr (by dsimp;omega)))
private lemma ua{y:F[X]}(b:∀ j,2048<j->y.coeff j≠0->j=3072)
  (i:ℕ)(c:4096< i)(d:i≠6144):(y^2).coeff i=0:=by
 by_contra a
 obtain⟨k,hk,nk⟩:=uiL y 1 i a
 have:=b k oT nk
 omega
private lemma wY{x y:F[X]}(c:x.natDegree=2048)(dy:y.natDegree=3072)
  (n:∀ j,2048<j->y.coeff j≠0->j=3072)
  (f:GQ S 0 0 4 x)(k:GQ S 0 0 8 y)(g:ℕ)
  (m:∀ j,g<j->x.coeff j≠0->j=2048):
  ∃ w:F[X],GQ S 0 0 16 w/\w.natDegree<6144 /\
   ∀ j,4096<j->j<6144->2*g+2048<j->
    w.coeff j=(x^2).coeff 4096*x.coeff (j-4096):=by
 have b:(y^2).natDegree=6144:=by norm_num[natDegree_pow,dy]
 obtain⟨z,cancel⟩:=wn (we b oQ) (x^3)
 refine⟨x^3+C z*y^2,((f.pow 3).raise oQ).add ((k.pow 2).scale z),?_,?_⟩
 ·have a:(x^3+C z*y^2).natDegree<=6144:=by
   apply(natDegree_add_le _ _).trans
   apply max_le
   ·norm_num[natDegree_pow,c]
   exact(natDegree_C_mul_le _ _).trans b.le
  exact lt_of_le_of_ne a (fun h=>we h oQ cancel)
 intro i d e l
 rw[coeff_add,coeff_C_mul,ua n i d e.ne,mul_zero,add_zero,w8 c g m i l d.le]
private lemma w7{x y:F[X]}(b:x.natDegree=2048)(dy:y.natDegree=3072)
  (g:GQ S 0 0 4 x)(k:GQ S 0 0 8 y)
  (e:∀ j,1536<j->x.coeff j≠0->j=2048)(a:x.coeff 1536≠0)
  (l:∀ j,2048<j->y.coeff j≠0->j=3072):
  abG S 0 0 16 0 5632:=by
 obtain⟨w,pw,dw,top⟩:=wY b dy l g k 1536 e
 apply wf pw _ oQ
 apply le_antisymm
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j m
  by_cases c:6144<=j
  ·exact coeff_eq_zero_of_natDegree_lt oT
  rw[top j oT oT oT]
  have f:x.coeff (j-4096)=0:=by
   by_contra h
   have:=e _ oT h
   omega
  rw[f,mul_zero]
 apply le_natDegree_of_ne_zero
 rw[top 5632 oQ oQ oQ]
 have d:(x^2).natDegree=4096:=by norm_num[natDegree_pow,b]
 exact mul_ne_zero (we d oQ) a
private lemma wR{x y:F[X]}(g:x.natDegree=2048)(dy:y.natDegree=3072)
  (m:GQ S 0 0 4 x)(n:GQ S 0 0 8 y)
  (o:∀ j,512<j->x.coeff j≠0->j=1024\/j=2048)(k:x.coeff 512≠0)
  (p:∀ j,2048<j->y.coeff j≠0->j=3072):
  abG S 0 0 16 0 4608:=by
 have f:∀ j,1024<j->x.coeff j≠0->j=2048:=by
  intro j u A
  exact(o j oT A).resolve_left oT
 obtain⟨w,pw,dw,top⟩:=wY g dy p m n 1024 f
 have s:(x*y).natDegree=5120:=by
  have D:x≠0:=by intro h;rw[h,natDegree_zero] at g;omega
  have E:y≠0:=by intro h;rw[h,natDegree_zero] at dy;omega
  norm_num[natDegree_mul D E,g,dy]
 obtain⟨z,cancel⟩:=wn (we s oQ) w
 have c (i:ℕ)(u:4096< i)(aGu:i≠5120):(x*y).coeff i=0:=by
  rw[coeff_mul]
  apply Finset.sum_eq_zero
  rintro⟨a,b⟩ mem
  have e:a+b=i:=Finset.mem_antidiagonal.mp mem
  change x.coeff a*y.coeff b=0
  by_contra l
  have q:x.coeff a≠0:=left_ne_zero_of_mul l
  have r:y.coeff b≠0:=right_ne_zero_of_mul l
  have G:=le_natDegree_of_ne_zero q
  have H:=le_natDegree_of_ne_zero r
  have:=f a oT q
  have:=p b oT r
  omega
 have B:GQ S 0 0 16 (w+C z*(x*y)):=pw.add (((m.mul n).scale z).raise oQ)
 apply wf B _ oQ
 apply le_antisymm
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j J
  by_cases t:j=5120
  ·subst j;exact cancel
  rw[coeff_add,coeff_C_mul,c j oT t,mul_zero,add_zero]
  by_cases I:6144<=j
  ·exact coeff_eq_zero_of_natDegree_lt oT
  rw[top j oT oT oT]
  have v:x.coeff (j-4096)=0:=by
   by_contra h
   have:=o _ oT h
   omega
  rw[v,mul_zero]
 apply le_natDegree_of_ne_zero
 rw[coeff_add,coeff_C_mul,c 4608 oQ oQ,mul_zero,add_zero,
  top 4608 oQ oQ oQ]
 have d:(x^2).natDegree=4096:=by norm_num[natDegree_pow,g]
 exact mul_ne_zero (we d oQ) k
private def wl(i:Fin 24):ℕ:=
 if i.val=0 then 0 else if i.val=1 then 4 else if i.val=2 then 6 else
 if i.val=3 then 8 else if i.val=4 then 9 else if i.val=5 then 10 else i.val+6
private lemma ub(u:abG S 0 0 4 0 2048)(v:abG S 0 0 8 0 3072)
  (w:abG S 0 0 16 0 4608)(i:Fin 24):ahm S 0 0 36 (512*wl i):=by
 fin_cases i
 ·exact(ahm.mul (ahm.mul (u.2.pow 0) (v.2.pow 0)) (w.2.pow 0)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 1) (v.2.pow 0)) (w.2.pow 0)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 0) (v.2.pow 1)) (w.2.pow 0)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 2) (v.2.pow 0)) (w.2.pow 0)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 0) (v.2.pow 0)) (w.2.pow 1)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 1) (v.2.pow 1)) (w.2.pow 0)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 3) (v.2.pow 0)) (w.2.pow 0)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 1) (v.2.pow 0)) (w.2.pow 1)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 2) (v.2.pow 1)) (w.2.pow 0)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 0) (v.2.pow 1)) (w.2.pow 1)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 4) (v.2.pow 0)) (w.2.pow 0)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 2) (v.2.pow 0)) (w.2.pow 1)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 3) (v.2.pow 1)) (w.2.pow 0)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 1) (v.2.pow 1)) (w.2.pow 1)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 5) (v.2.pow 0)) (w.2.pow 0)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 3) (v.2.pow 0)) (w.2.pow 1)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 4) (v.2.pow 1)) (w.2.pow 0)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 2) (v.2.pow 1)) (w.2.pow 1)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 6) (v.2.pow 0)) (w.2.pow 0)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 4) (v.2.pow 0)) (w.2.pow 1)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 5) (v.2.pow 1)) (w.2.pow 0)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 3) (v.2.pow 1)) (w.2.pow 1)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 7) (v.2.pow 0)) (w.2.pow 0)).raise oQ
 ·exact(ahm.mul (ahm.mul (u.2.pow 5) (v.2.pow 0)) (w.2.pow 1)).raise oQ
private lemma wV(u:abG S 0 0 4 0 2048)(v:abG S 0 0 8 0 3072)
  (w:abG S 0 0 16 0 4608)(f:22<=S.ℓ):Pb S 698:=by
 let a (i:Fin 24×Fin 512):ℕ:=512*wl i.1+i.2.val
 have c (i:Fin 24×Fin 512):ahm S 0 0 547 (a i):=
  ((ub u v w i.1).shift i.2.val).raise oT
 have d:∀ i j:Fin 24,wl i=wl j->i=j:=by decide+kernel
 have e:∀ i:Fin 24,wl i<=29:=by decide+kernel
 apply b0t a c 22 698 oQ f
 ·rintro⟨i,k⟩ ⟨j,l⟩ eq
  change 512*wl i+k.val=512*wl j+l.val at eq
  have g:=d i j oT
  have h:k=l:=Fin.ext oT
  rw[g,h]
 ·intro z
  have b:=e z.1
  unfold a
  omega
 ·simp[Fintype.card_prod]
private lemma ux(u:abG S 0 512 0 (512*0) 2048)(v:abG S 0 0 8 0 3072)
  (w:abG S 0 0 16 0 5632)(a:489<=S.ℓ):Pb S 550:=by
 apply FU u v w 127 1 1 510 489 _ oQ a
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have b:4*i.val+6*j.val+11*k.val=4*i'.val+6*j'.val+11*k'.val:=by lia
  ext<;>dsimp only<;>lia
 ·decide
 ·decide
private lemma wi(j:ℕ)(g:j<=4096)(f:512<j)(e:∃ k,j=2^k):
  j=1024\/j=2048\/j=4096:=by
 by_cases a:j<1024
 ·exact False.elim (axy 9 j f a e)
 by_cases b:j=1024
 ·exact .inl b
 by_cases c:j<2048
 ·exact False.elim (axy 10 j oT c e)
 by_cases d:j=2048
 ·exact .inr (.inl d)
 by_cases z:j=4096
 ·exact .inr (.inr z)
 exact False.elim (axy 11 j oT oT e)
private lemma w5(b:p.natDegree=2048)
  (sp:∀ j,1024<j->p.coeff j≠0->j=2048):
  ∀ j,2048<j->(p^2).coeff j≠0->j=4096:=by
 intro j c a
 obtain⟨k,hk,nk⟩:=uiL p 1 j a
 have:=sp _ oT nk
 omega
lemma jlL(η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η aeK) (linear η aeN) p)
  (e:S.e.natDegree=0)(o:p.natDegree=3):Pb S 698:=by
 have g:S.J.natDegree=2048:=by rw[f.jd,e,zero_add]
 have k:S.U.natDegree=3072:=by
  have t:=f.top
  omega
 obtain⟨pack,_,pu,_⟩:=f.pack (c:=4) oT
 have x:=wg pack e f.en
 have y:GQ S 0 0 8 S.U:=(wg pu e f.en).raise oQ
 have m:∀ j,512<j->S.J.coeff j≠0->j=1024\/j=2048:=by
  intro j l a
  have b:=le_natDegree_of_ne_zero a
  have h:=wj f e (ueW η aeK) oT a
  have:=wi j oT l h
  omega
 have d:S.J.coeff 512≠0:=by
  apply wp f e oT
  rw[show (512:ℕ)=2^9 by decide,uek]
  exact(map_ne_zero η).mpr (by decide+kernel)
 have n:∀ j,2048<j->S.U.coeff j≠0->j=3072:=by
  intro j l a
  have b:=le_natDegree_of_ne_zero a
  have q:(linear η aeN).natDegree<=512:=ujC η _ 9 oQ
  have:=wk f e (i:=10) oQ oT a
  omega
 exact wV (wf x g oQ) (wf y k oQ)
  (wR g k x y m d n) (by rw[f.len];decide)
lemma jlM(η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η aeK) (linear η aeN) p)
  (e:S.e.natDegree=0)(u:p.natDegree=4)(o:p.coeff 3≠0):Pb S 698:=by
 have g:S.J.natDegree=2048:=by rw[f.jd,e,zero_add]
 have n:S.U.natDegree=4096:=by have t:=f.top;omega
 have q:(S.J^2).natDegree=4096:=by norm_num[natDegree_pow,g]
 obtain⟨pack,_,pu,_⟩:=f.pack (c:=4) oT
 have x:=wg pack e f.en
 have y:GQ S 0 0 8 S.U:=(wg pu e f.en).raise oQ
 have m:∀ j,1024<j->S.J.coeff j≠0->j=2048:=by
  intro j l a
  have b:=le_natDegree_of_ne_zero a
  have h:=wj f e (ueW η aeK) oT a
  have:=wi j oT oT h
  omega
 have w:(linear η aeN).natDegree<=512:=ujC η _ 9 oQ
 have s:∀ j,2048<j->S.U.coeff j≠0->j=3072\/j=4096:=by
  intro j l a
  have b:=le_natDegree_of_ne_zero a
  have:=wk f e (i:=10) oQ oT a
  omega
 have k:S.U.coeff 3072≠0:=w4 f e (i:=10) oQ oT o
 obtain⟨v,dv,pv,sv⟩:=w1 q n y (x.pow 2) s (w5 g m) k
 have r:∀ j,512<j->S.J.coeff j≠0->j=1024\/j=2048:=by
  intro j l a
  have b:=le_natDegree_of_ne_zero a
  have h:=wj f e (ueW η aeK) oT a
  have:=wi j oT l h
  omega
 have d:S.J.coeff 512≠0:=by
  apply wp f e oT
  rw[show (512:ℕ)=2^9 by decide,uek]
  exact(map_ne_zero η).mpr (by decide+kernel)
 exact wV (wf x g oQ) (wf pv dv oQ)
  (wR g dv x pv r d sv) (by rw[f.len];decide)
private lemma wx{x y:F[X]}{m n i g k:ℕ}
 (s:x.natDegree=m)(dy:y.natDegree=n)
 (f:∀ j,g<j->x.coeff j≠0->j=m)(l:∀ j,k<j->y.coeff j≠0->j=n)
 (u:g+n < i)(v:k+m < i)(e:(x*y).coeff i≠0):i=m+n:=by
 by_contra w
 apply e
 rw[coeff_mul]
 apply Finset.sum_eq_zero
 rintro⟨a,b⟩ mem
 have t:a+b=i:=Finset.mem_antidiagonal.mp mem
 change x.coeff a*y.coeff b=0
 by_contra h
 have c:=left_ne_zero_of_mul h
 have d:=right_ne_zero_of_mul h
 have q:=le_natDegree_of_ne_zero c
 have r:=le_natDegree_of_ne_zero d
 have o:=f a oT c
 have p:=l b oT d
 omega
private lemma ww{x y:F[X]}{D:ℕ}{B:ℕ->Prop}
 (g:GQ S 0 0 24 x)(k:GQ S 0 0 24 y)
 (dy:y.natDegree=D)(m:8448<D)
 (l:∀ j,8448<j->x.coeff j≠0->j=D\/B j)
 (d:∀ j,8448<=j->y.coeff j≠0->j=D)(e:x.coeff 8448≠0):
 ∃ v:F[X],GQ S 0 0 24 v/\v.coeff 8448≠0 /\ ∀ j,8448<j->v.coeff j≠0->B j:=by
 obtain⟨z,cancel⟩:=wn (we dy oT) x
 refine⟨x+C z*y,g.add (k.scale z),?_,?_⟩
 ·have b:y.coeff 8448=0:=by by_contra n;have:=d 8448 oQ n;omega
  rwa[coeff_add,coeff_C_mul,b,mul_zero,add_zero]
 intro j f a
 have c:j≠D:=by intro h;subst j;exact a cancel
 have b:y.coeff j=0:=by by_contra n;exact c (d j oT n)
 rw[coeff_add,coeff_C_mul,b,mul_zero,add_zero] at a
 exact(l j f a).resolve_left c
private lemma wm(x:F[X])(d:x.natDegree=4096)
 (b:∀ j,2048<j->x.coeff j≠0->j=4096)(i:ℕ)(f:8448<=i):
 (x^3).coeff i=(x^2).coeff 8192*x.coeff (i-8192):=by
 rw[pow_succ,coeff_mul,Finset.sum_eq_single (8192,i-8192)]
 ·rintro⟨j,k⟩ mem ne
  have e:j+k=i:=Finset.mem_antidiagonal.mp mem
  change (x^2).coeff j*x.coeff k=0
  by_contra a
  have g:k<=x.natDegree:=le_natDegree_of_ne_zero (right_ne_zero_of_mul a)
  obtain⟨u,hu,nu⟩:=uiL x 1 j (left_ne_zero_of_mul a)
  have c:=b u oT nu
  exact ne (Prod.ext (by dsimp;omega) (by dsimp;omega))
 exact fun h=>False.elim (h (Finset.mem_antidiagonal.mpr (by dsimp;omega)))
private lemma uw(u:abG S 0 512 0 (512*0) 1536)(v:abG S 0 0 3 0 4096)
  (w:abG S 0 0 24 0 8448)(b:504<=S.ℓ):Pb S 316:=by
 apply FU u v w 93 2 1 255 504 _ oQ b
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have a:6*i.val+16*j.val+33*k.val=6*i'.val+16*j'.val+33*k'.val:=by lia
  have c:k.val=k'.val:=by omega
  ext<;>dsimp only<;>lia
 ·decide
 ·decide
lemma ltm(η:BF64 →+* F)
 (f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
 (e:S.e.natDegree=0)(H:p.natDegree=3):Pb S 316:=by
 have n:S.U.natDegree=1536:=by have t:=f.top;omega
 have g:S.J.natDegree=4096:=by rw[f.jd,e,zero_add]
 obtain⟨pack,_,pu,_⟩:=f.pack (c:=3) oT
 have o:GQ S 0 0 3 S.U:=(wg pu e f.en).raise oQ
 have r:=wg pack e f.en
 have I:(linear η Qm).natDegree<=256:=ujC η _ 8 oQ
 have s:∀ j,1024<j->S.U.coeff j≠0->j=1536:=by
  intro j d a
  have b:=le_natDegree_of_ne_zero a
  have:=wk f e (i:=9) oQ oT a
  omega
 have u:∀ j,2048<j->S.J.coeff j≠0->j=4096:=by
  intro j d a
  have b:=le_natDegree_of_ne_zero a
  have h:=wj f e (ueW η Os) oT a
  have:=wi j oT oT h
  omega
 have D:S.J.coeff 256≠0:=by
  apply wp f e oT
  rw[show (256:ℕ)=2^8 by decide,uek]
  exact(map_ne_zero η).mpr (by decide+kernel)
 have x:(S.J^3).coeff 8448≠0:=by
  rw[wm S.J g u _ oQ]
  exact mul_ne_zero (wo S.J 4096 1 (we g oQ)) D
 have l:∀ j,8448<j->(S.J^3).coeff j≠0->j=12288\/j=10240\/j=9216\/j=8704\/False:=by
  intro j d a
  rw[wm S.J g u j oT] at a
  have z:=right_ne_zero_of_mul a
  have b:=le_natDegree_of_ne_zero z
  have h:=wj f e (ueW η Os) oT z
  by_cases w:512<j-8192
  ·have:=wi _ oT w h
   omega
  by_cases y:j-8192=512
  ·omega
  exact False.elim (axy 8 _ oT oT h)
 have q:(S.U^2).natDegree=3072:=by rw[natDegree_pow,n]
 have m:(S.U^4).natDegree=6144:=by rw[natDegree_pow,n]
 have v:(S.U^3).natDegree=4608:=by rw[natDegree_pow,n]
 have A:∀ j,2048<j->(S.U^2).coeff j≠0->j=3072:=by
  intro j d a
  obtain⟨k,hk,nk⟩:=uiL S.U 1 j a
  have:=s k oT nk
  omega
 have B:∀ j,4096<j->(S.U^4).coeff j≠0->j=6144:=by
  intro j d a
  obtain⟨k,hk,nk⟩:=uiL S.U 2 j a
  have:=s k oT nk
  omega
 have G:∀ j,4096<j->(S.U^3).coeff j≠0->j=4608:=by
  intro j d a
  rw[pow_succ] at a
  exact wx q n A s oT oT a
 obtain⟨v1,p1,h1,t1⟩:=ww ((r.pow 3).raise oQ) (o.pow 8)
    (by rw[natDegree_pow,n]) oQ l (by
     intro j d a
     obtain⟨k,hk,nk⟩:=uiL S.U 3 j a
     have:=s k oT nk
     omega) x
 obtain⟨v2,p2,w,t2⟩:=ww p1 ((r.mul (o.pow 4)).raise oQ)
    (by rw[natDegree_mul (by intro h;rw[h,natDegree_zero] at g;omega)
      (by intro h;rw[h,natDegree_zero] at m;omega),g,m]) oQ t1
    (by intro j d a;exact wx g m u B oT oT a) h1
 obtain⟨v3,p3,y,t3⟩:=ww p2 (((o.pow 4).mul (o.pow 2)).raise oQ)
    (by rw[natDegree_mul (by intro h;rw[h,natDegree_zero] at m;omega)
      (by intro h;rw[h,natDegree_zero] at q;omega),m,q]) oQ t2
    (by intro j d a;exact wx m q B A oT oT a) w
 obtain⟨v4,p4,h4,t4⟩:=ww p3 ((r.mul (o.pow 3)).raise oQ)
    (by rw[natDegree_mul (by intro h;rw[h,natDegree_zero] at g;omega)
      (by intro h;rw[h,natDegree_zero] at v;omega),g,v]) oQ t3
    (by intro j d a;exact wx g v u G oT oT a) y
 have C:v4.natDegree=8448:=by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero h4)
  intro j d
  by_contra E
  exact t4 j d E
 obtain⟨_,u70⟩:=f.ae1 e (T:=1536) (c:=3) oT oT
 exact uw u70 (wf r g oQ) (wf p4 C oQ) (by rw[f.len];decide)
private lemma wz{x y:F[X]}{D:ℕ}{B:ℕ->Prop}
 (g:GQ S 0 0 18 x)(k:GQ S 0 0 18 y)
 (dy:y.natDegree=D)(m:8448<D)
 (l:∀ j,8448<j->x.coeff j≠0->j=D\/B j)
 (e:∀ j,8448<=j->y.coeff j≠0->j=D\/(8448<j/\B j))(f:x.coeff 8448≠0):
 ∃ v:F[X],GQ S 0 0 18 v/\v.coeff 8448≠0 /\ ∀ j,8448<j->v.coeff j≠0->B j:=by
 obtain⟨z,cancel⟩:=wn (we dy oT) x
 refine⟨x+C z*y,g.add (k.scale z),?_,?_⟩
 ·have a:y.coeff 8448=0:=by by_contra n;have:=e 8448 oQ n;omega
  rwa[coeff_add,coeff_C_mul,a,mul_zero,add_zero]
 intro j c b
 have d:j≠D:=by intro h;subst j;exact b cancel
 by_cases a:y.coeff j=0
 ·rw[coeff_add,coeff_C_mul,a,mul_zero,add_zero] at b
  exact(l j c b).resolve_left d
 exact((e j c.le a).resolve_left d).2
lemma hU3(η:BF64 →+* F)
 (f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
 (e:S.e.natDegree=0)(W:p.natDegree=6):Pb S 570:=by
 have y:S.U.natDegree=3072:=by have t:=f.top;omega
 have g:S.J.natDegree=4096:=by rw[f.jd,e,zero_add]
 obtain⟨pack,_,pu,_⟩:=f.pack (c:=6) oT
 have H:GQ S 0 0 6 S.U:=(wg pu e f.en).raise oQ
 have v:=wg pack e f.en
 have lo:(linear η Qm).natDegree<=256:=ujC η _ 8 oQ
 have sx:∀ j,2560<j->S.U.coeff j≠0->j=3072:=by
  intro j n d
  have b:=le_natDegree_of_ne_zero d
  have:=wk f e (i:=9) oQ oT d
  omega
 have B:∀ j,2048<j->S.J.coeff j≠0->j=4096:=by
  intro j n d
  have b:=le_natDegree_of_ne_zero d
  have h:=wj f e (ueW η Os) oT d
  have:=wi j oT oT h
  omega
 have Q:S.J.coeff 256≠0:=by
  apply wp f e oT
  rw[show (256:ℕ)=2^8 by decide,uek]
  exact(map_ne_zero η).mpr (by decide+kernel)
 have A:(S.J^3).coeff 8448≠0:=by
  rw[wm S.J g B _ oQ]
  exact mul_ne_zero (wo S.J 4096 1 (we g oQ)) Q
 have o:∀ j,8448<j->(S.J^3).coeff j≠0->j=12288\/j=10240\/j=9216\/j=8704\/False:=by
  intro j n d
  rw[wm S.J g B j oT] at d
  have G:=right_ne_zero_of_mul d
  have b:=le_natDegree_of_ne_zero G
  have h:=wj f e (ueW η Os) oT G
  by_cases z:512<j-8192
  ·have:=wi _ oT z h
   omega
  by_cases E:j-8192=512
  ·omega
  exact False.elim (axy 8 _ oT oT h)
 have D:(S.U^2).natDegree=6144:=by rw[natDegree_pow,y]
 have M:(S.U^3).natDegree=9216:=by rw[natDegree_pow,y]
 have C:∀ j,256<j->S.U.coeff j≠0->512∣j:=by
  intro j n d
  exact wk f e (i:=9) oQ oT d
 have u:∀ j,512<j->(S.U^2).coeff j≠0->1024∣j:=by
  intro j n d
  obtain⟨k,hk,nk⟩:=uiL S.U 1 j d
  have:=C k oT nk
  omega
 obtain⟨v1,p1,h1,t1⟩:=wz (v.pow 3) (((wg pu e f.en).pow 4).raise oQ)
    (by rw[natDegree_pow,y]) oQ o (by
     intro j n d
     obtain⟨k,hk,nk⟩:=uiL S.U 2 j d
     have:=C k oT nk
     have:=le_natDegree_of_ne_zero nk
     omega) A
 obtain⟨v2,p2,z,t2⟩:=wz p1 (v.mul (H.pow 2))
    (by rw[natDegree_mul (by intro h;rw[h,natDegree_zero] at g;omega)
      (by intro h;rw[h,natDegree_zero] at D;omega),g,D]) oQ t1
    (by
     intro j n d
     by_contra w
     apply d
     rw[coeff_mul]
     apply Finset.sum_eq_zero
     rintro⟨k,l⟩ mem
     have r:k+l=j:=Finset.mem_antidiagonal.mp mem
     change S.J.coeff k*(S.U^2).coeff l=0
     by_contra s
     have a:=left_ne_zero_of_mul s
     have b:=right_ne_zero_of_mul s
     have I:=le_natDegree_of_ne_zero a
     have N:=le_natDegree_of_ne_zero b
     have P:=u l oT b
     have O:=B k oT a
     omega) h1
 obtain⟨v3,p3,E,t3⟩:=wz p2 (H.pow 3) M oQ t2 (by
    intro j n d
    by_contra w
    apply d
    rw[pow_succ,coeff_mul]
    apply Finset.sum_eq_zero
    rintro⟨k,l⟩ mem
    have r:k+l=j:=Finset.mem_antidiagonal.mp mem
    change (S.U^2).coeff k*S.U.coeff l=0
    by_contra s
    have a:=left_ne_zero_of_mul s
    have b:=right_ne_zero_of_mul s
    have I:=le_natDegree_of_ne_zero a
    have N:=le_natDegree_of_ne_zero b
    have P:=C l oT b
    have O:=u k oT a
    omega) z
 have q:v3.natDegree=8448\/v3.natDegree=8704:=by
  have le:=le_natDegree_of_ne_zero E
  by_cases V:8448<v3.natDegree
  ·exact Or.inr ((t3 _ V (we rfl oT)).resolve_right id)
  left;omega
 obtain⟨_,u70⟩:=f.ae1 e (T:=3072) (c:=6) oT oT
 rcases q with q|q
 ·apply FU u70 (wf v g oQ) (wf p3 q oQ) 51 2 3 255 496 _ oQ (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ r
   dsimp only at r
   have m:12*i.val+16*j.val+33*k.val=12*i'.val+16*j'.val+33*k'.val:=by omega
   have R:k.val=k'.val:=by omega
   ext<;>dsimp only<;>omega
  ·decide
  ·decide
 ·apply FU u70 (wf v g oQ) (wf p3 q oQ) 88 2 1 504 504 _ oQ (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ r
   dsimp only at r
   have m:6*i.val+8*j.val+17*k.val=6*i'.val+8*j'.val+17*k'.val:=by omega
   have R:k.val=k'.val:=by omega
   ext<;>dsimp only<;>omega
  ·decide
  ·decide
lemma apL(η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
  (e:S.e.natDegree=0)(w:p.natDegree=4)(q:p.coeff 3≠0):Pb S 550:=by
 have m:S.U.natDegree=2048:=by have t:=f.top;omega
 have o:S.J.natDegree=4096:=by rw[f.jd,e,zero_add]
 have r:(S.U^2).natDegree=4096:=by norm_num[natDegree_pow,m]
 obtain⟨pack,_,pu,_⟩:=f.pack (c:=8) oT
 have x:GQ S 0 0 4 S.U:=(wg pu e f.en).raise oQ
 have y:=wg pack e f.en
 have u:∀ j,2048<j->S.J.coeff j≠0->j=4096:=by
  intro j n a
  have b:=le_natDegree_of_ne_zero a
  have h:=wj f e (ueW η Os) oT a
  have:=wi j oT oT h
  omega
 have z:(linear η Qm).natDegree<=256:=ujC η _ 8 oQ
 have s:∀ j,1536<j->S.U.coeff j≠0->j=2048:=by
  intro j n a
  have b:=le_natDegree_of_ne_zero a
  have:=wk f e (i:=9) oQ oT a
  omega
 have d:S.U.coeff 1536≠0:=w4 f e (i:=9) oQ oT q
 have l:∀ j,2048<j->(S.U^2).coeff j≠0->j=3072\/j=4096:=by
  intro j n a
  obtain⟨k,hk,nk⟩:=uiL S.U 1 j a
  have b:=le_natDegree_of_ne_zero nk
  have:=wk f e (i:=9) oQ oT nk
  omega
 have g:(S.U^2).coeff 3072≠0:=wo S.U 1536 1 d
 obtain⟨v,dv,pv,sv⟩:=w1 o r (x.pow 2) y l u g
 obtain⟨_,u70⟩:=f.ae1 e (T:=2048) (c:=4) oT oT
 exact ux u70 (wf pv dv oQ)
  (w7 m dv x pv s d sv) (by rw[f.len];decide)
private lemma wQ{x y:F[X]}{D:ℕ}{B:ℕ->Prop}
 (g:GQ S 0 0 36 x)(k:GQ S 0 0 36 y)
 (dy:y.natDegree=D)(m:8448<D)
 (l:∀ j,8448<j->x.coeff j≠0->j=D\/B j)
 (e:∀ j,8448<=j->y.coeff j≠0->j=D\/(8448<j/\B j))(f:x.coeff 8448≠0):
 ∃ v:F[X],GQ S 0 0 36 v/\v.coeff 8448≠0 /\ ∀ j,8448<j->v.coeff j≠0->B j:=by
 obtain⟨z,cancel⟩:=wn (we dy oT) x
 refine⟨x+C z*y,g.add (k.scale z),?_,?_⟩
 ·have a:y.coeff 8448=0:=by by_contra n;have:=e 8448 oQ n;omega
  rwa[coeff_add,coeff_C_mul,a,mul_zero,add_zero]
 intro j c b
 have d:j≠D:=by intro h;subst j;exact b cancel
 by_cases a:y.coeff j=0
 ·rw[coeff_add,coeff_C_mul,a,mul_zero,add_zero] at b
  exact(l j c b).resolve_left d
 exact((e j c.le a).resolve_left d).2
lemma iyG(η:BF64 →+* F)
 (f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
 (e:S.e.natDegree=0)(dp:p.natDegree=12):Pb S 1298:=by
 have M:S.U.natDegree=6144:=by have t:=f.top;omega
 have z:S.J.natDegree=4096:=by rw[f.jd,e,zero_add]
 obtain⟨pack,_,pu,_⟩:=f.pack (c:=12) oT
 have R:GQ S 0 0 12 S.U:=(wg pu e f.en).raise oQ
 have V:=wg pack e f.en
 have lo:(linear η Qm).natDegree<=256:=ujC η _ 8 oQ
 have H:∀ j,2048<j->S.J.coeff j≠0->j=4096:=by
  intro j n d
  have b:=le_natDegree_of_ne_zero d
  have h:=wj f e (ueW η Os) oT d
  have:=wi j oT oT h
  omega
 have hy:S.J.coeff 256≠0:=by
  apply wp f e oT
  rw[show (256:ℕ)=2^8 by decide,uek]
  exact(map_ne_zero η).mpr (by decide+kernel)
 have G:(S.J^3).coeff 8448≠0:=by
  rw[wm S.J z H _ oQ]
  exact mul_ne_zero (wo S.J 4096 1 (we z oQ)) hy
 have o:∀ j,8448<j->(S.J^3).coeff j≠0->j=12288\/j=10240\/j=9216\/j=8704\/False:=by
  intro j n d
  rw[wm S.J z H j oT] at d
  have P:=right_ne_zero_of_mul d
  have b:=le_natDegree_of_ne_zero P
  have h:=wj f e (ueW η Os) oT P
  by_cases h2:512<j-8192
  ·have:=wi _ oT h2 h
   omega
  by_cases h3:j-8192=512
  ·omega
  exact False.elim (axy 8 _ oT oT h)
 have W:∀ j,256<j->S.U.coeff j≠0->512∣j:=by
  intro j n d
  exact wk f e (i:=9) oQ oT d
 have I:∀ j,512<j->(S.U^2).coeff j≠0->1024∣j:=by
  intro j n d
  obtain⟨k,hk,nk⟩:=uiL S.U 1 j d
  have:=W k oT nk
  omega
 have B:(S.U^2).natDegree=12288:=by rw[natDegree_pow,M]
 have g:∀ j,8448<j->(S.J^3).coeff j≠0->
    j=12288\/j=10240\/(j<=11264/\512∣j/\j≠10240):=by
  intro j n d
  rcases o j n d with h|h|h|h|q
  ·exact .inl h
  ·exact .inr (.inl h)
  ·subst j;decide
  ·subst j;decide
  ·exact q.elim
 obtain⟨w,pw,hw,tw⟩:=wQ (V.pow 3) ((R.pow 2).raise oQ)
  B oQ g (by
   intro j n d
   have:=I j oT d
   have:=le_natDegree_of_ne_zero d
   omega) G
 have ju:(S.J*S.U).natDegree=10240:=by rw[natDegree_mul f.jn f.un,z,M]
 obtain⟨v,pv,hv,tv⟩:=wQ pw ((V.mul R).raise oQ)
  ju oQ tw (by
   intro j n d
   by_contra q
   apply d
   rw[coeff_mul]
   apply Finset.sum_eq_zero
   rintro⟨a,b⟩ mem
   have A:a+b=j:=Finset.mem_antidiagonal.mp mem
   change S.J.coeff a*S.U.coeff b=0
   by_contra Q
   have N:=left_ne_zero_of_mul Q
   have O:=right_ne_zero_of_mul Q
   have da:=le_natDegree_of_ne_zero N
   have db:=le_natDegree_of_ne_zero O
   have:=H a oT N
   have:=W b oT O
   omega) hw
 have C:8448<=v.natDegree/\v.natDegree<=9984\/10496<=v.natDegree/\v.natDegree<=11264:=by
  have ge:=le_natDegree_of_ne_zero hv
  by_cases gt:8448<v.natDegree
  ·have:=tv _ gt (we rfl oT)
   omega
  omega
 obtain⟨u,w0⟩:=f.ae1 e (T:=6144) (c:=12) oT oT
 apply FU u w0 (wf pv rfl oT) 2 105 1 255 512 _ oQ (by rw[f.len])
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ A
  dsimp only at A
  have r:k.val=k'.val:=by
   have f1:k.val=0\/k.val=1:=by omega
   have f2:k'.val=0\/k'.val=1:=by omega
   have s:∀ a b x y:ℕ,x<256->y<256->2048*a+x=2048*b+v.natDegree+y->False:=by
    intro a b l m hl hm he
    rcases C with h|h
    ·by_cases lt:a<=b+4<;>omega
    ·by_cases lt:a<=b+5<;>omega
   rcases f1 with h|h<;>rcases f2 with D|D<;>
    simp only[h,D,zero_mul,one_mul] at A<;>try exact h.trans D.symm
   ·exact False.elim (s (2*i.val+3*j.val) (2*i'.val+3*j'.val) x.val x'.val x.isLt x'.isLt oT)
   ·exact False.elim (s (2*i'.val+3*j'.val) (2*i.val+3*j.val) x'.val x.val x'.isLt x.isLt oT)
  rw[r] at A
  have E:2*i.val+3*j.val=2*i'.val+3*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
end u1Z
end
end ProximityPrize.SubmissionBinaryLower.DE
end
set_option maxHeartbeats 2700000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace unL
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{p:F[X]}(η:BF64 →+* F)
lemma aKe{u v:ℕ}(h:Pb S u)(a:u<=v):Pb S v:=by
 obtain⟨r,pos,g,gn,d,w⟩:=h
 exact⟨r,pos,g,gn,d.trans_le (Nat.mul_le_mul_right _ (Nat.add_le_add_right a 1)),w⟩
private lemma wD(y:ℕ)(m:2816<=y)(dy:256∣y)(a:y≠4096)(b:y≠8192):
  Function.Injective (fun z:Fin (1+1)×Fin (16+1)×Fin (0+1)×Fin (255+1)=>
   z.1.val*8192+z.2.1.val*y+z.2.2.1.val*0+z.2.2.2.val):=by
 have c (i j i' j' x x':ℕ)(li:i<=1)(lxx:x<=255)(lx:x'<=255)
   (h:i*8192+j*y+x=i'*8192+j'*y+x')(li':i'<=1):j<=j':=by
  by_contra! n
  obtain⟨v,hv⟩:=Nat.exists_eq_add_of_le n.le
  rw[hv,add_mul] at h
  have o:v<=2:=by
   by_contra! d
   have e:3*2816<=v*y:=Nat.mul_le_mul d m
   omega
  have g:1<=v:=by omega
  interval_cases v<;>omega
 rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
 simp only[Nat.mul_zero,add_zero] at eq
 have l:=c _ _ _ _ _ _ oT oT oT eq oT
 have f:=c _ _ _ _ _ _ oT oT oT eq.symm oT
 rw[le_antisymm l f] at eq
 ext<;>dsimp only<;>omega
private lemma uL(f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
  (e:S.e.natDegree=0)(dy:S.U.natDegree=4096):Pb S 2650:=by
 have t:=f.top
 have g:S.U.natDegree=256*S.e.natDegree+4096:=by omega
 have d:0+max 0 p.natDegree<=16:=by omega
 obtain⟨_,v⟩:=f.ae1 e (T:=4096) oT d
 obtain⟨V,lo,rg,w⟩:=dN0 η f e d oT g
 by_cases c:V<256
 ·apply FU v w (flat S) 1 1 0 31 2 _ oQ (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have b:j.val=0\/j.val=1:=by omega
   have a:j'.val=0\/j'.val=1:=by omega
   rcases b with b|b<;>rcases a with a|a<;>
    simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply FU v w (flat S) 6 1 0 255 13 _ oQ (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have b:j.val=0\/j.val=1:=by omega
  have a:j'.val=0\/j'.val=1:=by omega
  rcases b with b|b<;>rcases a with a|a<;>
   simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private lemma uM(f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
  (e:S.e.natDegree=0)(dy:S.U.natDegree=8192):Pb S 5200:=by
 have t:=f.top
 have g:S.U.natDegree=256*S.e.natDegree+8192:=by omega
 have d:0+max 0 p.natDegree<=32:=by omega
 obtain⟨_,v⟩:=f.ae1 e (T:=8192) oT d
 obtain⟨V,lo,rg,w⟩:=hS5 η f e d oT g
 by_cases c:V<256
 ·apply FU v w (flat S) 1 1 0 63 2 _ oQ (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have b:j.val=0\/j.val=1:=by omega
   have a:j'.val=0\/j'.val=1:=by omega
   rcases b with b|b<;>rcases a with a|a<;>
    simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply FU v w (flat S) 6 1 0 255 12 _ oQ (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have b:j.val=0\/j.val=1:=by omega
  have a:j'.val=0\/j'.val=1:=by omega
  rcases b with b|b<;>rcases a with a|a<;>
   simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
lemma frd(f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
  (d:2688<=S.U.natDegree)(c:S.U.natDegree<=3072):
  Pb S (2*S.U.natDegree/3):=by
 by_cases b:0<S.e.natDegree
 ·exact aKe (uk4.fm5 η f b oT) oT
 have e:S.e.natDegree=0:=by omega
 have t:=f.top
 have a:0+max 0 p.natDegree<=12:=by omega
 obtain⟨u,v⟩:=f.ae1 e (T:=S.U.natDegree) oT a
 apply FU u v (flat S) 1 16 0 255 29 _ oQ (by rw[f.len];decide)
 ·exact wD _ oT oT oT oT
 ·omega
 ·decide
lemma cMU(f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
  (h:3200<=S.U.natDegree)(g:S.U.natDegree<=9344):
  Pb S ((8319+164*S.U.natDegree)/256):=by
 by_cases d:0<S.e.natDegree
 ·exact uk4.fm5 η f d g
 have e:S.e.natDegree=0:=by lia
 have t:=f.top
 by_cases a:S.U.natDegree=4096
 ·exact aKe (uL η f e a) oT
 by_cases b:S.U.natDegree=8192
 ·exact aKe (uM η f e b) oT
 have c:0+max 0 p.natDegree<=37:=by lia
 obtain⟨u,v⟩:=f.ae1 e (T:=S.U.natDegree) oT c
 apply FU u v (flat S) 1 16 0 255 29 _ oQ (by rw[f.len];decide)
 ·exact wD _ oT oT a b
 ·lia
 ·decide
lemma hOV(f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
  (d:9472<=S.U.natDegree)(c:S.U.natDegree<=10880):
  Pb S ((8319+S.U.natDegree)/3):=by
 by_cases b:0<S.e.natDegree
 ·simpa using uk4.lg0 η f b c
 have e:S.e.natDegree=0:=by omega
 have t:=f.top
 have a:0+max 0 p.natDegree<=42:=by omega
 obtain⟨u,v⟩:=f.ae1 e (T:=S.U.natDegree) oT a
 apply FU u v (flat S) 1 16 0 255 29 _ oQ (by rw[f.len];decide)
 ·exact wD _ oT oT oT oT
 ·omega
 ·decide
private lemma uN(f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
  (e:S.e.natDegree=0)(dy:S.U.natDegree=4096):Pb S 2108:=by
 have t:=f.top
 have g:S.U.natDegree=512*S.e.natDegree+4096:=by omega
 have d:0+max 0 p.natDegree<=8:=by omega
 obtain⟨_,v⟩:=f.ae1 e (T:=4096) oT d
 obtain⟨V,lo,rg,w⟩:=hS6 η f e d oT g
 by_cases c:V<256
 ·apply FU v w (flat S) 1 1 0 63 3 _ oQ (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have b:j.val=0\/j.val=1:=by omega
   have a:j'.val=0\/j'.val=1:=by omega
   rcases b with b|b<;>rcases a with a|a<;>
    simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply FU v w (flat S) 15 1 0 255 31 _ oQ (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have b:j.val=0\/j.val=1:=by omega
  have a:j'.val=0\/j'.val=1:=by omega
  rcases b with b|b<;>rcases a with a|a<;>
   simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
lemma lKe(f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
  (b:S.U.natDegree<=768):Pb S 278:=by
 by_cases a:0<S.e.natDegree
 ·exact aKe (uk4.cMZ η f a oT) oT
 have t:=f.top
 exact aKe (utN.cxK η f oT oT) oQ
lemma lKf(f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
  (q:1024<=S.U.natDegree)(o:S.U.natDegree<=3840):
  Pb S ((S.U.natDegree-160)/2):=by
 by_cases g:0<S.e.natDegree
 ·exact aKe (uk4.cMZ η f g oT) oT
 have e:S.e.natDegree=0:=by lia
 have t:=f.top
 by_cases b:p.natDegree<=2
 ·exact aKe (utN.cxK η f e b) oT
 by_cases d:p.natDegree=4
 ·by_cases a:p.coeff 3=0
  ·exact aKe (utN.dHH η f e d.le a) oT
  exact aKe (u1Z.apL η f e d a) oT
 by_cases h:p.natDegree=3
 ·obtain⟨u,v⟩:=f.ae1 e (T:=1536) (c:=3) oT oT
  apply FU u v (flat S) 6 7 0 255 52 _ oQ (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  ·lia
  ·decide
 by_cases l:p.natDegree=5
 ·obtain⟨u,v⟩:=f.ae1 e (T:=2560) (c:=5) oT oT
  apply FU u v (flat S) 2 6 0 255 20 _ oQ (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  ·lia
  ·decide
 by_cases m:p.natDegree=6
 ·obtain⟨u,v⟩:=f.ae1 e (T:=3072) (c:=6) oT oT
  apply FU u v (flat S) 2 5 0 255 17 _ oQ (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  ·lia
  ·decide
 by_cases n:p.natDegree=7
 ·obtain⟨u,v⟩:=f.ae1 e (T:=3584) (c:=7) oT oT
  apply FU u v (flat S) 2 4 0 255 14 _ oQ (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  ·lia
  ·decide
 lia
lemma lKg(f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
  (n:4096<=S.U.natDegree)(m:S.U.natDegree<=6144):
  Pb S ((S.U.natDegree+120-128*S.e.natDegree)/2):=by
 have t:=f.top
 by_cases h:0<S.e.natDegree
 ·exact aKe (uk4.cMZ η f h oT) oT
 have e:S.e.natDegree=0:=by lia
 by_cases a:S.U.natDegree=4096
 ·exact aKe (uN η f e a) oT
 by_cases l:p.natDegree=9
 ·obtain⟨u,v⟩:=f.ae1 e (T:=4608) (c:=9) oT oT
  apply FU u v (flat S) 2 2 0 255 8 _ oQ (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  ·lia
  ·decide
 by_cases b:p.natDegree=10
 ·obtain⟨u,v⟩:=f.ae1 e (T:=5120) (c:=10) oT oT
  apply FU u v (flat S) 2 2 0 255 8 _ oQ (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  ·lia
  ·decide
 by_cases d:p.natDegree=11
 ·obtain⟨u,v⟩:=f.ae1 e (T:=5632) (c:=11) oT oT
  apply FU u v (flat S) 2 1 0 127 5 _ oQ (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  ·lia
  ·decide
 by_cases g:p.natDegree=12
 ·obtain⟨u,v⟩:=f.ae1 e (T:=6144) (c:=12) oT oT
  apply FU u v (flat S) 2 2 0 255 8 _ oQ (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  ·lia
  ·decide
 lia
lemma dyZ(f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
  (e:S.e.natDegree=0)(a:p.natDegree=9):Pb S 642:=by
 have t:=f.top
 obtain⟨u,v⟩:=f.ae1 e (T:=4608) (c:=9) oT oT
 apply FU u v (flat S) 8 63 0 511 504 642 oQ (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
lemma eru(f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
  (e:S.e.natDegree=0)(a:p.natDegree=10):Pb S 1090:=by
 have t:=f.top
 obtain⟨u,v⟩:=f.ae1 e (T:=5120) (c:=10) oT oT
 apply FU u v (flat S) 4 105 0 1023 509 1090 oQ (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>lia
 ·lia
 ·decide
lemma fRx(f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
  (e:S.e.natDegree=0)(a:p.natDegree=11):Pb S 694:=by
 have t:=f.top
 obtain⟨u,v⟩:=f.ae1 e (T:=5632) (c:=11) oT oT
 apply FU u v (flat S) 10 55 0 511 506 694 oQ (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>lia
 ·lia
 ·decide
lemma iIV(f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
  (e:S.e.natDegree=0)(a:p.natDegree=12):Pb S 2080:=by
 have t:=f.top
 obtain⟨u,v⟩:=f.ae1 e (T:=6144) (c:=12) oT oT
 apply FU u v (flat S) 2 170 0 2047 507 2080 oQ (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>lia
 ·lia
 ·decide
