import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetRank9144
import ProximityPrize.SubmissionBinaryLower.QuarticRange68
import ProximityPrize.SubmissionBinaryLower.JointMain67
import ProximityPrize.SubmissionBinaryLower.CubicLayer67
import ProximityPrize.SubmissionBinaryLower.JointSixteen65
import ProximityPrize.SubmissionBinaryLower.JAffine53
set_option Elab.async false
set_option linter.all false
section _Merged_JointInject67
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucw
private def uAja:List BF64:=[elt 10275096747110473863,elt 12645409053282227032,elt 5616909837579967505,elt 4124415116306494523,elt 4525184540263146071,elt 14716065787625654403,elt 11726277219936723220,elt 17630251445883666589,elt 9088316898118220514,elt 13874567287257490196,elt 12606896271053972343,elt 9348824697826686675]
private theorem uBaC:combine 4 (elt 12399655958283915419) (elt 1) high7 low7=uAja ++ List.replicate 1 0:=by decide+kernel
private def uAjb:List BF64:=[elt 9172013415446396073,elt 14014705829592821282,elt 17949957577052789121,elt 6495126874147682169,elt 3128666794812780334,elt 17565031366689495212,elt 1099018947537017233,elt 6855467061104708207,elt 10905031599049489081,elt 11483605852867288022,elt 10824950339051372551]
private theorem uBaD:combine 3 (elt 6907510793186970840) (elt 9348824697826686675) uAja low7=uAjb ++ List.replicate 1 0:=by decide+kernel
private def uAjg:List BF64:=[elt 6775141024159960442,elt 9902317945759569851,elt 7032083064920685618,elt 13929579843682250099,elt 241076026993652168,elt 1501634453896917886,elt 14550411274046022277,elt 15488437241140081412,elt 16788761471230618789,elt 10761223304778953013]
private theorem uBaN:combine 2 (elt 16851890254278694235) (elt 10824950339051372551) uAjb low7=uAjg ++ List.replicate 1 0:=by decide+kernel
private def uAjh:List BF64:=[elt 15371354701145731760,elt 9336387431708212221,elt 7843669013584278563,elt 10769246331367085479,elt 12417426364929086172,elt 6548053383182077516,elt 16244948369587242053,elt 14486714415211379846,elt 15954359989058631312]
private theorem uBaO:combine 1 (elt 6465835359994121592) (elt 10761223304778953013) uAjg low7=uAjh ++ List.replicate 1 0:=by decide+kernel
private def uAG4:List BF64:=[elt 16823316534797895022,elt 1262231733132222469,elt 4296701556371538515,elt 9670293413118059540,elt 15579162123147554037,elt 7972502840821738262,elt 11315452709696685017,elt 8075266451189469823]
private theorem uBaP:combine 0 (elt 16505615542411941983) (elt 15954359989058631312) uAjh low7=uAG4 ++ List.replicate 1 0:=by decide+kernel
private def uAji:List BF64:=[elt 8297407853847637863,elt 10831802876643098192,elt 8514209688079879537,elt 10179762623151527162,elt 701781931114673110,elt 1241063498593667705,elt 3273617859047058228,elt 6143004495652778415]
private theorem uBaQ:combine 1 (elt 9728139194092753445) (elt 16505615542411941983) low7 uAG4=uAji ++ List.replicate 1 0:=by decide+kernel
private def uAG5:List BF64:=[elt 14166861029959341862,elt 8119635723953693305,elt 2553649848373246016,elt 15527412954551284754,elt 15057583429423862726,elt 5989505653525635361,elt 12252617265674704765]
private theorem uBaR:combine 0 (elt 8075266451189469823) (elt 6143004495652778415) uAji uAG4=uAG5 ++ List.replicate 1 0:=by decide+kernel
private def uAjj:List BF64:=[elt 12541214886665524411,elt 12720769736464694447,elt 5813827128087852323,elt 636230778699767185,elt 931135885480878533,elt 11764091789161756741,elt 12123952641903740211]
private theorem uBaS:combine 1 (elt 13757678727653283195) (elt 8075266451189469823) uAG4 uAG5=uAjj ++ List.replicate 1 0:=by decide+kernel
private def uAG6:List BF64:=[elt 5196380881965444253,elt 3309816859066699625,elt 11149905684854034597,elt 380619804356755237,elt 14540807824635571006,elt 11859008974274445134]
private theorem uBaT:combine 0 (elt 12252617265674704765) (elt 12123952641903740211) uAjj uAG5=uAG6 ++ List.replicate 1 0:=by decide+kernel
private def uAjk:List BF64:=[elt 2268170847104942417,elt 9317801635544051995,elt 13689663270697704526,elt 7295514421985251769,elt 6957148237687444461,elt 11083879253663513837]
private theorem uBaU:combine 1 (elt 17056129190577404606) (elt 12252617265674704765) uAG5 uAG6=uAjk ++ List.replicate 1 0:=by decide+kernel
private def uAG1:List BF64:=[elt 11804108972662023218,elt 1305803796625504590,elt 4838696898552366201,elt 5737201565419287561,elt 14365728108581119506]
private theorem uBaE:combine 0 (elt 11859008974274445134) (elt 11083879253663513837) uAjk uAG6=uAG1 ++ List.replicate 1 0:=by decide+kernel
private def uAjc:List BF64:=[elt 17894992402740450509,elt 11290451009846435558,elt 18003127976992989114,elt 13088011074428631907,elt 5415310463767668565]
private theorem uBaF:combine 1 (elt 8125616804799831273) (elt 11859008974274445134) uAG6 uAG1=uAjc ++ List.replicate 1 0:=by decide+kernel
private def uAG2:List BF64:=[elt 16426793627370218980,elt 17880584037678991473,elt 553421701154069312,elt 9575702035195892961]
private theorem uBaG:combine 0 (elt 14365728108581119506) (elt 5415310463767668565) uAjc uAG1=uAG2 ++ List.replicate 1 0:=by decide+kernel
private def uAjd:List BF64:=[elt 11325236521670360391,elt 17000857860120840246,elt 7757931876826002489,elt 15333266092405101521]
private theorem uBaH:combine 1 (elt 15128520672419898859) (elt 14365728108581119506) uAG1 uAG2=uAjd ++ List.replicate 1 0:=by decide+kernel
private def uAG3:List BF64:=[elt 2846905104023575283,elt 9660946385183678875,elt 5036939649224032435]
private theorem uBaI:combine 0 (elt 9575702035195892961) (elt 15333266092405101521) uAjd uAG2=uAG3 ++ List.replicate 1 0:=by decide+kernel
private def uAje:List BF64:=[elt 17194973838187696345,elt 5131462666725339716,elt 3783759922713378531]
private theorem uBaJ:combine 1 (elt 17341423500105899630) (elt 9575702035195892961) uAG2 uAG3=uAje ++ List.replicate 1 0:=by decide+kernel
private def uAV4:List BF64:=[elt 14569499075755143244,elt 17941267446259661569]
private theorem uBaK:combine 0 (elt 5036939649224032435) (elt 3783759922713378531) uAje uAG3=uAV4 ++ List.replicate 1 0:=by decide+kernel
private def uAjf:List BF64:=[elt 16865413961884832742,elt 9700219062744796814]
private theorem uBaL:combine 1 (elt 1478097002310183751) (elt 5036939649224032435) uAG3 uAV4=uAjf ++ List.replicate 1 0:=by decide+kernel
private def uBAt:List BF64:=[elt 14083882271925673990]
private theorem uBaM:combine 0 (elt 17941267446259661569) (elt 9700219062744796814) uAjf uAV4=uBAt ++ List.replicate 1 0:=by decide+kernel
theorem uCOU{E:Type*} [Field E] [CharP E 2](ι:BF64 →+* E)
  (x:E)(xlow7:leval ι low7 x=0)(xhigh7:leval ι high7 x=0):x=0:=by
 have xpart7_0:=lcombine ι 4 1 (elt 12399655958283915419) (elt 1) uAja uBaC xhigh7 xlow7
 have xpart7_1:=lcombine ι 3 1 (elt 6907510793186970840) (elt 9348824697826686675) uAjb uBaD xpart7_0 xlow7
 have xpart7_2:=lcombine ι 2 1 (elt 16851890254278694235) (elt 10824950339051372551) uAjg uBaN xpart7_1 xlow7
 have xpart7_3:=lcombine ι 1 1 (elt 6465835359994121592) (elt 10761223304778953013) uAjh uBaO xpart7_2 xlow7
 have xpart7_4:=lcombine ι 0 1 (elt 16505615542411941983) (elt 15954359989058631312) uAG4 uBaP xpart7_3 xlow7
 have xpart7_5:=lcombine ι 1 1 (elt 9728139194092753445) (elt 16505615542411941983) uAji uBaQ xlow7 xpart7_4
 have xpart7_6:=lcombine ι 0 1 (elt 8075266451189469823) (elt 6143004495652778415) uAG5 uBaR xpart7_5 xpart7_4
 have xpart7_7:=lcombine ι 1 1 (elt 13757678727653283195) (elt 8075266451189469823) uAjj uBaS xpart7_4 xpart7_6
 have xpart7_8:=lcombine ι 0 1 (elt 12252617265674704765) (elt 12123952641903740211) uAG6 uBaT xpart7_7 xpart7_6
 have xpart7_9:=lcombine ι 1 1 (elt 17056129190577404606) (elt 12252617265674704765) uAjk uBaU xpart7_6 xpart7_8
 have xpart7_10:=lcombine ι 0 1 (elt 11859008974274445134) (elt 11083879253663513837) uAG1 uBaE xpart7_9 xpart7_8
 have xpart7_11:=lcombine ι 1 1 (elt 8125616804799831273) (elt 11859008974274445134) uAjc uBaF xpart7_8 xpart7_10
 have xpart7_12:=lcombine ι 0 1 (elt 14365728108581119506) (elt 5415310463767668565) uAG2 uBaG xpart7_11 xpart7_10
 have xpart7_13:=lcombine ι 1 1 (elt 15128520672419898859) (elt 14365728108581119506) uAjd uBaH xpart7_10 xpart7_12
 have xpart7_14:=lcombine ι 0 1 (elt 9575702035195892961) (elt 15333266092405101521) uAG3 uBaI xpart7_13 xpart7_12
 have xpart7_15:=lcombine ι 1 1 (elt 17341423500105899630) (elt 9575702035195892961) uAje uBaJ xpart7_12 xpart7_14
 have xpart7_16:=lcombine ι 0 1 (elt 5036939649224032435) (elt 3783759922713378531) uAV4 uBaK xpart7_15 xpart7_14
 have xpart7_17:=lcombine ι 1 1 (elt 1478097002310183751) (elt 5036939649224032435) uAjf uBaL xpart7_14 xpart7_16
 have xpart7_18:=lcombine ι 0 1 (elt 17941267446259661569) (elt 9700219062744796814) uBAt uBaM xpart7_17 xpart7_16
 have nz:ι (elt 14083882271925673990)≠0:=(_root_.map_ne_zero ι).mpr (by decide+kernel)
 change ι (elt 14083882271925673990)*x+0=0 at xpart7_18
 exact(mul_eq_zero.mp (by simpa using xpart7_18:ι (elt 14083882271925673990)*x=0)).resolve_left nz
end ProximityPrize.SubmissionBinaryLower.ucw
end _Merged_JointInject67
section UnitMidRange68
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
theorem Frame.uDQF{S:Source BinaryIRSProfile.Field}{h l p:Polynomial BinaryIRSProfile.Field}
 (f:Frame S 256 8192 h l p)(hd:h.natDegree=8192)(sep:S.U.Separable)
 (lo:2304<S.U.natDegree)(hi:S.U.natDegree<=2560):
 ∃ B:ℕ,Witness S B/\256*B<=8832+129*S.U.natDegree:=by
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have slab:S.U.natDegree=2432\/S.U.natDegree=2560:=by omega
 have cc:max S.e.natDegree p.natDegree<=10:=by omega
 let M:=(8262+3*S.U.natDegree)/7
 have u0:=f.u0e hd 10 70 3 7 M cc (by omega) (by omega) (by decide) (by decide)
    (by unfold M;omega) (by decide)
 let B:=(8382+134*S.U.natDegree)/256
 have u1:=f.ujm sep hd u0 10 190 134 256 B cc
    (by unfold M;omega) (by unfold B;omega) (by decide) (by decide)
    (by unfold B;omega) (by decide)
 let T:=(8832+129*S.U.natDegree)/256
 have u2:=f.ujm sep hd u1 10 640 129 256 T cc
    (by unfold B;omega) (by unfold T;omega) (by decide) (by decide)
    (by unfold T;omega) (by decide)
 exact⟨T,u2,by unfold T;omega⟩
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial ucw R67 ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def sixth(a b c d g h i x z:F[X]):F[X]:=
 a*x^6+b*x^5*z+c*x^4*z^2+d*x^3*z^3+g*x^2*z^4+h*x*z^5+i*z^6
variable {l y:F[X]}(s:Basis l y) [PerfectRing F 2]
theorem fourthOne{a:F[X]}(ha:Flat a):Small s (a*l^4):=by
 simpa only [fourth,mul_one,zero_mul,add_zero] using
  fourthSmall s ha flatClosed.zero flatClosed.zero flatClosed.zero flatClosed.zero
theorem sixthLayer{a b c d g h i:F[X]}
 (ha:Flat a)(hb:Flat b)(hc:Flat c)(hd:Flat d)(hg:Flat g)(hh:Flat h)(hi:Flat i):
 L3 s (sixth a b c d g h i l 1):=by
 have a4:=fourthOne s ha
 have h3:=close3 s
 have r:L3 s (a*l^6):=by
  have p:=h3.add (h3.add (thirdU s a4) (h3.scale (thirdL s a4) s.a))
   (h3.sc (small3 s a4) (show Flat (s.q^128) from ⟨s.q,rfl⟩))
  convert p using 1
  linear_combination a*l^4*s.low
 have u:L3 s (b*l^5):=by
  convert thirdL s (fourthOne s hb) using 1
  ring
 convert h3.add (h3.add r u) (small3 s (fourthSmall s hc hd hg hh hi)) using 1
 unfold fourth sixth
 ring
variable (r:Tail s)
theorem lastV{n:F[X]}(hn:L3 s n):L4 r (n*s.v):=by
 obtain⟨a,b,ha,hb,rfl⟩:=hn
 have h2:=close2 s
 have h3:=close3 s
 have h4:=close4 s r
 have fb:L2 s b:=hb
 rw[add_mul,mul_assoc,<-_root_.sq,r.mid,mul_add,mul_add,mul_left_comm b (C r.a),mul_left_comm b (C r.b)]
 exact h4.add (h3.lift (h2.times ha s.v) r.w)
  (h4.add (h4.add (h3.times (h2.lift fb s.v) r.w)
   (h3.lift (h3.scale (secondU s fb) r.a) r.w))
   (h3.lift (h3.scale (h2.times fb s.v) r.b) r.w))
theorem lastL{n:F[X]}(hn:L3 s n):L4 r (n*l):=by
 obtain⟨a,b,ha,hb,rfl⟩:=hn
 rw[add_mul,mul_right_comm b s.v l]
 exact(close4 s r).add ((close3 s).lift (secondL s ha) r.w) (lastV s r (secondL s hb))
theorem lastU{n:F[X]}(hn:L3 s n):L4 r (n*s.u):=by
 obtain⟨a,b,ha,hb,rfl⟩:=hn
 rw[add_mul,mul_right_comm b s.v s.u]
 exact(close4 s r).add ((close3 s).lift (secondU s ha) r.w) (lastV s r (secondU s hb))
theorem uDLO{n u:F[X]}(hn:L3 s n)(hu:L3 s u):
 ∃b:F[X],L4 r b/\y*n+u=r.t*n+b:=by
 have h3:=close3 s
 have h4:=close4 s r
 refine⟨_,h4.add (h4.add (h4.add (h4.add
  (h4.scale (lastL s r hn) s.d)
  (h4.scale (lastU s r hn) s.e))
  (h4.scale (lastV s r hn) s.g))
  (h4.scale (h3.times hn r.w) r.c))
  (h3.lift hu r.w),?_⟩
 linear_combination n*s.top+n*r.top
include r in
theorem jump6{n u p e:F[X]}(hn:L3 s n)(hu:L3 s u)
 (nn:n≠0)(en:e≠0)(eq:p*n=e*(y*n+u)):
 ∃i:ℕ,p.natDegree=e.natDegree+4*i/\0 < i:=by
 obtain⟨b,hb,ee⟩:=uDLO s r hn hu
 have tn:r.t≠0:=by intro z;have:=r.dt;rw[z,natDegree_zero] at this;omega
 have dt:(r.t*n).natDegree=4+n.natDegree:=by rw[natDegree_mul tn nn,r.dt]
 have dn:16∣n.natDegree:=uAXO s hn
 have db:8∣b.natDegree:=uBN4 s r hb
 have ne:(r.t*n).natDegree≠b.natDegree:=by omega
 have step:4∣(r.t*n+b).natDegree/\4+n.natDegree<=(r.t*n+b).natDegree:=by
  rcases lt_or_gt_of_ne ne with lt|gt
  ·rw[natDegree_add_eq_right_of_natDegree_lt lt];omega
  rw[natDegree_add_eq_left_of_natDegree_lt gt];omega
 have live:r.t*n+b≠0:=by intro z;rw[z,natDegree_zero] at step;omega
 rw[ee] at eq
 have pn:p≠0:=left_ne_zero_of_mul (eq.symm ▸ mul_ne_zero en live)
 have h:=congrArg Polynomial.natDegree eq
 rw[natDegree_mul pn nn,natDegree_mul en live] at h
 exact⟨(p.natDegree-e.natDegree)/4,by omega,by omega⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 16500000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open ucw Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
private theorem single{x y a r:F[X]}(cp:IsCoprime y x)
 (dy:1600<y.natDegree)(da:a.natDegree<=1600)(k:ℕ)(e:a*x^k+r*y=0):
 a=0/\r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(cp.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact(not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans da)
 have ny:y≠0:=by intro q;rw[q,natDegree_zero] at dy;lia
 rw[z,zero_mul,zero_add] at e
 exact⟨z,(mul_eq_zero.mp e).resolve_right ny⟩
private theorem separate{b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 x y:F[X]}(cp:IsCoprime y x)(dy:1600<y.natDegree)
 (db0:b0.natDegree<=1600)
 (db1:b1.natDegree<=1600)
 (db2:b2.natDegree<=1600)
 (db3:b3.natDegree<=1600)
 (db4:b4.natDegree<=1600)
 (db5:b5.natDegree<=1600)
 (db6:b6.natDegree<=1600)
 (db7:b7.natDegree<=1600)
 (db8:b8.natDegree<=1600)
 (db9:b9.natDegree<=1600)
 (db10:b10.natDegree<=1600)
 (db11:b11.natDegree<=1600)
 (db12:b12.natDegree<=1600)
 (eq:b0*x^12+b1*x^11*y+b2*x^10*y^2+b3*x^9*y^3+b4*x^8*y^4+b5*x^7*y^5+b6*x^6*y^6+b7*x^5*y^7+b8*x^4*y^8+b9*x^3*y^9+b10*x^2*y^10+b11*x*y^11+b12*y^12=0):
 b0=0/\b1=0/\b2=0/\b3=0/\b4=0/\b5=0/\b6=0/\b7=0/\b8=0/\b9=0/\b10=0/\b11=0/\b12=0:=by
 obtain⟨zb0,z⟩:=single (r:=b1*x^11+b2*x^10*y+b3*x^9*y^2+b4*x^8*y^3+b5*x^7*y^4+b6*x^6*y^5+b7*x^5*y^6+b8*x^4*y^7+b9*x^3*y^8+b10*x^2*y^9+b11*x*y^10+b12*y^11) cp dy db0 12 (by linear_combination eq)
 obtain⟨zb1,z⟩:=single (r:=b2*x^10+b3*x^9*y+b4*x^8*y^2+b5*x^7*y^3+b6*x^6*y^4+b7*x^5*y^5+b8*x^4*y^6+b9*x^3*y^7+b10*x^2*y^8+b11*x*y^9+b12*y^10) cp dy db1 11 (by linear_combination z)
 obtain⟨zb2,z⟩:=single (r:=b3*x^9+b4*x^8*y+b5*x^7*y^2+b6*x^6*y^3+b7*x^5*y^4+b8*x^4*y^5+b9*x^3*y^6+b10*x^2*y^7+b11*x*y^8+b12*y^9) cp dy db2 10 (by linear_combination z)
 obtain⟨zb3,z⟩:=single (r:=b4*x^8+b5*x^7*y+b6*x^6*y^2+b7*x^5*y^3+b8*x^4*y^4+b9*x^3*y^5+b10*x^2*y^6+b11*x*y^7+b12*y^8) cp dy db3 9 (by linear_combination z)
 obtain⟨zb4,z⟩:=single (r:=b5*x^7+b6*x^6*y+b7*x^5*y^2+b8*x^4*y^3+b9*x^3*y^4+b10*x^2*y^5+b11*x*y^6+b12*y^7) cp dy db4 8 (by linear_combination z)
 obtain⟨zb5,z⟩:=single (r:=b6*x^6+b7*x^5*y+b8*x^4*y^2+b9*x^3*y^3+b10*x^2*y^4+b11*x*y^5+b12*y^6) cp dy db5 7 (by linear_combination z)
 obtain⟨zb6,z⟩:=single (r:=b7*x^5+b8*x^4*y+b9*x^3*y^2+b10*x^2*y^3+b11*x*y^4+b12*y^5) cp dy db6 6 (by linear_combination z)
 obtain⟨zb7,z⟩:=single (r:=b8*x^4+b9*x^3*y+b10*x^2*y^2+b11*x*y^3+b12*y^4) cp dy db7 5 (by linear_combination z)
 obtain⟨zb8,z⟩:=single (r:=b9*x^3+b10*x^2*y+b11*x*y^2+b12*y^3) cp dy db8 4 (by linear_combination z)
 obtain⟨zb9,z⟩:=single (r:=b10*x^2+b11*x*y+b12*y^2) cp dy db9 3 (by linear_combination z)
 obtain⟨zb10,z⟩:=single (r:=b11*x+b12*y) cp dy db10 2 (by linear_combination z)
 obtain⟨zb11,z⟩:=single (r:=b12) cp dy db11 1 (by linear_combination z)
 exact⟨zb0,zb1,zb2,zb3,zb4,zb5,zb6,zb7,zb8,zb9,zb10,zb11,z⟩
theorem uDc8{A0 A1 A2 A3 A4 A5 A6 B0 B1 B2 B3 B4 B5 B6 a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 x y:F[X]}(cp:IsCoprime y x)(high:1600<max x.natDegree y.natDegree)
 (dA0:A0.natDegree<=800)
 (dA1:A1.natDegree<=800)
 (dA2:A2.natDegree<=800)
 (dA3:A3.natDegree<=800)
 (dA4:A4.natDegree<=800)
 (dA5:A5.natDegree<=800)
 (dA6:A6.natDegree<=800)
 (dB0:B0.natDegree<=800)
 (dB1:B1.natDegree<=800)
 (dB2:B2.natDegree<=800)
 (dB3:B3.natDegree<=800)
 (dB4:B4.natDegree<=800)
 (dB5:B5.natDegree<=800)
 (dB6:B6.natDegree<=800)
 (da0:a0.natDegree<=800)
 (da1:a1.natDegree<=800)
 (da2:a2.natDegree<=800)
 (da3:a3.natDegree<=800)
 (da4:a4.natDegree<=800)
 (da5:a5.natDegree<=800)
 (da6:a6.natDegree<=800)
 (db0:b0.natDegree<=800)
 (db1:b1.natDegree<=800)
 (db2:b2.natDegree<=800)
 (db3:b3.natDegree<=800)
 (db4:b4.natDegree<=800)
 (db5:b5.natDegree<=800)
 (db6:b6.natDegree<=800)
 (eq:sixth A0 A1 A2 A3 A4 A5 A6 x y*sixth b0 b1 b2 b3 b4 b5 b6 x y=sixth B0 B1 B2 B3 B4 B5 B6 x y*sixth a0 a1 a2 a3 a4 a5 a6 x y)(l:F[X]):
 sixth A0 A1 A2 A3 A4 A5 A6 l 1*sixth b0 b1 b2 b3 b4 b5 b6 l 1=sixth B0 B1 B2 B3 B4 B5 B6 l 1*sixth a0 a1 a2 a3 a4 a5 a6 l 1:=by
 unfold sixth at *
 let q0:=(A0*b0)-(B0*a0)
 have h0:q0.natDegree<=1600:=by
  unfold q0
  exact(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db0)) (natDegree_mul_le.trans (Nat.add_le_add dB0 da0)))
 let q1:=(A0*b1+A1*b0)-(B0*a1+B1*a0)
 have h1:q1.natDegree<=1600:=by
  unfold q1
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db1)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db0)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da1)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da0)))))
 let q2:=(A0*b2+A1*b1+A2*b0)-(B0*a2+B1*a1+B2*a0)
 have h2:q2.natDegree<=1600:=by
  unfold q2
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db2)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db1)))) (natDegree_mul_le.trans (Nat.add_le_add dA2 db0)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da2)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da1)))) (natDegree_mul_le.trans (Nat.add_le_add dB2 da0)))))
 let q3:=(A0*b3+A1*b2+A2*b1+A3*b0)-(B0*a3+B1*a2+B2*a1+B3*a0)
 have h3:q3.natDegree<=1600:=by
  unfold q3
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db3)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db2)))) (natDegree_mul_le.trans (Nat.add_le_add dA2 db1)))) (natDegree_mul_le.trans (Nat.add_le_add dA3 db0)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da3)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da2)))) (natDegree_mul_le.trans (Nat.add_le_add dB2 da1)))) (natDegree_mul_le.trans (Nat.add_le_add dB3 da0)))))
 let q4:=(A0*b4+A1*b3+A2*b2+A3*b1+A4*b0)-(B0*a4+B1*a3+B2*a2+B3*a1+B4*a0)
 have h4:q4.natDegree<=1600:=by
  unfold q4
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db4)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db3)))) (natDegree_mul_le.trans (Nat.add_le_add dA2 db2)))) (natDegree_mul_le.trans (Nat.add_le_add dA3 db1)))) (natDegree_mul_le.trans (Nat.add_le_add dA4 db0)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da4)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da3)))) (natDegree_mul_le.trans (Nat.add_le_add dB2 da2)))) (natDegree_mul_le.trans (Nat.add_le_add dB3 da1)))) (natDegree_mul_le.trans (Nat.add_le_add dB4 da0)))))
 let q5:=(A0*b5+A1*b4+A2*b3+A3*b2+A4*b1+A5*b0)-(B0*a5+B1*a4+B2*a3+B3*a2+B4*a1+B5*a0)
 have h5:q5.natDegree<=1600:=by
  unfold q5
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db5)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db4)))) (natDegree_mul_le.trans (Nat.add_le_add dA2 db3)))) (natDegree_mul_le.trans (Nat.add_le_add dA3 db2)))) (natDegree_mul_le.trans (Nat.add_le_add dA4 db1)))) (natDegree_mul_le.trans (Nat.add_le_add dA5 db0)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da5)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da4)))) (natDegree_mul_le.trans (Nat.add_le_add dB2 da3)))) (natDegree_mul_le.trans (Nat.add_le_add dB3 da2)))) (natDegree_mul_le.trans (Nat.add_le_add dB4 da1)))) (natDegree_mul_le.trans (Nat.add_le_add dB5 da0)))))
 let q6:=(A0*b6+A1*b5+A2*b4+A3*b3+A4*b2+A5*b1+A6*b0)-(B0*a6+B1*a5+B2*a4+B3*a3+B4*a2+B5*a1+B6*a0)
 have h6:q6.natDegree<=1600:=by
  unfold q6
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA0 db6)) (natDegree_mul_le.trans (Nat.add_le_add dA1 db5)))) (natDegree_mul_le.trans (Nat.add_le_add dA2 db4)))) (natDegree_mul_le.trans (Nat.add_le_add dA3 db3)))) (natDegree_mul_le.trans (Nat.add_le_add dA4 db2)))) (natDegree_mul_le.trans (Nat.add_le_add dA5 db1)))) (natDegree_mul_le.trans (Nat.add_le_add dA6 db0)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB0 da6)) (natDegree_mul_le.trans (Nat.add_le_add dB1 da5)))) (natDegree_mul_le.trans (Nat.add_le_add dB2 da4)))) (natDegree_mul_le.trans (Nat.add_le_add dB3 da3)))) (natDegree_mul_le.trans (Nat.add_le_add dB4 da2)))) (natDegree_mul_le.trans (Nat.add_le_add dB5 da1)))) (natDegree_mul_le.trans (Nat.add_le_add dB6 da0)))))
 let q7:=(A1*b6+A2*b5+A3*b4+A4*b3+A5*b2+A6*b1)-(B1*a6+B2*a5+B3*a4+B4*a3+B5*a2+B6*a1)
 have h7:q7.natDegree<=1600:=by
  unfold q7
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA1 db6)) (natDegree_mul_le.trans (Nat.add_le_add dA2 db5)))) (natDegree_mul_le.trans (Nat.add_le_add dA3 db4)))) (natDegree_mul_le.trans (Nat.add_le_add dA4 db3)))) (natDegree_mul_le.trans (Nat.add_le_add dA5 db2)))) (natDegree_mul_le.trans (Nat.add_le_add dA6 db1)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB1 da6)) (natDegree_mul_le.trans (Nat.add_le_add dB2 da5)))) (natDegree_mul_le.trans (Nat.add_le_add dB3 da4)))) (natDegree_mul_le.trans (Nat.add_le_add dB4 da3)))) (natDegree_mul_le.trans (Nat.add_le_add dB5 da2)))) (natDegree_mul_le.trans (Nat.add_le_add dB6 da1)))))
 let q8:=(A2*b6+A3*b5+A4*b4+A5*b3+A6*b2)-(B2*a6+B3*a5+B4*a4+B5*a3+B6*a2)
 have h8:q8.natDegree<=1600:=by
  unfold q8
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA2 db6)) (natDegree_mul_le.trans (Nat.add_le_add dA3 db5)))) (natDegree_mul_le.trans (Nat.add_le_add dA4 db4)))) (natDegree_mul_le.trans (Nat.add_le_add dA5 db3)))) (natDegree_mul_le.trans (Nat.add_le_add dA6 db2)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB2 da6)) (natDegree_mul_le.trans (Nat.add_le_add dB3 da5)))) (natDegree_mul_le.trans (Nat.add_le_add dB4 da4)))) (natDegree_mul_le.trans (Nat.add_le_add dB5 da3)))) (natDegree_mul_le.trans (Nat.add_le_add dB6 da2)))))
 let q9:=(A3*b6+A4*b5+A5*b4+A6*b3)-(B3*a6+B4*a5+B5*a4+B6*a3)
 have h9:q9.natDegree<=1600:=by
  unfold q9
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA3 db6)) (natDegree_mul_le.trans (Nat.add_le_add dA4 db5)))) (natDegree_mul_le.trans (Nat.add_le_add dA5 db4)))) (natDegree_mul_le.trans (Nat.add_le_add dA6 db3)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB3 da6)) (natDegree_mul_le.trans (Nat.add_le_add dB4 da5)))) (natDegree_mul_le.trans (Nat.add_le_add dB5 da4)))) (natDegree_mul_le.trans (Nat.add_le_add dB6 da3)))))
 let q10:=(A4*b6+A5*b5+A6*b4)-(B4*a6+B5*a5+B6*a4)
 have h10:q10.natDegree<=1600:=by
  unfold q10
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA4 db6)) (natDegree_mul_le.trans (Nat.add_le_add dA5 db5)))) (natDegree_mul_le.trans (Nat.add_le_add dA6 db4)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB4 da6)) (natDegree_mul_le.trans (Nat.add_le_add dB5 da5)))) (natDegree_mul_le.trans (Nat.add_le_add dB6 da4)))))
 let q11:=(A5*b6+A6*b5)-(B5*a6+B6*a5)
 have h11:q11.natDegree<=1600:=by
  unfold q11
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA5 db6)) (natDegree_mul_le.trans (Nat.add_le_add dA6 db5)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB5 da6)) (natDegree_mul_le.trans (Nat.add_le_add dB6 da5)))))
 let q12:=(A6*b6)-(B6*a6)
 have h12:q12.natDegree<=1600:=by
  unfold q12
  exact(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA6 db6)) (natDegree_mul_le.trans (Nat.add_le_add dB6 da6)))
 have z:q0=0/\q1=0/\q2=0/\q3=0/\q4=0/\q5=0/\q6=0/\q7=0/\q8=0/\q9=0/\q10=0/\q11=0/\q12=0:=by
  rcases lt_max_iff.mp high with u|u
  ·obtain⟨z12,z11,z10,z9,z8,z7,z6,z5,z4,z3,z2,z1,z0⟩:=separate cp.symm u h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0 (by
    unfold q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12
    linear_combination eq)
   exact⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12⟩
  apply separate cp u h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  unfold q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12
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
 unfold q10 at z10
 unfold q11 at z11
 unfold q12 at z12
 linear_combination l^12*z0+l^11*z1+l^10*z2+l^9*z3+l^8*z4+l^7*z5+l^6*z6+l^5*z7+l^4*z8+l^3*z9+l^2*z10+l*z11+z12
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 16500000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open ucw Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open uoI
private theorem pickIndex{a0 a1 a2 a3 a4 a5 a6 l:F[X]}(live:sixth a0 a1 a2 a3 a4 a5 a6 l 1≠0):
 ∃i:ℕ,sixth (residue 128 i a0) (residue 128 i a1) (residue 128 i a2) (residue 128 i a3) (residue 128 i a4) (residue 128 i a5) (residue 128 i a6) l 1≠0:=by
 by_contra! h
 apply live
 have eq:=Finset.sum_eq_zero (s:=Finset.range 128) (fun i _=>h i)
 unfold sixth at eq ⊢
 simp only[Finset.sum_add_distrib,<-Finset.sum_mul,uBDj] at eq
 exact eq
private theorem project{A0 A1 A2 A3 A4 A5 A6 a0 a1 a2 a3 a4 a5 a6:F[X]}{i:ℕ}(p e:F[X])
 (ea0:residue 128 i A0=Polynomial.X^i*a0^128)
 (ea1:residue 128 i A1=Polynomial.X^i*a1^128)
 (ea2:residue 128 i A2=Polynomial.X^i*a2^128)
 (ea3:residue 128 i A3=Polynomial.X^i*a3^128)
 (ea4:residue 128 i A4=Polynomial.X^i*a4^128)
 (ea5:residue 128 i A5=Polynomial.X^i*a5^128)
 (ea6:residue 128 i A6=Polynomial.X^i*a6^128):
 residue 128 i (sixth A0 A1 A2 A3 A4 A5 A6 (p^128) (e^128))=
  Polynomial.X^i*sixth (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) (a5^128) (a6^128) (p^128) (e^128):=by
 have t2 (u:F[X]):(u^128)^2=(u^2)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have t3 (u:F[X]):(u^128)^3=(u^3)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have t4 (u:F[X]):(u^128)^4=(u^4)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have t5 (u:F[X]):(u^128)^5=(u^5)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have t6 (u:F[X]):(u^128)^6=(u^6)^128:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 unfold sixth
 rw[residue_add,residue_add,residue_add,residue_add,residue_add,residue_add,t2 p,t2 e,t3 p,t3 e,t4 p,t4 e,t5 p,t5 e,t6 p,t6 e,upO,upO,upO,upO,upO,upO,upO,upO,upO,upO,upO,upO,ea0,ea1,ea2,ea3,ea4,ea5,ea6]
 ring
theorem uDAT[PerfectRing F 2](η:BF64 →+* F){A0 A1 A2 A3 A4 A5 A6 B0 B1 B2 B3 B4 B5 B6 p e:F[X]}
 (en:e≠0)(cp:IsCoprime (e^128) (p^128))
 (top:1600<max (p^128).natDegree (e^128).natDegree)
 (dA0:A0.natDegree<=800)
 (dA1:A1.natDegree<=800)
 (dA2:A2.natDegree<=800)
 (dA3:A3.natDegree<=800)
 (dA4:A4.natDegree<=800)
 (dA5:A5.natDegree<=800)
 (dA6:A6.natDegree<=800)
 (dB0:B0.natDegree<=800)
 (dB1:B1.natDegree<=800)
 (dB2:B2.natDegree<=800)
 (dB3:B3.natDegree<=800)
 (dB4:B4.natDegree<=800)
 (dB5:B5.natDegree<=800)
 (dB6:B6.natDegree<=800)
 (live:sixth A0 A1 A2 A3 A4 A5 A6 (linear η low5) 1≠0)
 (eq:sixth A0 A1 A2 A3 A4 A5 A6 (p^128) (e^128)*(linear η top52)^128+
  sixth B0 B1 B2 B3 B4 B5 B6 (p^128) (e^128)=0)
 (mix:p*sixth A0 A1 A2 A3 A4 A5 A6 (linear η low5) 1=e*(linear η base52*sixth A0 A1 A2 A3 A4 A5 A6 (linear η low5) 1+
  sixth B0 B1 B2 B3 B4 B5 B6 (linear η low5) 1)):
 ∃i:ℕ,p.natDegree=e.natDegree+4*i/\0 < i:=by
 let l:=linear η low5
 let y:=linear η base52
 let h:=linear η top52
 obtain⟨i,hi⟩:=pickIndex live
 obtain⟨a0,ea0,da0⟩:=uoY i A0
 obtain⟨a1,ea1,da1⟩:=uoY i A1
 obtain⟨a2,ea2,da2⟩:=uoY i A2
 obtain⟨a3,ea3,da3⟩:=uoY i A3
 obtain⟨a4,ea4,da4⟩:=uoY i A4
 obtain⟨a5,ea5,da5⟩:=uoY i A5
 obtain⟨a6,ea6,da6⟩:=uoY i A6
 obtain⟨b0,eb0,db0⟩:=uoY i B0
 obtain⟨b1,eb1,db1⟩:=uoY i B1
 obtain⟨b2,eb2,db2⟩:=uoY i B2
 obtain⟨b3,eb3,db3⟩:=uoY i B3
 obtain⟨b4,eb4,db4⟩:=uoY i B4
 obtain⟨b5,eb5,db5⟩:=uoY i B5
 obtain⟨b6,eb6,db6⟩:=uoY i B6
 let M:=sixth (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) (a5^128) (a6^128)
 let T:=sixth (b0^128) (b1^128) (b2^128) (b3^128) (b4^128) (b5^128) (b6^128)
 have mn:M l 1≠0:=by
  rw[ea0,ea1,ea2,ea3,ea4,ea5,ea6] at hi
  intro hz
  apply hi
  unfold M sixth at hz
  unfold sixth
  unfold l at hz
  linear_combination Polynomial.X^i*hz
 have up:M (p^128) (e^128)*h^128+T (p^128) (e^128)=0:=by
  have q:=congrArg (residue 128 i) eq
  have rz:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,upO,project _ _ ea0 ea1 ea2 ea3 ea4 ea5 ea6,project _ _ eb0 eb1 eb2 eb3 eb4 eb5 eb6,
    rz,mul_assoc,<-mul_add] at q
  exact(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
 have pe:sixth A0 A1 A2 A3 A4 A5 A6 l 1*T l 1=sixth B0 B1 B2 B3 B4 B5 B6 l 1*M l 1:=by
  unfold M T
  apply uDc8 cp top dA0 dA1 dA2 dA3 dA4 dA5 dA6 dB0 dB1 dB2 dB3 dB4 dB5 dB6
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
  unfold M T h at up
  linear_combination sixth A0 A1 A2 A3 A4 A5 A6 (p^128) (e^128)*up-
    sixth (a0^128) (a1^128) (a2^128) (a3^128) (a4^128) (a5^128) (a6^128) (p^128) (e^128)*eq
 have link:p*M l 1=e*(y*M l 1+T l 1):=by
  apply mul_left_cancel₀ live
  change sixth A0 A1 A2 A3 A4 A5 A6 l 1*_=sixth A0 A1 A2 A3 A4 A5 A6 l 1*_
  unfold l at pe ⊢
  unfold y
  linear_combination M (linear η low5) 1*mix-e*pe
 exact jump6 (basis η) (tail η) (sixthLayer (basis η) ⟨a0,rfl⟩ ⟨a1,rfl⟩ ⟨a2,rfl⟩ ⟨a3,rfl⟩ ⟨a4,rfl⟩ ⟨a5,rfl⟩ ⟨a6,rfl⟩)
  (sixthLayer (basis η) ⟨b0,rfl⟩ ⟨b1,rfl⟩ ⟨b2,rfl⟩ ⟨b3,rfl⟩ ⟨b4,rfl⟩ ⟨b5,rfl⟩ ⟨b6,rfl⟩) mn en link
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 11500000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open ucw Polynomial ukN R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private theorem trans6(a b c d g h i l x z:F[X]):
 sixth a b c d g h i (l*z+x) z=
 sixth a b (a*l^2+b*l+c) d (a*l^4+d*l+g) (b*l^4+d*l^2+h)
   (sixth a b c d g h i l 1) x z:=by
 have sq:(l*z+x)^2=(l*z)^2+x^2:=CharTwo.add_sq _ _
 have qq:(l*z+x)^4=(l*z)^4+x^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,sq,CharTwo.add_sq,pow_mul,pow_mul]
 unfold sixth
 rw[show (l*z+x)^6=(l*z+x)^4*(l*z+x)^2 by rw[<-pow_add],
   pow_succ (l*z+x) 4,qq,pow_succ (l*z+x) 2,sq]
 ring
private theorem back6(a b c d g h i l:F[X]):
 sixth a b (a*l^2+b*l+c) d (a*l^4+d*l+g) (b*l^4+d*l^2+h)
   (sixth a b c d g h i l 1) l 1=i:=by
 have s:=trans6 a b c d g h i l l 1
 rw[mul_one,CharTwo.add_self_eq_zero] at s
 simpa only [sixth,zero_pow (by decide:(6:ℕ)≠0),zero_pow (by decide:(5:ℕ)≠0),
  zero_pow (by decide:(4:ℕ)≠0),zero_pow (by decide:(3:ℕ)≠0),
  zero_pow (by decide:(2:ℕ)≠0),mul_zero,zero_mul,zero_add,one_pow,mul_one] using s.symm
private theorem along6(a b c d g h i u v w r t m j x z y:F[X]):
 sixth (y*a+u) (y*b+v) (y*c+w) (y*d+r) (y*g+t) (y*h+m) (y*i+j) x z=
 y*sixth a b c d g h i x z+sixth u v w r t m j x z:=by
 unfold sixth
 ring
private theorem dims6{a b c d g h i l:F[X]}(dl:l.natDegree=64)
 (da:a.natDegree<=286)(db:b.natDegree<=286)(dc:c.natDegree<=286)
 (dd:d.natDegree<=286)(dg:g.natDegree<=286)(dh:h.natDegree<=286)
 (di:i.natDegree<=286):
 a.natDegree<=670/\b.natDegree<=670/\(a*l^2+b*l+c).natDegree<=670/\d.natDegree<=670 /\
 (a*l^4+d*l+g).natDegree<=670/\(b*l^4+d*l^2+h).natDegree<=670 /\
 (sixth a b c d g h i l 1).natDegree<=670:=by
 have dl2:(l^2).natDegree=128:=by rw[natDegree_pow,dl]
 have dl3:(l^3).natDegree=192:=by rw[natDegree_pow,dl]
 have dl4:(l^4).natDegree=256:=by rw[natDegree_pow,dl]
 have dl5:(l^5).natDegree=320:=by rw[natDegree_pow,dl]
 have dl6:(l^6).natDegree=384:=by rw[natDegree_pow,dl]
 refine⟨by omega,by omega,?_,by omega,?_,?_,?_⟩
 ·refine(natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega))
  all_goals apply natDegree_mul_le.trans;omega
 ·refine(natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega))
  all_goals apply natDegree_mul_le.trans;omega
 ·refine(natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega))
  all_goals apply natDegree_mul_le.trans;omega
 simp only[sixth,one_pow,mul_one]
 apply(natDegree_add_le _ _).trans
 refine max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)) ?_)) (by omega)
 all_goals apply natDegree_mul_le.trans;omega
theorem uBPW[PerfectRing F 2](η:BF64 →+* F)
 {a b c d g h i u v w r t m j p e:F[X]}
 (en:e≠0)(cp:IsCoprime (e^128) (p^128))
 (top:1600<max (p^128).natDegree (e^128).natDegree)
 (da:a.natDegree<=286)(db:b.natDegree<=286)(dc:c.natDegree<=286)
 (dd:d.natDegree<=286)(dg:g.natDegree<=286)(dh:h.natDegree<=286)
 (di:i.natDegree<=286)
 (du:u.natDegree<=286)(dv:v.natDegree<=286)(dw:w.natDegree<=286)
 (dr:r.natDegree<=286)(dt:t.natDegree<=286)(dm:m.natDegree<=286)
 (dj:j.natDegree<=286)
 (live:i≠0)
 (eq:linear η high5*sixth a b c d g h i (linear η low5*e^128+p^128) (e^128)+
  sixth u v w r t m j (linear η low5*e^128+p^128) (e^128)=0)
 (mix:p*i=e*j):∃k:ℕ,p.natDegree=e.natDegree+4*k/\0 < k:=by
 let y:=linear η base52
 let s:=basis η
 have d1:=dims6 s.dl da db dc dd dg dh di
 have d2:=dims6 s.dl du dv dw dr dt dm dj
 have bound {a b:F[X]}(ha:a.natDegree<=670)(hb:b.natDegree<=670):
   (y*a+b).natDegree<=800:=by
  have dy:y.natDegree=64:=udv η base52 6 (by decide) (by decide+kernel)
  exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 apply uDAT η en cp top
   (d1.1.trans (by decide))
   (d1.2.1.trans (by decide))
   (d1.2.2.1.trans (by decide))
   (d1.2.2.2.1.trans (by decide))
   (d1.2.2.2.2.1.trans (by decide))
   (d1.2.2.2.2.2.1.trans (by decide))
   (d1.2.2.2.2.2.2.trans (by decide))
   (bound d1.1 d2.1)
   (bound d1.2.1 d2.2.1)
   (bound d1.2.2.1 d2.2.2.1)
   (bound d1.2.2.2.1 d2.2.2.2.1)
   (bound d1.2.2.2.2.1 d2.2.2.2.2.1)
   (bound d1.2.2.2.2.2.1 d2.2.2.2.2.2.1)
   (bound d1.2.2.2.2.2.2 d2.2.2.2.2.2.2)
 ·rwa[back6]
 ·rw[ukN.split η,trans6,trans6 u v w r t m j] at eq
  rw[along6]
  unfold y
  linear_combination eq
 rw[along6,back6,back6]
 unfold y
 rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 exact mix
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 7200000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial R67
noncomputable section
variable {F:Type} [Field F]
private def band(d s n:ℕ)(x:F[X]):Prop:=
 x=0 \/ ∃i c:ℕ,i<=n/\c<=286/\x.natDegree=d+i*s+c
private theorem top{d s n:ℕ}(hs:286<s){a b:F[X]}
 (ha:a=0\/∃c:ℕ,c<=286/\a.natDegree=d+(n+1)*s+c)
 (hb:band d s n b):band d s (n+1) (a+b):=by
 rcases ha with eq|⟨c,hc,ea⟩
 ·rw[eq,zero_add]
  rcases hb with h|⟨i,v,hi,hv,eb⟩
  ·exact .inl h
  exact .inr ⟨i,v,by omega,hv,eb⟩
 have lt:b.natDegree<a.natDegree:=by
  rw[ea,Nat.succ_mul]
  rcases hb with h|⟨i,v,hi,hv,eb⟩
  ·rw[h,natDegree_zero];omega
  have:=Nat.mul_le_mul_right s hi
  omega
 exact .inr ⟨n+1,c,le_rfl,hc,(natDegree_add_eq_left_of_natDegree_lt lt).trans ea⟩
private theorem sizes6{a b c d g h i u v:F[X]}{s:ℕ}(hs:286<s)(un:u≠0)(vn:v≠0)
 (du:u.natDegree=v.natDegree+s)
 (da:a.natDegree<=286)(db:b.natDegree<=286)(dc:c.natDegree<=286)
 (dd:d.natDegree<=286)(dg:g.natDegree<=286)(dh:h.natDegree<=286)
 (di:i.natDegree<=286):
 band (6*v.natDegree) s 6 (sixth a b c d g h i u v):=by
 unfold sixth
 rw[add_assoc,add_assoc,add_assoc,add_assoc,add_assoc]
 apply top (n:=5) hs
 ·by_cases z:a=0
  ·left;rw[z,zero_mul]
  right;refine⟨_,da,?_⟩
  rw[natDegree_mul z (pow_ne_zero _ un),natDegree_pow];lia
 apply top (n:=4) hs
 ·by_cases z:b=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine⟨_,db,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) vn,natDegree_mul z (pow_ne_zero _ un),natDegree_pow];lia
 apply top (n:=3) hs
 ·by_cases z:c=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine⟨_,dc,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) (pow_ne_zero _ vn),natDegree_mul z (pow_ne_zero _ un),natDegree_pow,natDegree_pow];lia
 apply top (n:=2) hs
 ·by_cases z:d=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine⟨_,dd,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) (pow_ne_zero _ vn),natDegree_mul z (pow_ne_zero _ un),natDegree_pow,natDegree_pow];lia
 apply top (n:=1) hs
 ·by_cases z:g=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine⟨_,dg,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) (pow_ne_zero _ vn),natDegree_mul z (pow_ne_zero _ un),natDegree_pow,natDegree_pow];lia
 apply top (n:=0) hs
 ·by_cases z:h=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine⟨_,dh,?_⟩
  rw[natDegree_mul (mul_ne_zero z un) (pow_ne_zero _ vn),natDegree_mul z un,natDegree_pow];lia
 by_cases z:i=0
 ·left;rw[z,zero_mul]
 right;refine⟨0,_,le_rfl,di,?_⟩
 rw[natDegree_mul z (pow_ne_zero _ vn),natDegree_pow];lia
private theorem clash6{i m n d a b:ℕ}(hi:1<=i)(ui:i<=6)(hm:m<=6)(hn:n<=6)
 (ha:a<=286)(hb:b<=286)
 (eq:16384+(d+m*(512*i)+a)=d+n*(512*i)+b):False:=by
 interval_cases i<;>lia
theorem avoid6{a b c d g h i A B C D E F₁ G u v H:F[X]}
 (un:u≠0)(vn:v≠0)(cp:IsCoprime u v)(dh0:H.natDegree=16384)
 (du:u.natDegree<=3392)(big:286<u.natDegree)
 (da:a.natDegree<=286)(db:b.natDegree<=286)(dc:c.natDegree<=286)
 (dd:d.natDegree<=286)(dg:g.natDegree<=286)(dh:h.natDegree<=286)
 (di:i.natDegree<=286)
 (dA:A.natDegree<=286)(dB:B.natDegree<=286)(dC:C.natDegree<=286)
 (dD:D.natDegree<=286)(dE:E.natDegree<=286)(dF₁:F₁.natDegree<=286)
 (dG:G.natDegree<=286)
 (live:i≠0)
 (eq:H*sixth a b c d g h i u v+sixth A B C D E F₁ G u v=0)
 (jump:∃k:ℕ,u.natDegree=v.natDegree+512*k/\0 < k):False:=by
 obtain⟨k,dk,pos⟩:=jump
 have hz:H≠0:=by intro z;rw[z,natDegree_zero] at dh0;omega
 have nn:sixth a b c d g h i u v≠0:=by
  intro z
  unfold sixth at z
  have dvd:u∣i:=(cp.pow_right (n:=6)).dvd_of_dvd_mul_right
   ⟨-(a*u^5+b*u^4*v+c*u^3*v^2+d*u^2*v^3+g*u*v^4+h*v^5),by linear_combination z⟩
  exact(not_le.mpr big) ((natDegree_le_of_dvd dvd live).trans di)
 have zz:sixth A B C D E F₁ G u v≠0:=by
  intro z
  rw[z,add_zero] at eq
  exact mul_ne_zero hz nn eq
 obtain⟨m,aa,hm,ha,ta⟩:=(sizes6 (by omega:286<512*k) un vn dk da db dc dd dg dh di).resolve_left nn
 obtain⟨n,bb,hn,hb,tb⟩:=(sizes6 (by omega:286<512*k) un vn dk dA dB dC dD dE dF₁ dG).resolve_left zz
 have rel:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left eq)
 rw[natDegree_mul hz nn,natDegree_neg,dh0,ta,tb] at rel
 exact clash6 pos (by omega) hm hn ha hb rel
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 7200000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial R67 ucw ukN
noncomputable section
variable {F:Type} [Field F]
private theorem gap68{h x y:F[X]}(dh:h.natDegree=16384)(dy:y.natDegree<=16383)
 (eq:h*x+y=0):x=0/\y=0:=by
 have zx:x=0:=by
  by_contra nz
  have nh:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  have el:h*x= -y:=eq_neg_of_add_eq_zero_left eq
  have dd:=natDegree_mul nh nz
  rw[el,natDegree_neg] at dd
  omega
 exact⟨zx,by simpa[zx] using eq⟩
def fifth(a b c d g h u v:F[X]):F[X]:=a*u^5+b*u^4*v+c*u^3*v^2+d*u^2*v^3+g*u*v^4+h*v^5
private theorem uAli{a b c d g u v:F[X]}(un:u≠0)(cp:IsCoprime u v)
 (du:297<u.natDegree)
 (db:b.natDegree<=286)(dc:c.natDegree<=286)(dd:d.natDegree<=286)
 (dg:g.natDegree<=286)
 (eq:fourth a b c d g u v=0):a=0/\b=0/\c=0/\d=0/\g=0:=by
 unfold fourth at eq
 have div:u∣g:=(cp.pow_right (n:=4)).dvd_of_dvd_mul_right
  ⟨-(a*u^3+b*u^2*v+c*u*v^2+d*v^3),by linear_combination eq⟩
 have last:g=0:=by
  by_contra nz
  exact(not_le.mpr du) ((natDegree_le_of_dvd div nz).trans (by omega))
 have e:cube a b c d u v=0:=by
  apply mul_right_cancel₀ un
  unfold cube
  rw[last] at eq
  linear_combination eq
 obtain⟨za,zb,zc,zd⟩:=uABy un cp du (by omega) (by omega) (by omega) e
 exact⟨za,zb,zc,zd,last⟩
private theorem uBFr{a b c d g h u v:F[X]}(un:u≠0)(cp:IsCoprime u v)
 (du:297<u.natDegree)
 (db:b.natDegree<=286)(dc:c.natDegree<=286)(dd:d.natDegree<=286)
 (dg:g.natDegree<=286)(dh:h.natDegree<=286)
 (eq:fifth a b c d g h u v=0):a=0/\b=0/\c=0/\d=0/\g=0/\h=0:=by
 unfold fifth at eq
 have div:u∣h:=(cp.pow_right (n:=5)).dvd_of_dvd_mul_right
  ⟨-(a*u^4+b*u^3*v+c*u^2*v^2+d*u*v^3+g*v^4),by linear_combination eq⟩
 have last:h=0:=by
  by_contra nz
  exact(not_le.mpr du) ((natDegree_le_of_dvd div nz).trans (by omega))
 have e:fourth a b c d g u v=0:=by
  apply mul_right_cancel₀ un
  unfold fourth
  rw[last] at eq
  linear_combination eq
 obtain⟨za,zb,zc,zd,zg⟩:=uAli un cp du db dc dd dg e
 exact⟨za,zb,zc,zd,zg,last⟩
theorem pair4{a b c d g A B C D E u v H:F[X]}
 (un:u≠0)(cp:IsCoprime u v)(dh0:H.natDegree=16384)
 (du:u.natDegree<=3392)(big:297<u.natDegree)(dv:v.natDegree<=3392)
 (da:a.natDegree<=286)(db:b.natDegree<=286)(dc:c.natDegree<=286)
 (dd:d.natDegree<=286)(dg:g.natDegree<=286)
 (dA:A.natDegree<=286)(dB:B.natDegree<=286)(dC:C.natDegree<=286)
 (dD:D.natDegree<=286)(dE:E.natDegree<=286)
 (eq:H*fourth a b c d g u v+fourth A B C D E u v=0):
 a=0/\b=0/\c=0/\d=0/\g=0/\A=0/\B=0/\C=0/\D=0/\E=0:=by
 have cap:(fourth A B C D E u v).natDegree<=16383:=by
  unfold fourth
  refine((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_))
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow]
   omega
  ·apply natDegree_mul_le.trans
   have d0:(B*u^3).natDegree<=B.natDegree+(u^3).natDegree:=natDegree_mul_le
   rw[natDegree_pow] at d0
   omega
  ·apply natDegree_mul_le.trans
   have d0:(C*u^2).natDegree<=C.natDegree+(u^2).natDegree:=natDegree_mul_le
   rw[natDegree_pow] at d0
   rw[natDegree_pow]
   omega
  ·apply natDegree_mul_le.trans
   have d0:(D*u).natDegree<=D.natDegree+(u).natDegree:=natDegree_mul_le
   rw[natDegree_pow]
   omega
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow]
   omega
 obtain⟨za0,zb0⟩:=gap68 dh0 cap eq
 obtain⟨za,zb,zc,zd,zg⟩:=uAli un cp big db dc dd dg za0
 obtain⟨zA,zB,zC,zD,zE⟩:=uAli un cp big dB dC dD dE zb0
 exact⟨za,zb,zc,zd,zg,zA,zB,zC,zD,zE⟩
theorem pair5{a b c d g h A B C D E F₁ u v H:F[X]}
 (un:u≠0)(cp:IsCoprime u v)(dh0:H.natDegree=16384)
 (du:u.natDegree<=2816)(big:297<u.natDegree)(dv:v.natDegree<=2816)
 (da:a.natDegree<=286)(db:b.natDegree<=286)(dc:c.natDegree<=286)
 (dd:d.natDegree<=286)(dg:g.natDegree<=286)(dh:h.natDegree<=286)
 (dA:A.natDegree<=286)(dB:B.natDegree<=286)(dC:C.natDegree<=286)
 (dD:D.natDegree<=286)(dE:E.natDegree<=286)(dF₁:F₁.natDegree<=286)
 (eq:H*fifth a b c d g h u v+fifth A B C D E F₁ u v=0):
 a=0/\b=0/\c=0/\d=0/\g=0/\h=0/\A=0/\B=0/\C=0/\D=0/\E=0/\F₁=0:=by
 have cap:(fifth A B C D E F₁ u v).natDegree<=16383:=by
  unfold fifth
  refine((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)) ?_))
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow]
   omega
  ·apply natDegree_mul_le.trans
   have d0:(B*u^4).natDegree<=B.natDegree+(u^4).natDegree:=natDegree_mul_le
   rw[natDegree_pow] at d0
   omega
  ·apply natDegree_mul_le.trans
   have d0:(C*u^3).natDegree<=C.natDegree+(u^3).natDegree:=natDegree_mul_le
   rw[natDegree_pow] at d0
   rw[natDegree_pow]
   omega
  ·apply natDegree_mul_le.trans
   have d0:(D*u^2).natDegree<=D.natDegree+(u^2).natDegree:=natDegree_mul_le
   rw[natDegree_pow] at d0
   rw[natDegree_pow]
   omega
  ·apply natDegree_mul_le.trans
   have d0:(E*u).natDegree<=E.natDegree+(u).natDegree:=natDegree_mul_le
   rw[natDegree_pow]
   omega
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow]
   omega
 obtain⟨za0,zb0⟩:=gap68 dh0 cap eq
 obtain⟨za,zb,zc,zd,zg,zh⟩:=uBFr un cp big db dc dd dg dh za0
 obtain⟨zA,zB,zC,zD,zE,zF₁⟩:=uBFr un cp big dB dC dD dE dF₁ zb0
 exact⟨za,zb,zc,zd,zg,zh,zA,zB,zC,zD,zE,zF₁⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 7200000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.Q68
open Polynomial R67 ucw ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
theorem uCb6[PerfectRing F 2](η:BF64 →+* F){S:Source F}
 {p b c d g h i B C D E F₁ G:F[X]}(f:Frame S 128 16384 (linear η high5) (linear η low5) p)
 (lo:3264<=S.U.natDegree)(hi:S.U.natDegree<=3392)
 (db:b.natDegree<=286)(dc:c.natDegree<=286)(dd:d.natDegree<=286)
 (dg:g.natDegree<=286)(dh:h.natDegree<=286)(di:i.natDegree<=286)
 (dB:B.natDegree<=286)(dC:C.natDegree<=286)(dD:D.natDegree<=286)
 (dE:E.natDegree<=286)(dF₁:F₁.natDegree<=286)(dG:G.natDegree<=286)
 (eq:linear η high5*fifth b c d g h i S.U (S.e^S.ℓ)+fifth B C D E F₁ G S.U (S.e^S.ℓ)=0)
 (mix:p*i=S.e*G):
 b=0/\c=0/\d=0/\g=0/\h=0/\i=0/\B=0/\C=0/\D=0/\E=0/\F₁=0/\G=0:=by
 let H:=linear η high5
 let u:=S.U
 let v:=S.e^S.ℓ
 have vn:v≠0:=pow_ne_zero _ f.en
 have dv:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have tt:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have dh0:H.natDegree=16384:=udv η high5 14 uhw.1 uhw.2
 change H*fifth b c d g h i u v+fifth B C D E F₁ G u v=0 at eq
 by_cases z:i=0
 ·have zG:G=0:=by rw[z,mul_zero] at mix;exact(mul_eq_zero.mp mix.symm).resolve_left f.en
  have rel:H*fourth b c d g h u v+fourth B C D E F₁ u v=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold fifth at eq
   unfold fourth
   rw[z,zG] at eq
   linear_combination eq
  obtain⟨zb,zc,zd,zg,zh,zB,zC,zD,zE,zF₁⟩:=pair4 (v:=v) f.un f.redU dh0 hi (by omega) (by omega)
    db dc dd dg dh dB dC dD dE dF₁ rel
  exact⟨zb,zc,zd,zg,zh,z,zB,zC,zD,zE,zF₁,zG⟩
 exfalso
 have cp:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:1600<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 have eq6:H*sixth 0 b c d g h i u v+sixth 0 B C D E F₁ G u v=0:=by
  unfold fifth at eq
  unfold sixth
  linear_combination v*eq
 have tr:linear η high5*sixth 0 b c d g h i (linear η low5*S.e^128+p^128) (S.e^128)+
   sixth 0 B C D E F₁ G (linear η low5*S.e^128+p^128) (S.e^128)=0:=by
  unfold u v at eq6
  rwa[f.eu,f.len] at eq6
 obtain⟨k,dk,pos⟩:=uBPW η f.en cp top (by simp) db dc dd dg dh di (by simp) dB dC dD dE dF₁ dG z tr mix
 exact avoid6 (v:=v) f.un vn f.redU dh0 (by omega) (by omega) (by simp) db dc dd dg dh di (by simp) dB dC dD dE dF₁ dG
  z eq6 ⟨k,by omega,pos⟩
theorem uCb7[PerfectRing F 2](η:BF64 →+* F){S:Source F}
 {p a b c d g h i A B C D E F₁ G:F[X]}(f:Frame S 128 16384 (linear η high5) (linear η low5) p)
 (lo:2688<=S.U.natDegree)(hi:S.U.natDegree<=2816)
 (da:a.natDegree<=286)(db:b.natDegree<=286)(dc:c.natDegree<=286)
 (dd:d.natDegree<=286)(dg:g.natDegree<=286)(dh:h.natDegree<=286)
 (di:i.natDegree<=286)
 (dA:A.natDegree<=286)(dB:B.natDegree<=286)(dC:C.natDegree<=286)
 (dD:D.natDegree<=286)(dE:E.natDegree<=286)(dF₁:F₁.natDegree<=286)
 (dG:G.natDegree<=286)
 (eq:linear η high5*sixth a b c d g h i S.U (S.e^S.ℓ)+sixth A B C D E F₁ G S.U (S.e^S.ℓ)=0)
 (mix:p*i=S.e*G):
 a=0/\b=0/\c=0/\d=0/\g=0/\h=0/\i=0/\A=0/\B=0/\C=0/\D=0/\E=0/\F₁=0/\G=0:=by
 let H:=linear η high5
 let u:=S.U
 let v:=S.e^S.ℓ
 have vn:v≠0:=pow_ne_zero _ f.en
 have dv:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have tt:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have dh0:H.natDegree=16384:=udv η high5 14 uhw.1 uhw.2
 change H*sixth a b c d g h i u v+sixth A B C D E F₁ G u v=0 at eq
 by_cases z:i=0
 ·have zG:G=0:=by rw[z,mul_zero] at mix;exact(mul_eq_zero.mp mix.symm).resolve_left f.en
  have rel:H*fifth a b c d g h u v+fifth A B C D E F₁ u v=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold sixth at eq
   unfold fifth
   rw[z,zG] at eq
   linear_combination eq
  obtain⟨za,zb,zc,zd,zg,zh,zA,zB,zC,zD,zE,zF₁⟩:=pair5 (v:=v) f.un f.redU dh0 hi (by omega) (by omega)
    da db dc dd dg dh dA dB dC dD dE dF₁ rel
  exact⟨za,zb,zc,zd,zg,zh,z,zA,zB,zC,zD,zE,zF₁,zG⟩
 exfalso
 have cp:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:1600<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 have eq6:H*sixth a b c d g h i u v+sixth A B C D E F₁ G u v=0:=by
  exact eq
 have tr:linear η high5*sixth a b c d g h i (linear η low5*S.e^128+p^128) (S.e^128)+
   sixth A B C D E F₁ G (linear η low5*S.e^128+p^128) (S.e^128)=0:=by
  unfold u v at eq6
  rwa[f.eu,f.len] at eq6
 obtain⟨k,dk,pos⟩:=uBPW η f.en cp top da db dc dd dg dh di dA dB dC dD dE dF₁ dG z tr mix
 exact avoid6 (v:=v) f.un vn f.redU dh0 (by omega) (by omega) da db dc dd dg dh di dA dB dC dD dE dF₁ dG
  z eq6 ⟨k,by omega,pos⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.Q68
end
section
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K}{P D:ℕ}{h l p:K[X]}
open ucw Q68
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK high5
local notation "loK" => linear ηK low5
private theorem uD01(f:Frame S 128 16384 hiK loK p)
 (lo:3264<=S.U.natDegree)(hi:S.U.natDegree<=3392)
 (cc:max S.e.natDegree p.natDegree<=26)
 {B:ℕ}(cheap:26+286<=B)(no:¬Witness S B)
 (w:Fin 6->Bool->K[X])(dw:∀j i,(w j i).natDegree<=286)
 (eq:(∑j:Fin 6,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(5-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 6,(w j true+hiK*w j false)*v^j.val*S.U^(5-j.val))=0 at eq
 rw[Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_four] at eq
 change (w 0 true+hiK*w 0 false)*v^0*S.U^5+
  (w 1 true+hiK*w 1 false)*v^1*S.U^4+
  (w 2 true+hiK*w 2 false)*v^2*S.U^3+
  (w 3 true+hiK*w 3 false)*v^3*S.U^2+
  (w 4 true+hiK*w 4 false)*v^4*S.U^1+
  (w 5 true+hiK*w 5 false)*v^5*S.U^0=0 at eq
 have div:S.U∣w 5 true+hiK*w 5 false:=by
  apply(f.redU.pow_right (n:=5)).dvd_of_dvd_mul_right
  refine⟨-((w 0 true+hiK*w 0 false)*S.U^4+
   (w 1 true+hiK*w 1 false)*v*S.U^3+
   (w 2 true+hiK*w 2 false)*v^2*S.U^2+
   (w 3 true+hiK*w 3 false)*v^3*S.U+
   (w 4 true+hiK*w 4 false)*v^4),?_⟩
  change _*v^5=_
  linear_combination eq
 have mix:p*w 5 false=S.e*w 5 true:=by
  let a:=w 5 true
  let b:=w 5 false
  have da:=dw 5 true
  have db:=dw 5 false
  change a.natDegree<=286 at da
  change b.natDegree<=286 at db
  change S.U∣a+hiK*b at div
  have eq:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have short:S.e*a-p*b=0:=by
   by_contra ne
   apply no
   apply f.witness
   refine⟨1,by decide,_,ne,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans cc) da).trans cheap))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans cc) db).trans cheap))))
   intro R _ _ σ x y nil hJ hU _
   rw[pow_one] at nil
   rw[nil,add_zero,eq]
   obtain⟨z,hz⟩:=div
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact(sub_eq_zero.mp short).symm
 have rel:hiK*fifth (w 0 false) (w 1 false) (w 2 false) (w 3 false) (w 4 false) (w 5 false) S.U v+
   fifth (w 0 true) (w 1 true) (w 2 true) (w 3 true) (w 4 true) (w 5 true) S.U v=0:=by
  unfold fifth
  linear_combination eq
 obtain⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11⟩:=uCb6 ηK f lo hi
   (dw 0 false) (dw 1 false) (dw 2 false) (dw 3 false) (dw 4 false) (dw 5 false)
   (dw 0 true) (dw 1 true) (dw 2 true) (dw 3 true) (dw 4 true) (dw 5 true) rel mix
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
theorem Frame.uCDE(f:Frame S 128 16384 hiK loK p)
 (lo:3264<=S.U.natDegree)(hi:S.U.natDegree<=3392)
 (k n c r B:ℕ)(ek:k<=286)(ene:n=5)(ec:c<=26)
 (cc:max S.e.natDegree p.natDegree<=c)
 (cheap:26+286<=B)(pos:0<r)(low:r<=128)
 (high:16384+k+n*S.U.natDegree<(B+1)*r)
 (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
 by_contra no
 have e0:Packed S 1 0 c (1:K[X]):=by
  refine⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c hiK:=by
  refine⟨here S.e*C hiK-here p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool×Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1*Polynomial.X^i.2.val
 let R (z:Fin (n+1)×I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1)×I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1)×I):(R z).natDegree<=16384+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) hiK z.2.1).natDegree<=16384:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree<=16384+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have inj (u:Fin (n+1)×I->K)(ne:u≠0):(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1))(i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have eq (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool×Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  subst n
  have z:=uD01 f lo hi (cc.trans ec) cheap no w
   (fun _ _=>(row_deg _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1)×I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact no (f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
section
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K}{P D:ℕ}{h l p:K[X]}
open ucw Q68
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK high5
local notation "loK" => linear ηK low5
private theorem uD04(f:Frame S 128 16384 hiK loK p)
 (lo:2688<=S.U.natDegree)(hi:S.U.natDegree<=2816)
 (cc:max S.e.natDegree p.natDegree<=22)
 {B:ℕ}(cheap:22+286<=B)(no:¬Witness S B)
 (w:Fin 7->Bool->K[X])(dw:∀j i,(w j i).natDegree<=286)
 (eq:(∑j:Fin 7,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(6-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 7,(w j true+hiK*w j false)*v^j.val*S.U^(6-j.val))=0 at eq
 rw[Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_four] at eq
 change (w 0 true+hiK*w 0 false)*v^0*S.U^6+
  (w 1 true+hiK*w 1 false)*v^1*S.U^5+
  (w 2 true+hiK*w 2 false)*v^2*S.U^4+
  (w 3 true+hiK*w 3 false)*v^3*S.U^3+
  (w 4 true+hiK*w 4 false)*v^4*S.U^2+
  (w 5 true+hiK*w 5 false)*v^5*S.U^1+
  (w 6 true+hiK*w 6 false)*v^6*S.U^0=0 at eq
 have div:S.U∣w 6 true+hiK*w 6 false:=by
  apply(f.redU.pow_right (n:=6)).dvd_of_dvd_mul_right
  refine⟨-((w 0 true+hiK*w 0 false)*S.U^5+
   (w 1 true+hiK*w 1 false)*v*S.U^4+
   (w 2 true+hiK*w 2 false)*v^2*S.U^3+
   (w 3 true+hiK*w 3 false)*v^3*S.U^2+
   (w 4 true+hiK*w 4 false)*v^4*S.U+
   (w 5 true+hiK*w 5 false)*v^5),?_⟩
  change _*v^6=_
  linear_combination eq
 have mix:p*w 6 false=S.e*w 6 true:=by
  let a:=w 6 true
  let b:=w 6 false
  have da:=dw 6 true
  have db:=dw 6 false
  change a.natDegree<=286 at da
  change b.natDegree<=286 at db
  change S.U∣a+hiK*b at div
  have eq:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have short:S.e*a-p*b=0:=by
   by_contra ne
   apply no
   apply f.witness
   refine⟨1,by decide,_,ne,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans cc) da).trans cheap))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans cc) db).trans cheap))))
   intro R _ _ σ x y nil hJ hU _
   rw[pow_one] at nil
   rw[nil,add_zero,eq]
   obtain⟨z,hz⟩:=div
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact(sub_eq_zero.mp short).symm
 have rel:hiK*sixth (w 0 false) (w 1 false) (w 2 false) (w 3 false) (w 4 false) (w 5 false) (w 6 false) S.U v+
   sixth (w 0 true) (w 1 true) (w 2 true) (w 3 true) (w 4 true) (w 5 true) (w 6 true) S.U v=0:=by
  unfold sixth
  linear_combination eq
 obtain⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13⟩:=uCb7 ηK f lo hi
   (dw 0 false) (dw 1 false) (dw 2 false) (dw 3 false) (dw 4 false) (dw 5 false) (dw 6 false)
   (dw 0 true) (dw 1 true) (dw 2 true) (dw 3 true) (dw 4 true) (dw 5 true) (dw 6 true) rel mix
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
theorem Frame.uDPo(f:Frame S 128 16384 hiK loK p)
 (lo:2688<=S.U.natDegree)(hi:S.U.natDegree<=2816)
 (k n c r B:ℕ)(ek:k<=286)(ene:n=6)(ec:c<=22)
 (cc:max S.e.natDegree p.natDegree<=c)
 (cheap:22+286<=B)(pos:0<r)(low:r<=128)
 (high:16384+k+n*S.U.natDegree<(B+1)*r)
 (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
 by_contra no
 have e0:Packed S 1 0 c (1:K[X]):=by
  refine⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c hiK:=by
  refine⟨here S.e*C hiK-here p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool×Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1*Polynomial.X^i.2.val
 let R (z:Fin (n+1)×I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1)×I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1)×I):(R z).natDegree<=16384+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) hiK z.2.1).natDegree<=16384:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree<=16384+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have inj (u:Fin (n+1)×I->K)(ne:u≠0):(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1))(i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have eq (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool×Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  subst n
  have z:=uD04 f lo hi (cc.trans ec) cheap no w
   (fun _ _=>(row_deg _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1)×I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact no (f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
section
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K}{P D:ℕ}{h l p:K[X]}
open ucw
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK high5
local notation "loK" => linear ηK low5
private theorem uCez(f:Frame S 128 16384 hiK loK p)
 (sep:S.U.Separable)(lo:2496<=S.U.natDegree)(hi:S.U.natDegree<=2624):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have cc:max S.e.natDegree p.natDegree<=20:=by omega
 let M:=(16644+6*S.U.natDegree)/13
 have init:=f.u0e hd 20 260 6 13 M cc (by omega) (by omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16444+84*S.U.natDegree)/128
 have post:=f.ujm sep hd init 20 60 84 128 N cc (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact⟨N,post,by unfold N;omega⟩
private theorem uCe0(f:Frame S 128 16384 hiK loK p)
 (sep:S.U.Separable)(lo:2688<=S.U.natDegree)(hi:S.U.natDegree<=2816):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have cc:max S.e.natDegree p.natDegree<=22:=by omega
 let M:=(16670+6*S.U.natDegree)/13
 have init:=f.uDPo (by omega) (by omega) 286 6 22 13 M
   (by decide) rfl (by decide) cc (by unfold M;omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16540+72*S.U.natDegree)/128
 have post:=f.ujm sep hd init 22 156 72 128 N cc (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact⟨N,post,by unfold N;omega⟩
private theorem uCe1(f:Frame S 128 16384 hiK loK p)
 (sep:S.U.Separable)(lo:2880<=S.U.natDegree)(hi:S.U.natDegree<=3136):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have cc:max S.e.natDegree p.natDegree<=24:=by omega
 let M:=(16648+5*S.U.natDegree)/11
 have init:=f.u0e hd 24 264 5 11 M cc (by omega) (by omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16440+90*S.U.natDegree)/128
 have post:=f.ujm sep hd init 24 56 90 128 N cc (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact⟨N,post,by unfold N;omega⟩
private theorem uCe2(f:Frame S 128 16384 hiK loK p)
 (sep:S.U.Separable)(lo:3200<=S.U.natDegree)(hi:S.U.natDegree<=3200):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have cc:max S.e.natDegree p.natDegree<=25:=by omega
 let M:=(16659+5*S.U.natDegree)/11
 have init:=f.u0e hd 25 275 5 11 M cc (by omega) (by omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16612+70*S.U.natDegree)/128
 have post:=f.ujm sep hd init 25 228 70 128 N cc (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact⟨N,post,by unfold N;omega⟩
private theorem uCe3(f:Frame S 128 16384 hiK loK p)
 (sep:S.U.Separable)(lo:3264<=S.U.natDegree)(hi:S.U.natDegree<=3392):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have cc:max S.e.natDegree p.natDegree<=26:=by omega
 let M:=(16670+5*S.U.natDegree)/11
 have init:=f.uCDE (by omega) (by omega) 286 5 26 11 M
   (by decide) rfl (by decide) cc (by unfold M;omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16621+70*S.U.natDegree)/128
 have post:=f.ujm sep hd init 26 237 70 128 N cc (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact⟨N,post,by unfold N;omega⟩
private theorem uCe4(f:Frame S 128 16384 hiK loK p)
 (sep:S.U.Separable)(lo:3456<=S.U.natDegree)(hi:S.U.natDegree<=3904):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have cc:max S.e.natDegree p.natDegree<=30:=by omega
 let M:=(16654+4*S.U.natDegree)/9
 have init:=f.u0e hd 30 270 4 9 M cc (by omega) (by omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16452+91*S.U.natDegree)/128
 have post:=f.ujm sep hd init 30 68 91 128 N cc (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact⟨N,post,by unfold N;omega⟩
private theorem uCe5(f:Frame S 128 16384 hiK loK p)
 (sep:S.U.Separable)(lo:3968<=S.U.natDegree)(hi:S.U.natDegree<=3968):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have cc:max S.e.natDegree p.natDegree<=31:=by omega
 let M:=(16663+4*S.U.natDegree)/9
 have init:=f.u0e hd 31 279 4 9 M cc (by omega) (by omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16714+69*S.U.natDegree)/128
 have post:=f.ujm sep hd init 31 330 69 128 N cc (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact⟨N,post,by unfold N;omega⟩
private theorem uCe6(f:Frame S 128 16384 hiK loK p)
 (sep:S.U.Separable)(lo:4032<=S.U.natDegree)(hi:S.U.natDegree<=4224):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have cc:max S.e.natDegree p.natDegree<=33:=by omega
 let M:=(16681+4*S.U.natDegree)/9
 have init:=f.uCGT (by omega) (by omega) 297 4 33 9 M
   (by decide) rfl (by decide) cc (by unfold M;omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16736+69*S.U.natDegree)/128
 have post:=f.ujm sep hd init 33 352 69 128 N cc (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact⟨N,post,by unfold N;omega⟩
private theorem uCe7(f:Frame S 128 16384 hiK loK p)
 (sep:S.U.Separable)(lo:4288<=S.U.natDegree)(hi:S.U.natDegree<=4416):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have cc:max S.e.natDegree p.natDegree<=34:=by omega
 let M:=(16622+3*S.U.natDegree)/7
 have init:=f.u0e hd 34 238 3 7 M cc (by omega) (by omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16459+92*S.U.natDegree)/128
 have post:=f.ujm sep hd init 34 75 92 128 N cc (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact⟨N,post,by unfold N;omega⟩
private theorem uCe8(f:Frame S 128 16384 hiK loK p)
 (sep:S.U.Separable)(lo:4480<=S.U.natDegree)(hi:S.U.natDegree<=7040):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have cc:max S.e.natDegree p.natDegree<=55:=by omega
 let M:=(16769+3*S.U.natDegree)/7
 have init:=f.uBjy (by omega) (by omega) 385 3 55 7 M
   (by decide) rfl (by decide) cc (by unfold M;omega)
   (by decide) (by decide) (by unfold M;omega) (by decide)
 let N:=(16544+85*S.U.natDegree)/128
 have post:=f.ujm sep hd init 55 160 85 128 N cc (by unfold M;omega)
    (by unfold N;omega) (by decide) (by decide) (by unfold N;omega) (by decide)
 exact⟨N,post,by unfold N;omega⟩
theorem Frame.uA8y(f:Frame S 128 16384 hiK loK p)
 (sep:S.U.Separable)(lo:2432<S.U.natDegree)(hi:S.U.natDegree<=7040):
 ∃ M:ℕ,Witness S M/\4*M<=3*S.U.natDegree:=by
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 by_cases h0:S.U.natDegree<=2624
 ·exact uCez f sep (by omega) h0
 by_cases h1:S.U.natDegree<=2816
 ·exact uCe0 f sep (by omega) h1
 by_cases h2:S.U.natDegree<=3136
 ·exact uCe1 f sep (by omega) h2
 by_cases h3:S.U.natDegree<=3200
 ·exact uCe2 f sep (by omega) h3
 by_cases h4:S.U.natDegree<=3392
 ·exact uCe3 f sep (by omega) h4
 by_cases h5:S.U.natDegree<=3904
 ·exact uCe4 f sep (by omega) h5
 by_cases h6:S.U.natDegree<=3968
 ·exact uCe5 f sep (by omega) h6
 by_cases h7:S.U.natDegree<=4224
 ·exact uCe6 f sep (by omega) h7
 by_cases h8:S.U.natDegree<=4416
 ·exact uCe7 f sep (by omega) h8
 exact uCe8 f sep (by omega) hi
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
end UnitMidRange68
section UnitJLayer65
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K}{P D:ℕ}{h l p:K[X]}
open ucw J65
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK high5
local notation "loK" => linear ηK low5
private theorem uD0v(f:Frame S 128 16384 hiK loK p)
 (lo:5568<=S.U.natDegree)(hi:S.U.natDegree<=8384)
 (cc:max S.e.natDegree p.natDegree<=65)
 {B:ℕ}(cheap:65+325<=B)(no:¬Witness S B)
 (w:Fin 3->Bool->K[X])(dw:∀j i,(w j i).natDegree<=325)
 (eq:(∑j:Fin 3,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(2-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 3,(w j true+hiK*w j false)*v^j.val*S.U^(2-j.val))=0 at eq
 rw[Fin.sum_univ_three] at eq
 change (w 0 true+hiK*w 0 false)*v^0*S.U^2+
  (w 1 true+hiK*w 1 false)*v^1*S.U^1+(w 2 true+hiK*w 2 false)*v^2*S.U^0=0 at eq
 have div:S.U∣w 2 true+hiK*w 2 false:=by
  apply(f.redU.pow_right (n:=2)).dvd_of_dvd_mul_right
  refine⟨-((w 0 true+hiK*w 0 false)*S.U+(w 1 true+hiK*w 1 false)*v),?_⟩
  change _*v^2=_
  linear_combination eq
 have mix:p*w 2 false=S.e*w 2 true:=by
  let a:=w 2 true
  let b:=w 2 false
  have da:=dw 2 true
  have db:=dw 2 false
  change a.natDegree<=325 at da
  change b.natDegree<=325 at db
  change S.U∣a+hiK*b at div
  have eq:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have short:S.e*a-p*b=0:=by
   by_contra ne
   apply no
   apply f.witness
   refine⟨1,by decide,_,ne,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans cc) da).trans cheap))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans cc) db).trans cheap))))
   intro R _ _ σ x y nil hJ hU _
   rw[pow_one] at nil
   rw[nil,add_zero,eq]
   obtain⟨z,hz⟩:=div
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact(sub_eq_zero.mp short).symm
 have rel:hiK*form65 (w 0 false) (w 1 false) (w 2 false) S.U v+
   form65 (w 0 true) (w 1 true) (w 2 true) S.U v=0:=by
  unfold form65
  linear_combination eq
 obtain⟨z0,z1,z2,z3,z4,z5⟩:=uBgt ηK f lo hi (dw 0 false) (dw 1 false) (dw 2 false)
   (dw 0 true) (dw 1 true) (dw 2 true) rel mix
 intro j i
 fin_cases j<;>cases i
 ·exact z0
 ·exact z3
 ·exact z1
 ·exact z4
 ·exact z2
 ·exact z5
theorem Frame.uAu3(f:Frame S 128 16384 hiK loK p)
 (lo:5568<=S.U.natDegree)(hi:S.U.natDegree<=8384)
 (k n c r B:ℕ)(ek:k<=325)(ene:n=2)(ec:c<=65)
 (cc:max S.e.natDegree p.natDegree<=c)
 (cheap:65+325<=B)(pos:0<r)(low:r<=128)
 (high:16384+k+n*S.U.natDegree<(B+1)*r)
 (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=16384:=udv ηK high5 14 uhw.1 uhw.2
 by_contra no
 have e0:Packed S 1 0 c (1:K[X]):=by
  refine⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c hiK:=by
  refine⟨here S.e*C hiK-here p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool×Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1*Polynomial.X^i.2.val
 let R (z:Fin (n+1)×I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1)×I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1)×I):(R z).natDegree<=16384+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) hiK z.2.1).natDegree<=16384:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree<=16384+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have inj (u:Fin (n+1)×I->K)(ne:u≠0):(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1))(i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have eq (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool×Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  subst n
  have z:=uD0v f lo hi (cc.trans ec) cheap no w
   (fun _ _=>(row_deg _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1)×I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact no (f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitJLayer65
section UnitJClose53
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace u1Z
variable {F:Type} [Field F] [CharP F 2]{S:Source F}
variable {a b c P D:ℕ}{p q h l:F[X]}
private theorem plain(pk:Packed S a b c p)(e:S.e.natDegree=0)(en:S.e≠0):
  Packed S 0 0 c p:=by
 obtain⟨z,hz⟩:=natDegree_eq_zero.mp e
 have zn:z≠0:=by intro hc;apply en;rw[<-hz,hc,map_zero]
 obtain⟨W,dw,hw⟩:=pk
 refine⟨C (C ((z^a)⁻¹*z^b))*W,(natDegree_C_mul_le _ _).trans dw,?_⟩
 intro R _ _ σ x y nil hJ hU he
 have v:=hw R σ x y nil hJ hU he
 rw[<-hz,eval₂_C] at v
 rw[pow_zero,one_mul,one_mul,map_mul,see_scalar,map_mul,map_pow,mul_assoc,<-v,
  <-map_pow,<-mul_assoc,<-map_mul,inv_mul_cancel₀ (pow_ne_zero _ zn),map_one,one_mul]
private theorem axis(pk:Packed S 0 0 c p){n:ℕ}(dn:p.natDegree=n)(pos:0<n):
  Axis S 0 0 c 0 n:=by
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at dn;omega
 exact⟨⟨1,one_ne_zero,natDegree_one,by simpa using (Packed.const S 1).raise (Nat.zero_le c)⟩,
     ⟨p,pn,by omega,pk⟩⟩
private theorem trim{n:ℕ}(nz:q.coeff n≠0)(p:F[X]):
  ∃ z:F,(p+C z*q).coeff n=0:=by
 exact⟨-p.coeff n/q.coeff n,by rw[coeff_add,coeff_C_mul,div_mul_cancel₀ _ nz,add_neg_cancel]⟩
private theorem topHit{n:ℕ}(dn:p.natDegree=n)(pos:0<n):p.coeff n≠0:=by
 subst n
 apply leadingCoeff_ne_zero.mpr
 intro z
 rw[z,natDegree_zero] at pos
 omega
private theorem powHit(p:F[X])(r j:ℕ)(ne:p.coeff r≠0):
  (p^(2^j)).coeff (r*2^j)≠0:=by
 have eq:p=∑ n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 rw[eq,sum_pow_char_pow,finsetSum_coeff,Finset.sum_eq_single r]
 ·rw[monomial_pow,coeff_monomial,Finsupp.single_eq_same]
  exact pow_ne_zero _ ne
 ·intro x _ nx
  have dif:x*2^j≠r*2^j:=fun h=>nx (Nat.eq_of_mul_eq_mul_right (by positivity) h)
  rw[monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne dif.symm]
 exact fun h=>False.elim (h (mem_support_iff.mpr ne))
private theorem jbit(f:Frame S P D h l p)(e:S.e.natDegree=0)
  (sp:Sparse h){j:ℕ}(lo:p.natDegree<j)(ne:S.J.coeff j≠0):∃ k,j=2^k:=by
 obtain⟨z,hz⟩:=natDegree_eq_zero.mp e
 rw[f.ej,<-hz,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt lo,add_zero] at ne
 exact sp j (by omega) (left_ne_zero_of_mul ne)
private theorem jhit(f:Frame S P D h l p)(e:S.e.natDegree=0)
  {j:ℕ}(lo:p.natDegree<j)(ne:h.coeff j≠0):S.J.coeff j≠0:=by
 obtain⟨z,hz⟩:=natDegree_eq_zero.mp e
 have zn:z≠0:=by intro hc;apply f.en;rw[<-hz,hc,map_zero]
 rw[f.ej,<-hz,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt lo,add_zero]
 exact mul_ne_zero ne zn
private theorem ubit(f:Frame S P D h l p)(e:S.e.natDegree=0)
  {i:ℕ}(pow:P=2^i){j:ℕ}(lo:l.natDegree<j)(ne:S.U.coeff j≠0):P∣j:=by
 have lt:(l*S.e^S.ℓ).natDegree<j:=natDegree_mul_le.trans_lt (by rw[natDegree_pow,e];omega)
 rw[f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt lt,zero_add,f.len,pow] at ne
 obtain⟨k,hk,_⟩:=uiL _ _ _ ne
 exact⟨k,by rw[pow,hk,Nat.mul_comm]⟩
private theorem uhit(f:Frame S P D h l p)(e:S.e.natDegree=0)
  {i:ℕ}(pow:P=2^i)(lo:l.natDegree<3*P)(ne:p.coeff 3≠0):S.U.coeff (3*P)≠0:=by
 have lt:(l*S.e^S.ℓ).natDegree<3*P:=natDegree_mul_le.trans_lt (by rw[natDegree_pow,e];omega)
 rw[f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt lt,zero_add,f.len,pow]
 exact powHit p 3 i ne
private theorem uA8f{x y:F[X]}(dy:y.natDegree=4096)
  (dx:x.natDegree=4096)(px:Packed S 0 0 8 x)(py:Packed S 0 0 8 y)
  (sx:∀ j,2048<j->x.coeff j≠0->j=3072\/j=4096)
  (sy:∀ j,2048<j->y.coeff j≠0->j=4096)
  (hit:x.coeff 3072≠0):
  ∃ w:F[X],w.natDegree=3072/\Packed S 0 0 8 w /\
   ∀ j,2048<j->w.coeff j≠0->j=3072:=by
 obtain⟨z,cancel⟩:=trim (topHit dy (by decide)) x
 let w:=x+C z*y
 have sp:∀ j,2048<j->w.coeff j≠0->j=3072:=by
  intro j lo nz
  have ne:j≠4096:=by intro h;subst j;exact nz cancel
  by_contra bad
  have zx:x.coeff j=0:=by by_contra h;rcases sx j lo h with k|k<;>omega
  have zy:y.coeff j=0:=by by_contra h;exact ne (sy j lo h)
  apply nz
  rw[show w=x+C z*y from rfl,coeff_add,coeff_C_mul,zx,zy,mul_zero,add_zero]
 refine⟨w,le_antisymm ?_ ?_,px.add (py.scale z),sp⟩
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra h
  have:=sp j (by omega) h
  omega
 apply le_natDegree_of_ne_zero
 have zy:y.coeff 3072=0:=by by_contra h;have:=sy _ (by decide) h;omega
 unfold w
 rw[coeff_add,coeff_C_mul,zy,mul_zero,add_zero]
 exact hit
private theorem cubetop{x:F[X]}(dx:x.natDegree=2048)(g:ℕ)
  (sx:∀ j,g<j->x.coeff j≠0->j=2048)
  (i:ℕ)(hi:2*g+2048< i)(lo:4096<=i):
  (x^3).coeff i=(x^2).coeff 4096*x.coeff (i-4096):=by
 rw[pow_succ,coeff_mul,Finset.sum_eq_single (4096,i-4096)]
 ·rintro⟨j,k⟩ mem ne
  have eq:j+k=i:=Finset.mem_antidiagonal.mp mem
  change (x^2).coeff j*x.coeff k=0
  by_contra hn
  have xk:k<=x.natDegree:=le_natDegree_of_ne_zero (right_ne_zero_of_mul hn)
  obtain⟨u,hu,nu⟩:=uiL x 1 j (left_ne_zero_of_mul hn)
  have top:=sx u (by omega) nu
  exact ne (Prod.ext (by dsimp;omega) (by dsimp;omega))
 exact fun h=>False.elim (h (Finset.mem_antidiagonal.mpr (by dsimp;omega)))
private theorem y2top{y:F[X]}(sy:∀ j,2048<j->y.coeff j≠0->j=3072)
  (i:ℕ)(hi:4096< i)(ne:i≠6144):(y^2).coeff i=0:=by
 by_contra hn
 obtain⟨k,hk,nk⟩:=uiL y 1 i hn
 have:=sy k (by omega) nk
 omega
private theorem front{x y:F[X]}(dx:x.natDegree=2048)(dy:y.natDegree=3072)
  (sy:∀ j,2048<j->y.coeff j≠0->j=3072)
  (px:Packed S 0 0 4 x)(py:Packed S 0 0 8 y)(g:ℕ)
  (sx:∀ j,g<j->x.coeff j≠0->j=2048):
  ∃ w:F[X],Packed S 0 0 16 w/\w.natDegree<6144 /\
   ∀ j,4096<j->j<6144->2*g+2048<j->
    w.coeff j=(x^2).coeff 4096*x.coeff (j-4096):=by
 have dt:(y^2).natDegree=6144:=by norm_num[natDegree_pow,dy]
 obtain⟨z,cancel⟩:=trim (topHit dt (by decide)) (x^3)
 refine⟨x^3+C z*y^2,((px.pow 3).raise (by decide)).add ((py.pow 2).scale z),?_,?_⟩
 ·have bound:(x^3+C z*y^2).natDegree<=6144:=by
   apply(natDegree_add_le _ _).trans
   apply max_le
   ·norm_num[natDegree_pow,dx]
   exact(natDegree_C_mul_le _ _).trans dt.le
  exact lt_of_le_of_ne bound (fun h=>topHit h (by decide) cancel)
 intro i lo hi st
 rw[coeff_add,coeff_C_mul,y2top sy i lo hi.ne,mul_zero,add_zero,cubetop dx g sx i st lo.le]
private theorem firstMix{x y:F[X]}(dx:x.natDegree=2048)(dy:y.natDegree=3072)
  (px:Packed S 0 0 4 x)(py:Packed S 0 0 8 y)
  (sx:∀ j,1536<j->x.coeff j≠0->j=2048)(hit:x.coeff 1536≠0)
  (sy:∀ j,2048<j->y.coeff j≠0->j=3072):
  Axis S 0 0 16 0 5632:=by
 obtain⟨w,pw,dw,top⟩:=front dx dy sy px py 1536 sx
 apply axis pw _ (by decide)
 apply le_antisymm
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases high:6144<=j
  ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw[top j (by omega) (by omega) (by omega)]
  have no:x.coeff (j-4096)=0:=by
   by_contra h
   have:=sx _ (by omega) h
   omega
  rw[no,mul_zero]
 apply le_natDegree_of_ne_zero
 rw[top 5632 (by decide) (by decide) (by decide)]
 have d:(x^2).natDegree=4096:=by norm_num[natDegree_pow,dx]
 exact mul_ne_zero (topHit d (by decide)) hit
private theorem secondMix{x y:F[X]}(dx:x.natDegree=2048)(dy:y.natDegree=3072)
  (px:Packed S 0 0 4 x)(py:Packed S 0 0 8 y)
  (sx:∀ j,512<j->x.coeff j≠0->j=1024\/j=2048)(hit:x.coeff 512≠0)
  (sy:∀ j,2048<j->y.coeff j≠0->j=3072):
  Axis S 0 0 16 0 4608:=by
 have sx':∀ j,1024<j->x.coeff j≠0->j=2048:=by
  intro j lo nz
  exact(sx j (by omega) nz).resolve_left (by omega)
 obtain⟨w,pw,dw,top⟩:=front dx dy sy px py 1024 sx'
 have dt:(x*y).natDegree=5120:=by
  have xn:x≠0:=by intro h;rw[h,natDegree_zero] at dx;omega
  have yn:y≠0:=by intro h;rw[h,natDegree_zero] at dy;omega
  norm_num[natDegree_mul xn yn,dx,dy]
 obtain⟨z,cancel⟩:=trim (topHit dt (by decide)) w
 have vanish (i:ℕ)(lo:4096< i)(avoid:i≠5120):(x*y).coeff i=0:=by
  rw[coeff_mul]
  apply Finset.sum_eq_zero
  rintro⟨a,b⟩ mem
  have e:a+b=i:=Finset.mem_antidiagonal.mp mem
  change x.coeff a*y.coeff b=0
  by_contra hn
  have xa:x.coeff a≠0:=left_ne_zero_of_mul hn
  have yb:y.coeff b≠0:=right_ne_zero_of_mul hn
  have da:=le_natDegree_of_ne_zero xa
  have db:=le_natDegree_of_ne_zero yb
  have:=sx' a (by omega) xa
  have:=sy b (by omega) yb
  omega
 have pk:Packed S 0 0 16 (w+C z*(x*y)):=pw.add (((px.mul py).scale z).raise (by decide))
 apply axis pk _ (by decide)
 apply le_antisymm
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases eq:j=5120
  ·subst j;exact cancel
  rw[coeff_add,coeff_C_mul,vanish j (by omega) eq,mul_zero,add_zero]
  by_cases hi:6144<=j
  ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw[top j (by omega) (by omega) (by omega)]
  have no:x.coeff (j-4096)=0:=by
   by_contra h
   have:=sx _ (by omega) h
   omega
  rw[no,mul_zero]
 apply le_natDegree_of_ne_zero
 rw[coeff_add,coeff_C_mul,vanish 4608 (by decide) (by decide),mul_zero,add_zero,
  top 4608 (by decide) (by decide) (by decide)]
 have d:(x^2).natDegree=4096:=by norm_num[natDegree_pow,dx]
 exact mul_ne_zero (topHit d (by decide)) hit
private def u6O(i:Fin 24):ℕ:=
 if i.val=0 then 0 else if i.val=1 then 4 else if i.val=2 then 6 else
 if i.val=3 then 8 else if i.val=4 then 9 else if i.val=5 then 10 else i.val+6
private theorem uBVx(u:Axis S 0 0 4 0 2048)(v:Axis S 0 0 8 0 3072)
  (w:Axis S 0 0 16 0 4608)(i:Fin 24):Offers S 0 0 36 (512*u6O i):=by
 fin_cases i
 ·exact(Offers.mul (Offers.mul (u.2.pow 0) (v.2.pow 0)) (w.2.pow 0)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 1) (v.2.pow 0)) (w.2.pow 0)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 0) (v.2.pow 1)) (w.2.pow 0)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 2) (v.2.pow 0)) (w.2.pow 0)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 0) (v.2.pow 0)) (w.2.pow 1)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 1) (v.2.pow 1)) (w.2.pow 0)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 3) (v.2.pow 0)) (w.2.pow 0)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 1) (v.2.pow 0)) (w.2.pow 1)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 2) (v.2.pow 1)) (w.2.pow 0)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 0) (v.2.pow 1)) (w.2.pow 1)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 4) (v.2.pow 0)) (w.2.pow 0)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 2) (v.2.pow 0)) (w.2.pow 1)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 3) (v.2.pow 1)) (w.2.pow 0)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 1) (v.2.pow 1)) (w.2.pow 1)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 5) (v.2.pow 0)) (w.2.pow 0)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 3) (v.2.pow 0)) (w.2.pow 1)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 4) (v.2.pow 1)) (w.2.pow 0)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 2) (v.2.pow 1)) (w.2.pow 1)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 6) (v.2.pow 0)) (w.2.pow 0)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 4) (v.2.pow 0)) (w.2.pow 1)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 5) (v.2.pow 1)) (w.2.pow 0)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 3) (v.2.pow 1)) (w.2.pow 1)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 7) (v.2.pow 0)) (w.2.pow 0)).raise (by decide)
 ·exact(Offers.mul (Offers.mul (u.2.pow 5) (v.2.pow 0)) (w.2.pow 1)).raise (by decide)
private theorem grid73(u:Axis S 0 0 4 0 2048)(v:Axis S 0 0 8 0 3072)
  (w:Axis S 0 0 16 0 4608)(lim:22<=S.ℓ):Cut S 698:=by
 let key (i:Fin 24×Fin 512):ℕ:=512*u6O i.1+i.2.val
 have good (i:Fin 24×Fin 512):Offers S 0 0 547 (key i):=
  ((uBVx u v w i.1).shift i.2.val).raise (by omega)
 have uniq:∀ i j:Fin 24,u6O i=u6O j->i=j:=by decide+kernel
 have bds:∀ i:Fin 24,u6O i<=29:=by decide+kernel
 apply schedule key good 22 698 (by decide) lim
 ·rintro⟨i,k⟩ ⟨j,l⟩ eq
  change 512*u6O i+k.val=512*u6O j+l.val at eq
  have ij:=uniq i j (by omega)
  have kl:k=l:=Fin.ext (by omega)
  rw[ij,kl]
 ·intro z
  have b:=bds z.1
  unfold key
  omega
 ·simp [Fintype.card_prod]
private theorem uCMv(u:Axis S 0 512 0 (512*0) 2048)(v:Axis S 0 0 8 0 3072)
  (w:Axis S 0 0 16 0 5632)(lim:489<=S.ℓ):Cut S 550:=by
 apply grid u v w 127 1 1 510 489 _ (by decide) lim
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:4*i.val+6*j.val+11*k.val=4*i'.val+6*j'.val+11*k'.val:=by lia
  ext<;>dsimp only<;>lia
 ·decide
 ·decide
private theorem powerWindow(j:ℕ)(le:j<=4096)(lo:512<j)(e:∃ k,j=2^k):
  j=1024\/j=2048\/j=4096:=by
 by_cases a:j<1024
 ·exact False.elim (power_gap 9 j lo a e)
 by_cases b:j=1024
 ·exact .inl b
 by_cases c:j<2048
 ·exact False.elim (power_gap 10 j (by omega) c e)
 by_cases d:j=2048
 ·exact .inr (.inl d)
 by_cases z:j=4096
 ·exact .inr (.inr z)
 exact False.elim (power_gap 11 j (by omega) (by omega) e)
private theorem bitSquare(dx:p.natDegree=2048)
  (sp:∀ j,1024<j->p.coeff j≠0->j=2048) :
  ∀ j,2048<j->(p^2).coeff j≠0->j=4096:=by
 intro j lo nz
 obtain⟨k,hk,nk⟩:=uiL p 1 j nz
 have:=sp _ (by omega) nk
 omega
theorem cut83(η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e:S.e.natDegree=0)(dp:p.natDegree=3):Cut S 698:=by
 have dx:S.J.natDegree=2048:=by rw[f.jd,e,zero_add]
 have dy:S.U.natDegree=3072:=by
  have t:=f.top
  omega
 obtain⟨pack,_,pu,_⟩:=f.pack (c:=4) (by omega)
 have x:=plain pack e f.en
 have y:Packed S 0 0 8 S.U:=(plain pu e f.en).raise (by decide)
 have sx:∀ j,512<j->S.J.coeff j≠0->j=1024\/j=2048:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have h:=jbit f e (ueW η high8) (by omega) ne
  have:=powerWindow j (by omega) hj h
  omega
 have hit:S.J.coeff 512≠0:=by
  apply jhit f e (by omega)
  rw[show (512:ℕ)=2^9 by decide,uek]
  exact(map_ne_zero η).mpr (by decide+kernel)
 have sy:∀ j,2048<j->S.U.coeff j≠0->j=3072:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have lo:(linear η low8).natDegree<=512:=ujC η _ 9 (by decide)
  have:=ubit f e (i:=10) (by decide) (by omega) ne
  omega
 exact grid73 (axis x dx (by decide)) (axis y dy (by decide))
  (secondMix dx dy x y sx hit sy) (by rw[f.len];decide)
theorem cut84(η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e:S.e.natDegree=0)(dp:p.natDegree=4)(nz:p.coeff 3≠0):Cut S 698:=by
 have dx:S.J.natDegree=2048:=by rw[f.jd,e,zero_add]
 have dy:S.U.natDegree=4096:=by have t:=f.top;omega
 have sq:(S.J^2).natDegree=4096:=by norm_num[natDegree_pow,dx]
 obtain⟨pack,_,pu,_⟩:=f.pack (c:=4) (by omega)
 have x:=plain pack e f.en
 have y:Packed S 0 0 8 S.U:=(plain pu e f.en).raise (by decide)
 have sx0:∀ j,1024<j->S.J.coeff j≠0->j=2048:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have h:=jbit f e (ueW η high8) (by omega) ne
  have:=powerWindow j (by omega) (by omega) h
  omega
 have lo:(linear η low8).natDegree<=512:=ujC η _ 9 (by decide)
 have sy:∀ j,2048<j->S.U.coeff j≠0->j=3072\/j=4096:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have:=ubit f e (i:=10) (by decide) (by omega) ne
  omega
 have hit:S.U.coeff 3072≠0:=uhit f e (i:=10) (by decide) (by omega) nz
 obtain⟨v,dv,pv,sv⟩:=uA8f sq dy y (x.pow 2) sy (bitSquare dx sx0) hit
 have sx:∀ j,512<j->S.J.coeff j≠0->j=1024\/j=2048:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have h:=jbit f e (ueW η high8) (by omega) ne
  have:=powerWindow j (by omega) hj h
  omega
 have hitx:S.J.coeff 512≠0:=by
  apply jhit f e (by omega)
  rw[show (512:ℕ)=2^9 by decide,uek]
  exact(map_ne_zero η).mpr (by decide+kernel)
 exact grid73 (axis x dx (by decide)) (axis pv dv (by decide))
  (secondMix dx dv x pv sx hitx sv) (by rw[f.len];decide)
private theorem prod70{x y:F[X]}{m n i g k:ℕ}
 (dx:x.natDegree=m)(dy:y.natDegree=n)
 (sx:∀ j,g<j->x.coeff j≠0->j=m)(sy:∀ j,k<j->y.coeff j≠0->j=n)
 (gn:g+n < i)(km:k+m < i)(nz:(x*y).coeff i≠0):i=m+n:=by
 by_contra no
 apply nz
 rw[coeff_mul]
 apply Finset.sum_eq_zero
 rintro⟨a,b⟩ mem
 have eq:a+b=i:=Finset.mem_antidiagonal.mp mem
 change x.coeff a*y.coeff b=0
 by_contra h
 have xa:=left_ne_zero_of_mul h
 have yb:=right_ne_zero_of_mul h
 have da:=le_natDegree_of_ne_zero xa
 have db:=le_natDegree_of_ne_zero yb
 have a0:=sx a (by omega) xa
 have b0:=sy b (by omega) yb
 omega
private theorem peel70{x y:F[X]}{D:ℕ}{B:ℕ->Prop}
 (px:Packed S 0 0 24 x)(py:Packed S 0 0 24 y)
 (dy:y.natDegree=D)(hi:8448<D)
 (tx:∀ j,8448<j->x.coeff j≠0->j=D\/B j)
 (ty:∀ j,8448<=j->y.coeff j≠0->j=D)(hit:x.coeff 8448≠0):
 ∃ v:F[X],Packed S 0 0 24 v/\v.coeff 8448≠0 /\ ∀ j,8448<j->v.coeff j≠0->B j:=by
 obtain⟨z,cancel⟩:=trim (topHit dy (by omega)) x
 refine⟨x+C z*y,px.add (py.scale z),?_,?_⟩
 ·have z0:y.coeff 8448=0:=by by_contra n;have:=ty 8448 (by decide) n;omega
  rwa[coeff_add,coeff_C_mul,z0,mul_zero,add_zero]
 intro j ho nz
 have nd:j≠D:=by intro h;subst j;exact nz cancel
 have z0:y.coeff j=0:=by by_contra n;exact nd (ty j (by omega) n)
 rw[coeff_add,coeff_C_mul,z0,mul_zero,add_zero] at nz
 exact(tx j ho nz).resolve_left nd
private theorem cube70(x:F[X])(dx:x.natDegree=4096)
 (sx:∀ j,2048<j->x.coeff j≠0->j=4096)(i:ℕ)(hi:8448<=i):
 (x^3).coeff i=(x^2).coeff 8192*x.coeff (i-8192):=by
 rw[pow_succ,coeff_mul,Finset.sum_eq_single (8192,i-8192)]
 ·rintro⟨j,k⟩ mem ne
  have eq:j+k=i:=Finset.mem_antidiagonal.mp mem
  change (x^2).coeff j*x.coeff k=0
  by_contra hn
  have xk:k<=x.natDegree:=le_natDegree_of_ne_zero (right_ne_zero_of_mul hn)
  obtain⟨u,hu,nu⟩:=uiL x 1 j (left_ne_zero_of_mul hn)
  have top:=sx u (by omega) nu
  exact ne (Prod.ext (by dsimp;omega) (by dsimp;omega))
 exact fun h=>False.elim (h (Finset.mem_antidiagonal.mpr (by dsimp;omega)))
private theorem uCM2(u:Axis S 0 512 0 (512*0) 1536)(v:Axis S 0 0 3 0 4096)
  (w:Axis S 0 0 24 0 8448)(lim:504<=S.ℓ):Cut S 316:=by
 apply grid u v w 93 2 1 255 504 _ (by decide) lim
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have heads:6*i.val+16*j.val+33*k.val=6*i'.val+16*j'.val+33*k'.val:=by lia
  have kk:k.val=k'.val:=by omega
  ext<;>dsimp only<;>lia
 ·decide
 ·decide
theorem uBj5(η:BF64 →+* F)
 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
 (e:S.e.natDegree=0)(dp:p.natDegree=3):Cut S 316:=by
 have dx:S.U.natDegree=1536:=by have t:=f.top;omega
 have dy:S.J.natDegree=4096:=by rw[f.jd,e,zero_add]
 obtain⟨pack,_,pu,_⟩:=f.pack (c:=3) (by omega)
 have px:Packed S 0 0 3 S.U:=(plain pu e f.en).raise (by decide)
 have py:=plain pack e f.en
 have lo:(linear η low7).natDegree<=256:=ujC η _ 8 (by decide)
 have sx:∀ j,1024<j->S.U.coeff j≠0->j=1536:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have:=ubit f e (i:=9) (by decide) (by omega) ne
  omega
 have sy:∀ j,2048<j->S.J.coeff j≠0->j=4096:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have h:=jbit f e (ueW η high7) (by omega) ne
  have:=powerWindow j (by omega) (by omega) h
  omega
 have hy:S.J.coeff 256≠0:=by
  apply jhit f e (by omega)
  rw[show (256:ℕ)=2^8 by decide,uek]
  exact(map_ne_zero η).mpr (by decide+kernel)
 have hit:(S.J^3).coeff 8448≠0:=by
  rw[cube70 S.J dy sy _ (by decide)]
  exact mul_ne_zero (powHit S.J 4096 1 (topHit dy (by decide))) hy
 have shape:∀ j,8448<j->(S.J^3).coeff j≠0->j=12288\/j=10240\/j=9216\/j=8704\/False:=by
  intro j hj ne
  rw[cube70 S.J dy sy j (by omega)] at ne
  have hh:=right_ne_zero_of_mul ne
  have b:=le_natDegree_of_ne_zero hh
  have h:=jbit f e (ueW η high7) (by omega) hh
  by_cases h2:512<j-8192
  ·have:=powerWindow _ (by omega) h2 h
   omega
  by_cases h3:j-8192=512
  ·omega
  exact False.elim (power_gap 8 _ (by omega) (by omega) h)
 have d2:(S.U^2).natDegree=3072:=by rw[natDegree_pow,dx]
 have d4:(S.U^4).natDegree=6144:=by rw[natDegree_pow,dx]
 have d3:(S.U^3).natDegree=4608:=by rw[natDegree_pow,dx]
 have s2:∀ j,2048<j->(S.U^2).coeff j≠0->j=3072:=by
  intro j hj ne
  obtain⟨k,hk,nk⟩:=uiL S.U 1 j ne
  have:=sx k (by omega) nk
  omega
 have s4:∀ j,4096<j->(S.U^4).coeff j≠0->j=6144:=by
  intro j hj ne
  obtain⟨k,hk,nk⟩:=uiL S.U 2 j ne
  have:=sx k (by omega) nk
  omega
 have s3:∀ j,4096<j->(S.U^3).coeff j≠0->j=4608:=by
  intro j hj ne
  rw[pow_succ] at ne
  exact prod70 d2 dx s2 sx (by omega) (by omega) ne
 obtain⟨v1,p1,h1,t1⟩:=peel70 ((py.pow 3).raise (by decide)) (px.pow 8)
    (by rw[natDegree_pow,dx]) (by decide) shape (by
     intro j hj ne
     obtain⟨k,hk,nk⟩:=uiL S.U 3 j ne
     have:=sx k (by omega) nk
     omega) hit
 obtain⟨v2,p2,h2,t2⟩:=peel70 p1 ((py.mul (px.pow 4)).raise (by decide))
    (by rw[natDegree_mul (by intro h;rw[h,natDegree_zero] at dy;omega)
      (by intro h;rw[h,natDegree_zero] at d4;omega),dy,d4]) (by decide) t1
    (by intro j hj ne;exact prod70 dy d4 sy s4 (by omega) (by omega) ne) h1
 obtain⟨v3,p3,h3,t3⟩:=peel70 p2 (((px.pow 4).mul (px.pow 2)).raise (by decide))
    (by rw[natDegree_mul (by intro h;rw[h,natDegree_zero] at d4;omega)
      (by intro h;rw[h,natDegree_zero] at d2;omega),d4,d2]) (by decide) t2
    (by intro j hj ne;exact prod70 d4 d2 s4 s2 (by omega) (by omega) ne) h2
 obtain⟨v4,p4,h4,t4⟩:=peel70 p3 ((py.mul (px.pow 3)).raise (by decide))
    (by rw[natDegree_mul (by intro h;rw[h,natDegree_zero] at dy;omega)
      (by intro h;rw[h,natDegree_zero] at d3;omega),dy,d3]) (by decide) t3
    (by intro j hj ne;exact prod70 dy d3 sy s3 (by omega) (by omega) ne) h3
 have dv:v4.natDegree=8448:=by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero h4)
  intro j hj
  by_contra nz
  exact t4 j hj nz
 obtain⟨_,u70⟩:=f.axes e (T:=1536) (c:=3) (by omega) (by omega)
 exact uCM2 u70 (axis py dy (by decide)) (axis p4 dv (by decide)) (by rw[f.len];decide)
private theorem peel76{x y:F[X]}{D:ℕ}{B:ℕ->Prop}
 (px:Packed S 0 0 18 x)(py:Packed S 0 0 18 y)
 (dy:y.natDegree=D)(hi:8448<D)
 (tx:∀ j,8448<j->x.coeff j≠0->j=D\/B j)
 (ty:∀ j,8448<=j->y.coeff j≠0->j=D\/(8448<j/\B j))(hit:x.coeff 8448≠0):
 ∃ v:F[X],Packed S 0 0 18 v/\v.coeff 8448≠0 /\ ∀ j,8448<j->v.coeff j≠0->B j:=by
 obtain⟨z,cancel⟩:=trim (topHit dy (by omega)) x
 refine⟨x+C z*y,px.add (py.scale z),?_,?_⟩
 ·have z0:y.coeff 8448=0:=by by_contra n;have:=ty 8448 (by decide) n;omega
  rwa[coeff_add,coeff_C_mul,z0,mul_zero,add_zero]
 intro j ho nz
 have nd:j≠D:=by intro h;subst j;exact nz cancel
 by_cases z0:y.coeff j=0
 ·rw[coeff_add,coeff_C_mul,z0,mul_zero,add_zero] at nz
  exact(tx j ho nz).resolve_left nd
 exact((ty j ho.le z0).resolve_left nd).2
theorem uBj6(η:BF64 →+* F)
 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
 (e:S.e.natDegree=0)(dp:p.natDegree=6):Cut S 570:=by
 have dx:S.U.natDegree=3072:=by have t:=f.top;omega
 have dy:S.J.natDegree=4096:=by rw[f.jd,e,zero_add]
 obtain⟨pack,_,pu,_⟩:=f.pack (c:=6) (by omega)
 have px:Packed S 0 0 6 S.U:=(plain pu e f.en).raise (by decide)
 have py:=plain pack e f.en
 have lo:(linear η low7).natDegree<=256:=ujC η _ 8 (by decide)
 have sx:∀ j,2560<j->S.U.coeff j≠0->j=3072:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have:=ubit f e (i:=9) (by decide) (by omega) ne
  omega
 have sy:∀ j,2048<j->S.J.coeff j≠0->j=4096:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have h:=jbit f e (ueW η high7) (by omega) ne
  have:=powerWindow j (by omega) (by omega) h
  omega
 have hy:S.J.coeff 256≠0:=by
  apply jhit f e (by omega)
  rw[show (256:ℕ)=2^8 by decide,uek]
  exact(map_ne_zero η).mpr (by decide+kernel)
 have hit:(S.J^3).coeff 8448≠0:=by
  rw[cube70 S.J dy sy _ (by decide)]
  exact mul_ne_zero (powHit S.J 4096 1 (topHit dy (by decide))) hy
 have shape:∀ j,8448<j->(S.J^3).coeff j≠0->j=12288\/j=10240\/j=9216\/j=8704\/False:=by
  intro j hj ne
  rw[cube70 S.J dy sy j (by omega)] at ne
  have hh:=right_ne_zero_of_mul ne
  have b:=le_natDegree_of_ne_zero hh
  have h:=jbit f e (ueW η high7) (by omega) hh
  by_cases h2:512<j-8192
  ·have:=powerWindow _ (by omega) h2 h
   omega
  by_cases h3:j-8192=512
  ·omega
  exact False.elim (power_gap 8 _ (by omega) (by omega) h)
 have d2:(S.U^2).natDegree=6144:=by rw[natDegree_pow,dx]
 have d3:(S.U^3).natDegree=9216:=by rw[natDegree_pow,dx]
 have up:∀ j,256<j->S.U.coeff j≠0->512∣j:=by
  intro j hj ne
  exact ubit f e (i:=9) (by decide) (by omega) ne
 have up2:∀ j,512<j->(S.U^2).coeff j≠0->1024∣j:=by
  intro j hj ne
  obtain⟨k,hk,nk⟩:=uiL S.U 1 j ne
  have:=up k (by omega) nk
  omega
 obtain⟨v1,p1,h1,t1⟩:=peel76 (py.pow 3) (((plain pu e f.en).pow 4).raise (by decide))
    (by rw[natDegree_pow,dx]) (by decide) shape (by
     intro j hj ne
     obtain⟨k,hk,nk⟩:=uiL S.U 2 j ne
     have:=up k (by omega) nk
     have:=le_natDegree_of_ne_zero nk
     omega) hit
 obtain⟨v2,p2,h2,t2⟩:=peel76 p1 (py.mul (px.pow 2))
    (by rw[natDegree_mul (by intro h;rw[h,natDegree_zero] at dy;omega)
      (by intro h;rw[h,natDegree_zero] at d2;omega),dy,d2]) (by decide) t1
    (by
     intro j hj ne
     by_contra bad
     apply ne
     rw[coeff_mul]
     apply Finset.sum_eq_zero
     rintro⟨k,l⟩ mem
     have eq:k+l=j:=Finset.mem_antidiagonal.mp mem
     change S.J.coeff k*(S.U^2).coeff l=0
     by_contra hn
     have a:=left_ne_zero_of_mul hn
     have b:=right_ne_zero_of_mul hn
     have d1:=le_natDegree_of_ne_zero a
     have dd:=le_natDegree_of_ne_zero b
     have hu:=up2 l (by omega) b
     have ht:=sy k (by omega) a
     omega) h1
 obtain⟨v3,p3,h3,t3⟩:=peel76 p2 (px.pow 3) d3 (by decide) t2 (by
    intro j hj ne
    by_contra bad
    apply ne
    rw[pow_succ,coeff_mul]
    apply Finset.sum_eq_zero
    rintro⟨k,l⟩ mem
    have eq:k+l=j:=Finset.mem_antidiagonal.mp mem
    change (S.U^2).coeff k*S.U.coeff l=0
    by_contra hn
    have a:=left_ne_zero_of_mul hn
    have b:=right_ne_zero_of_mul hn
    have d1:=le_natDegree_of_ne_zero a
    have dd:=le_natDegree_of_ne_zero b
    have hu:=up l (by omega) b
    have ht:=up2 k (by omega) a
    omega) h2
 have dv:v3.natDegree=8448\/v3.natDegree=8704:=by
  have le:=le_natDegree_of_ne_zero h3
  by_cases lt:8448<v3.natDegree
  ·exact Or.inr ((t3 _ lt (topHit rfl (by omega))).resolve_right id)
  left;omega
 obtain⟨_,u70⟩:=f.axes e (T:=3072) (c:=6) (by omega) (by omega)
 rcases dv with dv|dv
 ·apply grid u70 (axis py dy (by decide)) (axis p3 dv (by decide)) 51 2 3 255 496 _ (by decide) (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have heads:12*i.val+16*j.val+33*k.val=12*i'.val+16*j'.val+33*k'.val:=by omega
   have kk:k.val=k'.val:=by omega
   ext<;>dsimp only<;>omega
  ·decide
  ·decide
 ·apply grid u70 (axis py dy (by decide)) (axis p3 dv (by decide)) 88 2 1 504 504 _ (by decide) (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have heads:6*i.val+8*j.val+17*k.val=6*i'.val+8*j'.val+17*k'.val:=by omega
   have kk:k.val=k'.val:=by omega
   ext<;>dsimp only<;>omega
  ·decide
  ·decide
theorem cut74(η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e:S.e.natDegree=0)(dp:p.natDegree=4)(nz:p.coeff 3≠0):Cut S 550:=by
 have dx:S.U.natDegree=2048:=by have t:=f.top;omega
 have dy:S.J.natDegree=4096:=by rw[f.jd,e,zero_add]
 have sq:(S.U^2).natDegree=4096:=by norm_num[natDegree_pow,dx]
 obtain⟨pack,_,pu,_⟩:=f.pack (c:=8) (by omega)
 have x:Packed S 0 0 4 S.U:=(plain pu e f.en).raise (by decide)
 have y:=plain pack e f.en
 have sy:∀ j,2048<j->S.J.coeff j≠0->j=4096:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have h:=jbit f e (ueW η high7) (by omega) ne
  have:=powerWindow j (by omega) (by omega) h
  omega
 have lo:(linear η low7).natDegree<=256:=ujC η _ 8 (by decide)
 have sx:∀ j,1536<j->S.U.coeff j≠0->j=2048:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have:=ubit f e (i:=9) (by decide) (by omega) ne
  omega
 have hit:S.U.coeff 1536≠0:=uhit f e (i:=9) (by decide) (by omega) nz
 have sxx:∀ j,2048<j->(S.U^2).coeff j≠0->j=3072\/j=4096:=by
  intro j hj ne
  obtain⟨k,hk,nk⟩:=uiL S.U 1 j ne
  have b:=le_natDegree_of_ne_zero nk
  have:=ubit f e (i:=9) (by decide) (by omega) nk
  omega
 have hit2:(S.U^2).coeff 3072≠0:=powHit S.U 1536 1 hit
 obtain⟨v,dv,pv,sv⟩:=uA8f dy sq (x.pow 2) y sxx sy hit2
 obtain⟨_,u70⟩:=f.axes e (T:=2048) (c:=4) (by omega) (by omega)
 exact uCMv u70 (axis pv dv (by decide))
  (firstMix dx dv x pv sx hit sv) (by rw[f.len];decide)
private theorem trim6144x79{x y:F[X]}{D:ℕ}{B:ℕ->Prop}
 (px:Packed S 0 0 36 x)(py:Packed S 0 0 36 y)
 (dy:y.natDegree=D)(hi:8448<D)
 (tx:∀ j,8448<j->x.coeff j≠0->j=D\/B j)
 (ty:∀ j,8448<=j->y.coeff j≠0->j=D\/(8448<j/\B j))(hit:x.coeff 8448≠0):
 ∃ v:F[X],Packed S 0 0 36 v/\v.coeff 8448≠0 /\ ∀ j,8448<j->v.coeff j≠0->B j:=by
 obtain⟨z,cancel⟩:=trim (topHit dy (by omega)) x
 refine⟨x+C z*y,px.add (py.scale z),?_,?_⟩
 ·have z0:y.coeff 8448=0:=by by_contra n;have:=ty 8448 (by decide) n;omega
  rwa[coeff_add,coeff_C_mul,z0,mul_zero,add_zero]
 intro j ho nz
 have nd:j≠D:=by intro h;subst j;exact nz cancel
 by_cases z0:y.coeff j=0
 ·rw[coeff_add,coeff_C_mul,z0,mul_zero,add_zero] at nz
  exact(tx j ho nz).resolve_left nd
 exact((ty j ho.le z0).resolve_left nd).2
theorem cut6144x79(η:BF64 →+* F)
 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
 (e:S.e.natDegree=0)(dp:p.natDegree=12):Cut S 1298:=by
 have dx:S.U.natDegree=6144:=by have t:=f.top;omega
 have dy:S.J.natDegree=4096:=by rw[f.jd,e,zero_add]
 obtain⟨pack,_,pu,_⟩:=f.pack (c:=12) (by omega)
 have px:Packed S 0 0 12 S.U:=(plain pu e f.en).raise (by decide)
 have py:=plain pack e f.en
 have lo:(linear η low7).natDegree<=256:=ujC η _ 8 (by decide)
 have sy:∀ j,2048<j->S.J.coeff j≠0->j=4096:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have h:=jbit f e (ueW η high7) (by omega) ne
  have:=powerWindow j (by omega) (by omega) h
  omega
 have hy:S.J.coeff 256≠0:=by
  apply jhit f e (by omega)
  rw[show (256:ℕ)=2^8 by decide,uek]
  exact(map_ne_zero η).mpr (by decide+kernel)
 have hit:(S.J^3).coeff 8448≠0:=by
  rw[cube70 S.J dy sy _ (by decide)]
  exact mul_ne_zero (powHit S.J 4096 1 (topHit dy (by decide))) hy
 have shape:∀ j,8448<j->(S.J^3).coeff j≠0->j=12288\/j=10240\/j=9216\/j=8704\/False:=by
  intro j hj ne
  rw[cube70 S.J dy sy j (by omega)] at ne
  have hh:=right_ne_zero_of_mul ne
  have b:=le_natDegree_of_ne_zero hh
  have h:=jbit f e (ueW η high7) (by omega) hh
  by_cases h2:512<j-8192
  ·have:=powerWindow _ (by omega) h2 h
   omega
  by_cases h3:j-8192=512
  ·omega
  exact False.elim (power_gap 8 _ (by omega) (by omega) h)
 have up:∀ j,256<j->S.U.coeff j≠0->512∣j:=by
  intro j hj ne
  exact ubit f e (i:=9) (by decide) (by omega) ne
 have up2:∀ j,512<j->(S.U^2).coeff j≠0->1024∣j:=by
  intro j hj ne
  obtain⟨k,hk,nk⟩:=uiL S.U 1 j ne
  have:=up k (by omega) nk
  omega
 have du2:(S.U^2).natDegree=12288:=by rw[natDegree_pow,dx]
 have shape1:∀ j,8448<j->(S.J^3).coeff j≠0->
    j=12288\/j=10240\/(j<=11264/\512∣j/\j≠10240):=by
  intro j hj ne
  rcases shape j hj ne with h|h|h|h|bad
  ·exact .inl h
  ·exact .inr (.inl h)
  ·subst j;decide
  ·subst j;decide
  ·exact bad.elim
 obtain⟨w,pw,hw,tw⟩:=trim6144x79 (py.pow 3) ((px.pow 2).raise (by decide))
  du2 (by decide) shape1 (by
   intro j hj ne
   have:=up2 j (by omega) ne
   have:=le_natDegree_of_ne_zero ne
   omega) hit
 have ju:(S.J*S.U).natDegree=10240:=by rw[natDegree_mul f.jn f.un,dy,dx]
 obtain⟨v,pv,hv,tv⟩:=trim6144x79 pw ((py.mul px).raise (by decide))
  ju (by decide) tw (by
   intro j hj ne
   by_contra bad
   apply ne
   rw[coeff_mul]
   apply Finset.sum_eq_zero
   rintro⟨a,b⟩ mem
   have eq:a+b=j:=Finset.mem_antidiagonal.mp mem
   change S.J.coeff a*S.U.coeff b=0
   by_contra hn
   have ha:=left_ne_zero_of_mul hn
   have hb:=right_ne_zero_of_mul hn
   have da:=le_natDegree_of_ne_zero ha
   have db:=le_natDegree_of_ne_zero hb
   have:=sy a (by omega) ha
   have:=up b (by omega) hb
   omega) hw
 have gap:8448<=v.natDegree/\v.natDegree<=9984\/10496<=v.natDegree/\v.natDegree<=11264:=by
  have ge:=le_natDegree_of_ne_zero hv
  by_cases gt:8448<v.natDegree
  ·have:=tv _ gt (topHit rfl (by omega))
   omega
  omega
 obtain⟨u,w0⟩:=f.axes e (T:=6144) (c:=12) (by omega) (by omega)
 apply grid u w0 (axis pv rfl (by omega)) 2 105 1 255 512 _ (by decide) (by rw[f.len])
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have same:k.val=k'.val:=by
   have f1:k.val=0\/k.val=1:=by omega
   have f2:k'.val=0\/k'.val=1:=by omega
   have sep:∀ a b x y:ℕ,x<256->y<256->2048*a+x=2048*b+v.natDegree+y->False:=by
    intro a b l m hl hm he
    rcases gap with h|h
    ·by_cases lt:a<=b+4<;>omega
    ·by_cases lt:a<=b+5<;>omega
   rcases f1 with h|h<;>rcases f2 with h'|h'<;>
    simp only[h,h',zero_mul,one_mul] at eq<;>try exact h.trans h'.symm
   ·exact False.elim (sep (2*i.val+3*j.val) (2*i'.val+3*j'.val) x.val x'.val x.isLt x'.isLt (by omega))
   ·exact False.elim (sep (2*i'.val+3*j'.val) (2*i.val+3*j.val) x'.val x.val x'.isLt x.isLt (by omega))
  rw[same] at eq
  have heads:2*i.val+3*j.val=2*i'.val+3*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
end u1Z
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
set_option maxHeartbeats 2700000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace unL
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{p:F[X]}(η:BF64 →+* F)
theorem relax{u v:ℕ}(h:Cut S u)(le:u<=v):Cut S v:=by
 obtain⟨r,pos,g,gn,d,w⟩:=h
 exact⟨r,pos,g,gn,d.trans_le (Nat.mul_le_mul_right _ (Nat.add_le_add_right le 1)),w⟩
private theorem uAHw(y:ℕ)(lo:2816<=y)(dy:256∣y)(a:y≠4096)(b:y≠8192) :
  Function.Injective (fun z:Fin (1+1)×Fin (16+1)×Fin (0+1)×Fin (255+1) =>
   z.1.val*8192+z.2.1.val*y+z.2.2.1.val*0+z.2.2.2.val):=by
 have aux (i j i' j' x x':ℕ)(li:i<=1)(lxx:x<=255)(lx:x'<=255)
   (h:i*8192+j*y+x=i'*8192+j'*y+x')(li':i'<=1):j<=j':=by
  by_contra! ne
  obtain⟨v,hv⟩:=Nat.exists_eq_add_of_le ne.le
  rw[hv,add_mul] at h
  have sm:v<=2:=by
   by_contra! bad
   have bound:3*2816<=v*y:=Nat.mul_le_mul bad lo
   omega
  have big:1<=v:=by omega
  interval_cases v<;>omega
 rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
 simp only[Nat.mul_zero,add_zero] at eq
 have jj:=aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
 have jj':=aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
 rw[le_antisymm jj jj'] at eq
 ext<;>dsimp only<;>omega
private theorem uDc2(f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (e:S.e.natDegree=0)(dy:S.U.natDegree=4096):Cut S 2650:=by
 have t:=f.top
 have dt:S.U.natDegree=256*S.e.natDegree+4096:=by omega
 have cc:0+max 0 p.natDegree<=16:=by omega
 obtain⟨_,v⟩:=f.axes e (T:=4096) (by omega) cc
 obtain⟨V,lo,rg,w⟩:=step6 η f e cc (by omega) dt
 by_cases small:V<256
 ·apply grid v w (flat S) 1 1 0 31 2 _ (by decide) (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hj:j.val=0\/j.val=1:=by omega
   have hj':j'.val=0\/j'.val=1:=by omega
   rcases hj with hj|hj<;>rcases hj' with hj'|hj'<;>
    simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply grid v w (flat S) 6 1 0 255 13 _ (by decide) (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hj:j.val=0\/j.val=1:=by omega
  have hj':j'.val=0\/j'.val=1:=by omega
  rcases hj with hj|hj<;>rcases hj' with hj'|hj'<;>
   simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem uDc3(f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (e:S.e.natDegree=0)(dy:S.U.natDegree=8192):Cut S 5200:=by
 have t:=f.top
 have dt:S.U.natDegree=256*S.e.natDegree+8192:=by omega
 have cc:0+max 0 p.natDegree<=32:=by omega
 obtain⟨_,v⟩:=f.axes e (T:=8192) (by omega) cc
 obtain⟨V,lo,rg,w⟩:=uBOU η f e cc (by omega) dt
 by_cases small:V<256
 ·apply grid v w (flat S) 1 1 0 63 2 _ (by decide) (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hj:j.val=0\/j.val=1:=by omega
   have hj':j'.val=0\/j'.val=1:=by omega
   rcases hj with hj|hj<;>rcases hj' with hj'|hj'<;>
    simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply grid v w (flat S) 6 1 0 255 12 _ (by decide) (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hj:j.val=0\/j.val=1:=by omega
  have hj':j'.val=0\/j'.val=1:=by omega
  rcases hj with hj|hj<;>rcases hj' with hj'|hj'<;>
   simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
theorem uAea(f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (lo:2688<=S.U.natDegree)(hi:S.U.natDegree<=3072):
  Cut S (2*S.U.natDegree/3):=by
 by_cases ep:0<S.e.natDegree
 ·exact relax (uk4.uAZf η f ep (by omega)) (by omega)
 have e:S.e.natDegree=0:=by omega
 have t:=f.top
 have cc:0+max 0 p.natDegree<=12:=by omega
 obtain⟨u,v⟩:=f.axes e (T:=S.U.natDegree) (by omega) cc
 apply grid u v (flat S) 1 16 0 255 29 _ (by decide) (by rw[f.len];decide)
 ·exact uAHw _ (by omega) (by omega) (by omega) (by omega)
 ·omega
 ·decide
theorem uAHQ(f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (lo:3200<=S.U.natDegree)(hi:S.U.natDegree<=9344):
  Cut S ((8319+164*S.U.natDegree)/256):=by
 by_cases ep:0<S.e.natDegree
 ·exact uk4.uAZf η f ep hi
 have e:S.e.natDegree=0:=by lia
 have t:=f.top
 by_cases a:S.U.natDegree=4096
 ·exact relax (uDc2 η f e a) (by omega)
 by_cases b:S.U.natDegree=8192
 ·exact relax (uDc3 η f e b) (by omega)
 have cc:0+max 0 p.natDegree<=37:=by lia
 obtain⟨u,v⟩:=f.axes e (T:=S.U.natDegree) (by omega) cc
 apply grid u v (flat S) 1 16 0 255 29 _ (by decide) (by rw[f.len];decide)
 ·exact uAHw _ (by omega) (by omega) a b
 ·lia
 ·decide
theorem uBCC(f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (lo:9472<=S.U.natDegree)(hi:S.U.natDegree<=10880):
  Cut S ((8319+S.U.natDegree)/3):=by
 by_cases ep:0<S.e.natDegree
 ·simpa using uk4.uBT6 η f ep hi
 have e:S.e.natDegree=0:=by omega
 have t:=f.top
 have cc:0+max 0 p.natDegree<=42:=by omega
 obtain⟨u,v⟩:=f.axes e (T:=S.U.natDegree) (by omega) cc
 apply grid u v (flat S) 1 16 0 255 29 _ (by decide) (by rw[f.len];decide)
 ·exact uAHw _ (by omega) (by omega) (by omega) (by omega)
 ·omega
 ·decide
private theorem uDc4(f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e:S.e.natDegree=0)(dy:S.U.natDegree=4096):Cut S 2108:=by
 have t:=f.top
 have dt:S.U.natDegree=512*S.e.natDegree+4096:=by omega
 have cc:0+max 0 p.natDegree<=8:=by omega
 obtain⟨_,v⟩:=f.axes e (T:=4096) (by omega) cc
 obtain⟨V,lo,rg,w⟩:=uBOV η f e cc (by omega) dt
 by_cases small:V<256
 ·apply grid v w (flat S) 1 1 0 63 3 _ (by decide) (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hj:j.val=0\/j.val=1:=by omega
   have hj':j'.val=0\/j'.val=1:=by omega
   rcases hj with hj|hj<;>rcases hj' with hj'|hj'<;>
    simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply grid v w (flat S) 15 1 0 255 31 _ (by decide) (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hj:j.val=0\/j.val=1:=by omega
  have hj':j'.val=0\/j'.val=1:=by omega
  rcases hj with hj|hj<;>rcases hj' with hj'|hj'<;>
   simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
theorem uC85(f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (hi:S.U.natDegree<=768):Cut S 278:=by
 by_cases ep:0<S.e.natDegree
 ·exact relax (uk4.uARl η f ep (by omega)) (by omega)
 have t:=f.top
 exact relax (utN.rank72 η f (by omega) (by omega)) (by decide)
theorem uC86(f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (lo:1024<=S.U.natDegree)(hi:S.U.natDegree<=3840):
  Cut S ((S.U.natDegree-160)/2):=by
 by_cases ep:0<S.e.natDegree
 ·exact relax (uk4.uARl η f ep (by omega)) (by omega)
 have e:S.e.natDegree=0:=by lia
 have t:=f.top
 by_cases dp:p.natDegree<=2
 ·exact relax (utN.rank72 η f e dp) (by omega)
 by_cases d:p.natDegree=4
 ·by_cases miss:p.coeff 3=0
  ·exact relax (utN.rank74 η f e d.le miss) (by omega)
  exact relax (u1Z.cut74 η f e d miss) (by omega)
 by_cases d3:p.natDegree=3
 ·obtain⟨u,v⟩:=f.axes e (T:=1536) (c:=3) (by omega) (by omega)
  apply grid u v (flat S) 6 7 0 255 52 _ (by decide) (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  ·lia
  ·decide
 by_cases d5:p.natDegree=5
 ·obtain⟨u,v⟩:=f.axes e (T:=2560) (c:=5) (by omega) (by omega)
  apply grid u v (flat S) 2 6 0 255 20 _ (by decide) (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  ·lia
  ·decide
 by_cases d6:p.natDegree=6
 ·obtain⟨u,v⟩:=f.axes e (T:=3072) (c:=6) (by omega) (by omega)
  apply grid u v (flat S) 2 5 0 255 17 _ (by decide) (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  ·lia
  ·decide
 by_cases d7:p.natDegree=7
 ·obtain⟨u,v⟩:=f.axes e (T:=3584) (c:=7) (by omega) (by omega)
  apply grid u v (flat S) 2 4 0 255 14 _ (by decide) (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  ·lia
  ·decide
 lia
theorem uC87(f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (lo:4096<=S.U.natDegree)(hi:S.U.natDegree<=6144):
  Cut S ((S.U.natDegree+120-128*S.e.natDegree)/2):=by
 have t:=f.top
 by_cases ep:0<S.e.natDegree
 ·exact relax (uk4.uARl η f ep (by omega)) (by omega)
 have e:S.e.natDegree=0:=by lia
 by_cases a:S.U.natDegree=4096
 ·exact relax (uDc4 η f e a) (by omega)
 by_cases d9:p.natDegree=9
 ·obtain⟨u,v⟩:=f.axes e (T:=4608) (c:=9) (by omega) (by omega)
  apply grid u v (flat S) 2 2 0 255 8 _ (by decide) (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  ·lia
  ·decide
 by_cases d10:p.natDegree=10
 ·obtain⟨u,v⟩:=f.axes e (T:=5120) (c:=10) (by omega) (by omega)
  apply grid u v (flat S) 2 2 0 255 8 _ (by decide) (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  ·lia
  ·decide
 by_cases d11:p.natDegree=11
 ·obtain⟨u,v⟩:=f.axes e (T:=5632) (c:=11) (by omega) (by omega)
  apply grid u v (flat S) 2 1 0 127 5 _ (by decide) (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  ·lia
  ·decide
 by_cases d12:p.natDegree=12
 ·obtain⟨u,v⟩:=f.axes e (T:=6144) (c:=12) (by omega) (by omega)
  apply grid u v (flat S) 2 2 0 255 8 _ (by decide) (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  ·lia
  ·decide
 lia
theorem uC87_4608(f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e:S.e.natDegree=0)(dp:p.natDegree=9):Cut S 642:=by
 have t:=f.top
 obtain⟨u,v⟩:=f.axes e (T:=4608) (c:=9) (by omega) (by omega)
 apply grid u v (flat S) 8 63 0 511 504 642 (by decide) (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
theorem uC87_5120(f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e:S.e.natDegree=0)(dp:p.natDegree=10):Cut S 1090:=by
 have t:=f.top
 obtain⟨u,v⟩:=f.axes e (T:=5120) (c:=10) (by omega) (by omega)
 apply grid u v (flat S) 4 105 0 1023 509 1090 (by decide) (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>lia
 ·lia
 ·decide
theorem uC87_5632(f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e:S.e.natDegree=0)(dp:p.natDegree=11):Cut S 694:=by
 have t:=f.top
 obtain⟨u,v⟩:=f.axes e (T:=5632) (c:=11) (by omega) (by omega)
 apply grid u v (flat S) 10 55 0 511 506 694 (by decide) (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>lia
 ·lia
 ·decide
theorem uC87_6144(f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e:S.e.natDegree=0)(dp:p.natDegree=12):Cut S 2080:=by
 have t:=f.top
 obtain⟨u,v⟩:=f.axes e (T:=6144) (c:=12) (by omega) (by omega)
 apply grid u v (flat S) 2 170 0 2047 507 2080 (by decide) (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>lia
 ·lia
 ·decide
end unL
end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitJClose53
