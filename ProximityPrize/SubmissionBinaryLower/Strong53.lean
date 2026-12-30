import ProximityPrize.SubmissionBinaryLower.EvenTotal74
import ProximityPrize.SubmissionBinaryLower.EvenWeight74
import ProximityPrize.SubmissionBinaryLower.Charge32Extra71
import ProximityPrize.SubmissionBinaryLower.FlatJoint71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.HighLayer71
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
import ProximityPrize.SubmissionBinaryLower.Extra53
local notation "OF" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OC" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
section UnitNativeEven53
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] LY
noncomputable section
section
section NewGrid
variable {F:Type} [Field F] {S:Source F} {a b p:F[X]}
private theorem Dbv (f:Frame S 256 8192 a b p)
  (lo:4096<S.U.natDegree) (hi:S.U.natDegree<4480):
  Cut S ((8192+3*S.U.natDegree)/5):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=33:=by omega
 by_cases small:S.e.natDegree=16
 .by_cases eq:S.U.natDegree=4224
  .have step:S.U.natDegree=256*S.e.natDegree+128:=by omega
   obtain ⟨u,v⟩:=f.Ag5 rfl step cc
   apply oD u v (flat S) 1 3 0 127 6 _ (by decide)
    (by rw[f.len];decide)
   .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext<;>dsimp only<;>omega
   .omega
   .decide
  .have step:S.U.natDegree=256*S.e.natDegree+256:=by omega
   obtain ⟨u,v⟩:=f.Ag5 rfl step cc
   apply oD u v (flat S) 1 3 0 127 6 _ (by decide)
    (by rw[f.len];decide)
   .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext<;>dsimp only<;>omega
   .omega
   .decide
 .let T:=S.U.natDegree-256*S.e.natDegree
  have low:512<=T:=by unfold T;omega
  have high:T<=4352:=by unfold T;omega
  have step:S.U.natDegree=256*S.e.natDegree+T:=by unfold T;omega
  obtain ⟨u,v⟩:=f.Ag5 rfl step cc
  apply oD u v (flat S) 2 1 0 330 5 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hj:j.val=0\/j.val=1:=by omega
   have hj':j'.val=0\/j'.val=1:=by omega
   rcases hj with hj|hj<;>rcases hj' with hj'|hj'<;>
    simp only[hj,hj',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
  .omega
  .decide
end NewGrid
structure LTO (H z y m:ℤ):Prop extends HX4 H z y m where
 Oek:H=16->31000<=y\/192*m<=2097152+67*y
 TF3:H=64->(y<=8320/\5*m<=8192+3*y)\/65536+z<=8*y
 TFz:H=32->y<=15744->384*m<=2097152+16*z+131*y
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
private theorem L7 (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem Oyc (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.WT B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (ON:Finset L):
  let U:=ACN (C A.eta) B.num B.den
  LTO ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (AM7 (A.WT B) U ON):=by
 intro U
 refine ⟨GXt A B j J e jn en gd ed num ON,?_,?_,?_⟩
 .intro hh
  have h4:j=4:=L7 _ 4 hh
  subst j
  exact SNR A B J e jn en gd ed num ON
 .intro hh
  have h6:j=6:=L7 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=BK6 A B 6 J e jn en gd ed num ON ABx AAZ 8192
   (by decide) (udv emb ABx 7 ujt.1 ujt.2) Ci1
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->AM7 (A.WT B) U ON<=(M:ℤ) at bound
  by_cases ZU:65536+B.den.natDegree<=8*U.natDegree
  .exact .inr (by omega)
  have yL:=(GXt A B 6 J e jn en gd ed num ON).Oem (by decide)
  change ((U.natDegree:ℤ)<=8320/\3*AM7 (A.WT B) U ON<=8448+(U.natDegree:ℤ))\/65536+(B.den.natDegree:ℤ)<=8*(U.natDegree:ℤ) at yL
  refine .inl ⟨by omega,?_⟩
  by_cases sm:S.U.natDegree<=4096
  .have:=bound _ (f.witness (f.direct _ le_rfl))
   omega
  by_cases md:S.U.natDegree<4480
  .have:=bound _ (f.witness (Dbv f (by omega) md))
   omega
  omega
 .intro hh hy
  have h5:j=5:=L7 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=BK6 A B 5 J e jn en gd ed num ON ZN AHY 16384
   (by decide) (udv emb ZN 6 unQ.1 unQ.2) CRg
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->AM7 (A.WT B) U ON<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=8192
  .have:=bound _ (f.witness (f.direct _ le_rfl))
   omega
  have j0:S.J.natDegree=S.e.natDegree+16384:=f.jd
  let c:=S.e.natDegree+S.U.natDegree/128
  let M:=(S.J.natDegree+S.U.natDegree+3*c)/3
  have q:=f.smallSquare c (3*c) M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by unfold M;omega) (by omega)
  have:=bound _ (f.witness q)
  unfold M c at this
  omega
end
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
section
private theorem LR (data:A.AFC B r) (x:L) (m:ℤ) {kind:ZR}
 (site:BYj D x kind) (pr:AIk kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 0<n.Np ->n.RE=0 ->0<n.Ajb ->n.AUI=0:=by
 intro n hg hz ha
 have away:kind.isNode=0:=by
  have node:=pr.BO2
  change kind.isNode=1 ->n.RE=(if 0<n.Np then 1 else 0) at node
  rw[if_pos hg,hz] at node
  have Iks:kind.isNode=0\/kind.isNode=1:=by cases kind<;>decide
  omega
 have loc:LY*A.Ow.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.Ow.A1h
 have cp:IsCoprime A.G A.Ow.den:=by
  obtain ⟨u,v,h⟩:=A.Ow.coprime
  let iv:=C A.gamma⁻¹
  have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,<-C_mul,inv_mul_cancel₀ A.AoP,map_one]
  refine ⟨u*iv,v-u*iv*A.nu,?_⟩
  unfold Ym.G Brl
  calc
   _=u*(iv*C A.gamma)*A.Ow.num+v*A.Ow.den:=by ring
   _=_:=by rw[unit,mul_one,h]
 have mn:LY≠0:=by
  intro z
  have h:=ucP.udu
  rw[z,natDegree_zero] at h
  omega
 have O:ord x (ext (KT LY))=0:=site.site_values.1.trans away
 change 0<ord x (ext (KT A.G)) at ha
 change ord x (ext (KT A.Y))=0
 rw[ucj] at ha O ⊢
 have gm:(A.G.map jK).eval x=0:=by
  by_contra nx
  rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
  exact lt_irrefl _ ha
 have dm:(A.Ow.den.map jK).eval x≠0:=by
  intro en
  obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
  have H:=congrArg (eval x) h
  change (u*A.G.map jK+v*A.Ow.den.map jK).eval x=(1:L[X]).eval x at H
  simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
  exact zero_ne_one H
 have mm:(LY.map jK).eval x≠0:=by
  intro z
  have u:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr mn)).mpr z
  omega
 have ym:(A.Y.map jK).eval x≠0:=by
  intro z
  have H:=congrArg (fun p:K[X]=>(p.map jK).eval x) loc
  simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,eval_mul,eval_pow,eval_add,
   z,gm,mul_zero,zero_pow (by decide:(4:ℕ)≠0),add_zero] at H
  exact mul_ne_zero mm (pow_ne_zero 4 dm) H
 rw[rootMultiplicity_eq_zero ym,Nat.cast_zero]
def u9V (x:ℕ->ℚ) (z db dt back δ:ℚ):Prop:=
 IaQ x z db δ back \/
 ∃P:ℤ,MY.uwV P/\
  (32<=P/\ T60.FXB P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (QY x) (LV x)
   (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))/\
  MY.upH .even P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (QY x) (LV x)
   (x 4+x 5) (x 5) (x 6) (x 8-z)
theorem SBL (data:A.AFC B r) (input:AaX A r)
  (MG Qw tP:K[X]) (cn:MG≠0) (pn:Qw≠0) (tn:tP≠0) (AT3:um0 data MG Qw tP)
  (j:ℕ) (level:4<=j) (ZU:32<=((2^j:ℕ):ℤ))
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
  (DE3:E1y data j) (L6:Ou (rho data)=0)
  :u9V (SV A B r)
   ((uby.Px (D.gj 2)).natDegree:ℚ) MG.natDegree Qw.natDegree
   (ujD D MG Qw) tP.natDegree:=by
 right
 let H:=((2^j:ℕ):ℤ)
 let g:=ext (KT (A.WT B))
 let rv:=ext R
 let k:=ext A.AY2
 let d:=ext (A.AZE B)
 let y:=ext (A.AHp B)
 let ADK:=KT (D.gj 2)
 let db:=ext (KT MG)
 let dt:=ext (KT Qw)
 let ds:=ext (KT tP)
 let ON:Finset L:=((
  ((((AAa g ∪ AAa rv) ∪ (AAa k ∪ AAa d)) ∪
   (AAa y ∪ (uil D ∪ ui8 D))) ∪ AAa (ext ADK)) ∪
   ((D.gj 2).map jK).roots.toFinset) ∪ AAa db) ∪ (AAa dt ∪ AAa ds) ∪
   (AAa (ext A.Ow.next) ∪ AAa (T60.ur9 A))
 let joint:=ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) ON
 have CXM:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[lB,natDegree_pow] at d
  exact d
 have sds:AAa ds ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have I7W:Mb ds=tP.natDegree:=by rw[uec jK _ (AXR tn)];exact AAJ _
 have sdb:AAa db ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have Lg:AAa dt ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have I7V:Mb db=MG.natDegree:=by rw[uec jK _ (AXR cn)];exact AAJ _
 have LP:Mb dt=Qw.natDegree:=by rw[uec jK _ (AXR pn)];exact AAJ _
 have sg:AAa g ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sr:AAa rv ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sk:AAa k ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sd:AAa d ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sy:AAa y ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sv:uil D ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sb:ui8 D ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sa:AAa (ext ADK) ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 let odd (x:L):=ord x (ext ADK)%2
 have Ar7:(∑ x∈ON,odd x)=((uby.Px (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc ON (by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,ADK]
  rw[ucj];omega
 have Ay7:(∑ x∈ON,ord x (ext ADK))=((D.gj 2).natDegree:ℤ):=by
  rw[yA (ext ADK) ON sa,uec jK ADK (AXR D.ucc)]
  exact AAJ _
 have bd:(∑x∈ON,(uhB D MG Qw x:ℤ))<=(ujD D MG Qw:ℤ):=by exact_mod_cast usT D MG Qw ON
 have low:=umP D ON
 have charge:=u09 A B j J e Jn en df lB Zm ON
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 obtain ⟨mn,dz,dy,dc⟩:=IDs A B input.bn input.width j J e lB Zm ON
 have Aa9:=ucG.usJ A B j J e Jn en lB Zm CXM ON
 have FDh:=ucG.IAq
   (fun f h y=>ucG.uADG.IBZ (algebraMap BF64 _) f h y)
   A B j J e Jn en df lB Zm CXM ON
 have levels:=(MY.IAz j H rfl ZU).1
 let U:=Mb A.P+Mb B.next+((ACN (C A.eta) B.num B.den).natDegree:ℤ)
 have later (P:ℤ) (d':MY.Ka) (OA:MY.ubJ P H)
   (eligible:MY.TE .even P d') (x:L) (_:x∈ON):
   0<=d'.val (ord x k-2*ord x db-ord x dt) (2*ord x d+ord x y-ord x db-ord x dt-ord x ds)
    (ord x y) (ord x g-ord x rv+ord x db-ord x ds) (ord x (ext ADK)-odd x-d'.offset*ord x dt) (ord x g)
    (uf0 j J x) (uem D x) (udQ D x) (oM D x)
    (uhB D MG Qw x:ℤ) (2*ord x ds) 0 0 0 0 (if 0<ord x g then ord x y else 0):=by
  obtain ⟨kind,AGx⟩:=ujT D input.Kw x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.Kw input.ADn x AGx
  obtain ⟨_,ai,av⟩:=AGx.site_values
  let n:=data.pointNumbers x m
  change AIk kind n at pr
  have hg:=uk9 j J Jn x
  have hz:=uk9 j e en x
  dsimp only at hg hz
  rw[<-lB] at hg
  rw[<-Zm] at hz
  have AQT:H∣n.Np:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have Ab2:H∣n.kU:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:uf0 j J x=n.Np-H*((n.Np/H)%2):=by
   change uf0 j J x=
    ord x (ext (KT (A.WT B)))-H*(ord x (ext (KT (A.WT B)))/H % 2)
   have hd':((2^j:ℕ):ℤ)∣ord x (ext (KT (A.WT B))):=AQT
   dsimp only[H]
   rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
  have km:H∣2*(n.tE-(2*n.Xq+n.RE)+
    (n.Np-n.W4)):=by
   have h:=DE3 x m pr
   dsimp only at h
   rw[show 2*(n.tE-(2*n.Xq+n.RE)+
    (n.Np-n.W4))=
    2*(n.kU+n.tE-(2*n.Xq+n.RE)+
    (n.Np-n.W4))-2*n.kU by ring]
   exact dvd_sub h (dvd_mul_of_dvd_right Ab2 2)
  rw[ai,av]
  have bcz:kind=.zero ->uem D x=0:=by intro h;subst kind;exact up1 AGx
  obtain ⟨hh,YF,_,_⟩:=BhO j level
  have one:=IEf (D:=D) x
  rw[ai] at one
  have BtH:0<=uem D x:=by unfold uem;split<;>decide
  have hs:=data.S_order_lower A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.Kw input.ADn x
  rw[ai,av] at hs
  have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.Kw input.ADn x AGx MG Qw pr
  have AOE:=data.utH input.p2 input.q2 input.r2 MG Qw x AGx pr input.bn input.qn direct
  have valid:=eligible.2.2.2
  rw[ite_eq_left rfl] at valid
  obtain ⟨dz',_,good⟩:=valid
  have val:=(AT3 x m kind AGx pr).even53 pr BtH one bcz hs (Int.natCast_nonneg _) AOE
   hh YF AQT hc km dz' OA good (LR data x m AGx pr)
  simp only[MY.Ka.AGx,MY.Ka.val,dz',zero_mul] at val ⊢
  exact val
 have BF5:=MY.Rh3 (db:=(MG.natDegree:ℤ)) (dt:=(Qw.natDegree:ℤ))
  (δ:=(tP.natDegree:ℤ)) (R:=Mb R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=((D.gj 2).natDegree:ℤ)-((uby.Px (D.gj 2)).natDegree:ℤ))
  (S:=0) (x:=0) («L»:=0) Aa9 FDh (by positivity) mn charge (by simp;positivity) dz dy dc
  (dvd_zero _) hk low bd (Or.inr rfl) (by simp[MY.CXC]) (by
   intro P d' OA eligible
   have valid:=eligible.2.2.2
   rw[ite_eq_left rfl] at valid
   have total:=Finset.sum_nonneg (later P d' OA eligible)
   have zero:=valid.1
   simp only[MY.Ka.val,zero,zero_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
    yA g ON sg,yA rv ON sr,yA k ON sk,
    yA d ON sd,yA y ON sy,uo9 D input.Kw ON sv,
    urE D ON sb,Ar7,Ay7,yA db ON sdb,yA dt ON Lg,
    yA ds ON sds,I7V,LP,I7W,Finset.sum_const_zero] at total ⊢
   rw[hg,hy,hr,hd] at total
   exact total)
 unfold U at BF5
 push_cast at BF5
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at BF5
 simp only[SV] at BF5
 push_cast at BF5
 refine ⟨min H 2048,levels,⟨le_min ZU (by decide),?_⟩,?_⟩
 .constructor
  .intro hp
   have hj:j=5:=by
    have val:H=32:=by omega
    have pow:(2:ℕ)^j=2^5:=by exact_mod_cast (show ((2^j:ℕ):ℤ)=((2^5:ℕ):ℤ) from val)
    exact Nat.pow_right_injective (by decide:2>(1:ℕ)) pow
   subst j
   have sf:AAa (ext A.Ow.next)⊆ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
   have st:AAa (T60.ur9 A)⊆ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
   have CfB:=T60.O0s data input J e Jn en lB Zm DE3 L6 ON sg sr sk sd sy sv sb sf st Ay7 Ar7
   push_cast at CfB
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at CfB
   rw[u5t (A:=A) (B:=B) (r:=r)] at CfB
   refine ⟨_,_,BF5.1,?_,BF5.2.2⟩
   simp only[SV] at CfB ⊢
   push_cast at CfB ⊢
   exact CfB
  .intro hp
   have hH:H=64 \/H=128:=by omega
   have hj:5<=j:=by
    by_contra! h
    have small:(2:ℕ)^j<=2^4:=Nat.pow_le_pow_right (by decide) (by omega)
    have Ln:H<=16:=by dsimp only [H];exact_mod_cast small
    omega
   have sf:AAa (ext A.Ow.next)⊆ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
   have st:AAa (T60.ur9 A)⊆ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
   have CfB:=T60.O0t data input j hj hH J e Jn en lB Zm DE3 L6 ON sg sr sk sd sy sv sb sf st Ay7 Ar7
   push_cast at CfB
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at CfB
   rw[u5t (A:=A) (B:=B) (r:=r)] at CfB
   have eq:min H 2048=H:=min_eq_left (by omega)
   refine ⟨_,_,BF5.1,?_,BF5.2.2⟩
   simp only[SV] at CfB ⊢
   push_cast at CfB ⊢
   rw[eq]
   exact CfB
 simp only[SV]
 push_cast
 exact ⟨_,_,_,_,BF5⟩
section
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
theorem OXd {i b v k r e w a g c D db ds H:ℤ}
 (h:EHn i b v k r e w a g c D db ds H)
 (m:Fll i b v k r e w a g ds):
  0<=157059470456*i-275329741528*v+73681085305*k+63983785459*r+15589253852*e-83378385151*w+17491926772*(a-a%2)+29091899538*c-184432632320*ds:=by
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=h
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 obtain ⟨src,pos⟩:=m
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 let N:=D/2
 have K5:2*N<=D:=by clear * - ii; dsimp only[N];omega
 have K9:D<=2*N+1:=by clear * - ii; dsimp only[N];omega
 let A:=a/2
 let G:=g/16
 let C:=c/32
 let Lq:=(k-r+w)/8
 let B:=Lq/2
 let R:=(r-e)/2
 let S:=ds/2
 let Zh:=if 0<g then e else 0
 have eqA:a-a%2=2*A:=by clear * - ii; dsimp only[A];omega
 have a0:2*A<=a:=by clear * - ii; dsimp only[A];omega
 have a1:a<=2*A+1:=by clear * - ii; dsimp only[A];omega
 have eqG:g=16*G:=by clear * - gd;dsimp only[G];omega
 have K4:c=32*C:=by clear * - hc gd G;dsimp only[C,G];omega
 have c0:c<=g:=by clear * - hc;clear * - hc;omega
 have c1:g<=c+16:=by clear * - hc;clear * - hc;omega
 have K2:k-r+w=8*Lq:=by clear * - km;dsimp only[Lq];omega
 have b0:2*B<=Lq:=by clear * - ii; dsimp only[B];omega
 have b1:Lq<=2*B+1:=by clear * - ii; dsimp only[B];omega
 have sL:r-e=2*R:=by clear * - er;dsimp only[R];omega
 have s0:2*S<=ds:=by clear * - ii; dsimp only[S];omega
 have s1:ds<=2*S+1:=by clear * - ii; dsimp only[S];omega
 have ABM:2*B-Lq<=D:=by
  clear * - loU zd ord
  dsimp only[B,Lq]
  omega
 have af:5*ds-2*S<=a:=by
  clear * - pos an
  by_cases dp:0<ds
  .have ht:=(pos dp).2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have det:3*ds-2*S<=k+i:=by
  clear * - pos kn
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have K3:4*v-3*i+b<=2*k-w-4*ds+2*S:=by
  clear * - pos so
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have L5:ds=0\/v=0:=by
  clear * - pos d0
  by_cases dp:0<ds
  .exact Or.inr (pos dp).1
  .exact Or.inl (by omega)
 have A2d:ds=0\/g=0\/e=i:=by
  clear * - pos gn d0
  by_cases dp:0<ds
  .by_cases gp:0<g
   .exact Or.inr (Or.inr ((pos dp).2.2.2.2.1 gp))
   .exact Or.inr (Or.inl (by omega))
  .exact Or.inl (by omega)
 have sh:ds=0\/w<=r+i\/2*g-i<=r\/w<=2*r-7*ds+4*S+i:=by
  clear * - pos d0
  by_cases dp:0<ds
  .have t:=(pos dp).2.2.2.2.2;dsimp only[S];omega
  .exact Or.inl (by omega)
 have K7:g=0\/i=0\/e=1:=by clear * - src ii iv vn gn;omega
 have K8:v=0\/a=1:=OF av vn iv ii
 have high:w<=r+i\/(w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=cs.imp_right (fun d=>⟨d.1,d.2.1,d.2.2.1⟩)
 have gl:g=0\/16<=g:=by clear * - gn gd;clear * - gn gd;omega
 have size:g=0\/(g=16\/(32<=g/\2*g<=3*c)):=by
  clear * - gn gd hc
  omega
 have vz:v=0\/g=0\/e=1:=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,ve,_⟩
  .omega
  .omega
 have zlo:0<=Zh:=by clear * - en;dsimp only[Zh];split<;>omega
 have K6:Zh<=e:=by clear * - en;dsimp only[Zh];split<;>omega
 have Kj:(g=0/\Zh=0)\/(16<=g/\Zh=e):=by clear * - gl;dsimp only[Zh];split<;>omega
 have zz:g>=16\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  clear * - parts ii iv vn K2 gl
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,_⟩
  .refine .inr ⟨hw,by omega,?_,by omega⟩
   rcases eq_or_ne v 1 with hv|hv
   .obtain ⟨vr,vl,vn⟩:=three hv;omega
   .omega
  .omega
 have gp:g=0\/(g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/
   (k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/
   (w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,_,⟨q,s,t,_,u⟩|⟨q,nd,vr,_,hn,alt⟩|⟨q,s,t,_⟩⟩
  .exact .inl gz
  .exact .inr (.inl ⟨q,by omega,t,u⟩)
  .dsimp only[N];exact .inr (.inr (.inl ⟨q,by omega,by omega,by omega⟩))
  .exact .inr (.inr (.inr ⟨q,s,t⟩))
 rw[eqA] at dt ⊢
 change 0<=157059470456*i-275329741528*v+73681085305*k+63983785459*r+15589253852*e-83378385151*w+17491926772*(2*A)+29091899538*c-184432632320*ds
 by_contra! hn
 have hf:157059470456*i-275329741528*v+73681085305*k+63983785459*r+15589253852*e-83378385151*w+17491926772*(2*A)+29091899538*c-184432632320*ds<= -1:=OC hn
 rcases high with q0z0|⟨q0z1x0,q0z1x1,q0z1x2⟩
 .rcases L5 with q1z0|q1z1
  .rcases UM v (0) with q2z0|q2z1
   .linarith only[hf,dt,bn,en,rn,cn,s0,K3,q0z0,q1z0,q2z0]
   .rcases UM Lq (0) with q3z0|q3z1
    .rcases UM Lq (-1) with q5z0|q5z1
     .linarith only[hf,dt,ii,bn,iv,en,rn,so,cn,K2,q1z0,q5z0]
     .rcases UM k (1) with q6z0|q6z1
      .linarith only[hf,bn,iv,rn,so,K2,q2z1,q5z1,q6z0]
      .linarith only[hf,dt,ii,bn,iv,en,so,cn,K2,q1z0,q3z0,q6z1]
    .linarith only[hf,dt,ii,bn,iv,en,so,cn,K2,q0z0,q1z0,q3z1]
  .linarith only[hf,dt,bn,en,so,cn,s0,det,K3,q0z0,q1z1]
 .rcases UM Lq (0) with q1z0|q1z1
  .linarith only[hf,dt,d0,bn,en,cn,K2,s0,K3,q0z1x1,q1z0]
  .rcases gl with q2z0|q2z1
   .linarith only[hf,dt,ii,bn,iv,en,cn,a0,K2,s0,K3,q0z1x0,q0z1x2,q1z1,q2z0]
   .rcases sh with q3z0|q3z1|q3z2|q3z3
    .rcases K7 with q4z0|q4z1|q4z2
     .linarith only[hf,dt,ii,bn,iv,en,cn,a0,K2,s0,K3,q0z1x0,q0z1x2,q1z1,q4z0]
     .rcases vz with q5z0|q5z1|q5z2
      .rcases size with q6z0|q6z1
       .linarith only[hf,dt,ii,bn,iv,en,cn,a0,K2,s0,K3,q0z1x0,q0z1x2,q1z1,q6z0]
       .rcases q6z1 with q7z0|⟨q7z1x0,q7z1x1⟩
        .rcases UM Lq (2) with q8z0|q8z1
         .rcases UM A (0) with q9z0|q9z1
          .rcases UM Lq (1) with q10z0|q10z1
           .linarith only[hf,dt,bn,en,so,an,cn,K2,q0z1x0,q2z1,q3z0,q4z1,q5z0,q10z0]
           .rcases UM R (6) with q11z0|q11z1
            .rcases UM w (19) with q12z0|q12z1
             .linarith only[hf,dt,ii,an,cn,K2,sL,q0z1x0,q2z1,q3z0,q5z0,q10z1,q11z0,q12z0]
             .linarith only[hf,bn,vn,so,a1,K2,q0z1x0,q4z1,q7z0,q8z0,q9z0,q12z1]
            .linarith only[hf,ii,en,cn,a1,K2,sL,q0z1x0,q3z0,q5z0,q7z0,q9z0,q10z1,q11z1]
          .linarith only[hf,bn,en,so,cn,a0,K2,q0z1x0,q2z1,q3z0,q4z1,q5z0,q8z0,q9z1]
         .rcases UM Lq (3) with q10z0|q10z1
          .rcases UM R (6) with q11z0|q11z1
           .rcases UM A (0) with q12z0|q12z1
            .rcases UM R (5) with q13z0|q13z1
             .rcases UM w (21) with q14z0|q14z1
              .linarith only[hf,dt,ii,eu,an,cn,K2,sL,q0z1x0,q2z1,q3z0,q5z0,q8z1,q10z0,q13z0,q14z0]
              .linarith only[hf,dt,ii,eu,cn,K2,sL,q0z1x2,q3z0,q4z1,q5z0,q7z0,q8z1,q10z0,q13z0,q14z1]
             .linarith only[hf,ii,en,cn,a1,K2,sL,q0z1x0,q3z0,q5z0,q7z0,q8z1,q12z0,q13z1]
            .rcases UM R (5) with q14z0|q14z1
             .linarith only[hf,vn,eu,a0,sL,q0z1x0,q0z1x1,q2z1,q4z1,q12z1,q14z0]
             .rcases UM w (22) with q15z0|q15z1
              .linarith only[hf,ii,en,cn,K2,sL,q3z0,q5z0,q8z1,q12z1,q14z1,q15z0]
              .rcases UM k (13) with q16z0|q16z1
               .linarith only[hf,en,K2,sL,q0z1x2,q4z1,q7z0,q8z1,q14z1,q16z0]
               .linarith only[hf,ii,cn,a1,K2,sL,q0z1x0,q3z0,q5z0,q7z0,q10z0,q11z0,q15z1,q16z1]
           .rcases UM k (13) with q12z0|q12z1
            .linarith only[hf,en,K2,sL,q0z1x2,q4z1,q7z0,q8z1,q11z1,q12z0]
            .linarith only[hf,ii,en,cn,a1,K2,sL,q0z1x0,q3z0,q5z0,q7z0,q10z0,q11z1,q12z1]
          .linarith only[hf,dt,en,rn,cn,K2,q0z1x2,q3z0,q5z0,q7z0,q10z1]
        .rcases UM Lq (5) with q8z0|q8z1
         .linarith only[hf,dt,bn,en,so,K2,q0z1x1,q3z0,q7z1x0,q7z1x1,q8z0]
         .rcases UM G (2) with q9z0|q9z1
          .linarith only[hf,dt,en,eqG,K2,q0z1x1,q0z1x2,q3z0,q5z0,q7z1x1,q8z1,q9z0]
          .rcases UM Lq (8) with q10z0|q10z1
           .linarith only[hf,dt,bn,en,so,eqG,c1,K2,q0z1x1,q3z0,q9z1,q10z0]
           .linarith only[hf,dt,ii,bn,vn,en,so,a1,c1,K2,q0z1x0,q0z1x1,q3z0,q10z1]
      .linarith only[hf,q2z1,q5z1]
      .rcases size with q6z0|q6z1
       .linarith only[hf,q2z1,q6z0]
       .rcases q6z1 with q7z0|⟨q7z1x0,q7z1x1⟩
        .rcases UM Lq (2) with q8z0|q8z1
         .rcases UM k (11) with q11z0|q11z1
          .rcases UM R (6) with q12z0|q12z1
           .rcases K8 with q13z0|q13z1
            .rcases UM k (9) with q14z0|q14z1
             .linarith only[hf,dt,bn,vn,so,an,cn,q0z1x0,q2z1,q3z0,q4z1,q5z2,q14z0]
             .linarith only[hf,dt,ii,eu,cn,K2,sL,q3z0,q8z0,q12z0,q13z0,q14z1]
            .linarith only[hf,bn,vn,eu,so,K2,sL,q0z1x0,q2z1,q4z1,q8z0,q12z0,q13z1]
           .linarith only[hf,dt,bn,so,cn,a1,sL,q0z1x0,q3z0,q4z1,q5z2,q7z0,q11z0,q12z1]
          .linarith only[hf,dt,ii,iv,cn,a1,K2,q0z1x0,q3z0,q5z2,q7z0,q8z0,q11z1]
         .rcases K8 with q10z0|q10z1
          .rcases UM w (21) with q11z0|q11z1
           .linarith only[hf,dt,ii,an,cn,K2,q0z1x0,q2z1,q3z0,q5z2,q8z1,q10z0,q11z0]
           .rcases UM Lq (3) with q12z0|q12z1
            .rcases UM A (0) with q13z0|q13z1
             .linarith only[hf,a1,q0z1x0,q0z1x2,q4z1,q5z2,q7z0,q11z1,q13z0]
             .rcases UM k (13) with q14z0|q14z1
              .linarith only[hf,K2,q0z1x2,q4z1,q5z2,q7z0,q8z1,q11z1,q14z0]
              .linarith only[hf,ii,cn,a1,K2,q0z1x0,q3z0,q5z2,q7z0,q10z0,q12z0,q13z1,q14z1]
            .linarith only[hf,ii,cn,a1,K2,q0z1x0,q0z1x1,q0z1x2,q3z0,q5z2,q7z0,q10z0,q12z1]
          .rcases UM R (5) with q11z0|q11z1
           .linarith only[hf,eu,sL,q0z1x0,q0z1x2,q2z1,q4z1,q10z1,q11z0]
           .linarith only[hf,ii,iv,cn,a1,K2,sL,q0z1x0,q3z0,q5z2,q7z0,q8z1,q10z1,q11z1]
        .linarith only[hf,dt,ii,bn,so,a1,q0z1x0,q0z1x1,q0z1x2,q3z0,q5z2,q7z1x1]
     .rcases size with q5z0|q5z1
      .linarith only[hf,q2z1,q5z0]
      .rcases q5z1 with q6z0|⟨q6z1x0,q6z1x1⟩
       .rcases UM Lq (3) with q7z0|q7z1
        .rcases K8 with q8z0|q8z1
         .rcases UM Lq (2) with q11z0|q11z1
          .rcases UM A (1) with q12z0|q12z1
           .rcases UM R (6) with q13z0|q13z1
            .rcases UM Lq (1) with q14z0|q14z1
             .linarith only[hf,dt,bn,iv,so,an,cn,K2,q0z1x0,q2z1,q3z0,q4z2,q8z0,q14z0]
             .rcases UM w (19) with q15z0|q15z1
              .linarith only[hf,dt,ii,an,cn,K2,q0z1x0,q2z1,q3z0,q4z2,q8z0,q14z1,q15z0]
              .rcases UM i (0) with q16z0|q16z1
               .linarith only[hf,bn,vn,eu,so,K2,sL,q11z0,q13z0,q15z1,q16z0]
               .rcases UM k (8) with q17z0|q17z1
                .linarith only[hf,bn,vn,iv,so,q15z1,q17z0]
                .linarith only[hf,dt,cn,a1,K2,q0z1x0,q3z0,q4z2,q6z0,q8z0,q11z0,q16z1,q17z1]
            .linarith only[hf,ii,bn,so,cn,a1,sL,q0z1x0,q3z0,q4z2,q6z0,q8z0,q12z0,q13z1]
           .linarith only[hf,bn,iv,so,cn,a0,K2,q0z1x0,q2z1,q3z0,q4z2,q8z0,q11z0,q12z1]
          .rcases UM R (6) with q12z0|q12z1
           .rcases UM i (0) with q13z0|q13z1
            .rcases UM A (2) with q14z0|q14z1
             .rcases UM w (23) with q15z0|q15z1
              .rcases UM A (1) with q16z0|q16z1
               .rcases UM R (5) with q17z0|q17z1
                .rcases UM w (21) with q18z0|q18z1
                 .linarith only[hf,dt,ii,an,cn,K2,q0z1x0,q2z1,q3z0,q4z2,q8z0,q11z1,q18z0]
                 .linarith only[hf,eu,sL,q0z1x2,q6z0,q13z0,q17z0,q18z1]
                .linarith only[hf,ii,cn,a1,K2,sL,q0z1x0,q3z0,q4z2,q6z0,q8z0,q11z1,q16z0,q17z1]
               .linarith only[hf,ii,cn,a0,K2,q0z1x0,q2z1,q3z0,q4z2,q8z0,q11z1,q15z0,q16z1]
              .linarith only[hf,a1,q0z1x0,q0z1x2,q4z2,q6z0,q13z0,q14z0,q15z1]
             .linarith only[hf,bn,vn,eu,so,a0,K2,sL,q0z1x0,q2z1,q7z0,q12z0,q13z0,q14z1]
            .rcases UM k (12) with q14z0|q14z1
             .linarith only[hf,vn,iv,K2,q0z1x1,q0z1x2,q4z2,q6z0,q11z1,q14z0]
             .linarith only[hf,dt,cn,a1,K2,q0z1x0,q3z0,q4z2,q6z0,q7z0,q8z0,q13z1,q14z1]
           .linarith only[hf,ii,cn,a1,K2,sL,q0z1x0,q0z1x2,q3z0,q4z2,q6z0,q8z0,q11z1,q12z1]
         .rcases UM Lq (1) with q9z0|q9z1
          .linarith only[hf,dt,ii,bn,iv,so,cn,K2,q0z1x0,q2z1,q3z0,q4z2,q8z1,q9z0]
          .rcases UM R (6) with q10z0|q10z1
           .rcases UM k (15) with q12z0|q12z1
            .rcases UM Lq (2) with q13z0|q13z1
             .rcases UM i (0) with q14z0|q14z1
              .linarith only[hf,bn,vn,eu,so,K2,sL,q0z1x0,q2z1,q8z1,q10z0,q13z0,q14z0]
              .rcases UM R (5) with q15z0|q15z1
               .linarith only[hf,bn,vn,iv,eu,so,K2,sL,q0z1x0,q2z1,q8z1,q13z0,q15z0]
               .linarith only[hf,dt,iv,cn,K2,sL,q0z1x0,q3z0,q4z2,q6z0,q8z1,q9z1,q14z1,q15z1]
             .rcases UM v (0) with q14z0|q14z1
              .rcases UM R (4) with q15z0|q15z1
               .linarith only[hf,bn,vn,iv,eu,so,K2,sL,q0z1x0,q2z1,q7z0,q8z1,q15z0]
               .rcases UM i (0) with q16z0|q16z1
                .rcases UM R (5) with q17z0|q17z1
                 .linarith only[hf,eu,sL,q0z1x0,q0z1x2,q2z1,q8z1,q16z0,q17z0]
                 .linarith only[hf,K2,sL,q0z1x0,q4z2,q6z0,q8z1,q12z0,q13z1,q17z1]
                .linarith only[hf,dt,cn,K2,sL,q0z1x0,q3z0,q4z2,q6z0,q8z1,q13z1,q14z0,q15z1,q16z1]
              .linarith only[hf,iv,K2,q0z1x0,q0z1x1,q6z0,q8z1,q12z0,q13z1,q14z1]
            .linarith only[hf,dt,ii,iv,cn,K2,q0z1x0,q3z0,q4z2,q6z0,q7z0,q8z1,q12z1]
           .linarith only[hf,dt,ii,bn,iv,so,cn,sL,q0z1x0,q3z0,q4z2,q6z0,q8z1,q10z1]
        .linarith only[hf,ii,iv,cn,a1,K2,q0z1x0,q0z1x1,q0z1x2,q3z0,q4z2,q6z0,q7z1]
       .linarith only[hf,dt,ii,bn,so,a1,q0z1x0,q0z1x1,q0z1x2,q3z0,q4z2,q6z1x1]
    .linarith only[hf,dt,ii,bn,iv,en,so,cn,a0,s0,K3,q0z1x0,q2z1,q3z1]
    .linarith only[hf,dt,ii,bn,iv,en,cn,a0,s0,K3,q0z1x0,q0z1x2,q2z1,q3z2]
    .rcases UM S (1) with q4z0|q4z1
     .rcases vz with q5z0|q5z1|q5z2
      .rcases size with q6z0|q6z1
       .linarith only[hf,q2z1,q6z0]
       .rcases UM Lq (8) with q7z0|q7z1
        .rcases UM G (2) with q8z0|q8z1
         .rcases UM Lq (5) with q9z0|q9z1
          .rcases q6z1 with q10z0|⟨q10z1x0,q10z1x1⟩
           .rcases UM Lq (2) with q12z0|q12z1
            .rcases UM w (20) with q13z0|q13z1
             .rcases UM Lq (1) with q14z0|q14z1
              .linarith only[hf,dt,bn,iv,en,so,an,cn,K2,s0,K3,q0z1x0,q2z1,q5z0,q14z0]
              .rcases UM A (0) with q15z0|q15z1
               .rcases UM R (6) with q16z0|q16z1
                .rcases UM i (0) with q17z0|q17z1
                 .rcases UM w (19) with q18z0|q18z1
                  .linarith only[hf,dt,ii,an,cn,K2,sL,q0z1x0,q2z1,q5z0,q14z1,q15z0,q16z0,q18z0]
                  .linarith only[hf,bn,vn,so,a1,K2,q0z1x0,q10z0,q12z0,q15z0,q17z0,q18z1]
                 .rcases UM r (12) with q18z0|q18z1
                  .linarith only[hf,bn,vn,iv,so,an,K2,q0z1x0,q2z1,q12z0,q18z0]
                  .linarith only[hf,dt,cn,K2,sL,q5z0,q13z0,q14z1,q15z0,q16z0,q17z1,q18z1]
                .linarith only[hf,dt,ii,en,cn,a1,K2,sL,q0z1x0,q5z0,q10z0,q14z1,q15z0,q16z1]
               .rcases UM S (0) with q16z0|q16z1
                .linarith only[hf,ii,bn,en,cn,a0,K2,K3,q0z1x0,q2z1,q5z0,q12z0,q13z0,q15z1,q16z0]
                .linarith only[hf,dt,ii,en,cn,a0,K2,s0,q0z1x0,q2z1,q5z0,q13z0,q14z1,q16z1]
             .linarith only[hf,d0,bn,vn,iv,en,cn,a1,K2,s0,K3,q0z1x0,q10z0,q12z0,q13z1]
            .rcases UM r (10) with q13z0|q13z1
             .linarith only[hf,dt,vn,iv,en,cn,a0,K2,q0z1x0,q0z1x1,q2z1,q12z1,q13z0]
             .rcases UM A (0) with q14z0|q14z1
              .rcases UM R (5) with q15z0|q15z1
               .rcases UM i (0) with q17z0|q17z1
                .rcases UM w (21) with q18z0|q18z1
                 .linarith only[hf,dt,ii,cn,K2,sL,q5z0,q12z1,q13z1,q14z0,q15z0,q18z0]
                 .linarith only[hf,eu,sL,q0z1x2,q10z0,q15z0,q17z0,q18z1]
                .linarith only[hf,dt,cn,a1,K2,sL,q0z1x0,q5z0,q10z0,q12z1,q13z1,q14z0,q15z0,q17z1]
               .linarith only[hf,dt,ii,en,cn,a1,K2,sL,q0z1x0,q5z0,q10z0,q12z1,q14z0,q15z1]
              .rcases A2d with q15z0|q15z1|q15z2
               .rcases UM Lq (3) with q17z0|q17z1
                .rcases UM R (6) with q18z0|q18z1
                 .rcases UM w (22) with q19z0|q19z1
                  .linarith only[hf,ii,en,cn,a0,K2,q0z1x0,q2z1,q5z0,q12z1,q14z1,q15z0,q19z0]
                  .rcases K7 with q20z0|q20z1|q20z2
                   .linarith only[hf,q2z1,q20z0]
                   .rcases UM k (13) with q21z0|q21z1
                    .linarith only[hf,en,K2,q0z1x2,q10z0,q12z1,q19z1,q20z1,q21z0]
                    .linarith only[hf,ii,cn,a1,K2,sL,q0z1x0,q5z0,q10z0,q15z0,q17z0,q18z0,q19z1,q21z1]
                   .rcases UM R (5) with q21z0|q21z1
                    .linarith only[hf,vn,iv,eu,sL,q0z1x2,q10z0,q19z1,q21z0]
                    .rcases UM i (0) with q22z0|q22z1
                     .rcases UM w (23) with q23z0|q23z1
                      .linarith only[hf,ii,cn,a1,K2,sL,q0z1x0,q5z0,q10z0,q12z1,q15z0,q20z2,q21z1,q23z0]
                      .linarith only[hf,eu,sL,q0z1x2,q10z0,q18z0,q22z0,q23z1]
                     .linarith only[hf,cn,a1,K2,sL,q0z1x0,q0z1x2,q5z0,q10z0,q12z1,q15z0,q20z2,q21z1,q22z1]
                 .rcases K7 with q19z0|q19z1|q19z2
                  .linarith only[hf,q2z1,q19z0]
                  .rcases UM k (13) with q20z0|q20z1
                   .linarith only[hf,en,a0,K2,q0z1x0,q0z1x2,q10z0,q12z1,q14z1,q19z1,q20z0]
                   .linarith only[hf,ii,en,cn,a1,K2,sL,q0z1x0,q5z0,q10z0,q15z0,q17z0,q18z1,q20z1]
                  .linarith only[hf,ii,cn,a1,K2,sL,q0z1x0,q0z1x2,q5z0,q10z0,q12z1,q15z0,q18z1,q19z2]
                .linarith only[hf,en,cn,K2,q0z1x2,q5z0,q10z0,q13z1,q14z1,q15z0,q17z1]
               .linarith only[hf,q2z1,q15z1]
               .rcases UM Lq (3) with q16z0|q16z1
                .rcases UM A (2) with q17z0|q17z1
                 .rcases UM S (0) with q18z0|q18z1
                  .rcases UM R (6) with q19z0|q19z1
                   .rcases UM ds (0) with q21z0|q21z1
                    .rcases UM R (5) with q22z0|q22z1
                     .linarith only[hf,eu,a0,sL,q0z1x0,q0z1x2,q2z1,q14z1,q15z2,q22z0]
                     .rcases K7 with q23z0|q23z1|q23z2
                      .linarith only[hf,q2z1,q23z0]
                      .rcases UM w (22) with q24z0|q24z1
                       .linarith only[hf,ii,cn,K2,sL,q5z0,q12z1,q14z1,q15z2,q21z0,q22z1,q24z0]
                       .linarith only[hf,sL,q0z1x2,q10z0,q15z2,q19z0,q23z1,q24z1]
                      .linarith only[hf,cn,a1,K2,sL,q0z1x0,q5z0,q10z0,q12z1,q15z2,q17z0,q21z0,q22z1,q23z2]
                    .linarith only[hf,eu,sL,af,q0z1x0,q2z1,q3z3,q15z2,q18z0,q19z0,q21z1]
                   .linarith only[hf,ii,cn,a1,K2,sL,q0z1x0,q3z3,q5z0,q10z0,q12z1,q15z2,q17z0,q18z0,q19z1]
                  .linarith only[hf,dt,s0,q17z0,q18z1]
                 .rcases UM w (23) with q18z0|q18z1
                  .linarith only[hf,ii,cn,a0,K2,s0,q0z1x0,q2z1,q3z3,q5z0,q12z1,q15z2,q17z1,q18z0]
                  .rcases UM R (6) with q19z0|q19z1
                   .linarith only[hf,eu,a0,sL,q0z1x0,q0z1x2,q2z1,q15z2,q17z1,q19z0]
                   .rcases UM A (3) with q20z0|q20z1
                    .rcases UM S (0) with q21z0|q21z1
                     .rcases UM R (7) with q22z0|q22z1
                      .rcases UM ds (0) with q24z0|q24z1
                       .rcases UM w (24) with q25z0|q25z1
                        .linarith only[hf,ii,cn,K2,sL,q5z0,q12z1,q15z2,q17z1,q19z1,q24z0,q25z0]
                        .linarith only[hf,a1,sL,q0z1x0,q0z1x2,q10z0,q15z2,q19z1,q20z0,q25z1]
                       .linarith only[hf,cn,a1,K2,sL,q0z1x0,q3z3,q5z0,q10z0,q12z1,q15z2,q20z0,q21z0,q22z0,q24z1]
                      .linarith only[hf,ii,a1,sL,q0z1x0,q10z0,q15z2,q18z1,q20z0,q22z1]
                     .linarith only[hf,dt,s0,q20z0,q21z1]
                    .rcases UM w (24) with q21z0|q21z1
                     .linarith only[hf,ii,cn,a0,K2,s0,q0z1x0,q2z1,q3z3,q5z0,q12z1,q15z2,q20z1,q21z0]
                     .rcases UM A (4) with q22z0|q22z1
                      .rcases UM S (0) with q23z0|q23z1
                       .rcases UM ds (0) with q24z0|q24z1
                        .linarith only[hf,ii,cn,K2,q0z1x2,q5z0,q10z0,q12z1,q15z2,q20z1,q21z1,q24z0]
                        .linarith only[hf,ii,cn,a1,K2,q0z1x0,q3z3,q5z0,q10z0,q12z1,q15z2,q22z0,q23z0,q24z1]
                       .linarith only[hf,eu,a1,s0,q0z1x0,q3z3,q10z0,q15z2,q21z1,q22z0,q23z1]
                      .rcases UM A (5) with q23z0|q23z1
                       .rcases UM S (0) with q24z0|q24z1
                        .rcases UM R (8) with q25z0|q25z1
                         .rcases UM R (7) with q27z0|q27z1
                          .linarith only[hf,eu,a0,sL,q0z1x0,q0z1x2,q2z1,q15z2,q22z1,q27z0]
                          .rcases K7 with q28z0|q28z1|q28z2
                           .linarith only[hf,q2z1,q28z0]
                           .rcases UM ds (0) with q29z0|q29z1
                            .linarith only[hf,ii,cn,K2,sL,q0z1x2,q5z0,q10z0,q12z1,q15z2,q22z1,q27z1,q29z0]
                            .linarith only[hf,bn,vn,a0,K2,sL,K3,q0z1x0,q2z1,q15z2,q16z0,q22z1,q24z0,q25z0,q28z1,q29z1]
                           .linarith only[hf,cn,a1,K2,sL,s1,q0z1x0,q5z0,q10z0,q12z1,q15z2,q23z0,q24z0,q27z1,q28z2]
                         .linarith only[hf,dt,ii,cn,a1,K2,sL,q0z1x0,q5z0,q10z0,q12z1,q15z2,q23z0,q25z1]
                        .linarith only[hf,ii,cn,a1,K2,s0,q0z1x0,q3z3,q5z0,q10z0,q12z1,q15z2,q23z0,q24z1]
                       .linarith only[hf,bn,eu,cn,a0,K2,s0,K3,q0z1x0,q2z1,q3z3,q5z0,q15z2,q16z0,q23z1]
                .linarith only[hf,dt,ii,bn,cn,K2,s0,K3,q0z1x2,q3z3,q5z0,q10z0,q15z2,q16z1]
           .linarith only[hf,dt,d0,bn,iv,en,an,K2,s0,K3,q0z1x0,q5z0,q9z0,q10z1x0,q10z1x1]
          .linarith only[hf,ii,bn,en,so,a1,eqG,c1,K2,s0,q0z1x0,q0z1x2,q3z3,q5z0,q8z0,q9z1]
         .linarith only[hf,dt,d0,bn,en,eqG,c1,K2,s0,K3,q0z1x1,q7z0,q8z1]
        .linarith only[hf,dt,bn,iv,en,so,a0,c1,K2,s0,K3,q0z1x0,q0z1x2,q5z0,q7z1]
      .linarith only[hf,q2z1,q5z1]
      .rcases size with q6z0|q6z1
       .linarith only[hf,q2z1,q6z0]
       .rcases A2d with q7z0|q7z1|q7z2
        .rcases q6z1 with q8z0|⟨q8z1x0,q8z1x1⟩
         .rcases UM Lq (2) with q10z0|q10z1
          .rcases UM w (20) with q11z0|q11z1
           .rcases UM Lq (1) with q12z0|q12z1
            .linarith only[hf,dt,ii,bn,iv,so,an,cn,K2,q0z1x0,q2z1,q5z2,q7z0,q12z0]
            .rcases UM A (0) with q13z0|q13z1
             .rcases UM R (6) with q14z0|q14z1
              .rcases UM i (0) with q15z0|q15z1
               .rcases UM w (19) with q16z0|q16z1
                .rcases K8 with q17z0|q17z1
                 .linarith only[hf,dt,ii,an,cn,K2,q0z1x0,q2z1,q5z2,q7z0,q12z1,q16z0,q17z0]
                 .linarith only[hf,eu,sL,q0z1x0,q2z1,q14z0,q16z0,q17z1]
                .linarith only[hf,bn,vn,so,a1,K2,q0z1x0,q8z0,q10z0,q13z0,q15z0,q16z1]
               .rcases UM R (5) with q16z0|q16z1
                .linarith only[hf,bn,vn,iv,eu,so,an,K2,sL,q0z1x0,q2z1,q10z0,q16z0]
                .linarith only[hf,dt,iv,cn,K2,sL,q5z2,q7z0,q11z0,q12z1,q15z1,q16z1]
              .linarith only[hf,ii,iv,cn,a1,K2,sL,q0z1x0,q5z2,q7z0,q8z0,q12z1,q13z0,q14z1]
             .rcases K8 with q14z0|q14z1
              .linarith only[hf,bn,so,cn,a0,K2,q0z1x0,q2z1,q5z2,q7z0,q10z0,q11z0,q13z1,q14z0]
              .linarith only[hf,a0,q13z1,q14z1]
           .linarith only[hf,bn,vn,iv,so,cn,a1,K2,q0z1x0,q5z2,q7z0,q8z0,q10z0,q11z1]
          .rcases UM R (4) with q11z0|q11z1
           .linarith only[hf,vn,iv,eu,an,sL,q0z1x0,q0z1x1,q2z1,q11z0]
           .rcases UM v (0) with q13z0|q13z1
            .rcases UM A (0) with q14z0|q14z1
             .rcases UM R (5) with q15z0|q15z1
              .rcases UM w (21) with q16z0|q16z1
               .linarith only[hf,dt,ii,cn,K2,sL,q5z2,q7z0,q10z1,q11z1,q13z0,q16z0]
               .rcases UM i (0) with q17z0|q17z1
                .linarith only[hf,eu,sL,q0z1x2,q8z0,q15z0,q16z1,q17z0]
                .linarith only[hf,cn,a1,K2,sL,q0z1x0,q5z2,q7z0,q8z0,q10z1,q11z1,q13z0,q14z0,q17z1]
              .linarith only[hf,ii,cn,a1,K2,sL,q0z1x0,q5z2,q7z0,q8z0,q10z1,q13z0,q14z0,q15z1]
             .rcases UM R (5) with q15z0|q15z1
              .linarith only[hf,vn,iv,eu,a0,sL,q0z1x0,q0z1x2,q2z1,q14z1,q15z0]
              .rcases UM A (1) with q16z0|q16z1
               .linarith only[hf,ii,cn,a1,K2,sL,q0z1x0,q5z2,q7z0,q8z0,q10z1,q13z0,q15z1,q16z0]
               .rcases UM i (0) with q18z0|q18z1
                .rcases UM w (23) with q19z0|q19z1
                 .linarith only[hf,ii,cn,K2,sL,q5z2,q7z0,q10z1,q13z0,q15z1,q16z1,q19z0]
                 .linarith only[hf,cn,K2,sL,q0z1x0,q0z1x2,q5z2,q7z0,q8z0,q10z1,q13z0,q15z1,q16z1,q18z0,q19z1]
                .linarith only[hf,cn,a1,K2,sL,q0z1x0,q0z1x2,q5z2,q7z0,q8z0,q10z1,q13z0,q15z1,q18z1]
            .rcases K8 with q14z0|q14z1
             .linarith only[hf,q13z1,q14z0]
             .rcases UM R (5) with q15z0|q15z1
              .linarith only[hf,iv,eu,sL,q0z1x0,q0z1x1,q2z1,q13z1,q14z1,q15z0]
              .linarith only[hf,dt,ii,cn,K2,sL,q0z1x0,q0z1x1,q5z2,q7z0,q8z0,q10z1,q14z1,q15z1]
         .linarith only[hf,dt,ii,bn,vn,so,a1,q0z1x0,q0z1x1,q5z2,q7z0,q8z1x1]
        .linarith only[hf,q2z1,q7z1]
        .rcases q6z1 with q8z0|⟨q8z1x0,q8z1x1⟩
         .rcases UM R (4) with q9z0|q9z1
          .linarith only[hf,dt,d0,eu,a0,sL,q0z1x0,q0z1x2,q2z1,q7z2,q9z0]
          .rcases UM Lq (2) with q11z0|q11z1
           .rcases UM R (5) with q12z0|q12z1
            .linarith only[hf,bn,vn,eu,so,an,K2,sL,q0z1x0,q2z1,q7z2,q11z0,q12z0]
            .rcases UM Lq (1) with q13z0|q13z1
             .linarith only[hf,dt,bn,iv,so,cn,a0,K2,s1,q0z1x0,q2z1,q4z0,q5z2,q7z2,q13z0]
             .rcases UM A (0) with q14z0|q14z1
              .linarith only[hf,dt,iv,cn,a1,K2,sL,q0z1x0,q5z2,q7z2,q8z0,q12z1,q13z1,q14z0]
              .rcases UM R (6) with q15z0|q15z1
               .linarith only[hf,bn,vn,eu,so,a0,K2,sL,q0z1x0,q2z1,q7z2,q11z0,q14z1,q15z0]
               .linarith only[hf,dt,bn,iv,cn,K2,sL,s0,K3,q5z2,q7z2,q11z0,q14z1,q15z1]
           .rcases UM A (0) with q12z0|q12z1
            .linarith only[hf,dt,iv,cn,a1,K2,sL,q0z1x0,q5z2,q7z2,q8z0,q9z1,q11z1,q12z0]
            .rcases UM Lq (3) with q13z0|q13z1
             .rcases UM A (5) with q14z0|q14z1
              .rcases UM S (0) with q15z0|q15z1
               .rcases UM R (7) with q16z0|q16z1
                .rcases UM ds (0) with q18z0|q18z1
                 .rcases UM R (5) with q19z0|q19z1
                  .linarith only[hf,eu,a0,sL,q0z1x0,q0z1x2,q2z1,q7z2,q12z1,q19z0]
                  .linarith only[hf,iv,cn,a1,K2,sL,q0z1x0,q0z1x2,q5z2,q7z2,q8z0,q11z1,q18z0,q19z1]
                 .linarith only[hf,iv,cn,a1,K2,sL,q0z1x0,q3z3,q5z2,q7z2,q8z0,q11z1,q15z0,q16z0,q18z1]
                .linarith only[hf,iv,cn,a1,K2,sL,s1,q0z1x0,q5z2,q7z2,q8z0,q11z1,q14z0,q15z0,q16z1]
               .linarith only[hf,iv,cn,a1,K2,s0,q0z1x0,q3z3,q5z2,q7z2,q8z0,q11z1,q14z0,q15z1]
              .linarith only[hf,bn,iv,cn,a0,K2,s0,K3,q0z1x0,q2z1,q3z3,q5z2,q7z2,q13z0,q14z1]
             .linarith only[hf,bn,iv,so,cn,a1,K2,s0,q0z1x0,q0z1x2,q3z3,q5z2,q7z2,q8z0,q13z1]
         .linarith only[hf,dt,bn,iv,a0,s0,K3,q0z1x0,q0z1x1,q0z1x2,q5z2,q7z2,q8z1x1]
     .linarith only[hf,dt,ii,bn,iv,en,cn,a1,c1,s0,K3,q0z1x0,q3z3,q4z1]
theorem OXe {i b v k r e w a g c D db ds H:ℤ}
 (h:EHn i b v k r e w a g c D db ds H)
 (m:Fll i b v k r e w a g ds):
  0<=41777892656867970424*i-73167884274484477912*v+19590458698527552345*k+16993483438714686611*r-17392159557774143844*e-22187433958340418079*w+4967662019763612788*(a-a%2)+7790925779438597202*c-50808062696946721280*ds+22133533077675637952*(if 0<g then e else 0):=by
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=h
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 obtain ⟨src,pos⟩:=m
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 let N:=D/2
 have K5:2*N<=D:=by clear * - ii; dsimp only[N];omega
 have K9:D<=2*N+1:=by clear * - ii; dsimp only[N];omega
 let A:=a/2
 let G:=g/16
 let C:=c/32
 let Lq:=(k-r+w)/8
 let B:=Lq/2
 let R:=(r-e)/2
 let S:=ds/2
 let Zh:=if 0<g then e else 0
 have eqA:a-a%2=2*A:=by clear * - ii; dsimp only[A];omega
 have a0:2*A<=a:=by clear * - ii; dsimp only[A];omega
 have a1:a<=2*A+1:=by clear * - ii; dsimp only[A];omega
 have eqG:g=16*G:=by clear * - gd;dsimp only[G];omega
 have K4:c=32*C:=by clear * - hc gd G;dsimp only[C,G];omega
 have c0:c<=g:=by clear * - hc;clear * - hc;omega
 have c1:g<=c+16:=by clear * - hc;clear * - hc;omega
 have K2:k-r+w=8*Lq:=by clear * - km;dsimp only[Lq];omega
 have b0:2*B<=Lq:=by clear * - ii; dsimp only[B];omega
 have b1:Lq<=2*B+1:=by clear * - ii; dsimp only[B];omega
 have sL:r-e=2*R:=by clear * - er;dsimp only[R];omega
 have s0:2*S<=ds:=by clear * - ii; dsimp only[S];omega
 have s1:ds<=2*S+1:=by clear * - ii; dsimp only[S];omega
 have ABM:2*B-Lq<=D:=by
  clear * - loU zd ord
  dsimp only[B,Lq]
  omega
 have af:5*ds-2*S<=a:=by
  clear * - pos an
  by_cases dp:0<ds
  .have ht:=(pos dp).2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have det:3*ds-2*S<=k+i:=by
  clear * - pos kn
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have K3:4*v-3*i+b<=2*k-w-4*ds+2*S:=by
  clear * - pos so
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have L5:ds=0\/v=0:=by
  clear * - pos d0
  by_cases dp:0<ds
  .exact Or.inr (pos dp).1
  .exact Or.inl (by omega)
 have A2d:ds=0\/g=0\/e=i:=by
  clear * - pos gn d0
  by_cases dp:0<ds
  .by_cases gp:0<g
   .exact Or.inr (Or.inr ((pos dp).2.2.2.2.1 gp))
   .exact Or.inr (Or.inl (by omega))
  .exact Or.inl (by omega)
 have sh:ds=0\/w<=r+i\/2*g-i<=r\/w<=2*r-7*ds+4*S+i:=by
  clear * - pos d0
  by_cases dp:0<ds
  .have t:=(pos dp).2.2.2.2.2;dsimp only[S];omega
  .exact Or.inl (by omega)
 have K7:g=0\/i=0\/e=1:=by clear * - src ii iv vn gn;omega
 have K8:v=0\/a=1:=OF av vn iv ii
 have high:w<=r+i\/(w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=cs.imp_right (fun d=>⟨d.1,d.2.1,d.2.2.1⟩)
 have gl:g=0\/16<=g:=by clear * - gn gd;clear * - gn gd;omega
 have size:g=0\/(g=16\/(32<=g/\2*g<=3*c)):=by
  clear * - gn gd hc
  omega
 have vz:v=0\/g=0\/e=1:=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,ve,_⟩
  .omega
  .omega
 have zlo:0<=Zh:=by clear * - en;dsimp only[Zh];split<;>omega
 have K6:Zh<=e:=by clear * - en;dsimp only[Zh];split<;>omega
 have Kj:(g=0/\Zh=0)\/(16<=g/\Zh=e):=by clear * - gl;dsimp only[Zh];split<;>omega
 have zz:g>=16\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  clear * - parts ii iv vn K2 gl
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,_⟩
  .refine .inr ⟨hw,by omega,?_,by omega⟩
   rcases eq_or_ne v 1 with hv|hv
   .obtain ⟨vr,vl,vn⟩:=three hv;omega
   .omega
  .omega
 have gp:g=0\/(g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/
   (k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/
   (w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,_,⟨q,s,t,_,u⟩|⟨q,nd,vr,_,hn,alt⟩|⟨q,s,t,_⟩⟩
  .exact .inl gz
  .exact .inr (.inl ⟨q,by omega,t,u⟩)
  .dsimp only[N];exact .inr (.inr (.inl ⟨q,by omega,by omega,by omega⟩))
  .exact .inr (.inr (.inr ⟨q,s,t⟩))
 rw[eqA] at dt ⊢
 change 0<=41777892656867970424*i-73167884274484477912*v+19590458698527552345*k+16993483438714686611*r-17392159557774143844*e-22187433958340418079*w+4967662019763612788*(2*A)+7790925779438597202*c-50808062696946721280*ds+22133533077675637952*(Zh)
 by_contra! hn
 have hf:41777892656867970424*i-73167884274484477912*v+19590458698527552345*k+16993483438714686611*r-17392159557774143844*e-22187433958340418079*w+4967662019763612788*(2*A)+7790925779438597202*c-50808062696946721280*ds+22133533077675637952*(Zh)<= -1:=OC hn
 rcases UM R (-1) with q0z0|q0z1
 .linarith only[hf,eu,rn,sL,q0z0]
 .rcases UM Lq (-1) with q1z0|q1z1
  .linarith only[hf,dt,d0,ii,bn,iv,eu,cn,K2,sL,s0,K3,zlo,q0z1,q1z0]
  .rcases UM w (0) with q2z0|q2z1
   .rcases K8 with q3z0|q3z1
    .linarith only[hf,dt,d0,ii,cn,K2,sL,s0,det,zlo,q0z1,q1z1,q2z0,q3z0]
    .rcases UM v (0) with q4z0|q4z1
     .linarith only[hf,dt,ii,rn,cn,K2,sL,s0,det,zlo,q0z1,q1z1,q2z0,q4z0]
     .rcases L5 with q5z0|q5z1
      .rcases UM Lq (0) with q6z0|q6z1
       .rcases UM R (0) with q8z0|q8z1
        .rcases UM w (-1) with q9z0|q9z1
         .rcases Kj with ⟨q10z0x0,q10z0x1⟩|⟨q10z1x0,q10z1x1⟩
          .rcases zz with q11z0|⟨q11z1x0,q11z1x1,q11z1x2,q11z1x3⟩
           .linarith only[hf,q10z0x0,q11z0]
           .rcases q11z1x2 with q12z0|⟨q12z1x0,q12z1x1,q12z1x2⟩
            .linarith only[hf,q4z1,q12z0]
            .linarith only[hf,eu,sL,q8z0,q12z1x0]
          .rcases vz with q11z0|q11z1|q11z2
           .linarith only[hf,q4z1,q11z0]
           .linarith only[hf,q10z1x0,q11z1]
           .linarith only[hf,dt,ii,iv,cn,K2,sL,q0z1,q1z1,q5z0,q9z0,q10z1x1,q11z2]
         .linarith only[hf,bn,iv,eu,so,K2,sL,q4z1,q6z0,q8z0,q9z1]
        .linarith only[hf,dt,ii,iv,en,cn,K2,sL,zlo,q1z1,q2z0,q5z0,q8z1]
       .linarith only[hf,dt,ii,iv,rn,cn,a0,K2,sL,zlo,q0z1,q2z0,q3z1,q6z1]
      .linarith only[hf,q4z1,q5z1]
   .rcases Kj with ⟨q3z0x0,q3z0x1⟩|⟨q3z1x0,q3z1x1⟩
    .rcases zz with q4z0|⟨q4z1x0,q4z1x1,q4z1x2,q4z1x3⟩
     .linarith only[hf,q3z0x0,q4z0]
     .rcases q4z1x2 with q5z0|⟨q5z1x0,q5z1x1,q5z1x2⟩
      .rcases UM Lq (1) with q6z0|q6z1
       .rcases UM R (2) with q7z0|q7z1
        .rcases UM A (7) with q9z0|q9z1
         .rcases UM Lq (0) with q10z0|q10z1
          .rcases UM e (0) with q11z0|q11z1
           .linarith only[hf,dt,d0,bn,rn,cn,K2,s0,K3,zlo,q5z0,q10z0,q11z0]
           .rcases UM S (0) with q12z0|q12z1
            .rcases UM A (0) with q13z0|q13z1
             .rcases UM k (-1) with q14z0|q14z1
              .linarith only[hf,bn,vn,iv,so,K2,sL,q0z1,q1z1,q11z1,q14z0]
              .rcases UM i (0) with q15z0|q15z1
               .rcases UM R (0) with q16z0|q16z1
                .linarith only[hf,bn,vn,eu,so,K2,sL,q2z1,q10z0,q15z0,q16z0]
                .linarith only[hf,dt,bn,eu,so,cn,K2,sL,zlo,q5z0,q10z0,q13z0,q16z1]
               .linarith only[hf,dt,bn,eu,cn,K2,s0,det,K3,zlo,q5z0,q10z0,q14z1,q15z1]
             .linarith only[hf,bn,eu,so,cn,K2,sL,K3,zlo,q0z1,q5z0,q10z0,q12z0,q13z1]
            .linarith only[hf,dt,bn,eu,rn,cn,K2,s0,K3,zlo,q5z0,q10z0,q12z1]
          .linarith only[hf,dt,eu,cn,K2,sL,zlo,q4z1x0,q5z0,q7z0,q9z0,q10z1]
         .rcases UM R (1) with q10z0|q10z1
          .linarith only[hf,eu,cn,K2,sL,s0,det,zlo,q4z1x0,q5z0,q6z0,q9z1,q10z0]
          .linarith only[hf,dt,bn,eu,cn,K2,sL,s0,K3,zlo,q5z0,q6z0,q9z1,q10z1]
        .linarith only[hf,dt,bn,en,eu,cn,sL,s0,det,K3,zlo,q4z1x0,q5z0,q7z1]
       .linarith only[hf,dt,bn,eu,cn,K2,s0,det,K3,zlo,q4z1x0,q5z0,q6z1]
      .linarith only[hf,q2z1,q5z1x1]
    .rcases high with q4z0|⟨q4z1x0,q4z1x1,q4z1x2⟩
     .rcases vz with q5z0|q5z1|q5z2
      .linarith only[hf,dt,bn,rn,cn,s0,det,K3,zlo,q3z1x1,q4z0,q5z0]
      .linarith only[hf,q3z1x0,q5z1]
      .rcases A2d with q6z0|q6z1|q6z2
       .rcases UM Lq (0) with q7z0|q7z1
        .linarith only[hf,dt,d0,bn,iv,rn,cn,K2,s0,K3,q2z1,q3z1x1,q5z2,q7z0]
        .linarith only[hf,dt,ii,bn,iv,cn,K2,s0,K3,q3z1x1,q4z0,q5z2,q6z0,q7z1]
       .linarith only[hf,q3z1x0,q6z1]
       .linarith only[hf,dt,bn,iv,cn,sL,s0,det,K3,q0z1,q3z1x1,q4z0,q5z2,q6z2]
     .rcases UM R (4) with q5z0|q5z1
      .linarith only[hf,vn,iv,eu,an,sL,q3z1x0,q4z1x0,q4z1x1,q5z0]
      .rcases UM Lq (8) with q7z0|q7z1
       .rcases UM G (2) with q8z0|q8z1
        .rcases UM C (0) with q9z0|q9z1
         .rcases vz with q10z0|q10z1|q10z2
          .rcases sh with q11z0|q11z1|q11z2|q11z3
           .rcases K7 with q14z0|q14z1|q14z2
            .linarith only[hf,q3z1x0,q14z0]
            .rcases UM Lq (2) with q16z0|q16z1
             .rcases UM Lq (1) with q17z0|q17z1
              .linarith only[hf,dt,bn,so,an,cn,K2,zlo,q3z1x0,q3z1x1,q4z1x0,q10z0,q11z0,q14z1,q17z0]
              .rcases UM k (9) with q18z0|q18z1
               .linarith only[hf,bn,vn,so,an,K2,q3z1x0,q4z1x0,q14z1,q17z1,q18z0]
               .rcases UM A (0) with q19z0|q19z1
                .rcases UM R (6) with q20z0|q20z1
                 .linarith only[hf,dt,ii,eu,cn,K2,sL,q3z1x1,q10z0,q11z0,q16z0,q18z1,q20z0]
                 .linarith only[hf,ii,a1,K4,c1,K2,sL,zlo,K6,q4z1x0,q9z0,q10z0,q11z0,q17z1,q19z0,q20z1]
                .linarith only[hf,ii,bn,so,cn,K2,zlo,q3z1x1,q10z0,q11z0,q16z0,q18z1,q19z1]
             .rcases UM R (5) with q17z0|q17z1
              .rcases UM w (21) with q18z0|q18z1
               .linarith only[hf,dt,ii,an,cn,K2,sL,q3z1x0,q3z1x1,q4z1x0,q10z0,q11z0,q16z1,q17z0,q18z0]
               .linarith only[hf,eu,K4,c1,sL,q4z1x2,q9z0,q14z1,q17z0,q18z1]
              .rcases UM A (0) with q18z0|q18z1
               .linarith only[hf,ii,a1,K4,c1,K2,sL,zlo,K6,q4z1x0,q9z0,q10z0,q11z0,q16z1,q17z1,q18z0]
               .rcases UM w (22) with q19z0|q19z1
                .linarith only[hf,ii,cn,a0,K2,zlo,q3z1x0,q3z1x1,q4z1x0,q10z0,q11z0,q16z1,q18z1,q19z0]
                .rcases UM A (1) with q20z0|q20z1
                 .linarith only[hf,a1,K4,c1,zlo,K6,q4z1x0,q4z1x2,q9z0,q14z1,q19z1,q20z0]
                 .rcases UM w (23) with q21z0|q21z1
                  .linarith only[hf,ii,cn,a0,K2,zlo,q3z1x0,q3z1x1,q4z1x0,q10z0,q11z0,q16z1,q20z1,q21z0]
                  .rcases UM A (2) with q22z0|q22z1
                   .linarith only[hf,a1,K4,c1,zlo,K6,q4z1x0,q4z1x2,q9z0,q14z1,q21z1,q22z0]
                   .rcases UM k (13) with q23z0|q23z1
                    .linarith only[hf,a0,K4,c1,K2,zlo,K6,q4z1x0,q4z1x2,q9z0,q14z1,q16z1,q22z1,q23z0]
                    .linarith only[hf,ii,a1,K4,c1,zlo,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z0,q11z0,q22z1,q23z1]
            .rcases UM Lq (2) with q16z0|q16z1
             .rcases UM R (5) with q17z0|q17z1
              .linarith only[hf,bn,vn,iv,eu,so,an,K2,sL,q3z1x0,q4z1x0,q16z0,q17z0]
              .rcases UM Lq (1) with q18z0|q18z1
               .linarith only[hf,dt,bn,iv,so,an,cn,K2,q3z1x0,q3z1x1,q4z1x0,q10z0,q11z0,q14z2,q18z0]
               .rcases UM R (6) with q19z0|q19z1
                .rcases UM i (0) with q20z0|q20z1
                 .rcases UM w (19) with q21z0|q21z1
                  .linarith only[hf,dt,ii,cn,K2,sL,q3z1x1,q10z0,q11z0,q14z2,q17z1,q18z1,q21z0]
                  .linarith only[hf,bn,vn,eu,so,K2,sL,q16z0,q19z0,q20z0,q21z1]
                 .rcases UM A (0) with q21z0|q21z1
                  .linarith only[hf,a1,K4,c1,K2,sL,q3z1x1,q4z1x0,q9z0,q10z0,q11z0,q14z2,q17z1,q18z1,q20z1,q21z0]
                  .linarith only[hf,bn,vn,iv,eu,so,a0,K2,sL,q3z1x0,q4z1x0,q16z0,q19z0,q21z1]
                .linarith only[hf,dt,bn,so,cn,K2,sL,q3z1x1,q10z0,q11z0,q14z2,q16z0,q19z1]
             .rcases UM w (24) with q18z0|q18z1
              .rcases UM a (4) with q19z0|q19z1
               .rcases UM R (5) with q20z0|q20z1
                .rcases UM w (21) with q21z0|q21z1
                 .linarith only[hf,dt,ii,cn,K2,sL,q3z1x1,q5z1,q10z0,q11z0,q14z2,q16z1,q21z0]
                 .rcases UM i (0) with q22z0|q22z1
                  .linarith only[hf,eu,K4,c1,sL,q4z1x2,q9z0,q20z0,q21z1,q22z0]
                  .rcases UM A (0) with q23z0|q23z1
                   .linarith only[hf,a1,K4,c1,K2,sL,q3z1x1,q4z1x0,q5z1,q9z0,q10z0,q11z0,q14z2,q16z1,q22z1,q23z0]
                   .linarith only[hf,vn,iv,eu,a0,sL,q3z1x0,q4z1x0,q4z1x2,q20z0,q23z1]
                .linarith only[hf,ii,a1,K4,c1,K2,sL,q3z1x1,q4z1x0,q9z0,q10z0,q11z0,q14z2,q16z1,q19z0,q20z1]
               .linarith only[hf,a1,K4,c1,K2,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z0,q11z0,q14z2,q16z1,q18z0,q19z1]
              .linarith only[hf,iv,a1,K4,c1,K2,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z0,q11z0,q14z2,q16z1,q18z1]
           .linarith only[hf,dt,bn,iv,rn,cn,a0,s0,K3,zlo,q3z1x0,q3z1x1,q4z1x0,q10z0,q11z1]
           .linarith only[hf,dt,bn,iv,cn,a0,s0,K3,zlo,q3z1x0,q3z1x1,q4z1x0,q4z1x2,q10z0,q11z2]
           .rcases K7 with q12z0|q12z1|q12z2
            .linarith only[hf,q3z1x0,q12z0]
            .rcases UM Lq (3) with q13z0|q13z1
             .rcases UM Lq (2) with q14z0|q14z1
              .rcases UM S (0) with q15z0|q15z1
               .rcases UM k (9) with q16z0|q16z1
                .linarith only[hf,dt,bn,vn,so,an,cn,a0,zlo,q3z1x0,q3z1x1,q4z1x0,q12z1,q16z0]
                .rcases UM A (0) with q17z0|q17z1
                 .rcases UM R (6) with q18z0|q18z1
                  .linarith only[hf,dt,ii,eu,cn,K2,sL,q3z1x1,q10z0,q14z0,q16z1,q17z0,q18z0]
                  .linarith only[hf,dt,ii,a1,K4,c1,sL,zlo,K6,q4z1x0,q9z0,q10z0,q16z1,q17z0,q18z1]
                 .linarith only[hf,ii,bn,cn,a0,K2,K3,zlo,q3z1x0,q3z1x1,q4z1x0,q10z0,q14z0,q15z0,q16z1,q17z1]
               .linarith only[hf,dt,bn,cn,a0,K2,s0,K3,zlo,q3z1x0,q3z1x1,q4z1x0,q10z0,q12z1,q14z0,q15z1]
              .rcases UM A (5) with q15z0|q15z1
               .rcases UM S (0) with q16z0|q16z1
                .rcases UM R (8) with q17z0|q17z1
                 .rcases UM A (4) with q18z0|q18z1
                  .rcases UM ds (0) with q20z0|q20z1
                   .rcases UM A (0) with q22z0|q22z1
                    .rcases UM R (5) with q23z0|q23z1
                     .rcases UM w (21) with q24z0|q24z1
                      .linarith only[hf,dt,ii,an,cn,K2,sL,q3z1x0,q3z1x1,q4z1x0,q10z0,q14z1,q20z0,q23z0,q24z0]
                      .linarith only[hf,eu,K4,c1,sL,q4z1x2,q9z0,q12z1,q23z0,q24z1]
                     .linarith only[hf,ii,a1,K4,c1,K2,sL,zlo,K6,q4z1x0,q9z0,q10z0,q14z1,q20z0,q22z0,q23z1]
                    .rcases UM w (22) with q23z0|q23z1
                     .linarith only[hf,ii,cn,a0,K2,zlo,q3z1x0,q3z1x1,q4z1x0,q10z0,q14z1,q20z0,q22z1,q23z0]
                     .rcases UM A (1) with q24z0|q24z1
                      .linarith only[hf,a1,K4,c1,zlo,K6,q4z1x0,q4z1x2,q9z0,q12z1,q23z1,q24z0]
                      .rcases UM k (13) with q25z0|q25z1
                       .linarith only[hf,K4,c1,K2,zlo,K6,q4z1x2,q9z0,q12z1,q14z1,q23z1,q25z0]
                       .linarith only[hf,ii,a1,c1,K2,zlo,q3z1x1,q4z1x0,q10z0,q13z0,q20z0,q23z1,q24z1,q25z1]
                   .linarith only[hf,ii,a1,K4,c1,K2,zlo,q3z1x1,q4z1x0,q9z0,q10z0,q11z3,q14z1,q16z0,q18z0,q20z1]
                  .rcases UM ds (0) with q19z0|q19z1
                   .linarith only[hf,a0,K4,c1,K2,zlo,K6,q4z1x0,q4z1x2,q9z0,q10z0,q12z1,q14z1,q18z1,q19z0]
                   .linarith only[hf,bn,cn,a0,K2,sL,K3,q3z1x0,q3z1x1,q4z1x0,q10z0,q12z1,q13z0,q16z0,q17z0,q18z1,q19z1]
                 .linarith only[hf,dt,d0,ii,bn,a1,c1,K2,sL,K3,zlo,q3z1x1,q4z1x0,q10z0,q13z0,q16z0,q17z1]
                .linarith only[hf,ii,a1,K4,c1,K2,s0,zlo,q3z1x1,q4z1x0,q9z0,q10z0,q11z3,q14z1,q15z0,q16z1]
               .linarith only[hf,bn,cn,a0,K2,s0,K3,zlo,q3z1x0,q3z1x1,q4z1x0,q10z0,q11z3,q12z1,q13z0,q15z1]
             .linarith only[hf,dt,bn,K4,c1,K2,s0,K3,zlo,q3z1x1,q4z1x2,q9z0,q10z0,q11z3,q13z1]
            .rcases UM Lq (3) with q14z0|q14z1
             .rcases UM Lq (2) with q15z0|q15z1
              .rcases UM R (6) with q16z0|q16z1
               .rcases UM A (0) with q17z0|q17z1
                .rcases UM i (0) with q18z0|q18z1
                 .rcases UM k (9) with q19z0|q19z1
                  .linarith only[hf,bn,vn,eu,so,an,sL,q3z1x0,q4z1x0,q16z0,q18z0,q19z0]
                  .linarith only[hf,dt,ii,eu,cn,K2,sL,q3z1x1,q10z0,q15z0,q16z0,q17z0,q19z1]
                 .rcases UM k (8) with q19z0|q19z1
                  .linarith only[hf,dt,bn,vn,iv,so,an,cn,q3z1x0,q3z1x1,q4z1x0,q12z2,q17z0,q19z0]
                  .linarith only[hf,dt,cn,a1,c1,K2,q3z1x1,q4z1x0,q10z0,q12z2,q15z0,q17z0,q18z1,q19z1]
                .linarith only[hf,bn,vn,iv,eu,so,a0,K2,sL,q3z1x0,q4z1x0,q15z0,q16z0,q17z1]
               .linarith only[hf,dt,ii,bn,cn,a1,c1,K2,sL,s0,K3,q3z1x1,q4z1x0,q10z0,q12z2,q15z0,q16z1]
              .rcases UM S (0) with q16z0|q16z1
               .rcases UM R (7) with q17z0|q17z1
                .rcases UM ds (0) with q19z0|q19z1
                 .rcases UM k (12) with q22z0|q22z1
                  .linarith only[hf,vn,iv,an,K4,c1,K2,q4z1x0,q4z1x2,q9z0,q12z2,q15z1,q22z0]
                  .rcases UM i (0) with q23z0|q23z1
                   .rcases UM w (21) with q24z0|q24z1
                    .linarith only[hf,dt,ii,an,cn,K2,q3z1x0,q3z1x1,q4z1x0,q10z0,q12z2,q15z1,q19z0,q24z0]
                    .rcases UM A (0) with q25z0|q25z1
                     .linarith only[hf,a1,K4,c1,q4z1x0,q4z1x2,q9z0,q12z2,q23z0,q24z1,q25z0]
                     .rcases UM k (13) with q26z0|q26z1
                      .linarith only[hf,K4,c1,K2,q4z1x2,q9z0,q12z2,q15z1,q23z0,q24z1,q26z0]
                      .linarith only[hf,ii,a1,c1,K2,q3z1x1,q4z1x0,q10z0,q12z2,q14z0,q19z0,q24z1,q25z1,q26z1]
                   .linarith only[hf,dt,cn,a1,c1,K2,q3z1x1,q4z1x0,q10z0,q12z2,q14z0,q19z0,q22z1,q23z1]
                 .linarith only[hf,dt,eu,cn,K2,sL,q3z1x1,q10z0,q11z3,q15z1,q16z0,q17z0,q19z1]
                .linarith only[hf,dt,ii,bn,a1,K4,c1,K2,sL,K3,q3z1x1,q4z1x0,q9z0,q10z0,q12z2,q14z0,q16z0,q17z1]
               .linarith only[hf,ii,bn,a1,K4,c1,K2,s0,K3,q3z1x1,q4z1x0,q9z0,q10z0,q11z3,q12z2,q15z1,q16z1]
             .linarith only[hf,ii,bn,a1,K4,c1,K2,s0,K3,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z0,q11z3,q12z2,q14z1]
          .linarith only[hf,q3z1x0,q10z1]
          .rcases sh with q11z0|q11z1|q11z2|q11z3
           .rcases UM Lq (1) with q12z0|q12z1
            .linarith only[hf,dt,ii,bn,iv,so,an,cn,K2,q3z1x0,q3z1x1,q4z1x0,q10z2,q11z0,q12z0]
            .rcases UM R (6) with q13z0|q13z1
             .rcases K8 with q14z0|q14z1
              .rcases UM Lq (2) with q15z0|q15z1
               .rcases UM w (19) with q16z0|q16z1
                .linarith only[hf,dt,ii,an,cn,K2,q3z1x0,q3z1x1,q4z1x0,q10z2,q11z0,q12z1,q14z0,q16z0]
                .rcases UM i (0) with q17z0|q17z1
                 .linarith only[hf,bn,vn,eu,so,K2,sL,q13z0,q15z0,q16z1,q17z0]
                 .rcases UM k (8) with q18z0|q18z1
                  .linarith only[hf,bn,vn,iv,so,q16z1,q18z0]
                  .linarith only[hf,dt,cn,a1,c1,K2,q3z1x1,q4z1x0,q10z2,q11z0,q14z0,q15z0,q17z1,q18z1]
               .rcases UM w (21) with q16z0|q16z1
                .linarith only[hf,dt,ii,an,cn,K2,q3z1x0,q3z1x1,q4z1x0,q10z2,q11z0,q14z0,q15z1,q16z0]
                .rcases UM i (0) with q17z0|q17z1
                 .rcases UM R (5) with q19z0|q19z1
                  .linarith only[hf,vn,eu,K4,c1,sL,q3z1x0,q4z1x0,q4z1x1,q4z1x2,q9z0,q10z2,q16z1,q17z0,q19z0]
                  .rcases UM A (1) with q20z0|q20z1
                   .linarith only[hf,ii,a1,K4,c1,K2,sL,q3z1x1,q4z1x0,q9z0,q10z2,q11z0,q14z0,q15z1,q19z1,q20z0]
                   .linarith only[hf,K4,c1,K2,sL,q3z1x1,q4z1x2,q9z0,q10z2,q11z0,q14z0,q15z1,q19z1,q20z1]
                 .rcases UM R (5) with q18z0|q18z1
                  .rcases UM A (0) with q19z0|q19z1
                   .linarith only[hf,a1,K4,c1,K2,sL,q3z1x1,q4z1x0,q5z1,q9z0,q10z2,q11z0,q14z0,q15z1,q17z1,q19z0]
                   .linarith only[hf,vn,iv,eu,a0,sL,q3z1x0,q4z1x0,q4z1x2,q18z0,q19z1]
                  .linarith only[hf,a1,K4,c1,K2,sL,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z2,q11z0,q14z0,q15z1,q17z1,q18z1]
              .rcases UM Lq (2) with q16z0|q16z1
               .rcases UM R (5) with q17z0|q17z1
                .linarith only[hf,bn,vn,iv,eu,so,K2,sL,q3z1x0,q4z1x0,q14z1,q16z0,q17z0]
                .rcases UM i (0) with q18z0|q18z1
                 .linarith only[hf,bn,vn,eu,so,K2,sL,q3z1x0,q4z1x0,q13z0,q14z1,q16z0,q18z0]
                 .linarith only[hf,dt,iv,K4,c1,K2,sL,q3z1x1,q4z1x0,q9z0,q10z2,q11z0,q12z1,q14z1,q17z1,q18z1]
               .rcases UM R (5) with q17z0|q17z1
                .rcases UM i (0) with q18z0|q18z1
                 .linarith only[hf,eu,K4,c1,sL,q3z1x0,q4z1x0,q4z1x2,q9z0,q10z2,q14z1,q17z0,q18z0]
                 .linarith only[hf,dt,iv,K4,c1,K2,sL,q3z1x1,q4z1x0,q5z1,q9z0,q10z2,q11z0,q14z1,q16z1,q18z1]
                .linarith only[hf,dt,ii,iv,K4,c1,K2,sL,q3z1x1,q4z1x0,q9z0,q10z2,q11z0,q14z1,q16z1,q17z1]
             .rcases K8 with q14z0|q14z1
              .rcases UM Lq (2) with q15z0|q15z1
               .linarith only[hf,ii,bn,so,a1,K4,c1,K2,sL,q3z1x1,q4z1x0,q9z0,q10z2,q11z0,q13z1,q14z0,q15z0]
               .linarith only[hf,ii,a1,K4,c1,K2,sL,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z2,q11z0,q13z1,q14z0,q15z1]
              .linarith only[hf,ii,iv,a1,K4,c1,K2,sL,zlo,q4z1x0,q9z0,q10z2,q11z0,q12z1,q13z1,q14z1]
           .linarith only[hf,dt,d0,ii,bn,iv,cn,a0,s0,K3,q3z1x0,q3z1x1,q4z1x0,q10z2,q11z1]
           .linarith only[hf,dt,ii,bn,iv,cn,a0,s0,K3,q3z1x0,q3z1x1,q4z1x0,q4z1x2,q10z2,q11z2]
           .rcases A2d with q12z0|q12z1|q12z2
            .rcases K8 with q13z0|q13z1
             .rcases UM Lq (1) with q14z0|q14z1
              .linarith only[hf,dt,bn,iv,so,an,cn,K2,q3z1x0,q3z1x1,q4z1x0,q10z2,q12z0,q13z0,q14z0]
              .rcases UM w (19) with q15z0|q15z1
               .linarith only[hf,dt,ii,an,cn,K2,q3z1x0,q3z1x1,q4z1x0,q10z2,q12z0,q13z0,q14z1,q15z0]
               .rcases UM Lq (2) with q16z0|q16z1
                .rcases UM i (0) with q17z0|q17z1
                 .rcases UM A (0) with q18z0|q18z1
                  .linarith only[hf,bn,vn,so,a1,K4,c1,K2,q4z1x0,q9z0,q15z1,q16z0,q17z0,q18z0]
                  .linarith only[hf,bn,so,cn,K2,q3z1x1,q10z2,q12z0,q15z1,q16z0,q17z0,q18z1]
                 .rcases UM k (8) with q18z0|q18z1
                  .linarith only[hf,bn,vn,iv,so,q15z1,q18z0]
                  .linarith only[hf,dt,cn,a1,c1,K2,q3z1x1,q4z1x0,q10z2,q12z0,q13z0,q16z0,q17z1,q18z1]
                .rcases UM w (21) with q17z0|q17z1
                 .linarith only[hf,dt,ii,an,cn,K2,q3z1x0,q3z1x1,q4z1x0,q10z2,q12z0,q13z0,q16z1,q17z0]
                 .rcases UM i (0) with q18z0|q18z1
                  .rcases UM R (5) with q20z0|q20z1
                   .linarith only[hf,d0,eu,K4,c1,sL,s0,q3z1x0,q4z1x0,q4z1x2,q9z0,q10z2,q11z3,q17z1,q18z0,q20z0]
                   .rcases UM A (1) with q21z0|q21z1
                    .linarith only[hf,ii,a1,K4,c1,K2,sL,q3z1x1,q4z1x0,q9z0,q10z2,q12z0,q13z0,q16z1,q20z1,q21z0]
                    .linarith only[hf,a0,K4,c1,K2,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z2,q12z0,q13z0,q16z1,q18z0,q21z1]
                  .rcases UM R (5) with q19z0|q19z1
                   .rcases UM A (0) with q20z0|q20z1
                    .linarith only[hf,a1,K4,c1,K2,sL,q3z1x1,q4z1x0,q5z1,q9z0,q10z2,q12z0,q13z0,q16z1,q18z1,q20z0]
                    .linarith only[hf,vn,iv,eu,a0,sL,q3z1x0,q4z1x0,q4z1x2,q19z0,q20z1]
                   .linarith only[hf,a1,K4,c1,K2,sL,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z2,q12z0,q13z0,q16z1,q18z1,q19z1]
             .rcases UM Lq (2) with q15z0|q15z1
              .rcases UM R (5) with q16z0|q16z1
               .linarith only[hf,bn,vn,iv,eu,so,K2,sL,q3z1x0,q4z1x0,q13z1,q15z0,q16z0]
               .rcases UM Lq (1) with q17z0|q17z1
                .linarith only[hf,dt,ii,bn,iv,so,cn,K2,q3z1x0,q3z1x1,q4z1x0,q10z2,q12z0,q13z1,q17z0]
                .rcases UM R (6) with q18z0|q18z1
                 .rcases UM i (0) with q19z0|q19z1
                  .linarith only[hf,bn,vn,eu,so,K2,sL,q3z1x0,q4z1x0,q13z1,q15z0,q18z0,q19z0]
                  .linarith only[hf,dt,iv,K4,c1,K2,sL,q3z1x1,q4z1x0,q9z0,q10z2,q12z0,q13z1,q16z1,q17z1,q19z1]
                 .linarith only[hf,dt,ii,iv,K4,c1,K2,sL,q3z1x1,q4z1x0,q9z0,q10z2,q12z0,q13z1,q17z1,q18z1]
              .rcases UM R (5) with q16z0|q16z1
               .rcases UM i (0) with q17z0|q17z1
                .linarith only[hf,eu,K4,c1,sL,q3z1x0,q4z1x0,q4z1x2,q9z0,q10z2,q13z1,q16z0,q17z0]
                .linarith only[hf,dt,iv,K4,c1,K2,sL,q3z1x1,q4z1x0,q5z1,q9z0,q10z2,q12z0,q13z1,q15z1,q17z1]
               .linarith only[hf,dt,ii,iv,K4,c1,K2,sL,q3z1x1,q4z1x0,q9z0,q10z2,q12z0,q13z1,q15z1,q16z1]
            .linarith only[hf,q3z1x0,q12z1]
            .rcases UM w (19) with q14z0|q14z1
             .linarith only[hf,dt,bn,iv,so,an,cn,a0,q3z1x0,q3z1x1,q4z1x0,q10z2,q12z2,q14z0]
             .rcases UM k (8) with q15z0|q15z1
              .linarith only[hf,bn,vn,eu,so,q12z2,q14z1,q15z0]
              .rcases UM Lq (2) with q16z0|q16z1
               .rcases UM ds (0) with q17z0|q17z1
                .linarith only[hf,dt,iv,cn,a1,c1,K2,q3z1x1,q4z1x0,q10z2,q12z2,q15z1,q16z0,q17z0]
                .linarith only[hf,dt,bn,iv,eu,cn,a0,K2,s0,K3,q3z1x0,q3z1x1,q4z1x0,q10z2,q12z2,q16z0,q17z1]
               .rcases UM A (0) with q17z0|q17z1
                .linarith only[hf,dt,iv,a1,K4,c1,K2,sL,q3z1x1,q4z1x0,q5z1,q9z0,q10z2,q12z2,q16z1,q17z0]
                .rcases UM Lq (3) with q18z0|q18z1
                 .rcases UM A (5) with q19z0|q19z1
                  .rcases UM S (0) with q20z0|q20z1
                   .rcases UM R (7) with q21z0|q21z1
                    .rcases UM ds (0) with q22z0|q22z1
                     .rcases UM R (5) with q23z0|q23z1
                      .linarith only[hf,eu,a0,sL,q3z1x0,q4z1x0,q4z1x2,q12z2,q17z1,q23z0]
                      .linarith only[hf,iv,a1,K4,c1,K2,sL,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z2,q12z2,q16z1,q22z0,q23z1]
                     .linarith only[hf,iv,a1,c1,K2,sL,q3z1x1,q4z1x0,q10z2,q11z3,q12z2,q16z1,q17z1,q20z0,q21z0,q22z1]
                    .linarith only[hf,iv,a1,K4,c1,K2,sL,s1,q3z1x1,q4z1x0,q9z0,q10z2,q12z2,q16z1,q19z0,q20z0,q21z1]
                   .linarith only[hf,iv,a1,K4,c1,K2,s0,q3z1x1,q4z1x0,q9z0,q10z2,q11z3,q12z2,q16z1,q19z0,q20z1]
                  .linarith only[hf,bn,iv,cn,a0,K2,s0,K3,q3z1x0,q3z1x1,q4z1x0,q10z2,q11z3,q12z2,q18z0,q19z1]
                 .linarith only[hf,bn,iv,so,a1,K4,c1,K2,s0,q3z1x1,q4z1x0,q4z1x2,q9z0,q10z2,q11z3,q12z2,q18z1]
         .linarith only[hf,dt,ii,bn,iv,so,a0,eqG,K4,s0,K3,zlo,q3z1x1,q4z1x0,q4z1x2,q8z0,q9z1]
        .linarith only[hf,dt,bn,so,eqG,c1,K2,s0,K3,zlo,q3z1x1,q4z1x1,q7z0,q8z1]
       .rcases L5 with q8z0|q8z1
        .linarith only[hf,dt,ii,bn,a1,c1,K2,s0,K3,zlo,q3z1x1,q4z1x0,q4z1x1,q4z1x2,q7z1,q8z0]
        .linarith only[hf,dt,bn,iv,a0,c1,K2,s0,K3,zlo,q3z1x1,q4z1x0,q4z1x1,q4z1x2,q7z1,q8z1]
theorem priceFlare78 {i b v k r e w a g c D db ds H:ℤ}
 (h:EHn i b v k r e w a g c D db ds H)
 (m:Fll i b v k r e w a g ds)
 (hot1:Hot78 i v k r e w a ds H):
  0<=12594303*i-2403926*b-10553164*v+5505962*k+3138453*r+2070700*e-4016432*w+665358*(a-a%2)+1263453*c-1249999*g+10000000*D+76199*H-18166796*db-7716679*ds:=by
 unfold Hot78 at hot1
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=h
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 obtain ⟨src,pos⟩:=m
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 let N:=D/2
 have K5:2*N<=D:=by clear * - ii; dsimp only[N];omega
 have K9:D<=2*N+1:=by clear * - ii; dsimp only[N];omega
 let A:=a/2
 let G:=g/16
 let C:=c/32
 let Lq:=(k-r+w)/8
 let B:=Lq/2
 let R:=(r-e)/2
 let S:=ds/2
 let Zh:=if 0<g then e else 0
 have eqA:a-a%2=2*A:=by clear * - ii; dsimp only[A];omega
 have a0:2*A<=a:=by clear * - ii; dsimp only[A];omega
 have a1:a<=2*A+1:=by clear * - ii; dsimp only[A];omega
 have eqG:g=16*G:=by clear * - gd;dsimp only[G];omega
 have K4:c=32*C:=by clear * - hc gd G;dsimp only[C,G];omega
 have c0:c<=g:=by clear * - hc;clear * - hc;omega
 have c1:g<=c+16:=by clear * - hc;clear * - hc;omega
 have K2:k-r+w=8*Lq:=by clear * - km;dsimp only[Lq];omega
 have b0:2*B<=Lq:=by clear * - ii; dsimp only[B];omega
 have b1:Lq<=2*B+1:=by clear * - ii; dsimp only[B];omega
 have sL:r-e=2*R:=by clear * - er;dsimp only[R];omega
 have s0:2*S<=ds:=by clear * - ii; dsimp only[S];omega
 have s1:ds<=2*S+1:=by clear * - ii; dsimp only[S];omega
 have ABM:2*B-Lq<=D:=by
  clear * - loU zd ord
  dsimp only[B,Lq]
  omega
 have af:5*ds-2*S<=a:=by
  clear * - pos an
  by_cases dp:0<ds
  .have ht:=(pos dp).2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have det:3*ds-2*S<=k+i:=by
  clear * - pos kn
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have K3:4*v-3*i+b<=2*k-w-4*ds+2*S:=by
  clear * - pos so
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have L5:ds=0\/v=0:=by
  clear * - pos d0
  by_cases dp:0<ds
  .exact Or.inr (pos dp).1
  .exact Or.inl (by omega)
 have A2d:ds=0\/g=0\/e=i:=by
  clear * - pos gn d0
  by_cases dp:0<ds
  .by_cases gp:0<g
   .exact Or.inr (Or.inr ((pos dp).2.2.2.2.1 gp))
   .exact Or.inr (Or.inl (by omega))
  .exact Or.inl (by omega)
 have sh:ds=0\/w<=r+i\/2*g-i<=r\/w<=2*r-7*ds+4*S+i:=by
  clear * - pos d0
  by_cases dp:0<ds
  .have t:=(pos dp).2.2.2.2.2;dsimp only[S];omega
  .exact Or.inl (by omega)
 have K7:g=0\/i=0\/e=1:=by clear * - src ii iv vn gn;omega
 have K8:v=0\/a=1:=OF av vn iv ii
 have high:w<=r+i\/(w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=cs.imp_right (fun d=>⟨d.1,d.2.1,d.2.2.1⟩)
 have gl:g=0\/16<=g:=by clear * - gn gd;clear * - gn gd;omega
 have size:g=0\/(g=16\/(32<=g/\2*g<=3*c)):=by
  clear * - gn gd hc
  omega
 have vz:v=0\/g=0\/e=1:=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,ve,_⟩
  .omega
  .omega
 have zlo:0<=Zh:=by clear * - en;dsimp only[Zh];split<;>omega
 have K6:Zh<=e:=by clear * - en;dsimp only[Zh];split<;>omega
 have Kj:(g=0/\Zh=0)\/(16<=g/\Zh=e):=by clear * - gl;dsimp only[Zh];split<;>omega
 have zz:g>=16\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  clear * - parts ii iv vn K2 gl
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,_⟩
  .refine .inr ⟨hw,by omega,?_,by omega⟩
   rcases eq_or_ne v 1 with hv|hv
   .obtain ⟨vr,vl,vn⟩:=three hv;omega
   .omega
  .omega
 have gp:g=0\/(g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/
   (k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/
   (w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,_,⟨q,s,t,_,u⟩|⟨q,nd,vr,_,hn,alt⟩|⟨q,s,t,_⟩⟩
  .exact .inl gz
  .exact .inr (.inl ⟨q,by omega,t,u⟩)
  .dsimp only[N];exact .inr (.inr (.inl ⟨q,by omega,by omega,by omega⟩))
  .exact .inr (.inr (.inr ⟨q,s,t⟩))
 have ax1:1 <= i \/ k<=13\/15<=k\/r<=10\/12<=r\/w<=20\/22<=w\/1<=a\/g<=15\/17<=g\/40<=H:=by clear * - ii an one;omega
 have ax2:1 <= i \/ k<=13\/15<=k\/r<=11\/13<=r\/w<=21\/23<=w\/a<=1\/3<=a\/g<=15\/17<=g\/30<=H:=by clear * - ii two;omega
 rw[eqA] at dt ⊢
 change 0<=12594303*i-2403926*b-10553164*v+5505962*k+3138453*r+2070700*e-4016432*w+665358*(2*A)+1263453*c-1249999*g+10000000*D+76199*H-18166796*db-7716679*ds
 by_contra! hn
 have hf:12594303*i-2403926*b-10553164*v+5505962*k+3138453*r+2070700*e-4016432*w+665358*(2*A)+1263453*c-1249999*g+10000000*D+76199*H-18166796*db-7716679*ds<= -1:=OC hn
 rcases raw with q0z0|⟨q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x4,q0z1x5,q0z1x6⟩
 .rcases zz with q1z0|⟨q1z1x0,q1z1x1,q1z1x2,q1z1x3⟩
  .rcases gp with q2z0|⟨q2z1x0,q2z1x1,q2z1x2,q2z1x3⟩|⟨q2z2x0,q2z2x1,q2z2x2,q2z2x3⟩|⟨q2z3x0,q2z3x1,q2z3x2⟩
   .linarith only[hf,q1z0,q2z0]
   .rcases vz with q3z0|q3z1|q3z2
    .rcases high with q4z0|⟨q4z1x0,q4z1x1,q4z1x2⟩
     .rcases UM N (-1) with lx1|lx1
      .linarith only[hf,hp,d0,ii,bn,vn,en,dt,c1,b1,s0,ABM,K3,q0z0,q1z0,q2z1x0,q4z0]
      .linarith only[hf,hp,d0,ii,bn,vn,en,K5,dt,c1,s0,K3,q0z0,q1z0,q2z1x0,q4z0,lx1]
     .rcases UM Lq (1) with q5z0|q5z1
      .rcases UM N (-1) with lx1|lx1
       .linarith only[hf,hp,d0,an,ii,bn,vn,en,dt,c1,K2,b1,s0,ABM,K3,q0z0,q1z0,q4z1x0,q5z0]
       .linarith only[hf,hp,d0,an,ii,bn,vn,en,K5,dt,c1,K2,s0,K3,q0z0,q1z0,q4z1x0,q5z0,lx1]
      .rcases UM B (0) with q6z0|q6z1
       .linarith only[hf,b1,q5z1,q6z0]
       .rcases UM N (-1) with q7z0|q7z1
        .rcases UM A (6) with q8z0|q8z1
         .rcases size with q9z0|q9z1
          .linarith only[hf,q1z0,q9z0]
          .rcases q9z1 with q10z0|⟨q10z1x0,q10z1x1⟩
           .rcases sh with q11z0|q11z1|q11z2|q11z3
            .rcases hot1 with lx1|lx1|lx1|lx1|lx1
             .linarith only[hf,q11z0,lx1]
             .linarith only[hf,hp,cn,ii,bi,en,K9,dt,a1,K2,ABM,q0z0,q3z0,q4z1x0,q6z1,q7z0,q10z0,q11z0,lx1]
             .linarith only[hf,hp,cn,ii,bi,eu,K9,a1,K2,ABM,q0z0,q2z1x0,q3z0,q4z1x0,q6z1,q7z0,q10z0,q11z0,lx1]
             .linarith only[hf,hp,cn,ii,bi,K9,a1,K2,ABM,q0z0,q2z1x0,q3z0,q4z1x0,q4z1x2,q6z1,q7z0,q10z0,q11z0,lx1]
             .linarith only[hf,hp,cn,bi,en,K9,a1,K2,ABM,q0z0,q2z1x0,q3z0,q4z1x0,q4z1x2,q6z1,q7z0,q10z0,q11z0,lx1]
            .linarith only[hf,hp,cn,ii,bi,en,K9,dt,a1,K2,ABM,q0z0,q3z0,q4z1x0,q6z1,q7z0,q8z0,q10z0,q11z1]
            .linarith only[hf,hp,cn,bi,iv,en,K9,dt,a1,K2,ABM,q0z0,q1z0,q3z0,q4z1x0,q6z1,q7z0,q8z0,q11z2]
            .rcases UM A (3) with q12z0|q12z1
             .linarith only[hf,hp,cn,ii,bi,en,K9,dt,a1,K2,ABM,q0z0,q2z1x0,q3z0,q4z1x0,q6z1,q7z0,q10z0,q12z0]
             .rcases UM Lq (3) with q13z0|q13z1
              .rcases A2d with q14z0|q14z1|q14z2
               .rcases hot1 with lx1|lx1|lx1|lx1|lx1
                .linarith only[hf,q14z0,lx1]
                .linarith only[hf,hp,cn,ii,bi,en,K9,a1,K2,ABM,q0z0,q3z0,q4z1x0,q6z1,q7z0,q10z0,q12z1,q14z0,lx1]
                .linarith only[hf,hp,cn,ii,bi,eu,K9,K2,ABM,q0z0,q2z1x0,q3z0,q4z1x0,q6z1,q7z0,q10z0,q12z1,q14z0,lx1]
                .linarith only[hf,hp,cn,ii,bi,K9,a1,K2,ABM,q0z0,q2z1x0,q3z0,q4z1x0,q4z1x2,q6z1,q7z0,q10z0,q14z0,lx1]
                .linarith only[hf,hp,cn,bi,en,K9,a1,K2,ABM,q0z0,q2z1x0,q3z0,q4z1x0,q4z1x2,q6z1,q7z0,q10z0,q14z0,lx1]
               .linarith only[hf,q1z0,q14z1]
               .rcases UM S (0) with q15z0|q15z1
                .rcases UM w (25) with q16z0|q16z1
                 .linarith only[hf,hp,cn,bi,en,K9,K2,s1,ABM,q0z0,q1z0,q2z1x0,q3z0,q6z1,q7z0,q12z1,q14z2,q15z0,q16z0]
                 .rcases UM A (4) with q17z0|q17z1
                  .linarith only[hf,a1,q2z1x0,q4z1x0,q10z0,q16z1,q17z0]
                  .rcases UM R (7) with q18z0|q18z1
                   .linarith only[hf,eu,sL,q1z0,q2z1x0,q18z0]
                   .rcases UM ds (0) with q19z0|q19z1
                    .rcases hot1 with lx1|lx1|lx1|lx1|lx1
                     .linarith only[hf,q19z0,lx1]
                     .linarith only[hf,vn,iv,a1,q4z1x0,q8z0,q10z0,q16z1,lx1]
                     .linarith only[hf,hp,cn,bi,K9,a1,K2,ABM,q0z0,q3z0,q4z1x0,q6z1,q7z0,q8z0,q10z0,q14z2,q16z1,q19z0,lx1]
                     .linarith only[hf,iv,q14z2,lx1]
                     .linarith only[hf,cn,bi,bn,K9,K2,ABM,q0z0,q2z1x0,q3z0,q4z1x0,q4z1x2,q6z1,q7z0,q10z0,q14z2,q17z1,q19z0,lx1]
                    .rcases K7 with q20z0|q20z1|q20z2
                     .linarith only[hf,q1z0,q20z0]
                     .linarith only[hf,hp,cn,bn,vn,en,K2,ABM,K3,q0z0,q6z1,q10z0,q13z0,q15z0,q16z1,q17z1,q19z1,q20z1]
                     .linarith only[hf,hp,cn,bn,vn,a1,K2,sL,ABM,K3,q0z0,q4z1x0,q6z1,q10z0,q13z0,q14z2,q15z0,q18z1,q19z1,q20z2]
                .linarith only[hf,hp,cn,ii,bi,K9,a1,K2,s0,ABM,K3,q0z0,q3z0,q4z1x0,q6z1,q7z0,q10z0,q11z3,q14z2,q15z1]
              .linarith only[hf,hp,cn,ii,bi,en,a1,K2,b1,s0,ABM,q0z0,q2z1x0,q3z0,q4z1x0,q4z1x2,q10z0,q11z3,q13z1]
           .linarith only[hf,hp,d0,ii,bn,vn,en,a1,b1,s0,ABM,K3,q0z0,q2z1x0,q4z1x0,q8z0,q10z1x0,q10z1x1]
         .linarith only[hf,hp,d0,ii,bn,en,a0,c1,K2,b1,s0,ABM,K3,q0z0,q3z0,q4z1x0,q4z1x2,q6z1,q8z1]
        .linarith only[hf,hp,d0,ii,bn,vn,en,K5,a1,c1,s0,K3,q0z0,q1z0,q2z1x0,q4z1x0,q4z1x2,q7z1]
    .linarith only[hf,q1z0,q3z1]
    .rcases UM R (7) with q4z0|q4z1
     .linarith only[hf,eu,sL,q1z0,q2z1x0,q4z0]
     .rcases A2d with q5z0|q5z1|q5z2
      .rcases high with q6z0|⟨q6z1x0,q6z1x1,q6z1x2⟩
       .rcases UM Lq (1) with q7z0|q7z1
        .rcases UM v (0) with q8z0|q8z1
         .linarith only[hf,hp,ii,bn,vn,so,dt,c1,K2,b1,sL,ABM,q0z0,q1z0,q3z2,q4z1,q5z0,q7z0]
         .rcases UM w (15) with q9z0|q9z1
          .rcases UM Lq (0) with q10z0|q10z1
           .linarith only[hf,hp,ii,bn,so,dt,c1,K2,b1,sL,ABM,q0z0,q1z0,q3z2,q4z1,q5z0,q8z1,q10z0]
           .linarith only[hf,hp,ii,bi,iv,dt,c1,K2,b1,sL,ABM,q0z0,q1z0,q3z2,q4z1,q5z0,q9z0,q10z1]
          .linarith only[hf,hp,bn,iv,so,dt,c1,K2,b1,ABM,q0z0,q1z0,q3z2,q5z0,q7z0,q8z1,q9z1]
        .linarith only[hf,hp,ii,bi,iv,so,dt,c1,K2,b1,ABM,q0z0,q1z0,q3z2,q5z0,q6z0,q7z1]
       .rcases UM B (1) with q9z0|q9z1
        .rcases UM C (0) with q10z0|q10z1
         .rcases K8 with q11z0|q11z1
          .rcases UM Lq (2) with q12z0|q12z1
           .linarith only[hf,hp,ii,bn,vn,so,a1,K4,c1,K2,b1,sL,ABM,q0z0,q3z2,q4z1,q5z0,q6z1x0,q10z0,q12z0]
           .linarith only[hf,hp,ii,bi,a1,K4,c1,K2,b1,sL,ABM,q0z0,q3z2,q4z1,q5z0,q6z1x0,q6z1x2,q10z0,q11z0,q12z1]
          .rcases UM Lq (1) with q12z0|q12z1
           .rcases UM v (0) with q13z0|q13z1
            .linarith only[hf,hp,ii,bn,vn,so,dt,K4,c1,b1,sL,ABM,q0z0,q3z2,q4z1,q5z0,q6z1x0,q10z0,q11z1]
            .rcases UM R (8) with q14z0|q14z1
             .linarith only[hf,bn,iv,eu,so,K2,sL,q1z0,q6z1x0,q11z1,q12z0,q13z1,q14z0]
             .linarith only[hf,hp,ii,bn,so,dt,K4,c1,b1,sL,ABM,q0z0,q3z2,q5z0,q6z1x0,q10z0,q11z1,q13z1,q14z1]
           .linarith only[hf,hp,ii,bi,iv,dt,K4,c1,K2,b1,sL,ABM,q0z0,q3z2,q4z1,q5z0,q6z1x0,q10z0,q11z1,q12z1]
         .linarith only[hf,hp,ii,bn,vn,so,a1,K4,c0,K2,b1,ABM,q0z0,q2z1x0,q3z2,q5z0,q6z1x0,q9z0,q10z1]
        .linarith only[hf,hp,ii,bi,iv,so,a1,c1,K2,b1,ABM,q0z0,q2z1x0,q3z2,q5z0,q6z1x0,q6z1x2,q9z1]
      .linarith only[hf,q1z0,q5z1]
      .rcases high with q6z0|⟨q6z1x0,q6z1x1,q6z1x2⟩
       .linarith only[hf,hp,d0,bn,vn,dt,c1,b1,sL,s0,ABM,K3,q0z0,q1z0,q3z2,q4z1,q5z2,q6z0]
       .rcases UM Lq (2) with q7z0|q7z1
        .linarith only[hf,hp,d0,bn,vn,a1,c1,K2,b1,sL,s0,ABM,K3,q0z0,q2z1x0,q3z2,q4z1,q5z2,q6z1x0,q7z0]
        .rcases UM A (4) with q8z0|q8z1
         .linarith only[hf,hp,iv,dt,a1,c1,K2,b1,sL,s0,ABM,K3,q0z0,q2z1x0,q3z2,q4z1,q5z2,q6z1x0,q7z1,q8z0]
         .rcases size with q9z0|q9z1
          .linarith only[hf,q1z0,q9z0]
          .rcases q9z1 with q10z0|⟨q10z1x0,q10z1x1⟩
           .rcases sh with q11z0|q11z1|q11z2|q11z3
            .linarith only[hf,hp,cn,bi,iv,a1,K2,b1,sL,ABM,q0z0,q3z2,q4z1,q5z2,q6z1x0,q6z1x2,q7z1,q10z0,q11z0]
            .linarith only[hf,hp,cn,bi,iv,dt,K2,b1,s0,ABM,af,K3,q0z0,q3z2,q5z2,q6z1x0,q7z1,q10z0,q11z1]
            .linarith only[hf,hp,d0,cn,bn,vn,a1,b1,s0,ABM,K3,q0z0,q1z0,q3z2,q5z2,q6z1x0,q6z1x2,q11z2]
            .rcases UM S (0) with q12z0|q12z1
             .linarith only[hf,hp,cn,bi,iv,a1,K2,b1,sL,ABM,K3,q0z0,q3z2,q4z1,q5z2,q6z1x0,q6z1x2,q7z1,q10z0,q12z0]
             .linarith only[hf,hp,cn,bi,iv,a1,K2,b1,s0,ABM,K3,q0z0,q3z2,q5z2,q6z1x0,q7z1,q10z0,q11z3,q12z1]
           .linarith only[hf,hp,d0,bn,vn,a1,b1,s0,ABM,K3,q0z0,q2z1x0,q3z2,q5z2,q6z1x0,q6z1x2,q10z1x0,q10z1x1]
   .rcases q2z2x3 with q4z0|q4z1
    .linarith only[hf,hp,d0,an,ii,bn,vn,en,rn,K5,dt,c1,s0,K3,q0z0,q1z0,q2z2x0,q4z0]
    .rcases vz with q6z0|q6z1|q6z2
     .rcases UM N (0) with q7z0|q7z1
      .linarith only[hf,hp,d0,ii,bn,vn,en,dt,c1,s0,K3,q0z0,q1z0,q2z2x0,q2z2x1,q4z1,q7z0]
      .rcases UM B (-1) with lx1|lx1
       .linarith only[hf,K2,b1,q2z2x0,lx1]
       .linarith only[hf,hp,d0,ii,bn,vn,en,rn,K5,dt,c1,s0,K3,q0z0,q1z0,q2z2x0,q7z1]
     .linarith only[hf,q1z0,q6z1]
     .rcases UM N (0) with q9z0|q9z1
      .linarith only[hf,hp,d0,ii,bn,vn,dt,c1,s0,K3,q0z0,q1z0,q2z2x0,q2z2x1,q4z1,q6z2,q9z0]
      .rcases q2z2x2 with q10z0|q10z1
       .linarith only[hf,hp,d0,ii,bn,vn,rn,K5,dt,c1,s0,K3,q0z0,q1z0,q2z2x0,q6z2,q9z1]
       .linarith only[hf,hp,d0,ii,bn,vn,K5,dt,c1,s0,K3,q0z0,q1z0,q2z2x0,q6z2,q9z1,q10z1]
   .rcases UM Lq (0) with q3z0|q3z1
    .linarith only[hf,hp,an,ii,bn,vn,en,so,dt,c1,K2,b1,s0,ABM,K3,q0z0,q1z0,q2z3x0,q3z0]
    .rcases UM w (15) with q4z0|q4z1
     .linarith only[hf,hp,an,ii,bi,iv,en,dt,c1,K2,b1,s0,ABM,af,q0z0,q1z0,q2z3x0,q3z1,q4z0]
     .rcases vz with q5z0|q5z1|q5z2
      .rcases K7 with q6z0|q6z1|q6z2
       .linarith only[hf,q1z0,q6z0]
       .rcases UM Lq (2) with q7z0|q7z1
        .rcases size with q8z0|q8z1
         .linarith only[hf,q1z0,q8z0]
         .rcases UM B (0) with q9z0|q9z1
          .linarith only[hf,hp,d0,an,ii,bn,vn,en,dt,c1,K2,b1,s0,ABM,K3,q0z0,q1z0,q2z3x0,q9z0]
          .rcases UM r (12) with q10z0|q10z1
           .linarith only[hf,an,bn,vn,so,K2,q1z0,q2z3x0,q6z1,q7z0,q10z0]
           .rcases UM D (0) with q11z0|q11z1
            .rcases UM k (9) with q12z0|q12z1
             .linarith only[hf,an,bn,vn,so,K2,b0,q1z0,q2z3x0,q6z1,q9z1,q12z0]
             .rcases UM A (0) with q13z0|q13z1
              .rcases UM R (6) with q14z0|q14z1
               .linarith only[hf,hp,an,cn,ii,bi,eu,dt,K2,sL,ABM,q0z0,q2z3x0,q5z0,q7z0,q9z1,q12z1,q13z0,q14z0]
               .rcases q8z1 with q15z0|⟨q15z1x0,q15z1x1⟩
                .linarith only[hf,hp,cn,ii,bi,en,dt,a1,K2,sL,ABM,q0z0,q2z3x0,q5z0,q9z1,q11z0,q13z0,q14z1,q15z0]
                .linarith only[hf,hp,an,ii,bn,vn,en,so,dt,K2,ABM,q0z0,q2z3x0,q7z0,q9z1,q13z0,q15z1x0,q15z1x1]
              .linarith only[hf,hp,ii,bn,en,a0,c1,K2,s0,ABM,K3,q0z0,q1z0,q2z3x0,q5z0,q7z0,q9z1,q12z1,q13z1]
            .linarith only[hf,hp,d0,ii,bn,vn,en,dt,c1,K2,s0,K3,q0z0,q1z0,q7z0,q10z1,q11z1]
        .rcases size with q8z0|q8z1
         .linarith only[hf,q1z0,q8z0]
         .rcases UM w (20) with q9z0|q9z1
          .linarith only[hf,hp,an,ii,bi,en,dt,c1,K2,b1,s0,ABM,af,q0z0,q1z0,q2z3x0,q5z0,q7z1,q9z0]
          .rcases UM R (5) with q10z0|q10z1
           .rcases q8z1 with q11z0|⟨q11z1x0,q11z1x1⟩
            .rcases ax1 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5|q12z6|q12z7|q12z8|q12z9|q12z10
             .linarith only[hf,q6z1,q12z0]
             .linarith only[hf,vn,K2,sL,q2z3x1,q2z3x2,q6z1,q7z1,q10z0,q11z0,q12z1]
             .linarith only[hf,hp,cn,ii,bi,dt,b1,sL,s0,ABM,af,q0z0,q2z3x0,q2z3x1,q2z3x2,q5z0,q10z0,q11z0,q12z2]
             .linarith only[hf,an,vn,q1z0,q2z3x0,q2z3x1,q6z1,q12z3]
             .linarith only[hf,eu,sL,q10z0,q12z4]
             .linarith only[hf,q9z1,q12z5]
             .linarith only[hf,eu,sL,q2z3x2,q6z1,q10z0,q11z0,q12z6]
             .linarith only[hf,eu,sL,q1z0,q2z3x0,q2z3x2,q6z1,q10z0,q12z7]
             .linarith only[hf,q1z0,q12z8]
             .linarith only[hf,q11z0,q12z9]
             .rcases UM w (21) with q13z0|q13z1
              .linarith only[hf,an,cn,ii,bi,dt,a0,K2,b1,sL,ABM,q0z0,q1z0,q2z3x0,q5z0,q7z1,q10z0,q12z10,q13z0]
              .linarith only[hf,eu,sL,q2z3x2,q6z1,q10z0,q11z0,q13z1]
            .linarith only[hf,an,eu,sL,q2z3x0,q2z3x2,q6z1,q10z0,q11z1x0]
           .rcases sh with q11z0|q11z1|q11z2|q11z3
            .rcases UM w (21) with q12z0|q12z1
             .linarith only[hf,hp,ii,bi,en,dt,c1,K2,b1,sL,ABM,q0z0,q1z0,q5z0,q7z1,q10z1,q11z0,q12z0]
             .rcases q8z1 with q13z0|⟨q13z1x0,q13z1x1⟩
              .rcases UM A (0) with q14z0|q14z1
               .linarith only[hf,en,a1,sL,q2z3x0,q10z1,q12z1,q13z0,q14z0]
               .rcases UM k (13) with q15z0|q15z1
                .linarith only[hf,en,K2,sL,q2z3x2,q6z1,q7z1,q10z1,q13z0,q15z0]
                .rcases UM A (4) with q16z0|q16z1
                 .rcases UM Lq (3) with q17z0|q17z1
                  .rcases UM A (1) with q22z0|q22z1
                   .rcases UM R (6) with q23z0|q23z1
                    .rcases UM e (0) with q24z0|q24z1
                     .rcases ax2 with q25z0|q25z1|q25z2|q25z3|q25z4|q25z5|q25z6|q25z7|q25z8|q25z9|q25z10|q25z11
                      .linarith only[hf,q6z1,q25z0]
                      .linarith only[hf,q15z1,q25z1]
                      .linarith only[hf,K2,sL,q12z1,q17z0,q23z0,q24z0,q25z2]
                      .linarith only[hf,en,sL,q10z1,q25z3]
                      .linarith only[hf,sL,q23z0,q24z0,q25z4]
                      .linarith only[hf,q12z1,q25z5]
                      .linarith only[hf,K2,sL,q15z1,q17z0,q23z0,q24z0,q25z6]
                      .linarith only[hf,a0,q14z1,q25z7]
                      .linarith only[hf,K2,sL,q1z0,q2z3x0,q15z1,q17z0,q23z0,q24z0,q25z8]
                      .linarith only[hf,q1z0,q25z9]
                      .linarith only[hf,q13z0,q25z10]
                      .rcases UM N (-1) with lx1|lx1
                       .linarith only[hf,cn,ii,bi,en,K2,b1,sL,ABM,q0z0,q5z0,q11z0,q13z0,q14z1,q15z1,q17z0,q23z0,q25z11]
                       .linarith only[hf,cn,ii,bi,en,K5,K2,sL,q0z0,q5z0,q11z0,q13z0,q14z1,q15z1,q17z0,q23z0,q25z11,lx1]
                     .linarith only[hf,hp,cn,ii,bi,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q10z1,q11z0,q13z0,q22z0,q24z1]
                    .linarith only[hf,en,a1,sL,q2z3x0,q12z1,q13z0,q22z0,q23z1]
                   .rcases UM R (6) with q23z0|q23z1
                    .linarith only[hf,hp,cn,ii,bi,a0,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q11z0,q13z0,q15z1,q17z0,q22z1,q23z0]
                    .rcases UM A (2) with q24z0|q24z1
                     .linarith only[hf,hp,cn,ii,bi,en,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q11z0,q13z0,q23z1,q24z0]
                     .rcases UM R (7) with q25z0|q25z1
                      .rcases UM e (0) with q26z0|q26z1
                       .rcases hot1 with lx1|lx1|lx1|lx1|lx1
                        .linarith only[hf,q11z0,lx1]
                        .linarith only[hf,sL,q6z1,q12z1,q25z0,q26z0,lx1]
                        .linarith only[hf,a0,sL,q1z0,q2z3x0,q24z1,q25z0,q26z0,lx1]
                        .linarith only[hf,ii,q5z0,q26z0,lx1]
                        .linarith only[hf,cn,ii,bi,en,a0,K2,b1,sL,ABM,q0z0,q5z0,q11z0,q13z0,q15z1,q17z0,q24z1,q25z0,lx1]
                       .linarith only[hf,hp,cn,ii,bi,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q2z3x2,q5z0,q7z1,q11z0,q13z0,q23z1,q26z1]
                      .linarith only[hf,hp,cn,ii,bi,en,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q11z0,q13z0,q16z0,q25z1]
                  .linarith only[hf,hp,cn,ii,bi,en,K2,b1,sL,ABM,q0z0,q2z3x2,q5z0,q10z1,q11z0,q13z0,q14z1,q17z1]
                 .rcases hot1 with lx1|lx1|lx1|lx1|lx1
                  .linarith only[hf,q11z0,lx1]
                  .linarith only[hf,hp,cn,ii,bi,en,a1,K2,b1,ABM,q0z0,q2z3x0,q5z0,q7z1,q11z0,q12z1,q13z0,lx1]
                  .linarith only[hf,hp,cn,ii,bi,eu,a0,K2,b1,ABM,q0z0,q2z3x0,q5z0,q7z1,q11z0,q13z0,q16z1,lx1]
                  .linarith only[hf,hp,cn,ii,bi,a0,K2,b1,ABM,q0z0,q2z3x0,q2z3x2,q5z0,q7z1,q11z0,q13z0,q16z1,lx1]
                  .linarith only[hf,cn,ii,bi,en,K2,b1,ABM,q0z0,q2z3x0,q2z3x2,q5z0,q7z1,q11z0,q13z0,q15z1,q16z1,lx1]
              .rcases UM A (2) with q14z0|q14z1
               .rcases UM C (0) with q15z0|q15z1
                .linarith only[hf,K4,q13z1x0,q13z1x1,q15z0]
                .rcases UM Lq (8) with q16z0|q16z1
                 .rcases UM G (2) with q17z0|q17z1
                  .linarith only[hf,hp,ii,bn,vn,en,so,dt,a0,eqG,K4,b1,ABM,q0z0,q2z3x0,q2z3x1,q11z0,q15z1,q17z0]
                  .rcases UM B (3) with q18z0|q18z1
                   .linarith only[hf,hp,d0,ii,bn,vn,en,so,dt,a0,eqG,K4,K2,b1,ABM,q0z0,q2z3x0,q15z1,q17z1,q18z0]
                   .linarith only[hf,hp,d0,ii,bn,vn,en,so,dt,a0,eqG,K4,K2,ABM,q0z0,q2z3x0,q15z1,q16z0,q17z1,q18z1]
                 .rcases UM C (1) with q17z0|q17z1
                  .linarith only[hf,hp,ii,bi,en,dt,K4,K2,b1,ABM,q0z0,q2z3x1,q2z3x2,q5z0,q11z0,q13z1x1,q16z1,q17z0]
                  .linarith only[hf,hp,ii,bn,vn,en,so,dt,a0,K4,c1,b1,ABM,q0z0,q2z3x0,q2z3x1,q11z0,q17z1]
               .linarith only[hf,hp,ii,bn,vn,en,so,a0,b1,ABM,q0z0,q2z3x0,q2z3x2,q11z0,q13z1x0,q13z1x1,q14z1]
            .linarith only[hf,hp,ii,bi,en,dt,c1,K2,b1,s0,ABM,af,K3,q0z0,q1z0,q2z3x0,q5z0,q7z1,q11z1]
            .linarith only[hf,hp,d0,ii,bn,vn,en,a1,c1,b1,s0,ABM,K3,q0z0,q1z0,q2z3x0,q2z3x2,q11z2]
            .rcases q8z1 with q12z0|⟨q12z1x0,q12z1x1⟩
             .rcases UM A (0) with q13z0|q13z1
              .linarith only[hf,hp,cn,ii,bi,en,dt,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q10z1,q12z0,q13z0]
              .rcases UM Lq (3) with q14z0|q14z1
               .rcases UM S (0) with q15z0|q15z1
                .rcases UM H (29) with q16z0|q16z1
                 .rcases UM R (8) with q18z0|q18z1
                  .rcases UM A (4) with q19z0|q19z1
                   .rcases UM R (7) with q20z0|q20z1
                    .rcases UM ds (0) with q21z0|q21z1
                     .rcases UM r (14) with q22z0|q22z1
                      .rcases UM w (24) with q23z0|q23z1
                       .rcases UM A (2) with q24z0|q24z1
                        .rcases UM R (6) with q25z0|q25z1
                         .rcases UM k (13) with q26z0|q26z1
                          .linarith only[hf,en,K2,sL,q2z3x2,q6z1,q7z1,q10z1,q12z0,q26z0]
                          .rcases UM A (1) with q27z0|q27z1
                           .rcases UM e (0) with q28z0|q28z1
                            .rcases ax2 with q29z0|q29z1|q29z2|q29z3|q29z4|q29z5|q29z6|q29z7|q29z8|q29z9|q29z10|q29z11
                             .linarith only[hf,q6z1,q29z0]
                             .linarith only[hf,q26z1,q29z1]
                             .linarith only[hf,a0,K2,sL,q1z0,q2z3x0,q13z1,q14z0,q25z0,q28z0,q29z2]
                             .linarith only[hf,en,sL,q10z1,q29z3]
                             .linarith only[hf,sL,q25z0,q28z0,q29z4]
                             .linarith only[hf,a0,sL,q1z0,q2z3x0,q13z1,q25z0,q28z0,q29z5]
                             .linarith only[hf,K2,sL,q14z0,q25z0,q26z1,q28z0,q29z6]
                             .linarith only[hf,a0,q13z1,q29z7]
                             .linarith only[hf,K2,sL,q1z0,q2z3x0,q14z0,q25z0,q26z1,q28z0,q29z8]
                             .linarith only[hf,q1z0,q29z9]
                             .linarith only[hf,q12z0,q29z10]
                             .linarith only[hf,q16z0,q29z11]
                            .linarith only[hf,hp,cn,ii,bi,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q10z1,q12z0,q21z0,q27z0,q28z1]
                           .linarith only[hf,hp,cn,ii,bi,a0,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q12z0,q14z0,q21z0,q25z0,q26z1,q27z1]
                         .linarith only[hf,hp,cn,ii,bi,en,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q12z0,q21z0,q24z0,q25z1]
                        .rcases hot1 with lx1|lx1|lx1|lx1|lx1
                         .linarith only[hf,q21z0,lx1]
                         .linarith only[hf,q6z1,q9z1,q22z0,lx1]
                         .linarith only[hf,eu,a0,q1z0,q2z3x0,q22z0,q24z1,lx1]
                         .linarith only[hf,hp,cn,ii,bi,a0,K2,b1,ABM,q0z0,q1z0,q2z3x0,q5z0,q7z1,q21z0,q23z0,q24z1,lx1]
                         .linarith only[hf,en,a0,K2,q2z3x0,q2z3x2,q6z1,q7z1,q16z0,q23z0,q24z1,lx1]
                       .linarith only[hf,en,q2z3x2,q6z1,q12z0,q22z0,q23z1]
                      .linarith only[hf,hp,cn,ii,bi,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q2z3x2,q5z0,q7z1,q12z0,q20z0,q21z0,q22z1]
                     .linarith only[hf,hp,cn,ii,bi,eu,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q11z3,q12z0,q15z0,q20z0,q21z1]
                    .rcases UM N (-1) with lx1|lx1
                     .linarith only[hf,hp,cn,ii,bi,en,a1,K2,b1,sL,s1,ABM,q0z0,q2z3x0,q5z0,q7z1,q12z0,q15z0,q19z0,q20z1]
                     .linarith only[hf,hp,cn,ii,bi,en,K5,a1,K2,sL,s1,q0z0,q2z3x0,q5z0,q7z1,q12z0,q15z0,q19z0,q20z1,lx1]
                   .rcases A2d with q20z0|q20z1|q20z2
                    .rcases hot1 with lx1|lx1|lx1|lx1|lx1
                     .linarith only[hf,q20z0,lx1]
                     .linarith only[hf,eu,sL,q6z1,q9z1,q18z0,lx1]
                     .linarith only[hf,hp,cn,ii,bi,eu,a0,K2,b1,ABM,q0z0,q2z3x0,q5z0,q7z1,q12z0,q19z1,q20z0,lx1]
                     .linarith only[hf,hp,cn,ii,bi,a0,K2,b1,ABM,q0z0,q2z3x0,q2z3x2,q5z0,q7z1,q12z0,q19z1,q20z0,lx1]
                     .linarith only[hf,en,a0,K2,q2z3x0,q2z3x2,q6z1,q7z1,q12z0,q16z0,q19z1,lx1]
                    .linarith only[hf,q1z0,q20z1]
                    .rcases UM ds (0) with q21z0|q21z1
                     .rcases hot1 with lx1|lx1|lx1|lx1|lx1
                      .linarith only[hf,q21z0,lx1]
                      .linarith only[hf,sL,q6z1,q9z1,q18z0,q20z2,lx1]
                      .linarith only[hf,a0,sL,q1z0,q2z3x0,q6z1,q18z0,q19z1,q20z2,lx1]
                      .linarith only[hf,q5z0,q6z1,q20z2,lx1]
                      .linarith only[hf,a0,K2,q2z3x0,q2z3x2,q6z1,q7z1,q12z0,q16z0,q19z1,q20z2,lx1]
                     .linarith only[hf,a0,sL,q1z0,q2z3x0,q6z1,q11z3,q15z0,q18z0,q19z1,q20z2,q21z1]
                  .linarith only[hf,hp,cn,ii,bi,en,a1,K2,b1,sL,ABM,K3,q0z0,q2z3x0,q2z3x2,q5z0,q7z1,q12z0,q15z0,q18z1]
                 .rcases UM k (13) with q17z0|q17z1
                  .linarith only[hf,en,K2,sL,q2z3x2,q6z1,q7z1,q10z1,q12z0,q17z0]
                  .rcases UM A (4) with q18z0|q18z1
                   .rcases UM R (7) with q19z0|q19z1
                    .rcases UM ds (0) with q20z0|q20z1
                     .rcases UM A (2) with q21z0|q21z1
                      .rcases UM R (6) with q22z0|q22z1
                       .rcases UM e (0) with q23z0|q23z1
                        .linarith only[hf,cn,ii,bi,en,K2,b1,sL,ABM,q0z0,q5z0,q12z0,q13z1,q14z0,q16z1,q17z1,q20z0,q22z0]
                        .linarith only[hf,cn,ii,bi,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q10z1,q12z0,q14z0,q16z1,q17z1,q20z0,q23z1]
                       .linarith only[hf,cn,ii,bi,en,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q12z0,q16z1,q20z0,q21z0,q22z1]
                      .linarith only[hf,cn,ii,bi,en,K2,b1,sL,ABM,q0z0,q5z0,q12z0,q14z0,q16z1,q17z1,q19z0,q20z0,q21z1]
                     .linarith only[hf,cn,ii,bi,eu,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q11z3,q12z0,q15z0,q16z1,q19z0,q20z1]
                    .linarith only[hf,cn,ii,bi,en,a1,K2,b1,sL,s1,ABM,q0z0,q2z3x0,q5z0,q7z1,q12z0,q15z0,q16z1,q18z0,q19z1]
                   .rcases UM ds (0) with q19z0|q19z1
                    .linarith only[hf,cn,ii,bi,en,K2,b1,ABM,q0z0,q2z3x2,q5z0,q7z1,q12z0,q16z1,q17z1,q18z1,q19z0]
                    .linarith only[hf,cn,ii,bn,vn,en,a0,K2,b1,ABM,K3,q0z0,q1z0,q2z3x0,q14z0,q15z0,q16z1,q18z1,q19z1]
                .linarith only[hf,hp,cn,ii,bi,en,a1,K2,b1,s0,ABM,K3,q0z0,q2z3x0,q5z0,q7z1,q11z3,q12z0,q15z1]
               .linarith only[hf,hp,cn,ii,bi,en,a1,K2,b1,s0,ABM,q0z0,q2z3x0,q2z3x2,q5z0,q11z3,q12z0,q13z1,q14z1]
             .rcases UM C (0) with q14z0|q14z1
              .linarith only[hf,K4,q12z1x0,q12z1x1,q14z0]
              .rcases UM G (2) with q15z0|q15z1
               .linarith only[hf,hp,d0,an,ii,bn,vn,en,dt,eqG,K4,b1,s0,ABM,K3,q0z0,q2z3x0,q11z3,q14z1,q15z0]
               .rcases UM B (3) with q16z0|q16z1
                .linarith only[hf,hp,d0,an,ii,bn,vn,en,dt,eqG,K4,K2,b1,s0,ABM,K3,q0z0,q2z3x0,q14z1,q15z1,q16z0]
                .rcases UM Lq (8) with q17z0|q17z1
                 .linarith only[hf,hp,d0,an,ii,bn,vn,en,dt,eqG,K4,K2,s0,ABM,K3,q0z0,q2z3x0,q14z1,q15z1,q16z1,q17z0]
                 .rcases UM C (1) with q18z0|q18z1
                  .linarith only[hf,hp,ii,bi,en,dt,a1,K4,K2,b1,s0,ABM,q0z0,q2z3x0,q2z3x2,q5z0,q11z3,q12z1x1,q17z1,q18z0]
                  .linarith only[hf,hp,d0,an,ii,bn,vn,en,dt,K4,c1,b1,s0,ABM,K3,q0z0,q2z3x0,q2z3x1,q18z1]
       .rcases UM G (4) with q7z0|q7z1
        .rcases size with q8z0|q8z1
         .linarith only[hf,q1z0,q8z0]
         .rcases q8z1 with q9z0|⟨q9z1x0,q9z1x1⟩
          .rcases UM B (0) with q10z0|q10z1
           .linarith only[hf,hp,d0,an,cn,ii,bn,vn,dt,K2,b1,s0,ABM,K3,q0z0,q1z0,q2z3x0,q6z2,q10z0]
           .rcases UM R (4) with q11z0|q11z1
            .linarith only[hf,an,vn,iv,eu,sL,q1z0,q2z3x0,q2z3x1,q11z0]
            .rcases UM Lq (3) with q12z0|q12z1
             .rcases UM Lq (2) with q14z0|q14z1
              .rcases UM R (5) with q15z0|q15z1
               .linarith only[hf,an,bn,vn,iv,eu,so,K2,sL,q1z0,q2z3x0,q14z0,q15z0]
               .rcases UM A (0) with q16z0|q16z1
                .rcases UM w (19) with q17z0|q17z1
                 .linarith only[hf,hp,an,cn,ii,bi,dt,K2,b0,ABM,q0z0,q1z0,q2z3x0,q5z0,q6z2,q10z1,q16z0,q17z0]
                 .rcases UM i (0) with q18z0|q18z1
                  .linarith only[hf,bn,vn,so,a1,K2,q2z3x0,q9z0,q14z0,q16z0,q17z1,q18z0]
                  .linarith only[hf,hp,cn,bi,dt,a1,K2,b0,sL,ABM,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q15z1,q16z0,q18z1]
                .linarith only[hf,hp,d0,cn,ii,bn,vn,a0,K2,s0,ABM,K3,q0z0,q1z0,q2z3x0,q6z2,q10z1,q14z0,q16z1]
              .rcases UM k (12) with q15z0|q15z1
               .linarith only[hf,vn,iv,K2,sL,q2z3x2,q6z2,q9z0,q11z1,q14z1,q15z0]
               .rcases sh with q16z0|q16z1|q16z2|q16z3
                .rcases UM i (0) with q19z0|q19z1
                 .rcases UM H (29) with q20z0|q20z1
                  .rcases UM k (13) with q21z0|q21z1
                   .linarith only[hf,K2,sL,q2z3x2,q6z2,q9z0,q11z1,q14z1,q19z0,q21z0]
                   .rcases UM A (2) with q22z0|q22z1
                    .rcases UM R (6) with q23z0|q23z1
                     .rcases UM A (1) with q24z0|q24z1
                      .rcases UM R (5) with q25z0|q25z1
                       .rcases ax1 with q26z0|q26z1|q26z2|q26z3|q26z4|q26z5|q26z6|q26z7|q26z8|q26z9|q26z10
                        .linarith only[hf,q19z0,q26z0]
                        .linarith only[hf,q21z1,q26z1]
                        .linarith only[hf,an,eu,K2,sL,q1z0,q2z3x0,q12z0,q25z0,q26z2]
                        .linarith only[hf,sL,q6z2,q11z1,q26z3]
                        .linarith only[hf,eu,sL,q25z0,q26z4]
                        .linarith only[hf,an,eu,sL,q1z0,q2z3x0,q25z0,q26z5]
                        .linarith only[hf,eu,sL,q2z3x2,q9z0,q19z0,q25z0,q26z6]
                        .linarith only[hf,eu,K2,sL,q1z0,q2z3x0,q12z0,q21z1,q25z0,q26z7]
                        .linarith only[hf,q1z0,q26z8]
                        .linarith only[hf,q9z0,q26z9]
                        .linarith only[hf,q20z0,q26z10]
                       .linarith only[hf,hp,cn,ii,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z0,q24z0,q25z1]
                      .linarith only[hf,hp,cn,ii,bi,K2,sL,ABM,q0z0,q5z0,q6z2,q9z0,q10z1,q12z0,q16z0,q21z1,q23z0,q24z1]
                     .linarith only[hf,hp,cn,ii,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z0,q22z0,q23z1]
                    .linarith only[hf,hp,cn,ii,bi,K2,ABM,q0z0,q2z3x2,q5z0,q6z2,q9z0,q10z1,q12z0,q16z0,q21z1,q22z1]
                  .rcases UM A (2) with q21z0|q21z1
                   .rcases UM A (1) with q23z0|q23z1
                    .rcases UM R (5) with q24z0|q24z1
                     .rcases UM w (21) with q25z0|q25z1
                      .linarith only[hf,cn,ii,bi,dt,K2,sL,ABM,q0z0,q5z0,q6z2,q9z0,q10z1,q11z1,q14z1,q16z0,q20z1,q25z0]
                      .linarith only[hf,eu,sL,q2z3x2,q9z0,q19z0,q24z0,q25z1]
                     .linarith only[hf,cn,ii,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z0,q20z1,q23z0,q24z1]
                    .rcases UM w (23) with q24z0|q24z1
                     .linarith only[hf,cn,ii,bi,a0,K2,ABM,q0z0,q1z0,q2z3x0,q5z0,q6z2,q10z1,q14z1,q16z0,q20z1,q23z1,q24z0]
                     .linarith only[hf,a1,q2z3x0,q2z3x2,q6z2,q9z0,q19z0,q21z0,q24z1]
                   .linarith only[hf,cn,ii,bi,a0,K2,ABM,q0z0,q2z3x0,q2z3x2,q5z0,q6z2,q9z0,q10z1,q14z1,q16z0,q20z1,q21z1]
                 .linarith only[hf,hp,cn,bi,dt,a1,K2,ABM,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q12z0,q15z1,q16z0,q19z1]
                .linarith only[hf,hp,cn,ii,bi,dt,K2,s0,ABM,af,K3,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z1]
                .linarith only[hf,hp,d0,cn,ii,bn,vn,a1,K2,s0,ABM,K3,q0z0,q1z0,q2z3x0,q6z2,q10z1,q12z0,q16z2]
                .rcases UM S (0) with q17z0|q17z1
                 .rcases A2d with q18z0|q18z1|q18z2
                  .rcases UM R (5) with q20z0|q20z1
                   .rcases UM w (21) with q21z0|q21z1
                    .rcases ax1 with q22z0|q22z1|q22z2|q22z3|q22z4|q22z5|q22z6|q22z7|q22z8|q22z9|q22z10
                     .linarith only[hf,hp,cn,bi,dt,K2,sL,ABM,q0z0,q5z0,q6z2,q9z0,q10z1,q11z1,q14z1,q18z0,q21z0,q22z0]
                     .linarith only[hf,K2,sL,q6z2,q11z1,q14z1,q21z0,q22z1]
                     .linarith only[hf,an,eu,K2,sL,q1z0,q2z3x0,q12z0,q20z0,q22z2]
                     .linarith only[hf,sL,q6z2,q11z1,q22z3]
                     .linarith only[hf,eu,sL,q20z0,q22z4]
                     .linarith only[hf,an,eu,sL,q1z0,q2z3x0,q20z0,q22z5]
                     .linarith only[hf,q21z0,q22z6]
                     .linarith only[hf,eu,sL,q1z0,q2z3x0,q20z0,q21z0,q22z7]
                     .linarith only[hf,q1z0,q22z8]
                     .linarith only[hf,q9z0,q22z9]
                     .linarith only[hf,cn,ii,bi,dt,K2,sL,ABM,q0z0,q5z0,q6z2,q9z0,q10z1,q11z1,q14z1,q18z0,q21z0,q22z10]
                    .rcases UM i (0) with q22z0|q22z1
                     .linarith only[hf,eu,sL,q2z3x2,q9z0,q20z0,q21z1,q22z0]
                     .rcases UM N (-1) with lx1|lx1
                      .linarith only[hf,hp,cn,bi,dt,K2,sL,ABM,q0z0,q5z0,q6z2,q9z0,q10z1,q12z0,q15z1,q18z0,q20z0,q22z1]
                      .linarith only[hf,hp,cn,bi,K5,dt,K2,sL,q0z0,q5z0,q6z2,q9z0,q12z0,q15z1,q18z0,q20z0,q22z1,lx1]
                   .rcases UM i (0) with q21z0|q21z1
                    .rcases UM A (1) with q22z0|q22z1
                     .linarith only[hf,hp,cn,ii,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q18z0,q20z1,q22z0]
                     .rcases UM R (6) with q23z0|q23z1
                      .rcases UM w (23) with q24z0|q24z1
                       .linarith only[hf,hp,cn,ii,bi,K2,sL,ABM,q0z0,q5z0,q6z2,q9z0,q10z1,q14z1,q18z0,q20z1,q22z1,q24z0]
                       .linarith only[hf,eu,sL,q2z3x2,q9z0,q21z0,q23z0,q24z1]
                      .linarith only[hf,hp,cn,ii,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q2z3x2,q5z0,q6z2,q9z0,q10z1,q14z1,q18z0,q23z1]
                    .linarith only[hf,hp,cn,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q12z0,q15z1,q18z0,q20z1,q21z1]
                  .linarith only[hf,q1z0,q18z1]
                  .rcases UM ds (0) with q19z0|q19z1
                   .linarith only[hf,hp,cn,bi,dt,a1,K2,ABM,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q12z0,q15z1,q18z2,q19z0]
                   .linarith only[hf,hp,cn,bi,a1,K2,ABM,K3,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z3,q17z0,q18z2,q19z1]
                 .linarith only[hf,hp,cn,ii,bi,a1,K2,s0,ABM,K3,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z3,q17z1]
             .linarith only[hf,hp,cn,ii,bi,dt,K2,b1,s0,ABM,af,K3,q0z0,q2z3x0,q2z3x2,q5z0,q6z2,q9z0,q12z1]
          .rcases UM C (0) with q10z0|q10z1
           .linarith only[hf,K4,q9z1x0,q9z1x1,q10z0]
           .rcases UM B (3) with q12z0|q12z1
            .rcases UM G (2) with q13z0|q13z1
             .linarith only[hf,hp,d0,an,ii,bn,vn,dt,eqG,K4,b1,s0,ABM,K3,q0z0,q2z3x0,q2z3x2,q6z2,q10z1,q13z0]
             .linarith only[hf,hp,d0,an,ii,bn,vn,dt,eqG,K4,K2,b1,s0,ABM,K3,q0z0,q2z3x0,q6z2,q10z1,q12z0,q13z1]
            .rcases UM C (1) with q13z0|q13z1
             .linarith only[hf,hp,d0,an,ii,bi,dt,K4,K2,s0,ABM,K3,q0z0,q2z3x0,q2z3x2,q5z0,q6z2,q9z1x1,q12z1,q13z0]
             .linarith only[hf,hp,d0,an,ii,bn,vn,dt,eqG,K4,b1,s0,ABM,K3,q0z0,q2z3x0,q2z3x2,q6z2,q7z0,q13z1]
        .linarith only[hf,hp,d0,an,ii,bn,vn,dt,eqG,c1,b1,s0,ABM,K3,q0z0,q2z3x0,q2z3x1,q6z2,q7z1]
      .linarith only[hf,q1z0,q5z1]
      .rcases UM G (4) with q6z0|q6z1
       .rcases UM C (1) with q7z0|q7z1
        .rcases K8 with q8z0|q8z1
         .rcases UM B (3) with q9z0|q9z1
          .rcases sh with q10z0|q10z1|q10z2|q10z3
           .rcases UM B (0) with q11z0|q11z1
            .linarith only[hf,hp,an,ii,bn,vn,so,dt,c1,K2,b1,ABM,q0z0,q1z0,q2z3x0,q5z2,q10z0,q11z0]
            .rcases UM R (4) with q12z0|q12z1
             .linarith only[hf,an,vn,iv,eu,sL,q1z0,q2z3x0,q2z3x1,q12z0]
             .rcases UM Lq (3) with q13z0|q13z1
              .rcases size with q15z0|q15z1
               .linarith only[hf,q1z0,q15z0]
               .rcases q15z1 with q16z0|⟨q16z1x0,q16z1x1⟩
                .rcases UM Lq (2) with q17z0|q17z1
                 .rcases UM R (5) with q18z0|q18z1
                  .linarith only[hf,an,bn,vn,iv,eu,so,K2,sL,q1z0,q2z3x0,q17z0,q18z0]
                  .rcases UM w (19) with q19z0|q19z1
                   .linarith only[hf,hp,d0,cn,ii,bi,dt,a0,K2,b0,ABM,q0z0,q1z0,q2z3x0,q5z2,q8z0,q11z1,q19z0]
                   .rcases UM i (0) with q20z0|q20z1
                    .rcases UM A (0) with q21z0|q21z1
                     .linarith only[hf,bn,vn,so,a1,K2,q2z3x0,q16z0,q17z0,q19z1,q20z0,q21z0]
                     .linarith only[hf,hp,cn,bn,vn,so,K2,ABM,q0z0,q5z2,q10z0,q11z1,q16z0,q17z0,q19z1,q20z0,q21z1]
                    .rcases UM A (0) with q21z0|q21z1
                     .linarith only[hf,hp,cn,bi,a1,K2,b0,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q16z0,q18z1,q20z1,q21z0]
                     .linarith only[hf,hp,cn,bn,vn,so,a0,K2,ABM,q0z0,q1z0,q2z3x0,q5z2,q10z0,q11z1,q17z0,q20z1,q21z1]
                 .rcases UM R (5) with q20z0|q20z1
                  .rcases UM H (29) with q21z0|q21z1
                   .rcases UM A (0) with q22z0|q22z1
                    .rcases UM i (0) with q23z0|q23z1
                     .rcases ax1 with q24z0|q24z1|q24z2|q24z3|q24z4|q24z5|q24z6|q24z7|q24z8|q24z9|q24z10
                      .linarith only[hf,q23z0,q24z0]
                      .linarith only[hf,K2,sL,q2z3x2,q5z2,q12z1,q16z0,q17z1,q23z0,q24z1]
                      .linarith only[hf,an,eu,K2,sL,q1z0,q2z3x0,q13z0,q20z0,q24z2]
                      .linarith only[hf,sL,q5z2,q12z1,q24z3]
                      .linarith only[hf,eu,sL,q20z0,q24z4]
                      .linarith only[hf,an,eu,sL,q1z0,q2z3x0,q20z0,q24z5]
                      .linarith only[hf,eu,sL,q2z3x2,q16z0,q20z0,q23z0,q24z6]
                      .linarith only[hf,eu,sL,q1z0,q2z3x0,q2z3x2,q20z0,q23z0,q24z7]
                      .linarith only[hf,q1z0,q24z8]
                      .linarith only[hf,q16z0,q24z9]
                      .linarith only[hf,q21z0,q24z10]
                     .rcases UM N (-1) with lx1|lx1
                      .linarith only[hf,hp,cn,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q12z1,q16z0,q17z1,q22z0,q23z1]
                      .linarith only[hf,hp,cn,bi,K5,a1,K2,sL,q0z0,q2z3x0,q5z2,q8z0,q10z0,q12z1,q16z0,q17z1,q22z0,q23z1,lx1]
                    .linarith only[hf,vn,iv,eu,a0,sL,q1z0,q2z3x0,q2z3x2,q20z0,q22z1]
                   .rcases UM A (0) with q22z0|q22z1
                    .rcases UM i (0) with q23z0|q23z1
                     .rcases UM w (21) with q24z0|q24z1
                      .linarith only[hf,cn,ii,bi,dt,K2,sL,ABM,q0z0,q5z2,q8z0,q10z0,q11z1,q12z1,q16z0,q17z1,q21z1,q24z0]
                      .linarith only[hf,eu,sL,q2z3x2,q16z0,q20z0,q23z0,q24z1]
                     .linarith only[hf,cn,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q12z1,q16z0,q17z1,q21z1,q22z0,q23z1]
                    .linarith only[hf,vn,iv,eu,a0,sL,q1z0,q2z3x0,q2z3x2,q20z0,q22z1]
                  .rcases UM A (2) with q21z0|q21z1
                   .rcases UM R (6) with q22z0|q22z1
                    .rcases UM w (23) with q23z0|q23z1
                     .rcases UM A (1) with q24z0|q24z1
                      .linarith only[hf,hp,cn,ii,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q16z0,q17z1,q20z1,q24z0]
                      .linarith only[hf,hp,cn,ii,bi,K2,sL,ABM,q0z0,q5z2,q8z0,q10z0,q11z1,q16z0,q17z1,q20z1,q23z0,q24z1]
                     .rcases UM i (0) with q24z0|q24z1
                      .linarith only[hf,eu,sL,q2z3x2,q16z0,q22z0,q23z1,q24z0]
                      .linarith only[hf,hp,cn,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q16z0,q17z1,q20z1,q21z0,q24z1]
                    .linarith only[hf,hp,cn,ii,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q16z0,q17z1,q21z0,q22z1]
                   .linarith only[hf,hp,cn,ii,bi,a0,K2,ABM,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q10z0,q11z1,q16z0,q17z1,q21z1]
                .linarith only[hf,hp,an,ii,bn,vn,so,dt,K2,ABM,q0z0,q2z3x0,q5z2,q10z0,q11z1,q13z0,q16z1x0,q16z1x1]
              .rcases size with q14z0|q14z1
               .linarith only[hf,q1z0,q14z0]
               .rcases q14z1 with q15z0|⟨q15z1x0,q15z1x1⟩
                .linarith only[hf,hp,cn,ii,bi,dt,K2,b1,sL,ABM,q0z0,q2z3x2,q5z2,q8z0,q10z0,q12z1,q13z1,q15z0]
                .rcases UM C (0) with q16z0|q16z1
                 .linarith only[hf,K4,q15z1x0,q15z1x1,q16z0]
                 .rcases UM G (2) with q17z0|q17z1
                  .linarith only[hf,hp,an,ii,bn,vn,so,dt,eqG,K4,b1,ABM,q0z0,q2z3x0,q2z3x2,q5z2,q10z0,q16z1,q17z0]
                  .linarith only[hf,hp,an,ii,bn,vn,so,dt,eqG,K4,K2,b1,ABM,q0z0,q2z3x0,q5z2,q9z0,q10z0,q16z1,q17z1]
           .linarith only[hf,hp,d0,an,ii,bn,vn,dt,c1,b1,s0,ABM,K3,q0z0,q1z0,q2z3x0,q5z2,q10z1]
           .linarith only[hf,hp,d0,ii,bn,vn,a1,c1,b1,s0,ABM,K3,q0z0,q1z0,q2z3x0,q2z3x2,q5z2,q10z2]
           .rcases UM R (4) with q11z0|q11z1
            .linarith only[hf,an,vn,iv,eu,sL,q1z0,q2z3x0,q2z3x1,q11z0]
            .rcases UM Lq (3) with q12z0|q12z1
             .rcases size with q13z0|q13z1
              .linarith only[hf,q1z0,q13z0]
              .rcases q13z1 with q14z0|⟨q14z1x0,q14z1x1⟩
               .rcases UM B (0) with q15z0|q15z1
                .linarith only[hf,hp,d0,an,cn,ii,bn,vn,dt,K2,b1,s0,ABM,K3,q0z0,q1z0,q2z3x0,q5z2,q15z0]
                .rcases UM Lq (2) with q16z0|q16z1
                 .rcases UM R (5) with q17z0|q17z1
                  .linarith only[hf,an,bn,vn,iv,eu,so,K2,sL,q1z0,q2z3x0,q16z0,q17z0]
                  .rcases UM A (0) with q18z0|q18z1
                   .rcases UM i (0) with q20z0|q20z1
                    .rcases UM w (19) with q21z0|q21z1
                     .linarith only[hf,hp,an,cn,ii,bi,dt,K2,b0,ABM,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z1,q18z0,q21z0]
                     .linarith only[hf,bn,vn,so,a1,K2,q2z3x0,q14z0,q16z0,q18z0,q20z0,q21z1]
                    .linarith only[hf,hp,cn,so,dt,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q14z0,q15z1,q16z0,q17z1,q18z0,q20z1]
                   .linarith only[hf,hp,d0,cn,ii,bn,vn,a0,K2,s0,ABM,K3,q0z0,q1z0,q2z3x0,q5z2,q15z1,q16z0,q18z1]
                 .rcases UM S (0) with q18z0|q18z1
                  .rcases UM w (20) with q20z0|q20z1
                   .linarith only[hf,hp,an,cn,ii,bi,dt,K2,ABM,af,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z1,q16z1,q18z0,q20z0]
                   .rcases ax1 with q21z0|q21z1|q21z2|q21z3|q21z4|q21z5|q21z6|q21z7|q21z8|q21z9|q21z10
                    .rcases UM k (12) with q22z0|q22z1
                     .linarith only[hf,vn,iv,K2,sL,q2z3x2,q5z2,q11z1,q14z0,q16z1,q22z0]
                     .rcases UM ds (0) with q23z0|q23z1
                      .linarith only[hf,hp,cn,bi,dt,a1,K2,ABM,q0z0,q2z3x0,q5z2,q8z0,q12z0,q14z0,q15z1,q21z0,q22z1,q23z0]
                      .linarith only[hf,hp,cn,bi,a1,K2,ABM,K3,q0z0,q2z3x0,q5z2,q8z0,q10z3,q14z0,q15z1,q16z1,q18z0,q21z0,q23z1]
                    .rcases UM R (6) with q22z0|q22z1
                     .rcases UM ds (0) with q23z0|q23z1
                      .rcases UM i (0) with q24z0|q24z1
                       .linarith only[hf,K2,sL,q2z3x2,q5z2,q11z1,q14z0,q16z1,q21z1,q24z0]
                       .rcases UM k (12) with q25z0|q25z1
                        .linarith only[hf,vn,iv,K2,sL,q2z3x2,q5z2,q11z1,q14z0,q16z1,q25z0]
                        .linarith only[hf,hp,cn,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q11z1,q12z0,q14z0,q15z1,q23z0,q24z1,q25z1]
                      .linarith only[hf,vn,iv,eu,K2,sL,q10z3,q16z1,q18z0,q21z1,q22z0,q23z1]
                     .linarith only[hf,vn,iv,K2,sL,q2z3x2,q5z2,q14z0,q16z1,q21z1,q22z1]
                    .linarith only[hf,hp,cn,ii,bi,a1,K2,s1,ABM,q0z0,q2z3x0,q5z2,q8z0,q10z3,q12z0,q14z0,q15z1,q18z0,q21z2]
                    .linarith only[hf,sL,q5z2,q11z1,q21z3]
                    .rcases UM R (5) with q23z0|q23z1
                     .linarith only[hf,eu,sL,q21z4,q23z0]
                     .rcases UM A (1) with q24z0|q24z1
                      .linarith only[hf,hp,cn,ii,bi,dt,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q14z0,q15z1,q16z1,q23z1,q24z0]
                      .rcases UM R (6) with q26z0|q26z1
                       .rcases UM ds (0) with q27z0|q27z1
                        .rcases UM A (2) with q28z0|q28z1
                         .rcases UM i (0) with q29z0|q29z1
                          .rcases UM w (23) with q30z0|q30z1
                           .linarith only[hf,hp,cn,ii,bi,K2,sL,ABM,q0z0,q5z2,q8z0,q14z0,q15z1,q16z1,q23z1,q24z1,q27z0,q30z0]
                           .linarith only[hf,eu,sL,q2z3x2,q14z0,q26z0,q29z0,q30z1]
                          .linarith only[hf,hp,cn,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q14z0,q15z1,q16z1,q23z1,q27z0,q28z0,q29z1]
                         .linarith only[hf,vn,iv,eu,a0,sL,q1z0,q2z3x0,q2z3x2,q26z0,q28z1]
                        .linarith only[hf,vn,iv,eu,sL,af,q1z0,q2z3x0,q10z3,q18z0,q26z0,q27z1]
                       .rcases A2d with q27z0|q27z1|q27z2
                        .linarith only[hf,hp,cn,ii,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q14z0,q15z1,q16z1,q26z1,q27z0]
                        .linarith only[hf,q1z0,q27z1]
                        .rcases UM ds (0) with q28z0|q28z1
                         .linarith only[hf,hp,cn,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q14z0,q15z1,q16z1,q26z1,q27z2,q28z0]
                         .linarith only[hf,hp,cn,bi,a1,K2,ABM,K3,q0z0,q2z3x0,q5z2,q8z0,q10z3,q14z0,q15z1,q16z1,q18z0,q27z2,q28z1]
                    .linarith only[hf,q20z1,q21z5]
                    .rcases UM R (7) with q22z0|q22z1
                     .rcases UM ds (0) with q23z0|q23z1
                      .rcases UM A (2) with q24z0|q24z1
                       .rcases UM i (0) with q26z0|q26z1
                        .rcases UM A (0) with q27z0|q27z1
                         .linarith only[hf,a1,q2z3x0,q2z3x2,q5z2,q14z0,q21z6,q26z0,q27z0]
                         .rcases UM R (5) with q28z0|q28z1
                          .linarith only[hf,eu,a0,sL,q1z0,q2z3x0,q2z3x2,q26z0,q27z1,q28z0]
                          .rcases UM A (1) with q29z0|q29z1
                           .linarith only[hf,hp,cn,ii,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q14z0,q15z1,q16z1,q23z0,q28z1,q29z0]
                           .rcases UM w (23) with q30z0|q30z1
                            .linarith only[hf,hp,cn,ii,bi,a0,K2,ABM,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z1,q16z1,q23z0,q29z1,q30z0]
                            .linarith only[hf,a1,q2z3x0,q2z3x2,q5z2,q14z0,q24z0,q26z0,q30z1]
                        .rcases UM k (12) with q27z0|q27z1
                         .linarith only[hf,vn,iv,K2,sL,q2z3x2,q5z2,q11z1,q14z0,q16z1,q27z0]
                         .linarith only[hf,hp,cn,bi,a1,K2,ABM,q0z0,q2z3x0,q5z2,q8z0,q12z0,q14z0,q15z1,q21z6,q23z0,q26z1,q27z1]
                       .linarith only[hf,hp,cn,ii,bi,a0,K2,ABM,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q14z0,q15z1,q16z1,q23z0,q24z1]
                      .linarith only[hf,hp,cn,ii,bi,eu,a1,K2,sL,ABM,q0z0,q2z3x0,q8z0,q10z3,q14z0,q15z1,q16z1,q18z0,q22z0,q23z1]
                     .linarith only[hf,hp,cn,ii,bi,a1,K2,sL,ABM,K3,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q14z0,q15z1,q16z1,q18z0,q22z1]
                    .rcases UM A (5) with q22z0|q22z1
                     .rcases UM R (7) with q23z0|q23z1
                      .rcases UM A (4) with q24z0|q24z1
                       .rcases UM ds (0) with q25z0|q25z1
                        .rcases UM A (2) with q26z0|q26z1
                         .rcases UM i (0) with q28z0|q28z1
                          .rcases UM R (5) with q29z0|q29z1
                           .linarith only[hf,eu,sL,q1z0,q2z3x0,q2z3x2,q21z7,q28z0,q29z0]
                           .rcases UM A (1) with q30z0|q30z1
                            .linarith only[hf,hp,cn,ii,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q14z0,q15z1,q16z1,q25z0,q29z1,q30z0]
                            .rcases UM w (23) with q31z0|q31z1
                             .linarith only[hf,hp,cn,ii,bi,a0,K2,ABM,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z1,q16z1,q25z0,q30z1,q31z0]
                             .linarith only[hf,a1,q2z3x0,q2z3x2,q5z2,q14z0,q26z0,q28z0,q31z1]
                          .rcases UM k (12) with q29z0|q29z1
                           .linarith only[hf,vn,iv,K2,sL,q2z3x2,q5z2,q11z1,q14z0,q16z1,q29z0]
                           .linarith only[hf,hp,cn,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q11z1,q12z0,q14z0,q15z1,q25z0,q28z1,q29z1]
                         .linarith only[hf,hp,cn,ii,bi,a0,K2,ABM,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q14z0,q15z1,q16z1,q25z0,q26z1]
                        .linarith only[hf,hp,cn,ii,bi,eu,a1,K2,sL,ABM,q0z0,q2z3x0,q8z0,q10z3,q14z0,q15z1,q16z1,q18z0,q23z0,q25z1]
                       .linarith only[hf,vn,iv,eu,a0,sL,q1z0,q2z3x0,q2z3x2,q23z0,q24z1]
                      .linarith only[hf,hp,cn,ii,bi,a1,K2,sL,ABM,K3,q0z0,q2z3x0,q5z2,q8z0,q14z0,q15z1,q16z1,q18z0,q22z0,q23z1]
                     .linarith only[hf,hp,cn,ii,bi,a0,K2,ABM,K3,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q14z0,q15z1,q16z1,q18z0,q22z1]
                    .linarith only[hf,q1z0,q21z8]
                    .linarith only[hf,q14z0,q21z9]
                    .rcases UM A (5) with q22z0|q22z1
                     .rcases UM R (7) with q23z0|q23z1
                      .rcases UM ds (0) with q24z0|q24z1
                       .rcases UM w (21) with q27z0|q27z1
                        .linarith only[hf,an,cn,ii,bi,dt,K2,ABM,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z1,q16z1,q21z10,q24z0,q27z0]
                        .rcases UM k (12) with q29z0|q29z1
                         .linarith only[hf,vn,iv,K2,sL,q2z3x2,q5z2,q11z1,q14z0,q16z1,q29z0]
                         .rcases UM i (0) with q30z0|q30z1
                          .rcases UM k (13) with q31z0|q31z1
                           .linarith only[hf,K2,q2z3x2,q5z2,q14z0,q16z1,q27z1,q30z0,q31z0]
                           .linarith only[hf,cn,ii,bi,a1,K2,ABM,q0z0,q2z3x0,q5z2,q8z0,q12z0,q14z0,q15z1,q21z10,q24z0,q27z1,q31z1]
                          .linarith only[hf,cn,bi,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q11z1,q12z0,q14z0,q15z1,q21z10,q24z0,q29z1,q30z1]
                       .linarith only[hf,cn,ii,bi,eu,a1,K2,sL,ABM,q0z0,q2z3x0,q8z0,q10z3,q14z0,q15z1,q16z1,q18z0,q21z10,q23z0,q24z1]
                      .linarith only[hf,cn,ii,bi,a1,K2,sL,ABM,K3,q0z0,q2z3x0,q5z2,q8z0,q14z0,q15z1,q16z1,q18z0,q21z10,q22z0,q23z1]
                     .linarith only[hf,cn,ii,bi,a0,K2,ABM,K3,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q14z0,q15z1,q16z1,q18z0,q21z10,q22z1]
                  .linarith only[hf,hp,cn,ii,bi,a1,K2,s0,ABM,K3,q0z0,q2z3x0,q5z2,q8z0,q10z3,q14z0,q15z1,q16z1,q18z1]
               .linarith only[hf,hp,d0,an,ii,bn,vn,dt,K2,b1,s0,ABM,K3,q0z0,q2z3x0,q5z2,q12z0,q14z1x0,q14z1x1]
             .rcases size with q13z0|q13z1
              .linarith only[hf,q1z0,q13z0]
              .rcases q13z1 with q14z0|⟨q14z1x0,q14z1x1⟩
               .linarith only[hf,hp,cn,ii,bi,dt,a1,K2,b1,s0,ABM,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q10z3,q12z1,q14z0]
               .rcases UM C (0) with q15z0|q15z1
                .linarith only[hf,K4,q14z1x0,q14z1x1,q15z0]
                .rcases UM G (2) with q16z0|q16z1
                 .linarith only[hf,hp,d0,an,ii,bn,vn,dt,eqG,K4,b1,s0,ABM,K3,q0z0,q2z3x0,q2z3x2,q5z2,q15z1,q16z0]
                 .linarith only[hf,hp,d0,an,ii,bn,vn,dt,eqG,K4,K2,b1,s0,ABM,K3,q0z0,q2z3x0,q5z2,q9z0,q15z1,q16z1]
          .linarith only[hf,hp,d0,an,ii,bi,dt,K4,c1,K2,s0,ABM,K3,q0z0,q2z3x0,q2z3x2,q5z2,q7z0,q8z0,q9z1]
         .rcases UM B (3) with q9z0|q9z1
          .rcases UM G (2) with q11z0|q11z1
           .rcases UM Lq (5) with q12z0|q12z1
            .rcases UM A (0) with q13z0|q13z1
             .rcases UM C (0) with q14z0|q14z1
              .rcases UM Lq (1) with q15z0|q15z1
               .rcases UM v (0) with q16z0|q16z1
                .linarith only[hf,hp,cn,ii,bn,vn,so,dt,K2,b1,ABM,q0z0,q1z0,q2z3x0,q5z2,q8z1,q13z0,q15z0]
                .linarith only[hf,bn,iv,so,K4,c1,K2,q2z3x0,q4z1,q8z1,q14z0,q15z0,q16z1]
               .rcases UM B (0) with q16z0|q16z1
                .linarith only[hf,b1,q15z1,q16z0]
                .rcases UM R (6) with q17z0|q17z1
                 .rcases UM Lq (2) with q19z0|q19z1
                  .rcases UM R (5) with q20z0|q20z1
                   .linarith only[hf,bn,vn,iv,eu,so,K2,sL,q1z0,q2z3x0,q8z1,q19z0,q20z0]
                   .rcases UM i (0) with q21z0|q21z1
                    .linarith only[hf,bn,vn,eu,so,K2,sL,q1z0,q2z3x0,q8z1,q17z0,q19z0,q21z0]
                    .linarith only[hf,hp,iv,dt,a1,K4,c1,K2,sL,s0,ABM,K3,q0z0,q2z3x0,q5z2,q8z1,q14z0,q16z1,q19z0,q20z1,q21z1]
                  .rcases UM R (5) with q20z0|q20z1
                   .rcases UM i (0) with q21z0|q21z1
                    .linarith only[hf,eu,sL,q1z0,q2z3x0,q2z3x2,q8z1,q20z0,q21z0]
                    .rcases UM R (4) with q22z0|q22z1
                     .linarith only[hf,vn,iv,eu,sL,q1z0,q2z3x0,q2z3x2,q8z1,q22z0]
                     .linarith only[hf,hp,bi,iv,dt,K4,c1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z2,q8z1,q13z0,q14z0,q19z1,q21z1,q22z1]
                   .linarith only[hf,hp,ii,bi,iv,dt,K4,c1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z2,q8z1,q13z0,q14z0,q19z1,q20z1]
                 .linarith only[hf,hp,ii,bi,iv,dt,K4,c1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z1,q13z0,q14z0,q15z1,q16z1,q17z1]
              .linarith only[hf,hp,ii,bn,vn,so,dt,K4,c0,K2,b1,ABM,q0z0,q2z3x0,q5z2,q8z1,q12z0,q13z0,q14z1]
             .linarith only[hf,a0,q8z1,q13z1]
            .linarith only[hf,hp,ii,bi,dt,a0,eqG,c1,K2,b1,ABM,q0z0,q2z3x0,q2z3x1,q2z3x2,q5z2,q8z1,q11z0,q12z1]
           .linarith only[hf,hp,ii,bn,vn,so,dt,eqG,c1,K2,b1,s0,ABM,K3,q0z0,q2z3x0,q5z2,q8z1,q9z0,q11z1]
          .linarith only[hf,hp,d0,ii,bi,dt,K4,c1,K2,s0,ABM,K3,q0z0,q2z3x0,q2z3x1,q2z3x2,q5z2,q7z0,q8z1,q9z1]
        .linarith only[hf,hp,ii,bn,vn,so,dt,eqG,K4,b1,s0,ABM,af,K3,q0z0,q2z3x0,q2z3x1,q5z2,q6z0,q7z1]
       .linarith only[hf,hp,ii,bn,vn,so,dt,a0,eqG,c1,b1,s0,ABM,K3,q0z0,q2z3x0,q2z3x1,q5z2,q6z1]
  .rcases K8 with q2z0|q2z1
   .rcases q1z1x3 with q3z0|q3z1
    .rcases gp with q4z0|⟨q4z1x0,q4z1x1,q4z1x2,q4z1x3⟩|⟨q4z2x0,q4z2x1,q4z2x2,q4z2x3⟩|⟨q4z3x0,q4z3x1,q4z3x2⟩
     .linarith only[hf,hp,d0,cn,ii,bi,en,rn,dt,K2,s0,K3,q0z0,q1z1x0,q2z0,q3z0,q4z0]
     .linarith only[hf,hp,d0,cn,ii,bi,en,dt,K2,s0,K3,q0z0,q1z1x0,q2z0,q3z0,q4z1x0,q4z1x3]
     .rcases gl with q5z0|q5z1
      .linarith only[hf,hp,d0,cn,ii,bn,vn,en,rn,dt,s0,K3,q0z0,q1z1x0,q4z2x1,q5z0]
      .rcases q4z2x3 with q6z0|q6z1
       .linarith only[hf,hp,d0,an,ii,bn,vn,en,rn,K5,dt,c1,s0,K3,q0z0,q4z2x0,q5z1,q6z0]
       .rcases UM N (0) with q7z0|q7z1
        .linarith only[hf,hp,d0,ii,bn,vn,en,dt,c1,s0,K3,q0z0,q4z2x0,q4z2x1,q5z1,q6z1,q7z0]
        .rcases UM B (-1) with lx1|lx1
         .linarith only[hf,K2,b1,q4z2x0,lx1]
         .linarith only[hf,hp,d0,ii,bn,vn,en,rn,K5,dt,c1,s0,K3,q0z0,q4z2x0,q5z1,q7z1]
     .rcases UM N (-1) with lx1|lx1
      .linarith only[hf,hp,d0,an,cn,ii,bi,en,K9,dt,K2,s0,K3,q0z0,q1z1x0,q2z0,q3z0,q4z3x0,lx1]
      .linarith only[hf,hp,d0,an,cn,ii,en,rn,K5,dt,s0,det,K3,q0z0,q1z1x0,q2z0,q4z3x0,lx1]
    .rcases gl with q4z0|q4z1
     .linarith only[hf,hp,d0,cn,ii,bn,vn,en,rn,dt,K2,s0,det,K3,q0z0,q3z1,q4z0]
     .rcases gp with q5z0|⟨q5z1x0,q5z1x1,q5z1x2,q5z1x3⟩|⟨q5z2x0,q5z2x1,q5z2x2,q5z2x3⟩|⟨q5z3x0,q5z3x1,q5z3x2⟩
      .linarith only[hf,q4z1,q5z0]
      .linarith only[hf,hp,d0,ii,bn,vn,en,dt,c1,K2,b1,s0,ABM,K3,q0z0,q3z1,q4z1,q5z1x0]
      .rcases q5z2x3 with q6z0|q6z1
       .linarith only[hf,hp,d0,an,ii,bn,vn,en,rn,K5,dt,c1,s0,K3,q0z0,q4z1,q5z2x0,q6z0]
       .rcases UM N (0) with q7z0|q7z1
        .linarith only[hf,hp,d0,ii,bn,vn,en,dt,c1,K2,s0,K3,q0z0,q3z1,q4z1,q5z2x1,q6z1,q7z0]
        .rcases UM B (-1) with lx1|lx1
         .linarith only[hf,K2,b1,q5z2x0,lx1]
         .linarith only[hf,hp,d0,ii,bn,vn,en,rn,K5,dt,c1,s0,K3,q0z0,q4z1,q5z2x0,q7z1]
      .linarith only[hf,hp,an,ii,bn,vn,en,so,dt,c1,K2,s0,K3,q0z0,q1z1x0,q3z1,q4z1,q5z3x0]
   .rcases UM Lq (1) with q3z0|q3z1
    .rcases UM A (0) with q4z0|q4z1
     .rcases q1z1x2 with q6z0|⟨q6z1x0,q6z1x1,q6z1x2⟩
      .rcases UM D (1) with q7z0|q7z1
       .rcases UM N (0) with q8z0|q8z1
        .rcases UM D (0) with q9z0|q9z1
         .rcases gl with q10z0|q10z1
          .rcases q1z1x3 with q11z0|q11z1
           .linarith only[hf,hp,cn,ii,bi,en,rn,so,dt,K2,q0z0,q1z1x0,q4z0,q6z0,q10z0,q11z0]
           .linarith only[hf,hp,cn,ii,bn,vn,en,rn,kn,so,dt,K2,q0z0,q4z0,q10z0,q11z1]
          .rcases gp with q11z0|⟨q11z1x0,q11z1x1,q11z1x2,q11z1x3⟩|⟨q11z2x0,q11z2x1,q11z2x2,q11z2x3⟩|⟨q11z3x0,q11z3x1,q11z3x2⟩
           .linarith only[hf,q10z1,q11z0]
           .linarith only[hf,hp,ii,bn,vn,en,so,dt,c1,b1,ABM,q0z0,q1z1x0,q4z0,q10z1,q11z1x0]
           .rcases q11z2x3 with q12z0|q12z1
            .linarith only[hf,hp,ii,bn,vn,en,so,dt,c1,q0z0,q2z1,q4z0,q8z0,q10z1,q11z2x0,q11z2x1,q12z0]
            .linarith only[hf,hp,bi,bn,vn,en,so,dt,c1,q0z0,q4z0,q8z0,q10z1,q11z2x0,q11z2x1,q12z1]
           .linarith only[hf,hp,ii,bn,vn,en,so,dt,c1,K2,b1,ABM,q0z0,q2z1,q3z0,q4z0,q10z1,q11z3x0]
         .rcases gp with q10z0|⟨q10z1x0,q10z1x1,q10z1x2,q10z1x3⟩|⟨q10z2x0,q10z2x1,q10z2x2,q10z2x3⟩|⟨q10z3x0,q10z3x1,q10z3x2⟩
          .linarith only[hf,hp,cn,bi,bn,vn,en,rn,so,dt,q0z0,q1z1x0,q4z0,q9z1,q10z0]
          .linarith only[hf,hp,cn,ii,bn,vn,en,so,dt,q0z0,q1z1x0,q4z0,q9z1,q10z1x0,q10z1x3]
          .rcases q10z2x3 with q11z0|q11z1
           .linarith only[hf,hp,cn,ii,bn,vn,en,rn,so,dt,q0z0,q2z1,q4z0,q8z0,q9z1,q10z2x0,q11z0]
           .linarith only[hf,hp,cn,ii,bn,vn,en,rn,so,dt,q0z0,q4z0,q8z0,q9z1,q10z2x0,q11z1]
          .linarith only[hf,hp,cn,ii,bn,vn,en,so,gn,dt,q0z0,q1z1x0,q2z1,q4z0,q9z1,q10z3x0]
        .linarith only[hf,K5,q7z0,q8z1]
       .linarith only[hf,hp,cn,bi,bn,vn,en,rn,so,dt,c1,q0z0,q1z1x0,q4z0,q7z1]
      .rcases UM D (1) with q7z0|q7z1
       .rcases UM N (0) with q8z0|q8z1
        .rcases UM Lq (-1) with q9z0|q9z1
         .rcases gp with q10z0|⟨q10z1x0,q10z1x1,q10z1x2,q10z1x3⟩|⟨q10z2x0,q10z2x1,q10z2x2,q10z2x3⟩|⟨q10z3x0,q10z3x1,q10z3x2⟩
          .linarith only[hf,hp,cn,ii,bi,iv,en,kn,so,dt,K2,b1,ABM,q0z0,q4z0,q9z0,q10z0]
          .rcases gl with q11z0|q11z1
           .linarith only[hf,hp,cn,ii,bi,iv,en,kn,so,dt,K2,b1,ABM,q0z0,q4z0,q9z0,q11z0]
           .linarith only[hf,hp,ii,bn,vn,en,so,dt,c1,b1,ABM,q0z0,q4z0,q6z1x1,q10z1x0,q11z1]
          .linarith only[hf,K2,q9z0,q10z2x0]
          .linarith only[hf,hp,cn,ii,bn,en,kn,so,gn,dt,K2,b1,ABM,q0z0,q2z1,q4z0,q9z0,q10z3x0]
         .rcases UM B (-1) with q10z0|q10z1
          .linarith only[hf,b1,q9z1,q10z0]
          .rcases gl with q11z0|q11z1
           .linarith only[hf,hp,cn,ii,bi,iv,en,so,dt,K2,ABM,q0z0,q4z0,q6z1x0,q6z1x1,q10z1,q11z0]
           .rcases gp with q12z0|⟨q12z1x0,q12z1x1,q12z1x2,q12z1x3⟩|⟨q12z2x0,q12z2x1,q12z2x2,q12z2x3⟩|⟨q12z3x0,q12z3x1,q12z3x2⟩
            .linarith only[hf,q11z1,q12z0]
            .linarith only[hf,hp,ii,bi,iv,en,dt,c1,K2,ABM,q0z0,q4z0,q6z1x1,q9z1,q10z1,q11z1,q12z1x0]
            .rcases q12z2x3 with q13z0|q13z1
             .linarith only[hf,hp,ii,bi,iv,en,dt,c1,K2,q0z0,q2z1,q4z0,q6z1x1,q8z0,q9z1,q11z1,q12z2x1,q13z0]
             .linarith only[hf,hp,ii,bi,iv,en,dt,c1,K2,q0z0,q4z0,q6z1x1,q8z0,q9z1,q11z1,q12z2x1,q13z1]
            .linarith only[hf,hp,ii,bi,iv,en,dt,c1,K2,ABM,q0z0,q2z1,q4z0,q6z1x1,q9z1,q10z1,q11z1,q12z3x0]
        .linarith only[hf,K5,q7z0,q8z1]
       .linarith only[hf,hp,cn,ii,bn,vn,en,so,dt,c1,q0z0,q4z0,q6z1x0,q6z1x1,q7z1]
     .linarith only[hf,a0,q2z1,q4z1]
    .linarith only[hf,hp,cn,ii,bi,iv,en,dt,a0,c1,K2,b1,s0,ABM,K3,q0z0,q1z1x0,q2z1,q3z1]
 .rcases UM B (-1) with q1z0|q1z1
  .linarith only[hf,K2,b1,q0z1x1,q0z1x2,q0z1x3,q1z0]
  .linarith only[hf,hp,an,cn,ii,bi,en,rn,dt,K2,ABM,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x5,q0z1x6,q1z1]
theorem OXf {i b v k r e w a g c D db ds H:ℤ}
 (h:EHn i b v k r e w a g c D db ds H)
 (m:Fll i b v k r e w a g ds):
  0<=1544955347800117440890194786775*i-2492233244922202014384310422450*v+812315270204039148395823074050*k+433801352257061858796332137175*r+73716579080112758929121600400*e-585206919435852774636128511925*w+112561073129451837384458987575*(a-a%2)+179049284333833200438216974900*c-169834711948819105572076774850*g+1358677695590552844576614198800*D+4914438605340850595274773360*H-1034269887440470346149046565012*db-1319833201541213766121276811625*ds:=by
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=h
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 obtain ⟨src,pos⟩:=m
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 let N:=D/2
 have K5:2*N<=D:=by clear * - ii; dsimp only[N];omega
 have K9:D<=2*N+1:=by clear * - ii; dsimp only[N];omega
 let A:=a/2
 let G:=g/16
 let C:=c/32
 let Lq:=(k-r+w)/8
 let B:=Lq/2
 let R:=(r-e)/2
 let S:=ds/2
 let Zh:=if 0<g then e else 0
 have eqA:a-a%2=2*A:=by clear * - ii; dsimp only[A];omega
 have a0:2*A<=a:=by clear * - ii; dsimp only[A];omega
 have a1:a<=2*A+1:=by clear * - ii; dsimp only[A];omega
 have eqG:g=16*G:=by clear * - gd;dsimp only[G];omega
 have K4:c=32*C:=by clear * - hc gd G;dsimp only[C,G];omega
 have c0:c<=g:=by clear * - hc;clear * - hc;omega
 have c1:g<=c+16:=by clear * - hc;clear * - hc;omega
 have K2:k-r+w=8*Lq:=by clear * - km;dsimp only[Lq];omega
 have b0:2*B<=Lq:=by clear * - ii; dsimp only[B];omega
 have b1:Lq<=2*B+1:=by clear * - ii; dsimp only[B];omega
 have sL:r-e=2*R:=by clear * - er;dsimp only[R];omega
 have s0:2*S<=ds:=by clear * - ii; dsimp only[S];omega
 have s1:ds<=2*S+1:=by clear * - ii; dsimp only[S];omega
 have ABM:2*B-Lq<=D:=by
  clear * - loU zd ord
  dsimp only[B,Lq]
  omega
 have af:5*ds-2*S<=a:=by
  clear * - pos an
  by_cases dp:0<ds
  .have ht:=(pos dp).2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have det:3*ds-2*S<=k+i:=by
  clear * - pos kn
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have K3:4*v-3*i+b<=2*k-w-4*ds+2*S:=by
  clear * - pos so
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have L5:ds=0\/v=0:=by
  clear * - pos d0
  by_cases dp:0<ds
  .exact Or.inr (pos dp).1
  .exact Or.inl (by omega)
 have A2d:ds=0\/g=0\/e=i:=by
  clear * - pos gn d0
  by_cases dp:0<ds
  .by_cases gp:0<g
   .exact Or.inr (Or.inr ((pos dp).2.2.2.2.1 gp))
   .exact Or.inr (Or.inl (by omega))
  .exact Or.inl (by omega)
 have sh:ds=0\/w<=r+i\/2*g-i<=r\/w<=2*r-7*ds+4*S+i:=by
  clear * - pos d0
  by_cases dp:0<ds
  .have t:=(pos dp).2.2.2.2.2;dsimp only[S];omega
  .exact Or.inl (by omega)
 have K7:g=0\/i=0\/e=1:=by clear * - src ii iv vn gn;omega
 have K8:v=0\/a=1:=OF av vn iv ii
 have high:w<=r+i\/(w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=cs.imp_right (fun d=>⟨d.1,d.2.1,d.2.2.1⟩)
 have gl:g=0\/16<=g:=by clear * - gn gd;clear * - gn gd;omega
 have size:g=0\/(g=16\/(32<=g/\2*g<=3*c)):=by
  clear * - gn gd hc
  omega
 have vz:v=0\/g=0\/e=1:=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,ve,_⟩
  .omega
  .omega
 have zlo:0<=Zh:=by clear * - en;dsimp only[Zh];split<;>omega
 have K6:Zh<=e:=by clear * - en;dsimp only[Zh];split<;>omega
 have Kj:(g=0/\Zh=0)\/(16<=g/\Zh=e):=by clear * - gl;dsimp only[Zh];split<;>omega
 have zz:g>=16\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  clear * - parts ii iv vn K2 gl
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,_⟩
  .refine .inr ⟨hw,by omega,?_,by omega⟩
   rcases eq_or_ne v 1 with hv|hv
   .obtain ⟨vr,vl,vn⟩:=three hv;omega
   .omega
  .omega
 have gp:g=0\/(g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/
   (k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/
   (w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,_,⟨q,s,t,_,u⟩|⟨q,nd,vr,_,hn,alt⟩|⟨q,s,t,_⟩⟩
  .exact .inl gz
  .exact .inr (.inl ⟨q,by omega,t,u⟩)
  .dsimp only[N];exact .inr (.inr (.inl ⟨q,by omega,by omega,by omega⟩))
  .exact .inr (.inr (.inr ⟨q,s,t⟩))
 have ax1:1 <= i \/ k<=13\/15<=k\/r<=10\/12<=r\/w<=20\/22<=w\/1<=a\/g<=15\/17<=g\/40<=H:=by clear * - ii an one;omega
 have ax2:1 <= i \/ k<=13\/15<=k\/r<=11\/13<=r\/w<=21\/23<=w\/a<=1\/3<=a\/g<=15\/17<=g\/30<=H:=by clear * - ii two;omega
 rw[eqA] at dt ⊢
 change 0<=1544955347800117440890194786775*i-2492233244922202014384310422450*v+812315270204039148395823074050*k+433801352257061858796332137175*r+73716579080112758929121600400*e-585206919435852774636128511925*w+112561073129451837384458987575*(2*A)+179049284333833200438216974900*c-169834711948819105572076774850*g+1358677695590552844576614198800*D+4914438605340850595274773360*H-1034269887440470346149046565012*db-1319833201541213766121276811625*ds
 by_contra! hn
 have hf:1544955347800117440890194786775*i-2492233244922202014384310422450*v+812315270204039148395823074050*k+433801352257061858796332137175*r+73716579080112758929121600400*e-585206919435852774636128511925*w+112561073129451837384458987575*(2*A)+179049284333833200438216974900*c-169834711948819105572076774850*g+1358677695590552844576614198800*D+4914438605340850595274773360*H-1034269887440470346149046565012*db-1319833201541213766121276811625*ds<= -1:=OC hn
 rcases raw with q0z0|⟨q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x4,q0z1x5,q0z1x6⟩
 .rcases zz with q1z0|⟨q1z1x0,q1z1x1,q1z1x2,q1z1x3⟩
  .rcases gp with q2z0|⟨q2z1x0,q2z1x1,q2z1x2,q2z1x3⟩|⟨q2z2x0,q2z2x1,q2z2x2,q2z2x3⟩|⟨q2z3x0,q2z3x1,q2z3x2⟩
   .linarith only[hf,q1z0,q2z0]
   .rcases vz with q3z0|q3z1|q3z2
    .rcases high with q4z0|⟨q4z1x0,q4z1x1,q4z1x2⟩
     .linarith only[hf,hp,dt,d0,ii,bn,en,cn,b1,s0,ABM,K3,q0z0,q1z0,q2z1x0,q3z0,q4z0]
     .rcases UM Lq (1) with q5z0|q5z1
      .linarith only[hf,hp,dt,d0,ii,bn,en,c1,K2,b1,s0,ABM,K3,q0z0,q1z0,q2z1x0,q3z0,q5z0]
      .rcases UM B (0) with q6z0|q6z1
       .linarith only[hf,b1,q5z1,q6z0]
       .rcases UM N (-1) with q7z0|q7z1
        .rcases UM A (6) with q8z0|q8z1
         .rcases size with q9z0|q9z1
          .linarith only[hf,q1z0,q9z0]
          .rcases q9z1 with q10z0|⟨q10z1x0,q10z1x1⟩
           .rcases sh with q11z0|q11z1|q11z2|q11z3
            .linarith only[hf,hp,ii,en,cn,K9,a1,K2,ABM,q0z0,q2z1x0,q3z0,q4z1x0,q4z1x2,q6z1,q7z0,q10z0,q11z0]
            .linarith only[hf,hp,dt,ii,bn,en,so,cn,K9,K2,ABM,q0z0,q3z0,q6z1,q7z0,q8z0,q10z0,q11z1]
            .linarith only[hf,hp,dt,iv,en,cn,K9,a1,K2,ABM,q0z0,q1z0,q3z0,q4z1x0,q6z1,q7z0,q8z0,q11z2]
            .rcases UM A (3) with q12z0|q12z1
             .linarith only[hf,hp,dt,ii,en,cn,K9,a1,K2,ABM,q0z0,q2z1x0,q3z0,q4z1x0,q6z1,q7z0,q10z0,q12z0]
             .rcases UM Lq (3) with q13z0|q13z1
              .rcases A2d with q14z0|q14z1|q14z2
               .linarith only[hf,hp,ii,en,cn,K9,a1,K2,ABM,q0z0,q2z1x0,q3z0,q4z1x0,q4z1x2,q6z1,q7z0,q10z0,q14z0]
               .linarith only[hf,q1z0,q14z1]
               .rcases UM S (0) with q15z0|q15z1
                .rcases UM w (25) with q16z0|q16z1
                 .linarith only[hf,hp,ii,cn,K9,K2,s1,ABM,q0z0,q1z0,q2z1x0,q3z0,q6z1,q7z0,q12z1,q14z2,q15z0,q16z0]
                 .rcases UM A (4) with q17z0|q17z1
                  .linarith only[hf,a1,q2z1x0,q4z1x0,q10z0,q16z1,q17z0]
                  .rcases UM R (7) with q18z0|q18z1
                   .linarith only[hf,eu,sL,q1z0,q2z1x0,q18z0]
                   .rcases UM ds (0) with q19z0|q19z1
                    .linarith only[hf,hp,ii,cn,K9,K2,sL,ABM,q0z0,q3z0,q4z1x2,q6z1,q7z0,q10z0,q14z2,q17z1,q18z1,q19z0]
                    .rcases K7 with q20z0|q20z1|q20z2
                     .linarith only[hf,q1z0,q20z0]
                     .linarith only[hf,hp,bn,cn,K2,ABM,K3,q0z0,q6z1,q10z0,q13z0,q14z2,q15z0,q16z1,q17z1,q19z1,q20z1]
                     .linarith only[hf,hp,bn,cn,K9,a1,K2,ABM,K3,q0z0,q3z0,q4z1x0,q6z1,q7z0,q10z0,q11z3,q14z2,q15z0,q19z1,q20z2]
                .linarith only[hf,hp,ii,bn,cn,a1,K2,s0,ABM,K3,q0z0,q3z0,q4z1x0,q6z1,q10z0,q11z3,q12z1,q14z2,q15z1]
              .linarith only[hf,hp,ii,bn,en,a1,c1,K2,b1,s0,ABM,K3,q0z0,q2z1x0,q3z0,q4z1x0,q4z1x2,q11z3,q13z1]
           .linarith only[hf,hp,dt,ii,bn,en,a1,c1,b1,s0,ABM,K3,q0z0,q2z1x0,q3z0,q4z1x0,q8z0,q10z1x0]
         .linarith only[hf,hp,dt,bn,iv,en,a0,c1,b1,s0,ABM,K3,q0z0,q1z0,q3z0,q4z1x0,q4z1x2,q8z1]
        .linarith only[hf,hp,dt,ii,bn,en,K5,a1,c1,s0,K3,q0z0,q1z0,q2z1x0,q3z0,q4z1x0,q4z1x2,q7z1]
    .linarith only[hf,q1z0,q3z1]
    .rcases UM R (7) with q4z0|q4z1
     .linarith only[hf,eu,sL,q1z0,q2z1x0,q4z0]
     .rcases A2d with q5z0|q5z1|q5z2
      .rcases high with q6z0|⟨q6z1x0,q6z1x1,q6z1x2⟩
       .rcases UM Lq (1) with q7z0|q7z1
        .rcases UM v (0) with q8z0|q8z1
         .linarith only[hf,hp,dt,ii,bn,so,c1,K2,b1,sL,ABM,q0z0,q1z0,q3z2,q4z1,q5z0,q7z0,q8z0]
         .rcases UM w (15) with q9z0|q9z1
          .rcases UM Lq (0) with q10z0|q10z1
           .linarith only[hf,hp,dt,ii,bn,iv,so,c1,K2,b1,sL,ABM,q0z0,q1z0,q3z2,q4z1,q5z0,q10z0]
           .linarith only[hf,hp,dt,ii,iv,c1,K2,b1,sL,ABM,q0z0,q1z0,q3z2,q4z1,q5z0,q9z0,q10z1]
          .linarith only[hf,hp,dt,bn,iv,so,c1,K2,b1,ABM,q0z0,q1z0,q3z2,q5z0,q7z0,q8z1,q9z1]
        .linarith only[hf,hp,dt,ii,bn,iv,so,c1,K2,b1,ABM,q0z0,q1z0,q3z2,q5z0,q6z0,q7z1]
       .rcases UM B (1) with q9z0|q9z1
        .rcases UM C (0) with q10z0|q10z1
         .rcases K8 with q11z0|q11z1
          .rcases UM Lq (2) with q12z0|q12z1
           .linarith only[hf,hp,ii,bn,so,a1,K4,c1,K2,b1,sL,ABM,q0z0,q3z2,q4z1,q5z0,q6z1x0,q10z0,q11z0,q12z0]
           .linarith only[hf,hp,ii,a1,K4,c1,K2,b1,sL,ABM,q0z0,q3z2,q4z1,q5z0,q6z1x0,q6z1x2,q10z0,q11z0,q12z1]
          .rcases UM Lq (1) with q12z0|q12z1
           .rcases UM v (0) with q13z0|q13z1
            .linarith only[hf,hp,bn,iv,so,cn,a1,K2,b1,ABM,q0z0,q1z0,q3z2,q5z0,q6z1x0,q11z1,q12z0,q13z0]
            .rcases UM R (8) with q14z0|q14z1
             .linarith only[hf,bn,iv,eu,so,K2,sL,q1z0,q6z1x0,q11z1,q12z0,q13z1,q14z0]
             .linarith only[hf,hp,ii,bn,iv,so,cn,a1,K2,b1,sL,ABM,q0z0,q3z2,q5z0,q6z1x0,q11z1,q12z0,q14z1]
           .linarith only[hf,hp,ii,iv,a1,K4,c1,K2,b1,sL,ABM,q0z0,q3z2,q4z1,q5z0,q6z1x0,q10z0,q11z1,q12z1]
         .linarith only[hf,hp,dt,ii,bn,iv,so,an,K4,K2,b1,ABM,q0z0,q1z0,q3z2,q5z0,q6z1x0,q9z0,q10z1]
        .linarith only[hf,hp,ii,bn,iv,so,a1,c1,K2,b1,ABM,q0z0,q2z1x0,q3z2,q5z0,q6z1x0,q6z1x2,q9z1]
      .linarith only[hf,q1z0,q5z1]
      .rcases high with q6z0|⟨q6z1x0,q6z1x1,q6z1x2⟩
       .linarith only[hf,hp,dt,d0,bn,iv,cn,b1,s0,ABM,K3,q0z0,q1z0,q2z1x0,q3z2,q5z2,q6z0]
       .rcases UM Lq (2) with q7z0|q7z1
        .linarith only[hf,hp,dt,bn,iv,a1,c1,K2,b1,sL,s0,ABM,K3,q0z0,q2z1x0,q3z2,q4z1,q5z2,q6z1x0,q7z0]
        .rcases UM A (4) with q8z0|q8z1
         .linarith only[hf,hp,dt,bn,iv,a1,c1,K2,b1,s0,ABM,K3,q0z0,q2z1x0,q3z2,q5z2,q6z1x0,q7z1,q8z0]
         .rcases size with q9z0|q9z1
          .linarith only[hf,q1z0,q9z0]
          .rcases q9z1 with q10z0|⟨q10z1x0,q10z1x1⟩
           .rcases sh with q11z0|q11z1|q11z2|q11z3
            .linarith only[hf,hp,bn,iv,so,a1,c1,b1,sL,ABM,q0z0,q3z2,q4z1,q5z2,q6z1x0,q6z1x2,q10z0,q11z0]
            .linarith only[hf,hp,dt,bn,iv,a0,c1,K2,b1,s0,ABM,K3,q0z0,q1z0,q3z2,q5z2,q6z1x0,q7z1,q11z1]
            .linarith only[hf,hp,dt,bn,iv,a1,c1,b1,s0,ABM,K3,q0z0,q1z0,q2z1x3,q3z2,q5z2,q6z1x0,q11z2]
            .rcases UM S (0) with q12z0|q12z1
             .linarith only[hf,hp,bn,iv,a1,c1,b1,sL,s0,ABM,K3,q0z0,q3z2,q4z1,q5z2,q6z1x0,q6z1x2,q10z0,q12z0]
             .linarith only[hf,hp,bn,iv,c1,b1,sL,s0,ABM,K3,q0z0,q1z0,q3z2,q4z1,q5z2,q8z1,q11z3,q12z1]
           .linarith only[hf,hp,dt,bn,iv,a1,c1,b1,s0,ABM,K3,q0z0,q2z1x0,q2z1x3,q3z2,q5z2,q6z1x0,q10z1x0]
   .rcases q2z2x3 with q4z0|q4z1
    .linarith only[hf,hp,dt,ii,bn,iv,en,rn,so,K5,a0,c1,s0,K3,q0z0,q1z0,q2z2x0,q4z0]
    .rcases vz with q6z0|q6z1|q6z2
     .rcases UM N (0) with q7z0|q7z1
      .linarith only[hf,hp,dt,bn,iv,en,so,K5,c1,s0,K3,q0z0,q1z0,q2z2x0,q4z1,q6z0,q7z0]
      .linarith only[hf,hp,dt,ii,bn,en,rn,so,K5,c1,s0,K3,q0z0,q1z0,q2z2x0,q6z0,q7z1]
     .linarith only[hf,q1z0,q6z1]
     .rcases UM N (0) with q9z0|q9z1
      .linarith only[hf,hp,dt,ii,bn,iv,so,K5,c1,s0,K3,q0z0,q1z0,q2z2x0,q4z1,q6z2,q9z0]
      .rcases q2z2x2 with q10z0|q10z1
       .linarith only[hf,hp,dt,ii,bn,rn,so,K5,c1,s0,K3,q0z0,q1z0,q2z2x0,q6z2,q9z1,q10z0]
       .linarith only[hf,hp,dt,ii,bn,iv,so,K5,c1,s0,K3,q0z0,q1z0,q2z2x0,q6z2,q9z1,q10z1]
   .rcases UM Lq (0) with q3z0|q3z1
    .linarith only[hf,hp,dt,ii,bn,iv,en,so,a0,c1,K2,b1,s0,ABM,det,q0z0,q1z0,q2z3x0,q3z0]
    .rcases UM w (15) with q4z0|q4z1
     .linarith only[hf,hp,dt,ii,iv,en,an,a0,c1,K2,b1,ABM,q0z0,q1z0,q2z3x0,q3z1,q4z0]
     .rcases vz with q5z0|q5z1|q5z2
      .rcases K7 with q6z0|q6z1|q6z2
       .linarith only[hf,q1z0,q6z0]
       .rcases UM Lq (2) with q7z0|q7z1
        .rcases size with q8z0|q8z1
         .linarith only[hf,q1z0,q8z0]
         .rcases UM B (0) with q9z0|q9z1
          .linarith only[hf,hp,dt,d0,bn,en,c1,K2,b1,s0,ABM,K3,q0z0,q1z0,q4z1,q6z1,q9z0]
          .rcases UM r (12) with q10z0|q10z1
           .linarith only[hf,dt,d0,bn,vn,so,a0,K2,q1z0,q2z3x0,q6z1,q7z0,q10z0]
           .rcases UM D (0) with q11z0|q11z1
            .rcases UM k (9) with q12z0|q12z1
             .linarith only[hf,bn,vn,so,K2,ABM,q6z1,q9z1,q10z1,q11z0,q12z0]
             .rcases UM A (0) with q13z0|q13z1
              .rcases UM R (6) with q14z0|q14z1
               .linarith only[hf,hp,dt,ii,eu,c1,K2,sL,ABM,q0z0,q1z0,q5z0,q7z0,q9z1,q12z1,q13z0,q14z0]
               .rcases q8z1 with q15z0|⟨q15z1x0,q15z1x1⟩
                .linarith only[hf,hp,dt,ii,en,a1,c1,K2,sL,ABM,q0z0,q2z3x0,q5z0,q9z1,q12z1,q13z0,q14z1,q15z0]
                .linarith only[hf,hp,dt,bn,en,so,an,c1,K2,ABM,q0z0,q2z3x0,q5z0,q6z1,q7z0,q9z1,q13z0,q15z1x0]
              .linarith only[hf,hp,ii,bn,en,a0,c1,K2,s0,ABM,K3,q0z0,q1z0,q2z3x0,q5z0,q7z0,q9z1,q12z1,q13z1]
            .linarith only[hf,hp,dt,d0,ii,bn,en,c1,K2,s0,K3,q0z0,q1z0,q5z0,q7z0,q10z1,q11z1]
        .rcases size with q8z0|q8z1
         .linarith only[hf,q1z0,q8z0]
         .rcases UM w (20) with q9z0|q9z1
          .linarith only[hf,hp,dt,d0,ii,en,cn,a0,K2,b1,ABM,q0z0,q1z0,q2z3x0,q5z0,q7z1,q9z0]
          .rcases UM R (5) with q10z0|q10z1
           .rcases q8z1 with q11z0|⟨q11z1x0,q11z1x1⟩
            .rcases ax1 with q12z0|q12z1|q12z2|q12z3|q12z4|q12z5|q12z6|q12z7|q12z8|q12z9|q12z10
             .linarith only[hf,q6z1,q12z0]
             .linarith only[hf,dt,d0,a0,K2,sL,q2z3x0,q2z3x2,q6z1,q7z1,q10z0,q11z0,q12z1]
             .linarith only[hf,hp,dt,ii,eu,a0,c1,b1,sL,ABM,q0z0,q2z3x0,q2z3x2,q5z0,q10z0,q11z0,q12z2]
             .linarith only[hf,en,an,q1z0,q2z3x0,q2z3x2,q6z1,q12z3]
             .linarith only[hf,eu,sL,q10z0,q12z4]
             .linarith only[hf,q9z1,q12z5]
             .linarith only[hf,eu,sL,q2z3x2,q6z1,q10z0,q11z0,q12z6]
             .linarith only[hf,eu,sL,q1z0,q2z3x0,q2z3x2,q6z1,q10z0,q12z7]
             .linarith only[hf,q1z0,q12z8]
             .linarith only[hf,dt,d0,vn,eu,a0,sL,q2z3x0,q2z3x1,q6z1,q10z0,q12z9]
             .rcases UM w (21) with q13z0|q13z1
              .linarith only[hf,dt,d0,ii,a0,c1,K2,b1,sL,ABM,q0z0,q1z0,q2z3x0,q5z0,q7z1,q10z0,q12z10,q13z0]
              .linarith only[hf,eu,sL,q2z3x2,q6z1,q10z0,q11z0,q13z1]
            .linarith only[hf,dt,d0,vn,eu,a0,sL,q2z3x0,q2z3x1,q6z1,q10z0,q11z1x0]
           .rcases sh with q11z0|q11z1|q11z2|q11z3
            .rcases UM w (21) with q12z0|q12z1
             .linarith only[hf,hp,dt,ii,en,c1,K2,b1,sL,ABM,q0z0,q1z0,q5z0,q7z1,q10z1,q11z0,q12z0]
             .rcases q8z1 with q13z0|⟨q13z1x0,q13z1x1⟩
              .rcases UM A (0) with q14z0|q14z1
               .linarith only[hf,en,a1,sL,q2z3x0,q10z1,q12z1,q13z0,q14z0]
               .rcases UM k (13) with q15z0|q15z1
                .linarith only[hf,en,a0,K2,q2z3x0,q2z3x2,q6z1,q7z1,q13z0,q14z1,q15z0]
                .rcases UM A (4) with q16z0|q16z1
                 .rcases UM Lq (3) with q17z0|q17z1
                  .rcases UM A (1) with q22z0|q22z1
                   .rcases UM R (6) with q23z0|q23z1
                    .rcases UM e (0) with q24z0|q24z1
                     .rcases ax2 with q25z0|q25z1|q25z2|q25z3|q25z4|q25z5|q25z6|q25z7|q25z8|q25z9|q25z10|q25z11
                      .linarith only[hf,q6z1,q25z0]
                      .linarith only[hf,q15z1,q25z1]
                      .linarith only[hf,K2,sL,q12z1,q17z0,q23z0,q24z0,q25z2]
                      .linarith only[hf,en,sL,q10z1,q25z3]
                      .linarith only[hf,sL,q23z0,q24z0,q25z4]
                      .linarith only[hf,q12z1,q25z5]
                      .linarith only[hf,K2,sL,q15z1,q17z0,q23z0,q24z0,q25z6]
                      .linarith only[hf,en,sL,q2z3x0,q10z1,q12z1,q13z0,q25z7]
                      .linarith only[hf,K2,sL,q1z0,q2z3x0,q15z1,q17z0,q23z0,q24z0,q25z8]
                      .linarith only[hf,q1z0,q25z9]
                      .linarith only[hf,q13z0,q25z10]
                      .linarith only[hf,ii,c1,K2,b1,sL,ABM,q0z0,q1z0,q5z0,q11z0,q14z1,q15z1,q17z0,q23z0,q24z0,q25z11]
                     .linarith only[hf,hp,ii,a1,c1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q10z1,q11z0,q13z0,q22z0,q24z1]
                    .linarith only[hf,en,a1,sL,q2z3x0,q12z1,q13z0,q22z0,q23z1]
                   .rcases UM R (6) with q23z0|q23z1
                    .linarith only[hf,hp,ii,eu,c1,K2,b1,sL,ABM,q0z0,q1z0,q5z0,q11z0,q15z1,q17z0,q22z1,q23z0]
                    .rcases UM A (2) with q24z0|q24z1
                     .linarith only[hf,hp,ii,en,a1,c1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q11z0,q13z0,q23z1,q24z0]
                     .rcases UM R (7) with q25z0|q25z1
                      .rcases UM e (0) with q26z0|q26z1
                       .linarith only[hf,hp,ii,c1,K2,b1,sL,ABM,q0z0,q1z0,q5z0,q11z0,q15z1,q17z0,q24z1,q25z0,q26z0]
                       .linarith only[hf,hp,ii,a1,c1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q11z0,q13z0,q15z1,q17z0,q23z1,q26z1]
                      .linarith only[hf,hp,ii,en,a1,c1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q11z0,q13z0,q16z0,q25z1]
                  .linarith only[hf,hp,ii,vn,en,a1,c1,K2,b1,ABM,q0z0,q2z3x0,q2z3x1,q11z0,q13z0,q16z0,q17z1]
                 .linarith only[hf,hp,ii,en,a1,c1,b1,ABM,q0z0,q2z3x0,q2z3x2,q5z0,q11z0,q13z0,q15z1,q16z1]
              .rcases UM A (2) with q14z0|q14z1
               .rcases UM C (0) with q15z0|q15z1
                .linarith only[hf,en,a1,K4,q2z3x0,q2z3x2,q6z1,q12z1,q13z1x1,q14z0,q15z0]
                .rcases UM Lq (8) with q16z0|q16z1
                 .rcases UM G (2) with q17z0|q17z1
                  .linarith only[hf,hp,dt,ii,bn,en,so,an,eqG,K4,b1,ABM,q0z0,q2z3x0,q2z3x1,q5z0,q11z0,q15z1,q17z0]
                  .rcases UM B (3) with q18z0|q18z1
                   .linarith only[hf,hp,dt,bn,en,so,an,eqG,K4,K2,b1,ABM,q0z0,q2z3x0,q5z0,q6z1,q11z0,q15z1,q17z1,q18z0]
                   .linarith only[hf,hp,dt,bn,en,so,an,eqG,K4,K2,ABM,q0z0,q2z3x0,q5z0,q6z1,q11z0,q15z1,q16z0,q17z1,q18z1]
                 .rcases UM C (1) with q17z0|q17z1
                  .linarith only[hf,hp,ii,vn,en,a1,K4,c1,K2,b1,ABM,q0z0,q2z3x0,q2z3x1,q11z0,q14z0,q16z1,q17z0]
                  .linarith only[hf,hp,dt,ii,bn,en,so,an,K4,c1,b1,ABM,q0z0,q2z3x0,q2z3x1,q5z0,q11z0,q17z1]
               .linarith only[hf,hp,bn,en,so,a0,b1,ABM,q0z0,q2z3x0,q2z3x2,q5z0,q6z1,q11z0,q13z1x1,q14z1]
            .linarith only[hf,hp,dt,ii,bn,en,a0,c1,K2,b1,s0,ABM,K3,q0z0,q1z0,q2z3x0,q5z0,q7z1,q11z1]
            .linarith only[hf,hp,dt,bn,en,a1,c1,b1,s0,ABM,K3,q0z0,q1z0,q2z3x0,q2z3x1,q5z0,q6z1,q11z2]
            .rcases q8z1 with q12z0|⟨q12z1x0,q12z1x1⟩
             .rcases UM A (0) with q13z0|q13z1
              .linarith only[hf,hp,dt,ii,en,cn,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q10z1,q12z0,q13z0]
              .rcases UM Lq (3) with q14z0|q14z1
               .rcases UM S (0) with q15z0|q15z1
                .rcases UM H (29) with q16z0|q16z1
                 .rcases UM R (8) with q18z0|q18z1
                  .rcases UM A (4) with q19z0|q19z1
                   .rcases UM R (7) with q20z0|q20z1
                    .rcases UM ds (0) with q21z0|q21z1
                     .rcases UM r (14) with q22z0|q22z1
                      .rcases UM w (24) with q23z0|q23z1
                       .rcases UM A (2) with q24z0|q24z1
                        .rcases UM R (6) with q25z0|q25z1
                         .rcases UM k (13) with q26z0|q26z1
                          .linarith only[hf,en,K2,sL,q2z3x2,q6z1,q7z1,q10z1,q12z0,q26z0]
                          .rcases UM A (1) with q27z0|q27z1
                           .rcases UM e (0) with q28z0|q28z1
                            .rcases ax2 with q29z0|q29z1|q29z2|q29z3|q29z4|q29z5|q29z6|q29z7|q29z8|q29z9|q29z10|q29z11
                             .linarith only[hf,q6z1,q29z0]
                             .linarith only[hf,q26z1,q29z1]
                             .linarith only[hf,hp,ii,cn,K2,b1,sL,ABM,q0z0,q5z0,q12z0,q13z1,q14z0,q21z0,q25z0,q28z0,q29z2]
                             .linarith only[hf,en,sL,q10z1,q29z3]
                             .linarith only[hf,sL,q25z0,q28z0,q29z4]
                             .linarith only[hf,hp,ii,en,cn,K2,b1,sL,ABM,q0z0,q5z0,q7z1,q10z1,q12z0,q13z1,q21z0,q29z5]
                             .linarith only[hf,K2,sL,q14z0,q25z0,q26z1,q28z0,q29z6]
                             .linarith only[hf,hp,ii,en,cn,K2,b1,sL,s0,ABM,q0z0,q2z3x0,q5z0,q7z1,q10z1,q11z3,q12z0,q13z1,q29z7]
                             .linarith only[hf,K2,sL,q1z0,q2z3x0,q14z0,q25z0,q26z1,q28z0,q29z8]
                             .linarith only[hf,q1z0,q29z9]
                             .linarith only[hf,q12z0,q29z10]
                             .linarith only[hf,q16z0,q29z11]
                            .linarith only[hf,hp,ii,cn,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q10z1,q12z0,q21z0,q27z0,q28z1]
                           .linarith only[hf,hp,ii,eu,cn,K2,b1,sL,ABM,q0z0,q5z0,q12z0,q14z0,q21z0,q25z0,q26z1,q27z1]
                         .linarith only[hf,hp,ii,en,cn,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q12z0,q21z0,q24z0,q25z1]
                        .linarith only[hf,hp,ii,en,cn,a0,K2,b1,ABM,q0z0,q1z0,q2z3x0,q5z0,q7z1,q21z0,q23z0,q24z1]
                       .linarith only[hf,en,q2z3x2,q6z1,q12z0,q22z0,q23z1]
                      .linarith only[hf,hp,ii,cn,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q2z3x2,q5z0,q7z1,q12z0,q20z0,q21z0,q22z1]
                     .linarith only[hf,hp,ii,cn,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q11z3,q12z0,q15z0,q19z0,q20z0,q21z1]
                    .linarith only[hf,hp,ii,en,cn,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q11z3,q12z0,q15z0,q19z0,q20z1]
                   .rcases A2d with q20z0|q20z1|q20z2
                    .linarith only[hf,hp,d0,ii,bn,vn,en,cn,a0,K2,b1,ABM,K3,q0z0,q1z0,q2z3x0,q2z3x2,q5z0,q6z1,q7z1,q12z0,q14z0,q15z0,q19z1,q20z0]
                    .linarith only[hf,q1z0,q20z1]
                    .rcases UM ds (0) with q21z0|q21z1
                     .linarith only[hf,hp,d0,ii,bn,vn,en,cn,a0,K2,b1,ABM,K3,q0z0,q1z0,q2z3x0,q2z3x2,q5z0,q6z1,q7z1,q12z0,q14z0,q15z0,q19z1,q21z0]
                     .linarith only[hf,bn,vn,a0,K2,sL,K3,q1z0,q2z3x0,q6z1,q14z0,q15z0,q18z0,q19z1,q20z2,q21z1]
                  .linarith only[hf,hp,d0,ii,bn,en,cn,a1,K2,b1,sL,ABM,K3,q0z0,q2z3x0,q5z0,q12z0,q14z0,q15z0,q18z1]
                 .rcases UM k (13) with q17z0|q17z1
                  .linarith only[hf,en,a0,K2,q2z3x0,q2z3x2,q6z1,q7z1,q12z0,q13z1,q17z0]
                  .rcases UM A (4) with q18z0|q18z1
                   .rcases UM R (7) with q19z0|q19z1
                    .rcases UM ds (0) with q20z0|q20z1
                     .rcases UM A (2) with q21z0|q21z1
                      .rcases UM R (6) with q22z0|q22z1
                       .rcases UM e (0) with q23z0|q23z1
                        .linarith only[hf,ii,cn,K2,b1,sL,ABM,q0z0,q5z0,q12z0,q13z1,q14z0,q16z1,q17z1,q20z0,q22z0,q23z0]
                        .linarith only[hf,ii,cn,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q10z1,q12z0,q14z0,q16z1,q17z1,q20z0,q23z1]
                       .linarith only[hf,ii,en,cn,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q7z1,q12z0,q16z1,q20z0,q21z0,q22z1]
                      .linarith only[hf,ii,cn,a1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z0,q12z0,q14z0,q16z1,q17z1,q19z0,q20z0,q21z1]
                     .linarith only[hf,ii,eu,cn,K2,b1,sL,ABM,q0z0,q5z0,q7z1,q11z3,q12z0,q13z1,q15z0,q16z1,q19z0,q20z1]
                    .linarith only[hf,ii,en,cn,a1,K2,b1,sL,s1,ABM,q0z0,q2z3x0,q5z0,q7z1,q12z0,q15z0,q16z1,q18z0,q19z1]
                   .rcases UM ds (0) with q19z0|q19z1
                    .linarith only[hf,hp,ii,en,cn,a0,K2,b1,ABM,q0z0,q1z0,q2z3x0,q2z3x2,q5z0,q7z1,q12z0,q14z0,q17z1,q18z1,q19z0]
                    .linarith only[hf,bn,en,cn,a0,K2,b1,ABM,K3,q0z0,q1z0,q2z3x0,q5z0,q6z1,q14z0,q15z0,q16z1,q18z1,q19z1]
                .linarith only[hf,hp,ii,bn,en,cn,a1,K2,b1,s0,ABM,K3,q0z0,q2z3x0,q5z0,q7z1,q11z3,q12z0,q15z1]
               .linarith only[hf,hp,ii,en,cn,a1,K2,b1,s0,ABM,q0z0,q2z3x0,q2z3x2,q5z0,q11z3,q12z0,q13z1,q14z1]
             .rcases UM C (0) with q14z0|q14z1
              .linarith only[hf,K4,q12z1x0,q12z1x1,q14z0]
              .rcases UM G (2) with q15z0|q15z1
               .linarith only[hf,hp,dt,ii,bn,en,so,an,eqG,K4,b1,s0,ABM,K3,q0z0,q2z3x0,q2z3x1,q5z0,q14z1,q15z0]
               .rcases UM B (3) with q16z0|q16z1
                .linarith only[hf,hp,dt,bn,en,so,a0,eqG,c1,K2,b1,s0,ABM,K3,q0z0,q2z3x0,q5z0,q6z1,q15z1,q16z0]
                .rcases UM Lq (8) with q17z0|q17z1
                 .linarith only[hf,hp,dt,d0,ii,bn,en,so,eqG,c1,K2,s0,ABM,q0z0,q5z0,q11z3,q15z1,q16z1,q17z0]
                 .rcases UM C (1) with q18z0|q18z1
                  .linarith only[hf,hp,d0,ii,bn,en,so,a1,K4,c1,K2,b1,s0,ABM,q0z0,q2z3x0,q5z0,q11z3,q17z1,q18z0]
                  .linarith only[hf,hp,dt,d0,ii,bn,en,so,an,K4,c1,b1,s0,ABM,q0z0,q2z3x0,q5z0,q11z3,q18z1]
       .rcases UM G (4) with q7z0|q7z1
        .rcases size with q8z0|q8z1
         .linarith only[hf,q1z0,q8z0]
         .rcases q8z1 with q9z0|⟨q9z1x0,q9z1x1⟩
          .rcases UM B (0) with q10z0|q10z1
           .linarith only[hf,hp,dt,d0,bn,iv,an,cn,K2,b1,s0,ABM,K3,q0z0,q1z0,q2z3x0,q5z0,q6z2,q10z0]
           .rcases UM R (4) with q11z0|q11z1
            .linarith only[hf,dt,d0,vn,iv,eu,a0,sL,q1z0,q2z3x0,q2z3x2,q11z0]
            .rcases UM Lq (3) with q12z0|q12z1
             .rcases UM Lq (2) with q14z0|q14z1
              .rcases UM R (5) with q15z0|q15z1
               .linarith only[hf,dt,d0,bn,vn,iv,eu,so,a0,K2,sL,q1z0,q2z3x0,q14z0,q15z0]
               .rcases UM A (0) with q16z0|q16z1
                .rcases UM w (19) with q17z0|q17z1
                 .linarith only[hf,hp,dt,ii,cn,K2,b0,sL,ABM,q0z0,q5z0,q6z2,q9z0,q10z1,q15z1,q16z0,q17z0]
                 .rcases UM i (0) with q18z0|q18z1
                  .linarith only[hf,bn,vn,so,a1,K2,q2z3x0,q9z0,q14z0,q16z0,q17z1,q18z0]
                  .linarith only[hf,hp,dt,cn,a1,K2,b0,sL,ABM,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q15z1,q16z0,q18z1]
                .linarith only[hf,hp,bn,iv,so,cn,a0,K2,s0,ABM,K3,q0z0,q1z0,q2z3x0,q5z0,q6z2,q10z1,q14z0,q16z1]
              .rcases UM k (12) with q15z0|q15z1
               .linarith only[hf,vn,iv,an,K2,q2z3x0,q2z3x2,q6z2,q9z0,q14z1,q15z0]
               .rcases sh with q16z0|q16z1|q16z2|q16z3
                .rcases UM i (0) with q19z0|q19z1
                 .rcases UM H (29) with q20z0|q20z1
                  .rcases UM k (13) with q21z0|q21z1
                   .linarith only[hf,dt,d0,a0,K2,q2z3x0,q2z3x2,q6z2,q9z0,q14z1,q19z0,q21z0]
                   .rcases UM A (2) with q22z0|q22z1
                    .rcases UM R (6) with q23z0|q23z1
                     .rcases UM A (1) with q24z0|q24z1
                      .rcases UM R (5) with q25z0|q25z1
                       .rcases ax1 with q26z0|q26z1|q26z2|q26z3|q26z4|q26z5|q26z6|q26z7|q26z8|q26z9|q26z10
                        .linarith only[hf,q19z0,q26z0]
                        .linarith only[hf,q21z1,q26z1]
                        .linarith only[hf,hp,dt,ii,eu,cn,K2,sL,ABM,q0z0,q5z0,q9z0,q10z1,q12z0,q16z0,q25z0,q26z2]
                        .linarith only[hf,sL,q6z2,q11z1,q26z3]
                        .linarith only[hf,eu,sL,q25z0,q26z4]
                        .linarith only[hf,hp,dt,ii,cn,K2,sL,ABM,q0z0,q5z0,q6z2,q9z0,q10z1,q11z1,q14z1,q16z0,q26z5]
                        .linarith only[hf,eu,K2,sL,q12z0,q21z1,q25z0,q26z6]
                        .linarith only[hf,eu,K2,sL,q1z0,q2z3x0,q12z0,q21z1,q25z0,q26z7]
                        .linarith only[hf,q1z0,q26z8]
                        .linarith only[hf,q9z0,q26z9]
                        .linarith only[hf,q20z0,q26z10]
                       .linarith only[hf,hp,ii,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z0,q24z0,q25z1]
                      .linarith only[hf,hp,ii,eu,cn,K2,sL,ABM,q0z0,q5z0,q9z0,q10z1,q12z0,q16z0,q21z1,q23z0,q24z1]
                     .linarith only[hf,hp,ii,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z0,q22z0,q23z1]
                    .linarith only[hf,hp,ii,cn,K2,ABM,q0z0,q2z3x2,q5z0,q6z2,q9z0,q10z1,q14z1,q16z0,q21z1,q22z1]
                  .rcases UM A (2) with q21z0|q21z1
                   .rcases UM A (1) with q23z0|q23z1
                    .rcases UM R (5) with q24z0|q24z1
                     .rcases UM w (21) with q25z0|q25z1
                      .linarith only[hf,dt,ii,cn,K2,sL,ABM,q0z0,q5z0,q6z2,q9z0,q10z1,q11z1,q14z1,q16z0,q20z1,q25z0]
                      .linarith only[hf,eu,sL,q2z3x2,q9z0,q19z0,q24z0,q25z1]
                     .linarith only[hf,ii,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z0,q20z1,q23z0,q24z1]
                    .rcases UM w (23) with q24z0|q24z1
                     .linarith only[hf,ii,cn,a0,K2,ABM,q0z0,q1z0,q2z3x0,q5z0,q6z2,q10z1,q14z1,q16z0,q20z1,q23z1,q24z0]
                     .linarith only[hf,a1,q2z3x0,q2z3x2,q6z2,q9z0,q19z0,q21z0,q24z1]
                   .linarith only[hf,ii,cn,a0,K2,ABM,q0z0,q2z3x0,q2z3x2,q5z0,q6z2,q9z0,q10z1,q14z1,q16z0,q20z1,q21z1]
                 .linarith only[hf,hp,dt,cn,a1,K2,ABM,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q12z0,q15z1,q16z0,q19z1]
                .linarith only[hf,hp,dt,ii,bn,rn,cn,K2,s0,ABM,K3,q0z0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z1]
                .linarith only[hf,hp,bn,iv,cn,a1,K2,s0,ABM,K3,q0z0,q1z0,q2z3x0,q4z1,q5z0,q6z2,q10z1,q12z0,q16z2]
                .rcases UM S (0) with q17z0|q17z1
                 .rcases A2d with q18z0|q18z1|q18z2
                  .rcases UM R (5) with q20z0|q20z1
                   .rcases UM w (21) with q21z0|q21z1
                    .rcases ax1 with q22z0|q22z1|q22z2|q22z3|q22z4|q22z5|q22z6|q22z7|q22z8|q22z9|q22z10
                     .linarith only[hf,hp,dt,cn,K2,sL,ABM,q0z0,q5z0,q6z2,q9z0,q10z1,q11z1,q14z1,q18z0,q21z0,q22z0]
                     .linarith only[hf,K2,sL,q6z2,q11z1,q14z1,q21z0,q22z1]
                     .linarith only[hf,hp,dt,ii,eu,cn,K2,sL,ABM,q0z0,q5z0,q9z0,q10z1,q12z0,q18z0,q20z0,q22z2]
                     .linarith only[hf,sL,q6z2,q11z1,q22z3]
                     .linarith only[hf,eu,sL,q20z0,q22z4]
                     .linarith only[hf,hp,dt,ii,cn,K2,sL,ABM,q0z0,q5z0,q6z2,q9z0,q10z1,q11z1,q14z1,q18z0,q22z5]
                     .linarith only[hf,q21z0,q22z6]
                     .linarith only[hf,eu,sL,q1z0,q2z3x0,q20z0,q21z0,q22z7]
                     .linarith only[hf,q1z0,q22z8]
                     .linarith only[hf,q9z0,q22z9]
                     .linarith only[hf,dt,ii,cn,K2,sL,ABM,q0z0,q5z0,q6z2,q9z0,q10z1,q11z1,q14z1,q18z0,q21z0,q22z10]
                    .rcases UM i (0) with q22z0|q22z1
                     .linarith only[hf,eu,sL,q2z3x2,q9z0,q20z0,q21z1,q22z0]
                     .linarith only[hf,hp,dt,eu,cn,K2,sL,ABM,q0z0,q5z0,q9z0,q10z1,q12z0,q15z1,q18z0,q20z0,q22z1]
                   .rcases UM i (0) with q21z0|q21z1
                    .rcases UM A (1) with q22z0|q22z1
                     .linarith only[hf,hp,ii,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q18z0,q20z1,q22z0]
                     .rcases UM R (6) with q23z0|q23z1
                      .rcases UM w (23) with q24z0|q24z1
                       .linarith only[hf,hp,ii,cn,K2,sL,ABM,q0z0,q5z0,q6z2,q9z0,q10z1,q14z1,q18z0,q20z1,q22z1,q24z0]
                       .linarith only[hf,eu,sL,q2z3x2,q9z0,q21z0,q23z0,q24z1]
                      .linarith only[hf,hp,ii,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q2z3x2,q5z0,q6z2,q9z0,q10z1,q14z1,q18z0,q23z1]
                    .linarith only[hf,hp,dt,cn,a1,K2,ABM,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q12z0,q15z1,q18z0,q21z1]
                  .linarith only[hf,q1z0,q18z1]
                  .rcases UM ds (0) with q19z0|q19z1
                   .linarith only[hf,hp,dt,cn,a1,K2,ABM,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q12z0,q15z1,q18z2,q19z0]
                   .linarith only[hf,hp,bn,cn,a1,K2,ABM,K3,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z3,q17z0,q18z2,q19z1]
                 .linarith only[hf,hp,ii,bn,cn,a1,K2,s0,ABM,K3,q0z0,q2z3x0,q5z0,q6z2,q9z0,q10z1,q14z1,q16z3,q17z1]
             .linarith only[hf,hp,dt,ii,bn,cn,a0,K2,b1,s0,ABM,K3,q0z0,q2z3x0,q2z3x2,q5z0,q6z2,q9z0,q12z1]
          .rcases UM C (0) with q10z0|q10z1
           .linarith only[hf,K4,q9z1x0,q9z1x1,q10z0]
           .rcases UM B (3) with q12z0|q12z1
            .rcases UM G (2) with q13z0|q13z1
             .linarith only[hf,hp,dt,ii,bn,so,an,eqG,K4,b1,s0,ABM,K3,q0z0,q2z3x0,q2z3x1,q5z0,q6z2,q10z1,q13z0]
             .linarith only[hf,hp,dt,bn,iv,so,an,eqG,K4,K2,b1,s0,ABM,K3,q0z0,q2z3x0,q5z0,q6z2,q10z1,q12z0,q13z1]
            .rcases UM C (1) with q13z0|q13z1
             .linarith only[hf,hp,dt,d0,ii,bn,an,K4,c1,K2,s0,ABM,K3,q0z0,q2z3x0,q2z3x2,q5z0,q6z2,q12z1,q13z0]
             .linarith only[hf,hp,dt,d0,ii,bn,an,eqG,K4,K2,s0,ABM,K3,q0z0,q2z3x0,q2z3x2,q5z0,q6z2,q7z0,q12z1,q13z1]
        .linarith only[hf,hp,dt,d0,bn,iv,an,eqG,c1,b1,s0,ABM,K3,q0z0,q2z3x0,q2z3x2,q5z0,q6z2,q7z1]
      .linarith only[hf,q1z0,q5z1]
      .rcases UM G (4) with q6z0|q6z1
       .rcases UM C (1) with q7z0|q7z1
        .rcases K8 with q8z0|q8z1
         .rcases UM B (3) with q9z0|q9z1
          .rcases sh with q10z0|q10z1|q10z2|q10z3
           .rcases UM B (0) with q11z0|q11z1
            .linarith only[hf,hp,dt,bn,iv,so,an,c1,K2,b1,ABM,q0z0,q1z0,q2z3x0,q5z2,q8z0,q10z0,q11z0]
            .rcases UM R (4) with q12z0|q12z1
             .linarith only[hf,vn,iv,eu,an,sL,q1z0,q2z3x0,q2z3x2,q12z0]
             .rcases UM Lq (3) with q13z0|q13z1
              .rcases size with q15z0|q15z1
               .linarith only[hf,q1z0,q15z0]
               .rcases q15z1 with q16z0|⟨q16z1x0,q16z1x1⟩
                .rcases UM Lq (2) with q17z0|q17z1
                 .rcases UM R (5) with q18z0|q18z1
                  .linarith only[hf,bn,vn,iv,eu,so,an,K2,sL,q1z0,q2z3x0,q17z0,q18z0]
                  .rcases UM w (19) with q19z0|q19z1
                   .linarith only[hf,hp,dt,ii,cn,K2,b0,sL,ABM,q0z0,q5z2,q8z0,q10z0,q11z1,q16z0,q18z1,q19z0]
                   .rcases UM i (0) with q20z0|q20z1
                    .rcases UM A (0) with q21z0|q21z1
                     .linarith only[hf,bn,vn,so,a1,K2,q2z3x0,q16z0,q17z0,q19z1,q20z0,q21z0]
                     .linarith only[hf,hp,bn,so,cn,K2,ABM,q0z0,q5z2,q10z0,q11z1,q16z0,q17z0,q19z1,q20z0,q21z1]
                    .rcases UM A (0) with q21z0|q21z1
                     .linarith only[hf,hp,cn,a1,K2,b0,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q16z0,q18z1,q20z1,q21z0]
                     .linarith only[hf,hp,bn,so,cn,a0,K2,sL,ABM,q0z0,q1z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q17z0,q18z1,q21z1]
                 .rcases UM R (5) with q20z0|q20z1
                  .rcases UM H (29) with q21z0|q21z1
                   .rcases UM A (0) with q22z0|q22z1
                    .rcases UM i (0) with q23z0|q23z1
                     .rcases ax1 with q24z0|q24z1|q24z2|q24z3|q24z4|q24z5|q24z6|q24z7|q24z8|q24z9|q24z10
                      .linarith only[hf,q23z0,q24z0]
                      .linarith only[hf,K2,sL,q2z3x2,q5z2,q12z1,q16z0,q17z1,q23z0,q24z1]
                      .linarith only[hf,hp,dt,ii,eu,cn,K2,sL,ABM,q0z0,q8z0,q10z0,q11z1,q13z0,q16z0,q20z0,q24z2]
                      .linarith only[hf,sL,q5z2,q12z1,q24z3]
                      .linarith only[hf,eu,sL,q20z0,q24z4]
                      .linarith only[hf,hp,dt,ii,cn,K2,sL,ABM,q0z0,q5z2,q8z0,q10z0,q11z1,q12z1,q16z0,q17z1,q24z5]
                      .linarith only[hf,eu,sL,q2z3x2,q16z0,q20z0,q23z0,q24z6]
                      .linarith only[hf,eu,sL,q1z0,q2z3x0,q2z3x2,q20z0,q23z0,q24z7]
                      .linarith only[hf,q1z0,q24z8]
                      .linarith only[hf,q16z0,q24z9]
                      .linarith only[hf,q21z0,q24z10]
                     .linarith only[hf,hp,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q12z1,q16z0,q17z1,q22z0,q23z1]
                    .linarith only[hf,vn,iv,eu,a0,sL,q1z0,q2z3x0,q2z3x2,q20z0,q22z1]
                   .rcases UM A (0) with q22z0|q22z1
                    .rcases UM i (0) with q23z0|q23z1
                     .rcases UM w (21) with q24z0|q24z1
                      .linarith only[hf,dt,ii,cn,K2,sL,ABM,q0z0,q5z2,q8z0,q10z0,q11z1,q12z1,q16z0,q17z1,q21z1,q24z0]
                      .linarith only[hf,eu,sL,q2z3x2,q16z0,q20z0,q23z0,q24z1]
                     .linarith only[hf,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q12z1,q16z0,q17z1,q21z1,q22z0,q23z1]
                    .linarith only[hf,vn,iv,eu,a0,sL,q1z0,q2z3x0,q2z3x2,q20z0,q22z1]
                  .rcases UM A (2) with q21z0|q21z1
                   .rcases UM R (6) with q22z0|q22z1
                    .rcases UM w (23) with q23z0|q23z1
                     .rcases UM A (1) with q24z0|q24z1
                      .linarith only[hf,hp,ii,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q16z0,q17z1,q20z1,q24z0]
                      .linarith only[hf,hp,ii,cn,K2,sL,ABM,q0z0,q5z2,q8z0,q10z0,q11z1,q16z0,q17z1,q20z1,q23z0,q24z1]
                     .rcases UM i (0) with q24z0|q24z1
                      .linarith only[hf,eu,sL,q2z3x2,q16z0,q22z0,q23z1,q24z0]
                      .linarith only[hf,hp,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q16z0,q17z1,q20z1,q21z0,q24z1]
                    .linarith only[hf,hp,ii,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q16z0,q17z1,q21z0,q22z1]
                   .linarith only[hf,hp,ii,cn,a0,K2,ABM,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q10z0,q11z1,q16z0,q17z1,q21z1]
                .linarith only[hf,hp,dt,bn,iv,so,an,c1,K2,ABM,q0z0,q2z3x0,q5z2,q8z0,q10z0,q11z1,q13z0,q16z1x0]
              .rcases size with q14z0|q14z1
               .linarith only[hf,q1z0,q14z0]
               .rcases q14z1 with q15z0|⟨q15z1x0,q15z1x1⟩
                .linarith only[hf,hp,ii,cn,a1,K2,b1,ABM,q0z0,q2z3x0,q2z3x1,q2z3x2,q5z2,q8z0,q10z0,q13z1,q15z0]
                .rcases UM C (0) with q16z0|q16z1
                 .linarith only[hf,K4,q15z1x0,q15z1x1,q16z0]
                 .rcases UM G (2) with q17z0|q17z1
                  .linarith only[hf,hp,dt,ii,bn,so,an,eqG,K4,b1,ABM,q0z0,q2z3x0,q2z3x1,q5z2,q8z0,q10z0,q16z1,q17z0]
                  .linarith only[hf,hp,dt,bn,iv,so,an,eqG,K4,K2,b1,ABM,q0z0,q2z3x0,q5z2,q8z0,q9z0,q10z0,q16z1,q17z1]
           .linarith only[hf,hp,dt,ii,bn,so,a0,c1,b1,s0,ABM,K3,q0z0,q1z0,q2z3x0,q5z2,q8z0,q10z1]
           .linarith only[hf,hp,dt,bn,iv,a1,c1,K2,b1,s0,ABM,K3,q0z0,q1z0,q2z3x0,q5z2,q8z0,q9z0,q10z2]
           .rcases UM R (4) with q11z0|q11z1
            .linarith only[hf,d0,vn,iv,eu,an,sL,s0,q1z0,q2z3x0,q10z3,q11z0]
            .rcases UM Lq (3) with q12z0|q12z1
             .rcases size with q13z0|q13z1
              .linarith only[hf,q1z0,q13z0]
              .rcases q13z1 with q14z0|⟨q14z1x0,q14z1x1⟩
               .rcases UM B (0) with q15z0|q15z1
                .linarith only[hf,hp,dt,bn,iv,so,cn,a0,K2,b1,s0,ABM,K3,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z0]
                .rcases UM Lq (2) with q16z0|q16z1
                 .rcases UM R (5) with q17z0|q17z1
                  .linarith only[hf,dt,d0,bn,vn,iv,eu,so,a0,K2,sL,q1z0,q2z3x0,q16z0,q17z0]
                  .rcases UM A (0) with q18z0|q18z1
                   .rcases UM i (0) with q20z0|q20z1
                    .rcases UM w (19) with q21z0|q21z1
                     .linarith only[hf,hp,dt,ii,an,cn,K2,b0,ABM,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z1,q18z0,q21z0]
                     .linarith only[hf,bn,vn,so,a1,K2,q2z3x0,q14z0,q16z0,q18z0,q20z0,q21z1]
                    .linarith only[hf,hp,dt,cn,a1,K2,b0,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q14z0,q15z1,q17z1,q18z0,q20z1]
                   .linarith only[hf,hp,bn,iv,so,cn,a0,K2,s0,ABM,K3,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z1,q16z0,q18z1]
                 .rcases UM S (0) with q18z0|q18z1
                  .rcases UM w (20) with q20z0|q20z1
                   .linarith only[hf,hp,dt,ii,an,cn,a0,K2,ABM,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z1,q16z1,q20z0]
                   .rcases ax1 with q21z0|q21z1|q21z2|q21z3|q21z4|q21z5|q21z6|q21z7|q21z8|q21z9|q21z10
                    .rcases UM k (12) with q22z0|q22z1
                     .linarith only[hf,d0,vn,iv,K2,q2z3x2,q5z2,q10z3,q14z0,q16z1,q18z0,q22z0]
                     .rcases UM ds (0) with q23z0|q23z1
                      .linarith only[hf,hp,dt,cn,a1,K2,ABM,q0z0,q2z3x0,q5z2,q8z0,q12z0,q14z0,q15z1,q21z0,q22z1,q23z0]
                      .linarith only[hf,hp,bn,cn,a1,K2,ABM,K3,q0z0,q2z3x0,q5z2,q8z0,q10z3,q14z0,q15z1,q16z1,q18z0,q21z0,q23z1]
                    .rcases UM R (6) with q22z0|q22z1
                     .rcases UM ds (0) with q23z0|q23z1
                      .rcases UM i (0) with q24z0|q24z1
                       .linarith only[hf,K2,sL,q2z3x2,q5z2,q11z1,q14z0,q16z1,q21z1,q24z0]
                       .rcases UM k (12) with q25z0|q25z1
                        .linarith only[hf,vn,iv,K2,sL,q2z3x2,q5z2,q11z1,q14z0,q16z1,q25z0]
                        .linarith only[hf,hp,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q11z1,q12z0,q14z0,q15z1,q23z0,q24z1,q25z1]
                      .linarith only[hf,vn,iv,eu,K2,sL,q10z3,q16z1,q18z0,q21z1,q22z0,q23z1]
                     .linarith only[hf,vn,iv,K2,sL,q2z3x2,q5z2,q14z0,q16z1,q21z1,q22z1]
                    .linarith only[hf,hp,ii,cn,a1,K2,s1,ABM,q0z0,q2z3x0,q5z2,q8z0,q10z3,q12z0,q14z0,q15z1,q18z0,q21z2]
                    .linarith only[hf,sL,q5z2,q11z1,q21z3]
                    .rcases UM R (5) with q23z0|q23z1
                     .linarith only[hf,eu,sL,q21z4,q23z0]
                     .rcases UM A (1) with q24z0|q24z1
                      .linarith only[hf,hp,ii,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q10z3,q14z0,q15z1,q16z1,q18z0,q23z1,q24z0]
                      .rcases UM R (6) with q26z0|q26z1
                       .rcases UM ds (0) with q27z0|q27z1
                        .rcases UM A (2) with q28z0|q28z1
                         .rcases UM i (0) with q29z0|q29z1
                          .rcases UM w (23) with q30z0|q30z1
                           .linarith only[hf,hp,ii,cn,K2,sL,ABM,q0z0,q5z2,q8z0,q14z0,q15z1,q16z1,q23z1,q24z1,q27z0,q30z0]
                           .linarith only[hf,eu,sL,q2z3x2,q14z0,q26z0,q29z0,q30z1]
                          .linarith only[hf,hp,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q14z0,q15z1,q16z1,q23z1,q27z0,q28z0,q29z1]
                         .linarith only[hf,hp,cn,a0,K2,sL,ABM,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q14z0,q15z1,q16z1,q26z0,q27z0,q28z1]
                        .linarith only[hf,vn,iv,eu,a0,sL,q1z0,q2z3x0,q10z3,q18z0,q24z1,q26z0,q27z1]
                       .rcases A2d with q27z0|q27z1|q27z2
                        .linarith only[hf,hp,ii,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q14z0,q15z1,q16z1,q26z1,q27z0]
                        .linarith only[hf,q1z0,q27z1]
                        .rcases UM ds (0) with q28z0|q28z1
                         .linarith only[hf,hp,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q14z0,q15z1,q16z1,q26z1,q27z2,q28z0]
                         .linarith only[hf,hp,bn,cn,a1,K2,ABM,K3,q0z0,q2z3x0,q5z2,q8z0,q10z3,q14z0,q15z1,q16z1,q18z0,q27z2,q28z1]
                    .linarith only[hf,q20z1,q21z5]
                    .rcases UM R (7) with q22z0|q22z1
                     .rcases UM ds (0) with q23z0|q23z1
                      .rcases UM A (2) with q24z0|q24z1
                       .rcases UM i (0) with q26z0|q26z1
                        .rcases UM A (0) with q27z0|q27z1
                         .linarith only[hf,a1,q2z3x0,q2z3x2,q5z2,q14z0,q21z6,q26z0,q27z0]
                         .rcases UM R (5) with q28z0|q28z1
                          .linarith only[hf,vn,eu,a0,sL,q1z0,q2z3x0,q2z3x1,q26z0,q27z1,q28z0]
                          .rcases UM A (1) with q29z0|q29z1
                           .linarith only[hf,hp,ii,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q14z0,q15z1,q16z1,q23z0,q28z1,q29z0]
                           .rcases UM w (23) with q30z0|q30z1
                            .linarith only[hf,hp,ii,cn,a0,K2,ABM,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z1,q16z1,q23z0,q29z1,q30z0]
                            .linarith only[hf,a1,q2z3x0,q2z3x2,q5z2,q14z0,q24z0,q26z0,q30z1]
                        .rcases UM k (12) with q27z0|q27z1
                         .linarith only[hf,vn,iv,K2,sL,q2z3x2,q5z2,q11z1,q14z0,q16z1,q27z0]
                         .linarith only[hf,hp,dt,cn,a1,K2,ABM,q0z0,q2z3x0,q5z2,q8z0,q12z0,q14z0,q15z1,q23z0,q26z1,q27z1]
                       .linarith only[hf,hp,ii,cn,a0,K2,ABM,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q14z0,q15z1,q16z1,q23z0,q24z1]
                      .linarith only[hf,hp,ii,eu,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q8z0,q10z3,q14z0,q15z1,q16z1,q18z0,q22z0,q23z1]
                     .linarith only[hf,hp,ii,bn,cn,a1,K2,sL,ABM,K3,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q12z0,q14z0,q15z1,q18z0,q22z1]
                    .rcases UM A (5) with q22z0|q22z1
                     .rcases UM R (7) with q23z0|q23z1
                      .rcases UM A (4) with q24z0|q24z1
                       .rcases UM ds (0) with q25z0|q25z1
                        .rcases UM A (2) with q26z0|q26z1
                         .rcases UM i (0) with q28z0|q28z1
                          .rcases UM R (5) with q29z0|q29z1
                           .linarith only[hf,eu,sL,q1z0,q2z3x0,q2z3x2,q21z7,q28z0,q29z0]
                           .rcases UM A (1) with q30z0|q30z1
                            .linarith only[hf,hp,ii,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z0,q14z0,q15z1,q16z1,q25z0,q29z1,q30z0]
                            .rcases UM w (23) with q31z0|q31z1
                             .linarith only[hf,hp,ii,cn,a0,K2,ABM,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z1,q16z1,q25z0,q30z1,q31z0]
                             .linarith only[hf,a1,q2z3x0,q2z3x2,q5z2,q14z0,q26z0,q28z0,q31z1]
                          .rcases UM k (12) with q29z0|q29z1
                           .linarith only[hf,vn,iv,K2,q2z3x0,q2z3x2,q5z2,q14z0,q16z1,q21z7,q29z0]
                           .linarith only[hf,hp,dt,cn,a1,K2,ABM,q0z0,q2z3x0,q5z2,q8z0,q12z0,q14z0,q15z1,q25z0,q28z1,q29z1]
                         .linarith only[hf,hp,ii,cn,a0,K2,ABM,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q14z0,q15z1,q16z1,q25z0,q26z1]
                        .linarith only[hf,hp,ii,cn,a1,K2,ABM,q0z0,q2z3x0,q5z2,q8z0,q10z3,q14z0,q15z1,q16z1,q18z0,q24z0,q25z1]
                       .linarith only[hf,vn,iv,eu,a0,sL,q1z0,q2z3x0,q2z3x2,q23z0,q24z1]
                      .linarith only[hf,hp,ii,bn,cn,a1,K2,sL,ABM,K3,q0z0,q2z3x0,q5z2,q8z0,q12z0,q14z0,q15z1,q18z0,q22z0,q23z1]
                     .linarith only[hf,hp,ii,bn,cn,a0,K2,ABM,K3,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q12z0,q14z0,q15z1,q18z0,q22z1]
                    .linarith only[hf,q1z0,q21z8]
                    .linarith only[hf,q14z0,q21z9]
                    .rcases UM A (5) with q22z0|q22z1
                     .rcases UM R (7) with q23z0|q23z1
                      .rcases UM ds (0) with q24z0|q24z1
                       .rcases UM w (21) with q27z0|q27z1
                        .linarith only[hf,dt,ii,an,cn,K2,ABM,q0z0,q1z0,q2z3x0,q5z2,q8z0,q15z1,q16z1,q21z10,q24z0,q27z0]
                        .rcases UM k (12) with q29z0|q29z1
                         .linarith only[hf,vn,iv,K2,q2z3x2,q5z2,q14z0,q16z1,q27z1,q29z0]
                         .rcases UM i (0) with q30z0|q30z1
                          .rcases UM k (13) with q31z0|q31z1
                           .linarith only[hf,K2,q2z3x2,q5z2,q14z0,q16z1,q27z1,q30z0,q31z0]
                           .linarith only[hf,ii,cn,a1,K2,ABM,q0z0,q2z3x0,q5z2,q8z0,q12z0,q14z0,q15z1,q21z10,q24z0,q27z1,q31z1]
                          .linarith only[hf,dt,cn,a1,K2,ABM,q0z0,q2z3x0,q5z2,q8z0,q12z0,q14z0,q15z1,q21z10,q24z0,q29z1,q30z1]
                       .linarith only[hf,ii,eu,cn,a1,K2,sL,ABM,q0z0,q2z3x0,q8z0,q10z3,q14z0,q15z1,q16z1,q18z0,q21z10,q23z0,q24z1]
                      .linarith only[hf,ii,cn,a1,K2,sL,s1,ABM,q0z0,q2z3x0,q5z2,q8z0,q14z0,q15z1,q16z1,q18z0,q21z10,q22z0,q23z1]
                     .linarith only[hf,ii,bn,cn,a0,K2,ABM,K3,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q12z0,q14z0,q15z1,q18z0,q21z10,q22z1]
                  .linarith only[hf,hp,ii,bn,cn,a1,K2,s0,ABM,K3,q0z0,q2z3x0,q5z2,q8z0,q10z3,q14z0,q15z1,q16z1,q18z1]
               .linarith only[hf,hp,dt,bn,iv,so,a0,c1,K2,b1,s0,ABM,det,q0z0,q2z3x0,q5z2,q8z0,q12z0,q14z1x0]
             .rcases size with q13z0|q13z1
              .linarith only[hf,q1z0,q13z0]
              .rcases q13z1 with q14z0|⟨q14z1x0,q14z1x1⟩
               .linarith only[hf,hp,d0,ii,cn,a1,K2,b1,s0,ABM,q0z0,q2z3x0,q2z3x2,q5z2,q8z0,q10z3,q12z1,q14z0]
               .rcases UM C (0) with q15z0|q15z1
                .linarith only[hf,K4,q14z1x0,q14z1x1,q15z0]
                .rcases UM G (2) with q16z0|q16z1
                 .linarith only[hf,hp,dt,ii,bn,so,a0,eqG,K4,b1,s0,ABM,K3,q0z0,q2z3x0,q2z3x1,q5z2,q8z0,q15z1,q16z0]
                 .linarith only[hf,hp,dt,bn,iv,so,a0,eqG,K4,K2,b1,s0,ABM,K3,q0z0,q2z3x0,q5z2,q8z0,q9z0,q15z1,q16z1]
          .linarith only[hf,hp,dt,d0,ii,bn,K4,c1,K2,s0,ABM,K3,q0z0,q2z3x1,q2z3x2,q5z2,q7z0,q8z0,q9z1]
         .rcases UM B (3) with q9z0|q9z1
          .rcases UM G (2) with q11z0|q11z1
           .rcases UM Lq (5) with q12z0|q12z1
            .rcases UM A (0) with q13z0|q13z1
             .rcases UM C (0) with q14z0|q14z1
              .rcases UM Lq (1) with q15z0|q15z1
               .rcases UM v (0) with q16z0|q16z1
                .linarith only[hf,hp,dt,bn,iv,so,cn,K2,b1,ABM,q0z0,q1z0,q2z3x0,q5z2,q8z1,q13z0,q15z0,q16z0]
                .linarith only[hf,bn,iv,so,K4,c1,K2,q2z3x0,q4z1,q8z1,q14z0,q15z0,q16z1]
               .rcases UM B (0) with q16z0|q16z1
                .linarith only[hf,b1,q15z1,q16z0]
                .rcases UM R (6) with q17z0|q17z1
                 .rcases UM Lq (2) with q19z0|q19z1
                  .rcases UM R (5) with q20z0|q20z1
                   .linarith only[hf,bn,vn,iv,eu,so,K2,sL,q1z0,q2z3x0,q8z1,q19z0,q20z0]
                   .rcases UM i (0) with q21z0|q21z1
                    .linarith only[hf,bn,vn,eu,so,K2,sL,q1z0,q2z3x0,q8z1,q17z0,q19z0,q21z0]
                    .linarith only[hf,hp,dt,iv,K4,c1,K2,sL,ABM,q0z0,q2z3x0,q5z2,q8z1,q13z0,q14z0,q15z1,q16z1,q20z1,q21z1]
                  .rcases UM R (5) with q20z0|q20z1
                   .rcases UM i (0) with q21z0|q21z1
                    .linarith only[hf,eu,sL,q1z0,q2z3x0,q2z3x2,q8z1,q20z0,q21z0]
                    .rcases UM R (4) with q22z0|q22z1
                     .linarith only[hf,vn,iv,eu,sL,q1z0,q2z3x0,q2z3x1,q8z1,q22z0]
                     .linarith only[hf,hp,dt,iv,K4,c1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z2,q8z1,q13z0,q14z0,q19z1,q21z1,q22z1]
                   .linarith only[hf,hp,dt,ii,iv,K4,c1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z2,q8z1,q13z0,q14z0,q19z1,q20z1]
                 .linarith only[hf,hp,dt,ii,iv,K4,c1,K2,b1,sL,ABM,q0z0,q2z3x0,q5z2,q8z1,q13z0,q14z0,q15z1,q17z1]
              .linarith only[hf,hp,dt,ii,bn,iv,so,K4,c0,K2,b1,ABM,q0z0,q2z3x0,q5z2,q8z1,q12z0,q13z0,q14z1]
             .linarith only[hf,a0,q8z1,q13z1]
            .linarith only[hf,hp,dt,ii,vn,a0,eqG,c1,K2,b1,ABM,q0z0,q2z3x0,q2z3x1,q5z2,q8z1,q11z0,q12z1]
           .linarith only[hf,hp,dt,ii,bn,iv,so,a0,eqG,c1,K2,b1,ABM,q0z0,q2z3x0,q5z2,q8z1,q9z0,q11z1]
          .linarith only[hf,hp,dt,d0,ii,bn,K4,c1,K2,s0,ABM,K3,q0z0,q2z3x0,q2z3x1,q2z3x2,q5z2,q7z0,q8z1,q9z1]
        .linarith only[hf,hp,dt,d0,ii,bn,iv,an,eqG,K4,b1,s0,ABM,K3,q0z0,q2z3x0,q2z3x1,q5z2,q6z0,q7z1]
       .linarith only[hf,hp,dt,d0,ii,bn,iv,an,eqG,c1,b1,s0,ABM,K3,q0z0,q2z3x0,q2z3x1,q5z2,q6z1]
  .rcases K8 with q2z0|q2z1
   .rcases q1z1x3 with q3z0|q3z1
    .rcases gp with q4z0|⟨q4z1x0,q4z1x1,q4z1x2,q4z1x3⟩|⟨q4z2x0,q4z2x1,q4z2x2,q4z2x3⟩|⟨q4z3x0,q4z3x1,q4z3x2⟩
     .linarith only[hf,hp,dt,d0,ii,bn,en,rn,cn,K2,s0,K3,q0z0,q1z1x0,q2z0,q3z0,q4z0]
     .linarith only[hf,hp,dt,d0,ii,bn,en,cn,K2,s0,K3,q0z0,q1z1x0,q2z0,q3z0,q4z1x0]
     .rcases gl with q5z0|q5z1
      .linarith only[hf,hp,dt,d0,ii,bn,en,rn,cn,K2,s0,K3,q0z0,q1z1x0,q2z0,q3z0,q5z0]
      .rcases q4z2x3 with q6z0|q6z1
       .linarith only[hf,hp,dt,d0,bn,en,cn,K5,a0,s0,K3,q0z0,q1z1x0,q2z0,q4z2x0,q4z2x1,q5z1,q6z0]
       .rcases UM N (0) with q7z0|q7z1
        .linarith only[hf,hp,dt,d0,bn,iv,en,cn,K5,s0,K3,q0z0,q2z0,q4z2x0,q5z1,q6z1,q7z0]
        .linarith only[hf,hp,dt,d0,ii,bn,en,rn,cn,K5,c1,s0,K3,q0z0,q2z0,q4z2x0,q7z1]
     .linarith only[hf,hp,dt,d0,ii,bn,en,cn,a0,K2,s0,K3,q0z0,q1z1x0,q2z0,q3z0,q4z3x0]
    .rcases gl with q4z0|q4z1
     .linarith only[hf,hp,dt,d0,ii,bn,en,rn,kn,cn,K2,s0,K3,q0z0,q2z0,q3z1,q4z0]
     .rcases gp with q5z0|⟨q5z1x0,q5z1x1,q5z1x2,q5z1x3⟩|⟨q5z2x0,q5z2x1,q5z2x2,q5z2x3⟩|⟨q5z3x0,q5z3x1,q5z3x2⟩
      .linarith only[hf,q4z1,q5z0]
      .linarith only[hf,hp,dt,d0,ii,bn,en,kn,cn,K2,s0,K3,q0z0,q2z0,q3z1,q4z1,q5z1x0]
      .rcases q5z2x3 with q6z0|q6z1
       .linarith only[hf,hp,dt,d0,bn,en,kn,cn,K5,a0,s0,K3,q0z0,q2z0,q4z1,q5z2x0,q5z2x1,q6z0]
       .rcases UM N (0) with q7z0|q7z1
        .linarith only[hf,hp,dt,d0,bn,iv,en,cn,K5,s0,K3,q0z0,q2z0,q4z1,q5z2x0,q6z1,q7z0]
        .linarith only[hf,hp,dt,d0,ii,bn,en,rn,cn,K5,c1,s0,K3,q0z0,q2z0,q5z2x0,q7z1]
      .linarith only[hf,hp,dt,d0,ii,bn,en,cn,a0,b1,s0,ABM,K3,q0z0,q1z1x0,q2z0,q4z1,q5z3x0]
   .rcases UM Lq (1) with q3z0|q3z1
    .rcases UM A (0) with q4z0|q4z1
     .rcases q1z1x2 with q6z0|⟨q6z1x0,q6z1x1,q6z1x2⟩
      .rcases UM D (1) with q7z0|q7z1
       .rcases UM N (0) with q8z0|q8z1
        .rcases UM D (0) with q9z0|q9z1
         .rcases gl with q10z0|q10z1
          .rcases q1z1x3 with q11z0|q11z1
           .linarith only[hf,hp,dt,ii,bn,en,rn,so,cn,K2,q0z0,q1z1x0,q4z0,q6z0,q10z0,q11z0]
           .linarith only[hf,hp,dt,ii,bn,en,rn,kn,so,cn,K2,q0z0,q4z0,q6z0,q10z0,q11z1]
          .rcases gp with q11z0|⟨q11z1x0,q11z1x1,q11z1x2,q11z1x3⟩|⟨q11z2x0,q11z2x1,q11z2x2,q11z2x3⟩|⟨q11z3x0,q11z3x1,q11z3x2⟩
           .linarith only[hf,q10z1,q11z0]
           .linarith only[hf,hp,dt,ii,bn,en,so,cn,b1,ABM,q0z0,q1z1x0,q4z0,q6z0,q10z1,q11z1x0]
           .rcases q11z2x3 with q12z0|q12z1
            .linarith only[hf,hp,dt,bn,iv,en,so,cn,K5,q0z0,q2z1,q4z0,q6z0,q9z0,q10z1,q11z2x0,q12z0]
            .linarith only[hf,hp,dt,bn,iv,en,so,cn,K5,q0z0,q4z0,q6z0,q9z0,q10z1,q11z2x0,q12z1]
           .linarith only[hf,hp,dt,bn,iv,en,so,cn,K2,b1,ABM,q0z0,q2z1,q3z0,q4z0,q6z0,q10z1,q11z3x0]
         .rcases gp with q10z0|⟨q10z1x0,q10z1x1,q10z1x2,q10z1x3⟩|⟨q10z2x0,q10z2x1,q10z2x2,q10z2x3⟩|⟨q10z3x0,q10z3x1,q10z3x2⟩
          .linarith only[hf,hp,dt,ii,bn,en,rn,so,cn,q0z0,q1z1x0,q4z0,q6z0,q9z1,q10z0]
          .linarith only[hf,hp,dt,ii,bn,en,rn,so,cn,q0z0,q1z1x0,q4z0,q6z0,q9z1,q10z1x0]
          .rcases q10z2x3 with q11z0|q11z1
           .linarith only[hf,hp,dt,ii,bn,en,rn,so,cn,q0z0,q1z1x0,q2z1,q4z0,q6z0,q8z0,q9z1,q11z0]
           .linarith only[hf,hp,dt,ii,bn,en,rn,so,cn,q0z0,q1z1x0,q4z0,q6z0,q8z0,q9z1,q11z1]
          .linarith only[hf,hp,dt,ii,bn,en,rn,so,cn,q0z0,q1z1x0,q2z1,q4z0,q6z0,q9z1,q10z3x0]
        .linarith only[hf,K5,q7z0,q8z1]
       .linarith only[hf,hp,dt,ii,bn,en,rn,so,cn,c1,q0z0,q1z1x0,q4z0,q6z0,q7z1]
      .rcases UM D (1) with q7z0|q7z1
       .rcases UM N (0) with q8z0|q8z1
        .rcases UM Lq (-1) with q9z0|q9z1
         .rcases gp with q10z0|⟨q10z1x0,q10z1x1,q10z1x2,q10z1x3⟩|⟨q10z2x0,q10z2x1,q10z2x2,q10z2x3⟩|⟨q10z3x0,q10z3x1,q10z3x2⟩
          .linarith only[hf,hp,dt,ii,bn,iv,en,kn,so,cn,K2,b1,ABM,q0z0,q4z0,q9z0,q10z0]
          .rcases gl with q11z0|q11z1
           .linarith only[hf,hp,dt,ii,bn,iv,en,kn,so,cn,K2,b1,ABM,q0z0,q4z0,q9z0,q11z0]
           .linarith only[hf,hp,dt,ii,iv,en,kn,cn,b1,ABM,q0z0,q4z0,q6z1x1,q10z1x0,q11z1]
          .linarith only[hf,K2,q9z0,q10z2x0]
          .linarith only[hf,hp,dt,ii,bn,iv,en,so,cn,gn,K2,b1,ABM,q0z0,q2z1,q4z0,q9z0,q10z3x0]
         .rcases UM B (-1) with q10z0|q10z1
          .linarith only[hf,b1,q9z1,q10z0]
          .rcases gl with q11z0|q11z1
           .linarith only[hf,hp,dt,ii,iv,en,cn,K2,ABM,q0z0,q4z0,q6z1x0,q6z1x1,q9z1,q10z1,q11z0]
           .rcases gp with q12z0|⟨q12z1x0,q12z1x1,q12z1x2,q12z1x3⟩|⟨q12z2x0,q12z2x1,q12z2x2,q12z2x3⟩|⟨q12z3x0,q12z3x1,q12z3x2⟩
            .linarith only[hf,q11z1,q12z0]
            .linarith only[hf,hp,dt,ii,iv,en,cn,K2,ABM,q0z0,q4z0,q6z1x1,q9z1,q10z1,q11z1,q12z1x0]
            .rcases q12z2x3 with q13z0|q13z1
             .linarith only[hf,hp,dt,ii,iv,en,cn,K2,q0z0,q2z1,q4z0,q6z1x1,q8z0,q9z1,q11z1,q12z2x1,q13z0]
             .linarith only[hf,hp,dt,ii,iv,en,cn,K2,q0z0,q4z0,q6z1x1,q8z0,q9z1,q11z1,q12z2x1,q13z1]
            .linarith only[hf,hp,dt,ii,iv,en,cn,K2,ABM,q0z0,q2z1,q4z0,q6z1x1,q9z1,q10z1,q11z1,q12z3x0]
        .linarith only[hf,K5,q7z0,q8z1]
       .linarith only[hf,hp,dt,ii,bn,iv,en,so,cn,c1,q0z0,q4z0,q6z1x0,q6z1x1,q7z1]
     .linarith only[hf,a0,q2z1,q4z1]
    .linarith only[hf,hp,dt,ii,bn,iv,en,cn,a0,c1,K2,b1,s0,ABM,K3,q0z0,q1z1x0,q2z1,q3z1]
 .rcases UM B (-1) with q1z0|q1z1
  .linarith only[hf,K2,b1,q0z1x1,q0z1x2,q0z1x3,q1z0]
  .linarith only[hf,hp,dt,bp,ii,en,rn,cn,K2,ABM,q0z1x0,q0z1x1,q0z1x2,q0z1x3,q0z1x5,q0z1x6,q1z1]
theorem OXg {i b v k r e w a g c D db ds H:ℤ}
 (h:EHn i b v k r e w a g c D db ds H)
 (m:Fll i b v k r e w a g ds):
  0<=513200406377687587941652037*i-835041973176773561224145610*v+272227257742983454238377050*k+145293728845403326373695755*r-315974163470322678320327769*e-196067140404435377519568273*w+37626839078064824578945899*(a-a%2)+59953511532943650400379748*c-56893478208306450648877338*g+455147825666451605191018704*D+1632017773139839867467952*H-382284398877998811484207424*ds+344508955031346716172678895*(if 0<g then e else 0):=by
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=h
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 obtain ⟨src,pos⟩:=m
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 let N:=D/2
 have K5:2*N<=D:=by clear * - ii; dsimp only[N];omega
 have K9:D<=2*N+1:=by clear * - ii; dsimp only[N];omega
 let A:=a/2
 let G:=g/16
 let C:=c/32
 let Lq:=(k-r+w)/8
 let B:=Lq/2
 let R:=(r-e)/2
 let S:=ds/2
 let Zh:=if 0<g then e else 0
 have eqA:a-a%2=2*A:=by clear * - ii; dsimp only[A];omega
 have a0:2*A<=a:=by clear * - ii; dsimp only[A];omega
 have a1:a<=2*A+1:=by clear * - ii; dsimp only[A];omega
 have eqG:g=16*G:=by clear * - gd;dsimp only[G];omega
 have K4:c=32*C:=by clear * - hc gd G;dsimp only[C,G];omega
 have c0:c<=g:=by clear * - hc;clear * - hc;omega
 have c1:g<=c+16:=by clear * - hc;clear * - hc;omega
 have K2:k-r+w=8*Lq:=by clear * - km;dsimp only[Lq];omega
 have b0:2*B<=Lq:=by clear * - ii; dsimp only[B];omega
 have b1:Lq<=2*B+1:=by clear * - ii; dsimp only[B];omega
 have sL:r-e=2*R:=by clear * - er;dsimp only[R];omega
 have s0:2*S<=ds:=by clear * - ii; dsimp only[S];omega
 have s1:ds<=2*S+1:=by clear * - ii; dsimp only[S];omega
 have ABM:2*B-Lq<=D:=by
  clear * - loU zd ord
  dsimp only[B,Lq]
  omega
 have af:5*ds-2*S<=a:=by
  clear * - pos an
  by_cases dp:0<ds
  .have ht:=(pos dp).2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have det:3*ds-2*S<=k+i:=by
  clear * - pos kn
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have K3:4*v-3*i+b<=2*k-w-4*ds+2*S:=by
  clear * - pos so
  by_cases dp:0<ds
  .have ht:=(pos dp).2.2.2.1;dsimp only[S];omega
  .dsimp only[S];omega
 have L5:ds=0\/v=0:=by
  clear * - pos d0
  by_cases dp:0<ds
  .exact Or.inr (pos dp).1
  .exact Or.inl (by omega)
 have A2d:ds=0\/g=0\/e=i:=by
  clear * - pos gn d0
  by_cases dp:0<ds
  .by_cases gp:0<g
   .exact Or.inr (Or.inr ((pos dp).2.2.2.2.1 gp))
   .exact Or.inr (Or.inl (by omega))
  .exact Or.inl (by omega)
 have sh:ds=0\/w<=r+i\/2*g-i<=r\/w<=2*r-7*ds+4*S+i:=by
  clear * - pos d0
  by_cases dp:0<ds
  .have t:=(pos dp).2.2.2.2.2;dsimp only[S];omega
  .exact Or.inl (by omega)
 have K7:g=0\/i=0\/e=1:=by clear * - src ii iv vn gn;omega
 have K8:v=0\/a=1:=OF av vn iv ii
 have high:w<=r+i\/(w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=cs.imp_right (fun d=>⟨d.1,d.2.1,d.2.2.1⟩)
 have gl:g=0\/16<=g:=by clear * - gn gd;clear * - gn gd;omega
 have size:g=0\/(g=16\/(32<=g/\2*g<=3*c)):=by
  clear * - gn gd hc
  omega
 have vz:v=0\/g=0\/e=1:=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,ve,_⟩
  .omega
  .omega
 have zlo:0<=Zh:=by clear * - en;dsimp only[Zh];split<;>omega
 have K6:Zh<=e:=by clear * - en;dsimp only[Zh];split<;>omega
 have Kj:(g=0/\Zh=0)\/(16<=g/\Zh=e):=by clear * - gl;dsimp only[Zh];split<;>omega
 have zz:g>=16\/(w<=r+i/\(0<=w\/ -w<=k)/\(v=0\/(2<=r/\w<=0/\(0<=w\/1-w<=k)))/\(-Lq<=D\/Lq<=D)):=by
  clear * - parts ii iv vn K2 gl
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,_⟩
  .refine .inr ⟨hw,by omega,?_,by omega⟩
   rcases eq_or_ne v 1 with hv|hv
   .obtain ⟨vr,vl,vn⟩:=three hv;omega
   .omega
  .omega
 have gp:g=0\/(g<=r/\(2*g<=w+r\/2*g-i<=r)/\(5*g<=4*r\/2*g<=w+r)/\w<=2*r+i)\/
   (k=r-w/\0<=D/\(v=0\/2<=r)/\(a+2*g-w-r<=16*N+8\/2*g-r-i<=32*N+16))\/
   (w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=by
  clear * - parts ii iv vn
  rcases parts with ⟨gz,_⟩|⟨_,_,_,⟨q,s,t,_,u⟩|⟨q,nd,vr,_,hn,alt⟩|⟨q,s,t,_⟩⟩
  .exact .inl gz
  .exact .inr (.inl ⟨q,by omega,t,u⟩)
  .dsimp only[N];exact .inr (.inr (.inl ⟨q,by omega,by omega,by omega⟩))
  .exact .inr (.inr (.inr ⟨q,s,t⟩))
 have ax1:1 <= i \/ k<=13\/15<=k\/r<=10\/12<=r\/w<=20\/22<=w\/1<=a\/g<=15\/17<=g\/40<=H:=by clear * - ii an one;omega
 have ax2:1 <= i \/ k<=13\/15<=k\/r<=11\/13<=r\/w<=21\/23<=w\/a<=1\/3<=a\/g<=15\/17<=g\/30<=H:=by clear * - ii two;omega
 rw[eqA] at dt ⊢
 change 0<=513200406377687587941652037*i-835041973176773561224145610*v+272227257742983454238377050*k+145293728845403326373695755*r-315974163470322678320327769*e-196067140404435377519568273*w+37626839078064824578945899*(2*A)+59953511532943650400379748*c-56893478208306450648877338*g+455147825666451605191018704*D+1632017773139839867467952*H-382284398877998811484207424*ds+344508955031346716172678895*(Zh)
 by_contra! hn
 have hf:513200406377687587941652037*i-835041973176773561224145610*v+272227257742983454238377050*k+145293728845403326373695755*r-315974163470322678320327769*e-196067140404435377519568273*w+37626839078064824578945899*(2*A)+59953511532943650400379748*c-56893478208306450648877338*g+455147825666451605191018704*D+1632017773139839867467952*H-382284398877998811484207424*ds+344508955031346716172678895*(Zh)<= -1:=OC hn
 rcases gl with q0z0|q0z1
 .rcases zz with q1z0|⟨q1z1x0,q1z1x1,q1z1x2,q1z1x3⟩
  .linarith only[hf,q0z0,q1z0]
  .rcases K8 with q3z0|q3z1
   .rcases UM Lq (0) with q4z0|q4z1
    .rcases UM B (-1) with q5z0|q5z1
     .linarith only[hf,hp,dt,ii,bn,eu,kn,so,cn,K2,b1,s0,ABM,det,zlo,q0z0,q3z0,q5z0]
     .rcases UM R (-1) with q6z0|q6z1
      .linarith only[hf,eu,rn,sL,q6z0]
      .rcases UM e (0) with q7z0|q7z1
       .linarith only[hf,hp,dt,ii,bn,rn,so,cn,K2,s0,ABM,det,zlo,q0z0,q3z0,q4z0,q5z1,q7z0]
       .rcases UM w (0) with q9z0|q9z1
        .rcases UM S (0) with q10z0|q10z1
         .linarith only[hf,hp,dt,ii,cn,K2,b0,sL,ABM,det,zlo,q0z0,q3z0,q5z1,q6z1,q7z1,q9z0,q10z0]
         .linarith only[hf,hp,dt,ii,eu,cn,K2,s0,ABM,det,zlo,q0z0,q3z0,q4z0,q5z1,q9z0,q10z1]
        .rcases UM i (0) with q10z0|q10z1
         .rcases UM R (0) with q11z0|q11z1
          .linarith only[hf,bn,vn,eu,so,K2,sL,q4z0,q9z1,q10z0,q11z0]
          .linarith only[hf,hp,dt,ii,bn,eu,so,cn,K2,sL,s0,ABM,K3,zlo,q0z0,q3z0,q4z0,q5z1,q11z1]
         .rcases UM k (-1) with q11z0|q11z1
          .linarith only[hf,bn,vn,iv,so,K2,b0,sL,q5z1,q6z1,q7z1,q11z0]
          .linarith only[hf,hp,dt,bn,eu,cn,K2,s0,ABM,det,K3,zlo,q0z0,q3z0,q4z0,q5z1,q10z1,q11z1]
    .linarith only[hf,hp,dt,ii,bn,eu,rn,cn,K2,b1,s0,ABM,K3,zlo,q0z0,q1z1x0,q3z0,q4z1]
   .rcases UM A (0) with q4z0|q4z1
    .rcases q1z1x2 with q5z0|⟨q5z1x0,q5z1x1,q5z1x2⟩
     .rcases UM Lq (0) with q6z0|q6z1
      .rcases UM B (-1) with q7z0|q7z1
       .linarith only[hf,hp,dt,ii,bn,eu,kn,cn,K2,b1,s0,ABM,K3,zlo,q0z0,q4z0,q5z0,q7z0]
       .rcases UM R (-1) with q8z0|q8z1
        .linarith only[hf,eu,rn,sL,q8z0]
        .rcases UM e (0) with q9z0|q9z1
         .linarith only[hf,hp,dt,ii,bn,rn,so,cn,K2,ABM,zlo,q0z0,q4z0,q5z0,q6z0,q7z1,q9z0]
         .rcases UM R (0) with q10z0|q10z1
          .rcases UM w (0) with q11z0|q11z1
           .linarith only[hf,hp,dt,ii,cn,K2,b0,sL,ABM,zlo,q0z0,q4z0,q5z0,q7z1,q8z1,q9z1,q11z0]
           .rcases UM i (0) with q12z0|q12z1
            .linarith only[hf,bn,vn,eu,so,K2,sL,q6z0,q10z0,q11z1,q12z0]
            .rcases UM w (1) with q13z0|q13z1
             .linarith only[hf,hp,dt,cn,K2,b0,sL,ABM,zlo,q0z0,q4z0,q5z0,q7z1,q8z1,q9z1,q12z1,q13z0]
             .linarith only[hf,bn,vn,iv,eu,so,K2,sL,q6z0,q10z0,q13z1]
          .linarith only[hf,hp,dt,ii,bn,eu,so,cn,K2,sL,ABM,zlo,q0z0,q4z0,q5z0,q6z0,q7z1,q10z1]
      .linarith only[hf,hp,dt,ii,bn,eu,so,cn,K2,b1,ABM,zlo,q0z0,q1z1x0,q4z0,q5z0,q6z1]
     .rcases UM Lq (-1) with q7z0|q7z1
      .rcases q1z1x1 with q8z0|q8z1
       .linarith only[hf,hp,dt,bn,vn,iv,eu,so,cn,K2,b1,ABM,zlo,q0z0,q4z0,q7z0,q8z0]
       .linarith only[hf,hp,dt,ii,bn,iv,eu,so,cn,a0,K2,b1,ABM,zlo,q0z0,q3z1,q7z0,q8z1]
      .rcases UM B (-1) with q8z0|q8z1
       .linarith only[hf,b1,q7z1,q8z0]
       .rcases UM R (0) with q9z0|q9z1
        .linarith only[hf,eu,sL,q5z1x0,q9z0]
        .linarith only[hf,hp,dt,ii,iv,cn,K2,sL,ABM,zlo,q0z0,q4z0,q5z1x0,q5z1x1,q7z1,q8z1,q9z1]
    .linarith only[hf,a0,q3z1,q4z1]
 .rcases Kj with ⟨q1z0x0,q1z0x1⟩|⟨q1z1x0,q1z1x1⟩
  .linarith only[hf,q0z1,q1z0x0]
  .rcases A2d with q2z0|q2z1|q2z2
   .rcases high with q3z0|⟨q3z1x0,q3z1x1,q3z1x2⟩
    .rcases UM Lq (1) with q4z0|q4z1
     .rcases UM R (8) with q5z0|q5z1
      .rcases UM k (9) with q6z0|q6z1
       .rcases K8 with q7z0|q7z1
        .rcases gp with q8z0|⟨q8z1x0,q8z1x1,q8z1x2,q8z1x3⟩|⟨q8z2x0,q8z2x1,q8z2x2,q8z2x3⟩|⟨q8z3x0,q8z3x1,q8z3x2⟩
         .linarith only[hf,q0z1,q1z1x0,q8z0]
         .linarith only[hf,hp,dt,ii,bn,so,c1,b1,ABM,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z0,q7z0,q8z1x0]
         .rcases q8z2x3 with q9z0|q9z1
          .linarith only[hf,hp,dt,bn,iv,so,an,K5,c1,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z0,q7z0,q8z2x0,q9z0]
          .rcases UM N (0) with q10z0|q10z1
           .linarith only[hf,hp,dt,bn,iv,so,K5,c1,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q7z0,q8z2x0,q9z1,q10z0]
           .linarith only[hf,hp,dt,ii,bn,rn,so,K5,c1,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q7z0,q8z2x0,q10z1]
         .linarith only[hf,hp,dt,bn,so,an,c1,K2,b1,ABM,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z0,q4z0,q7z0,q8z3x0]
        .rcases UM w (16) with q8z0|q8z1
         .rcases vz with q9z0|q9z1|q9z2
          .rcases gp with q10z0|⟨q10z1x0,q10z1x1,q10z1x2,q10z1x3⟩|⟨q10z2x0,q10z2x1,q10z2x2,q10z2x3⟩|⟨q10z3x0,q10z3x1,q10z3x2⟩
           .linarith only[hf,q0z1,q1z1x0,q10z0]
           .linarith only[hf,hp,dt,ii,bn,so,c1,b1,ABM,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z0,q9z0,q10z1x0]
           .rcases q10z2x3 with q11z0|q11z1
            .linarith only[hf,hp,dt,bn,iv,so,K5,c1,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z0,q7z1,q9z0,q10z2x0,q11z0]
            .rcases UM N (0) with q12z0|q12z1
             .linarith only[hf,hp,dt,bn,iv,so,K5,c1,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q9z0,q10z2x0,q11z1,q12z0]
             .linarith only[hf,hp,dt,ii,bn,rn,so,K5,c1,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q9z0,q10z2x0,q12z1]
           .linarith only[hf,hp,dt,ii,bn,so,c1,b1,ABM,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q7z1,q8z0,q9z0,q10z3x0]
          .linarith only[hf,q0z1,q1z1x0,q9z1]
          .rcases UM v (0) with q10z0|q10z1
           .rcases gp with q11z0|⟨q11z1x0,q11z1x1,q11z1x2,q11z1x3⟩|⟨q11z2x0,q11z2x1,q11z2x2,q11z2x3⟩|⟨q11z3x0,q11z3x1,q11z3x2⟩
            .linarith only[hf,q0z1,q1z1x0,q11z0]
            .linarith only[hf,hp,dt,ii,bn,so,c1,b1,ABM,q0z1,q1z1x0,q1z1x1,q2z0,q3z0,q9z2,q10z0,q11z1x0]
            .rcases q11z2x3 with q12z0|q12z1
             .linarith only[hf,hp,dt,bn,iv,rn,so,K5,c1,q0z1,q1z1x0,q1z1x1,q2z0,q7z1,q9z2,q10z0,q11z2x0,q12z0]
             .rcases UM N (0) with q13z0|q13z1
              .linarith only[hf,hp,dt,bn,iv,so,K5,c1,q0z1,q1z1x0,q1z1x1,q2z0,q9z2,q10z0,q11z2x0,q12z1,q13z0]
              .linarith only[hf,hp,dt,ii,bn,rn,so,K5,c1,q0z1,q1z1x0,q1z1x1,q2z0,q9z2,q10z0,q11z2x0,q13z1]
            .linarith only[hf,hp,dt,ii,bn,so,c1,b1,ABM,q0z1,q1z1x0,q1z1x1,q2z0,q7z1,q8z0,q9z2,q10z0,q11z3x0]
           .rcases UM R (7) with q11z0|q11z1
            .rcases gp with q12z0|⟨q12z1x0,q12z1x1,q12z1x2,q12z1x3⟩|⟨q12z2x0,q12z2x1,q12z2x2,q12z2x3⟩|⟨q12z3x0,q12z3x1,q12z3x2⟩
             .linarith only[hf,q0z1,q1z1x0,q12z0]
             .linarith only[hf,eu,sL,q0z1,q1z1x0,q11z0,q12z1x0]
             .rcases q12z2x3 with q13z0|q13z1
              .linarith only[hf,hp,dt,ii,bn,iv,rn,so,K5,c1,q0z1,q1z1x0,q1z1x1,q2z0,q7z1,q9z2,q12z2x0,q13z0]
              .rcases q12z2x2 with q14z0|q14z1
               .linarith only[hf,q10z1,q14z0]
               .rcases UM N (0) with q15z0|q15z1
                .linarith only[hf,hp,dt,ii,bn,iv,so,c1,q0z1,q1z1x0,q1z1x1,q2z0,q9z2,q12z2x0,q12z2x1,q13z1,q15z0]
                .linarith only[hf,hp,dt,ii,bn,iv,so,K5,c1,q0z1,q1z1x0,q1z1x1,q2z0,q9z2,q12z2x0,q14z1,q15z1]
             .linarith only[hf,bn,iv,eu,so,sL,q0z1,q1z1x0,q5z0,q6z0,q7z1,q10z1,q12z3x0]
            .linarith only[hf,hp,dt,bn,iv,so,c1,b1,sL,ABM,q0z1,q1z1x0,q1z1x1,q2z0,q6z0,q9z2,q10z1,q11z1]
         .linarith only[hf,hp,dt,bn,vn,iv,so,c1,K2,b1,ABM,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q4z0,q8z1]
       .linarith only[hf,hp,dt,ii,bn,iv,so,c1,K2,b1,ABM,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q4z0,q6z1]
      .linarith only[hf,hp,dt,ii,bn,iv,so,c1,K2,b1,sL,ABM,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q4z0,q5z1]
     .linarith only[hf,hp,dt,ii,bn,iv,so,c1,K2,b1,ABM,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z0,q4z1]
    .rcases UM B (0) with q4z0|q4z1
     .rcases UM k (9) with q6z0|q6z1
      .rcases UM v (0) with q7z0|q7z1
       .rcases K7 with q8z0|q8z1|q8z2
        .linarith only[hf,q0z1,q1z1x0,q8z0]
        .linarith only[hf,hp,dt,bn,so,an,c1,K2,b1,ABM,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z0,q7z0,q8z1]
        .linarith only[hf,hp,dt,bn,iv,so,an,c1,K2,b1,ABM,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z0,q7z0,q8z2]
       .linarith only[hf,hp,dt,bn,iv,so,an,c1,b1,ABM,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q6z0,q7z1]
      .linarith only[hf,hp,dt,ii,bn,iv,so,c1,K2,b1,ABM,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q4z0,q6z1]
     .rcases UM Lq (2) with q5z0|q5z1
      .rcases UM r (12) with q6z0|q6z1
       .linarith only[hf,bn,vn,iv,so,an,K2,q0z1,q1z1x0,q3z1x0,q5z0,q6z0]
       .rcases UM w (18) with q8z0|q8z1
        .linarith only[hf,hp,dt,ii,iv,an,c1,K2,b0,ABM,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q8z0]
        .rcases vz with q9z0|q9z1|q9z2
         .rcases UM k (10) with q10z0|q10z1
          .rcases UM A (0) with q11z0|q11z1
           .rcases UM R (6) with q12z0|q12z1
            .rcases UM w (19) with q13z0|q13z1
             .linarith only[hf,hp,dt,ii,an,cn,K2,b0,sL,ABM,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q6z1,q9z0,q12z0,q13z0]
             .rcases size with q14z0|q14z1
              .linarith only[hf,q0z1,q1z1x0,q14z0]
              .rcases q14z1 with q15z0|⟨q15z1x0,q15z1x1⟩
               .rcases UM i (0) with q16z0|q16z1
                .linarith only[hf,bn,vn,eu,so,K2,sL,q5z0,q12z0,q13z1,q16z0]
                .linarith only[hf,hp,a1,c1,K2,b0,sL,ABM,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q6z1,q9z0,q11z0,q12z0,q15z0,q16z1]
               .linarith only[hf,bn,vn,iv,eu,so,an,sL,q3z1x0,q10z0,q12z0,q15z1x0]
            .rcases UM G (1) with q13z0|q13z1
             .linarith only[hf,hp,ii,a1,eqG,c1,K2,b0,sL,ABM,zlo,K6,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q9z0,q11z0,q12z1,q13z0]
             .linarith only[hf,hp,dt,bn,vn,iv,so,an,eqG,c1,ABM,zlo,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q10z0,q13z1]
           .rcases K7 with q12z0|q12z1|q12z2
            .linarith only[hf,q0z1,q1z1x0,q12z0]
            .linarith only[hf,hp,bn,so,a0,c1,K2,ABM,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q9z0,q11z1,q12z1]
            .linarith only[hf,hp,bn,iv,so,a0,c1,K2,ABM,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q9z0,q11z1,q12z2]
          .linarith only[hf,hp,dt,ii,bn,so,c1,K2,ABM,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q4z1,q5z0,q9z0,q10z1]
         .linarith only[hf,q0z1,q1z1x0,q9z1]
         .rcases UM v (0) with q10z0|q10z1
          .rcases UM A (0) with q11z0|q11z1
           .rcases UM w (19) with q13z0|q13z1
            .linarith only[hf,hp,dt,ii,an,cn,K2,b0,ABM,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q6z1,q9z2,q10z0,q13z0]
            .rcases size with q14z0|q14z1
             .linarith only[hf,q0z1,q1z1x0,q14z0]
             .rcases q14z1 with q15z0|⟨q15z1x0,q15z1x1⟩
              .rcases UM i (0) with q16z0|q16z1
               .linarith only[hf,bn,vn,so,a1,K2,q3z1x0,q5z0,q11z0,q13z1,q15z0,q16z0]
               .linarith only[hf,hp,a1,c1,K2,b0,ABM,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q6z1,q9z2,q10z0,q11z0,q15z0,q16z1]
              .linarith only[hf,hp,dt,bn,so,an,c1,K2,ABM,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q6z1,q9z2,q10z0,q15z1x0]
           .linarith only[hf,hp,bn,iv,so,cn,a0,K2,ABM,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q9z2,q10z0,q11z1]
          .rcases K8 with q11z0|q11z1
           .linarith only[hf,q10z1,q11z0]
           .rcases UM G (1) with q12z0|q12z1
            .linarith only[hf,bn,iv,so,eqG,K2,q3z1x0,q5z0,q8z1,q10z1,q11z1,q12z0]
            .linarith only[hf,hp,dt,ii,bn,iv,so,eqG,c1,K2,ABM,q1z1x1,q2z0,q3z1x0,q4z1,q5z0,q9z2,q11z1,q12z1]
      .rcases UM G (2) with q7z0|q7z1
       .rcases UM Lq (5) with q8z0|q8z1
        .rcases UM C (0) with q9z0|q9z1
         .rcases UM R (5) with q10z0|q10z1
          .rcases UM e (0) with q11z0|q11z1
           .linarith only[hf,vn,iv,an,sL,q0z1,q1z1x0,q3z1x0,q3z1x1,q10z0,q11z0]
           .rcases UM R (4) with q12z0|q12z1
            .linarith only[hf,vn,iv,eu,an,sL,q0z1,q1z1x0,q3z1x0,q3z1x1,q12z0]
            .rcases UM B (1) with q13z0|q13z1
             .rcases UM v (0) with q14z0|q14z1
              .rcases UM D (-1) with q15z0|q15z1
               .rcases UM w (21) with q18z0|q18z1
                .rcases ax1 with q19z0|q19z1|q19z2|q19z3|q19z4|q19z5|q19z6|q19z7|q19z8|q19z9|q19z10
                 .linarith only[hf,hp,dt,an,cn,K2,sL,ABM,q1z1x1,q2z0,q3z1x0,q4z1,q11z1,q12z1,q14z0,q15z0,q18z0,q19z0]
                 .linarith only[hf,K2,sL,ABM,q4z1,q11z1,q12z1,q15z0,q18z0,q19z1]
                 .linarith only[hf,eu,an,K2,b1,sL,q0z1,q1z1x0,q3z1x0,q10z0,q13z0,q19z2]
                 .linarith only[hf,sL,q11z1,q12z1,q19z3]
                 .linarith only[hf,eu,sL,q10z0,q19z4]
                 .linarith only[hf,eu,an,sL,q0z1,q1z1x0,q3z1x0,q10z0,q19z5]
                 .linarith only[hf,q18z0,q19z6]
                 .linarith only[hf,eu,sL,q0z1,q1z1x0,q3z1x0,q10z0,q18z0,q19z7]
                 .linarith only[hf,q0z1,q1z1x0,q19z8]
                 .linarith only[hf,eu,an,sL,q3z1x0,q10z0,q18z0,q19z9]
                 .linarith only[hf,dt,ii,an,cn,K2,sL,ABM,q1z1x1,q2z0,q3z1x0,q4z1,q11z1,q12z1,q14z0,q15z0,q18z0,q19z10]
                .rcases UM i (0) with q19z0|q19z1
                 .linarith only[hf,eu,K4,c1,sL,q3z1x2,q9z0,q10z0,q18z1,q19z0]
                 .rcases UM A (0) with q20z0|q20z1
                  .linarith only[hf,hp,a1,K4,c1,K2,sL,ABM,q1z1x1,q2z0,q3z1x0,q4z1,q9z0,q11z1,q12z1,q14z0,q15z0,q19z1,q20z0]
                  .linarith only[hf,vn,iv,eu,a0,sL,q0z1,q1z1x0,q3z1x0,q3z1x2,q10z0,q20z1]
               .linarith only[hf,hp,dt,ii,K4,c1,K2,sL,q1z1x1,q2z0,q3z1x2,q5z1,q9z0,q11z1,q12z1,q14z0,q15z1]
              .linarith only[hf,iv,eu,an,sL,q0z1,q1z1x0,q3z1x0,q3z1x1,q10z0,q14z1]
             .linarith only[hf,hp,dt,ii,vn,eu,c1,K2,b0,sL,ABM,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x1,q10z0,q13z1]
          .rcases UM B (1) with q11z0|q11z1
           .rcases vz with q13z0|q13z1|q13z2
            .rcases UM k (14) with q14z0|q14z1
             .rcases UM A (0) with q15z0|q15z1
              .linarith only[hf,a1,K4,c1,K2,sL,zlo,K6,q3z1x0,q5z1,q9z0,q10z1,q14z0,q15z0]
              .rcases UM D (-1) with q16z0|q16z1
               .rcases UM w (22) with q19z0|q19z1
                .rcases ax2 with q20z0|q20z1|q20z2|q20z3|q20z4|q20z5|q20z6|q20z7|q20z8|q20z9|q20z10|q20z11
                 .linarith only[hf,hp,cn,a0,K2,ABM,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z1,q13z0,q15z1,q16z0,q19z0,q20z0]
                 .linarith only[hf,a0,K2,ABM,q0z1,q1z1x0,q3z1x0,q4z1,q15z1,q16z0,q19z0,q20z1]
                 .linarith only[hf,q14z0,q20z2]
                 .linarith only[hf,a0,q0z1,q1z1x0,q3z1x0,q15z1,q19z0,q20z3]
                 .linarith only[hf,K2,ABM,q4z1,q14z0,q16z0,q19z0,q20z4]
                 .linarith only[hf,a0,K2,q0z1,q1z1x0,q3z1x0,q5z1,q14z0,q15z1,q20z5]
                 .linarith only[hf,q19z0,q20z6]
                 .linarith only[hf,a0,q15z1,q20z7]
                 .linarith only[hf,K2,q0z1,q1z1x0,q3z1x0,q5z1,q14z0,q19z0,q20z8]
                 .linarith only[hf,q0z1,q1z1x0,q20z9]
                 .linarith only[hf,a0,K2,q3z1x0,q5z1,q14z0,q15z1,q19z0,q20z10]
                 .linarith only[hf,ii,cn,a0,K2,ABM,zlo,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z1,q5z1,q13z0,q15z1,q19z0,q20z11]
                .rcases UM A (1) with q20z0|q20z1
                 .rcases K7 with q21z0|q21z1|q21z2
                  .linarith only[hf,q0z1,q1z1x0,q21z0]
                  .linarith only[hf,a1,K4,c1,zlo,K6,q3z1x0,q3z1x2,q9z0,q19z1,q20z0,q21z1]
                  .linarith only[hf,a1,K4,c1,sL,q3z1x0,q9z0,q10z1,q19z1,q20z0,q21z2]
                 .rcases UM R (6) with q21z0|q21z1
                  .rcases UM w (23) with q22z0|q22z1
                   .linarith only[hf,hp,ii,a0,c1,K2,sL,ABM,q0z1,q1z1x0,q1z1x1,q2z0,q3z1x0,q4z1,q13z0,q16z0,q20z1,q21z0,q22z0]
                   .rcases UM i (0) with q23z0|q23z1
                    .linarith only[hf,eu,K4,c1,sL,q3z1x2,q9z0,q21z0,q22z1,q23z0]
                    .rcases UM k (12) with q24z0|q24z1
                     .linarith only[hf,vn,iv,K4,c1,K2,sL,ABM,q3z1x2,q4z1,q9z0,q16z0,q21z0,q22z1,q24z0]
                     .linarith only[hf,hp,eu,c1,K2,b1,sL,ABM,q0z1,q1z1x0,q1z1x1,q2z0,q11z0,q13z0,q20z1,q21z0,q23z1,q24z1]
                  .rcases UM e (0) with q22z0|q22z1
                   .rcases UM A (2) with q23z0|q23z1
                    .linarith only[hf,a1,K4,c1,K2,sL,ABM,zlo,K6,q3z1x0,q4z1,q9z0,q14z0,q16z0,q21z1,q23z0]
                    .rcases UM R (7) with q24z0|q24z1
                     .rcases UM w (24) with q25z0|q25z1
                      .linarith only[hf,hp,ii,en,c1,K2,sL,ABM,q0z1,q1z1x0,q1z1x1,q2z0,q4z1,q13z0,q16z0,q21z1,q23z1,q25z0]
                      .rcases K7 with q26z0|q26z1|q26z2
                       .linarith only[hf,q0z1,q1z1x0,q26z0]
                       .linarith only[hf,K4,c1,sL,q3z1x2,q9z0,q22z0,q24z0,q25z1,q26z1]
                       .linarith only[hf,q22z0,q26z2]
                     .linarith only[hf,hp,ii,en,a1,K4,c1,K2,sL,ABM,q1z1x1,q2z0,q3z1x0,q3z1x2,q4z1,q9z0,q13z0,q16z0,q24z1]
                   .linarith only[hf,hp,K4,c1,K2,sL,ABM,q1z1x1,q2z0,q3z1x2,q4z1,q9z0,q13z0,q14z0,q16z0,q20z1,q21z1,q22z1]
               .linarith only[hf,hp,ii,a0,K4,c1,K2,zlo,q1z1x1,q2z0,q3z1x0,q3z1x2,q5z1,q9z0,q13z0,q15z1,q16z1]
             .linarith only[hf,hp,ii,rn,a1,K4,c1,K2,b1,ABM,zlo,q1z1x1,q2z0,q3z1x0,q9z0,q11z0,q13z0,q14z1]
            .linarith only[hf,q0z1,q1z1x0,q13z1]
            .rcases K8 with q14z0|q14z1
             .rcases UM A (1) with q15z0|q15z1
              .linarith only[hf,hp,ii,a1,K4,c1,K2,sL,ABM,q1z1x1,q2z0,q3z1x0,q4z1,q5z1,q9z0,q10z1,q13z2,q14z0,q15z0]
              .rcases UM R (6) with q16z0|q16z1
               .rcases UM w (23) with q17z0|q17z1
                .linarith only[hf,hp,ii,cn,a0,K2,sL,ABM,q1z1x1,q2z0,q3z1x0,q4z1,q5z1,q10z1,q13z2,q14z0,q15z1,q17z0]
                .rcases UM i (0) with q18z0|q18z1
                 .linarith only[hf,eu,K4,c1,sL,q3z1x2,q9z0,q16z0,q17z1,q18z0]
                 .rcases UM A (2) with q19z0|q19z1
                  .linarith only[hf,hp,a1,K4,c1,K2,sL,ABM,q1z1x1,q2z0,q3z1x0,q4z1,q5z1,q9z0,q10z1,q13z2,q14z0,q18z1,q19z0]
                  .linarith only[hf,hp,a0,K4,c1,K2,sL,ABM,q1z1x1,q2z0,q3z1x0,q3z1x2,q4z1,q5z1,q9z0,q13z2,q14z0,q16z0,q19z1]
               .linarith only[hf,hp,ii,a1,K4,c1,K2,sL,ABM,q1z1x1,q2z0,q3z1x0,q3z1x2,q4z1,q5z1,q9z0,q13z2,q14z0,q16z1]
             .linarith only[hf,hp,dt,ii,iv,K4,c1,K2,sL,ABM,q1z1x1,q2z0,q3z1x0,q4z1,q5z1,q9z0,q10z1,q13z2,q14z1]
           .linarith only[hf,hp,ii,bn,vn,so,a1,K4,c1,K2,b0,ABM,zlo,q1z1x1,q2z0,q3z1x0,q3z1x1,q9z0,q11z1]
         .linarith only[hf,hp,dt,ii,bn,iv,so,an,K4,c0,K2,b1,ABM,zlo,q1z1x1,q2z0,q3z1x0,q8z0,q9z1]
        .linarith only[hf,hp,ii,iv,a1,eqG,c1,K2,b1,ABM,zlo,q1z1x1,q2z0,q3z1x0,q3z1x1,q3z1x2,q7z0,q8z1]
       .rcases UM B (3) with q8z0|q8z1
        .linarith only[hf,hp,dt,ii,bn,iv,so,an,eqG,c1,K2,b1,ABM,zlo,q1z1x1,q2z0,q3z1x0,q7z1,q8z0]
        .rcases UM Lq (8) with q9z0|q9z1
         .linarith only[hf,hp,dt,ii,bn,so,eqG,c1,K2,ABM,zlo,q1z1x1,q2z0,q3z1x1,q7z1,q8z1,q9z0]
         .rcases UM C (1) with q10z0|q10z1
          .linarith only[hf,hp,ii,bn,vn,so,a1,K4,c1,K2,b1,ABM,zlo,q1z1x1,q2z0,q3z1x0,q3z1x1,q9z1,q10z0]
          .linarith only[hf,hp,dt,ii,bn,iv,so,an,K4,c1,b1,ABM,zlo,q1z1x1,q2z0,q3z1x0,q3z1x1,q10z1]
   .linarith only[hf,q0z1,q1z1x0,q2z1]
   .rcases vz with q3z0|q3z1|q3z2
    .rcases high with q4z0|⟨q4z1x0,q4z1x1,q4z1x2⟩
     .rcases gp with q5z0|⟨q5z1x0,q5z1x1,q5z1x2,q5z1x3⟩|⟨q5z2x0,q5z2x1,q5z2x2,q5z2x3⟩|⟨q5z3x0,q5z3x1,q5z3x2⟩
      .linarith only[hf,q0z1,q1z1x0,q5z0]
      .linarith only[hf,hp,dt,d0,bn,cn,b1,s0,ABM,K3,zlo,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z0,q5z1x0]
      .rcases q5z2x3 with q6z0|q6z1
       .linarith only[hf,hp,dt,d0,bn,cn,K5,a0,s0,K3,zlo,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z0,q5z2x0,q6z0]
       .rcases UM N (0) with q7z0|q7z1
        .linarith only[hf,hp,dt,d0,bn,eu,cn,K5,s0,K3,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q5z2x0,q6z1,q7z0]
        .linarith only[hf,hp,dt,d0,bn,rn,cn,K5,c1,s0,K3,zlo,q1z1x1,q2z2,q3z0,q5z2x0,q7z1]
      .linarith only[hf,hp,dt,d0,bn,cn,a0,b1,s0,ABM,K3,zlo,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z0,q5z3x0]
     .rcases UM Lq (1) with q5z0|q5z1
      .linarith only[hf,hp,dt,d0,bn,an,cn,K2,b1,s0,ABM,K3,zlo,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z1x0,q5z0]
      .rcases UM B (0) with q6z0|q6z1
       .linarith only[hf,b1,q5z1,q6z0]
       .rcases UM r (10) with q7z0|q7z1
        .linarith only[hf,vn,eu,an,q0z1,q1z1x0,q2z2,q4z1x0,q4z1x1,q7z0]
        .rcases size with q8z0|q8z1
         .linarith only[hf,q0z1,q1z1x0,q8z0]
         .rcases q8z1 with q9z0|⟨q9z1x0,q9z1x1⟩
          .rcases UM Lq (2) with q10z0|q10z1
           .rcases UM r (12) with q11z0|q11z1
            .linarith only[hf,bn,vn,eu,so,an,K2,q0z1,q1z1x0,q2z2,q4z1x0,q10z0,q11z0]
            .rcases UM R (6) with q13z0|q13z1
             .rcases UM A (0) with q14z0|q14z1
              .linarith only[hf,hp,dt,a1,c1,K2,sL,ABM,q1z1x1,q2z2,q3z0,q4z1x0,q5z1,q6z1,q9z0,q10z0,q11z1,q13z0,q14z0]
              .linarith only[hf,bn,vn,eu,so,a0,K2,sL,q0z1,q1z1x0,q2z2,q4z1x0,q10z0,q13z0,q14z1]
             .rcases UM A (0) with q14z0|q14z1
              .linarith only[hf,hp,dt,a1,c1,K2,sL,ABM,zlo,K6,q2z2,q3z0,q4z1x0,q5z1,q6z1,q9z0,q10z0,q13z1,q14z0]
              .linarith only[hf,hp,bn,so,c1,K2,sL,s0,ABM,K3,zlo,K6,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q6z1,q10z0,q13z1,q14z1]
           .rcases sh with q11z0|q11z1|q11z2|q11z3
            .rcases UM Lq (3) with q12z0|q12z1
             .rcases UM A (0) with q13z0|q13z1
              .rcases UM R (5) with q14z0|q14z1
               .linarith only[hf,hp,a1,c1,K2,sL,ABM,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q7z1,q9z0,q10z1,q11z0,q13z0,q14z0]
               .linarith only[hf,hp,a1,c1,K2,sL,ABM,zlo,K6,q2z2,q3z0,q4z1x0,q6z1,q9z0,q10z1,q11z0,q13z0,q14z1]
              .rcases UM R (5) with q15z0|q15z1
               .linarith only[hf,eu,a0,sL,q0z1,q1z1x0,q2z2,q4z1x0,q4z1x2,q13z1,q15z0]
               .rcases UM H (29) with q16z0|q16z1
                .rcases UM R (6) with q17z0|q17z1
                 .rcases UM A (2) with q18z0|q18z1
                  .rcases K7 with q19z0|q19z1|q19z2
                   .linarith only[hf,q0z1,q1z1x0,q19z0]
                   .rcases ax2 with q20z0|q20z1|q20z2|q20z3|q20z4|q20z5|q20z6|q20z7|q20z8|q20z9|q20z10|q20z11
                    .linarith only[hf,q19z1,q20z0]
                    .linarith only[hf,K2,sL,q2z2,q4z1x2,q9z0,q10z1,q15z1,q19z1,q20z1]
                    .linarith only[hf,hp,ii,c1,K2,sL,ABM,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q6z1,q11z0,q12z0,q13z1,q17z0,q20z2]
                    .linarith only[hf,sL,zlo,K6,q15z1,q20z3]
                    .linarith only[hf,sL,q2z2,q17z0,q19z1,q20z4]
                    .linarith only[hf,hp,ii,c1,K2,sL,ABM,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q6z1,q10z1,q11z0,q13z1,q15z1,q20z5]
                    .linarith only[hf,sL,q2z2,q4z1x2,q9z0,q17z0,q19z1,q20z6]
                    .linarith only[hf,hp,ii,c1,K2,sL,ABM,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q9z0,q10z1,q11z0,q13z1,q15z1,q20z7]
                    .linarith only[hf,sL,q0z1,q1z1x0,q2z2,q4z1x0,q4z1x2,q17z0,q19z1,q20z8]
                    .linarith only[hf,q0z1,q1z1x0,q20z9]
                    .linarith only[hf,q9z0,q20z10]
                    .linarith only[hf,q16z0,q20z11]
                   .linarith only[hf,hp,a1,c1,K2,sL,ABM,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q9z0,q10z1,q11z0,q15z1,q18z0,q19z2]
                  .linarith only[hf,eu,a0,sL,q0z1,q1z1x0,q2z2,q4z1x0,q4z1x2,q17z0,q18z1]
                 .rcases K7 with q18z0|q18z1|q18z2
                  .linarith only[hf,q0z1,q1z1x0,q18z0]
                  .rcases UM A (2) with q19z0|q19z1
                   .linarith only[hf,hp,ii,a1,c1,K2,sL,ABM,zlo,K6,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q9z0,q10z1,q11z0,q17z1,q19z0]
                   .rcases UM R (7) with q20z0|q20z1
                    .rcases UM w (24) with q21z0|q21z1
                     .linarith only[hf,hp,ii,c1,K2,sL,ABM,zlo,K6,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q6z1,q10z1,q11z0,q17z1,q19z1,q21z0]
                     .linarith only[hf,sL,q2z2,q4z1x2,q9z0,q18z1,q20z0,q21z1]
                    .linarith only[hf,hp,ii,a1,c1,K2,sL,ABM,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q6z1,q9z0,q10z1,q11z0,q20z1]
                  .linarith only[hf,hp,a1,c1,K2,sL,ABM,zlo,K6,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q6z1,q9z0,q10z1,q11z0,q17z1,q18z2]
                .rcases K7 with q17z0|q17z1|q17z2
                 .linarith only[hf,q0z1,q1z1x0,q17z0]
                 .rcases UM A (4) with q18z0|q18z1
                  .rcases UM R (7) with q19z0|q19z1
                   .rcases UM A (2) with q20z0|q20z1
                    .rcases UM R (6) with q21z0|q21z1
                     .rcases UM w (22) with q22z0|q22z1
                      .linarith only[hf,ii,c1,K2,sL,ABM,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q6z1,q10z1,q11z0,q13z1,q15z1,q16z1,q22z0]
                      .linarith only[hf,sL,q2z2,q4z1x2,q9z0,q17z1,q21z0,q22z1]
                     .linarith only[hf,ii,a1,c1,K2,sL,ABM,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q9z0,q10z1,q11z0,q16z1,q20z0,q21z1]
                    .rcases UM w (24) with q21z0|q21z1
                     .linarith only[hf,ii,a0,c1,K2,ABM,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q10z1,q11z0,q16z1,q20z1,q21z0]
                     .linarith only[hf,sL,q2z2,q4z1x2,q9z0,q17z1,q19z0,q21z1]
                   .linarith only[hf,ii,a1,c1,K2,sL,ABM,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q9z0,q10z1,q11z0,q16z1,q18z0,q19z1]
                  .linarith only[hf,ii,a0,c1,K2,ABM,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q6z1,q9z0,q10z1,q11z0,q16z1,q18z1]
                 .linarith only[hf,a1,c1,K2,sL,ABM,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q6z1,q9z0,q10z1,q11z0,q15z1,q16z1,q17z2]
             .linarith only[hf,hp,a1,c1,K2,b1,ABM,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x1,q4z1x2,q9z0,q11z0,q12z1]
            .linarith only[hf,hp,dt,a1,c1,K2,b1,s0,ABM,det,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q9z0,q10z1,q11z1]
            .linarith only[hf,hp,d0,bn,a1,c1,b1,s0,ABM,K3,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x1,q7z1,q11z2]
            .rcases UM S (0) with q13z0|q13z1
             .rcases UM R (6) with q15z0|q15z1
              .rcases UM ds (0) with q16z0|q16z1
               .rcases UM Lq (3) with q17z0|q17z1
                .rcases K7 with q20z0|q20z1|q20z2
                 .linarith only[hf,q0z1,q1z1x0,q20z0]
                 .rcases UM A (1) with q21z0|q21z1
                  .rcases UM w (22) with q22z0|q22z1
                   .rcases UM A (0) with q23z0|q23z1
                    .rcases UM R (5) with q24z0|q24z1
                     .linarith only[hf,sL,q2z2,q7z1,q20z1,q24z0]
                     .linarith only[hf,hp,ii,a1,c1,K2,sL,ABM,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q9z0,q10z1,q16z0,q23z0,q24z1]
                    .rcases ax2 with q24z0|q24z1|q24z2|q24z3|q24z4|q24z5|q24z6|q24z7|q24z8|q24z9|q24z10|q24z11
                     .linarith only[hf,q20z1,q24z0]
                     .linarith only[hf,a0,K2,q0z1,q1z1x0,q4z1x0,q10z1,q22z0,q23z1,q24z1]
                     .linarith only[hf,hp,ii,c1,K2,ABM,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q6z1,q16z0,q17z0,q22z0,q23z1,q24z2]
                     .linarith only[hf,a0,q0z1,q1z1x0,q4z1x0,q22z0,q23z1,q24z3]
                     .linarith only[hf,hp,ii,c1,K2,ABM,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q6z1,q10z1,q16z0,q22z0,q23z1,q24z4]
                     .linarith only[hf,hp,ii,c1,K2,ABM,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q6z1,q7z1,q10z1,q16z0,q23z1,q24z5]
                     .linarith only[hf,q22z0,q24z6]
                     .linarith only[hf,a0,q23z1,q24z7]
                     .linarith only[hf,hp,ii,c1,K2,ABM,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q10z1,q16z0,q22z0,q23z1,q24z8]
                     .linarith only[hf,q0z1,q1z1x0,q24z9]
                     .linarith only[hf,q9z0,q24z10]
                     .linarith only[hf,ii,a0,c1,K2,ABM,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q10z1,q16z0,q22z0,q23z1,q24z11]
                   .linarith only[hf,a1,q2z2,q4z1x0,q4z1x2,q9z0,q20z1,q21z0,q22z1]
                  .linarith only[hf,a0,sL,q0z1,q1z1x0,q2z2,q4z1x0,q4z1x2,q15z0,q20z1,q21z1]
                 .rcases UM k (12) with q21z0|q21z1
                  .linarith only[hf,eu,K2,q2z2,q4z1x2,q7z1,q9z0,q10z1,q21z0]
                  .linarith only[hf,hp,a1,c1,K2,ABM,q1z1x1,q2z2,q3z0,q4z1x0,q6z1,q7z1,q9z0,q16z0,q17z0,q20z2,q21z1]
                .linarith only[hf,hp,vn,eu,a1,c1,K2,b1,sL,ABM,q1z1x1,q2z2,q4z1x0,q4z1x1,q9z0,q15z0,q16z0,q17z1]
               .linarith only[hf,dt,eu,a0,sL,q0z1,q1z1x0,q2z2,q4z1x0,q11z3,q13z0,q15z0,q16z1]
              .rcases K7 with q16z0|q16z1|q16z2
               .linarith only[hf,q0z1,q1z1x0,q16z0]
               .rcases UM A (5) with q17z0|q17z1
                .rcases UM R (8) with q18z0|q18z1
                 .rcases UM ds (0) with q19z0|q19z1
                  .rcases UM A (4) with q20z0|q20z1
                   .rcases UM A (2) with q22z0|q22z1
                    .linarith only[hf,hp,ii,a1,c1,K2,b1,sL,ABM,zlo,K6,q1z1x1,q2z2,q3z0,q4z1x0,q9z0,q10z1,q15z1,q19z0,q22z0]
                    .rcases UM R (7) with q23z0|q23z1
                     .rcases UM w (24) with q24z0|q24z1
                      .linarith only[hf,hp,ii,c1,K2,b1,sL,ABM,zlo,K6,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q10z1,q15z1,q19z0,q22z1,q24z0]
                      .linarith only[hf,sL,q2z2,q4z1x2,q9z0,q16z1,q23z0,q24z1]
                     .linarith only[hf,hp,ii,a1,c1,K2,b1,sL,ABM,q1z1x1,q2z2,q3z0,q4z1x0,q9z0,q10z1,q19z0,q20z0,q23z1]
                   .linarith only[hf,hp,ii,a0,c1,K2,b1,ABM,q0z1,q1z1x0,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q9z0,q10z1,q16z1,q19z0,q20z1]
                  .linarith only[hf,hp,a1,c1,K2,b1,sL,ABM,q1z1x1,q2z2,q3z0,q4z1x0,q9z0,q10z1,q11z3,q13z0,q16z1,q18z0,q19z1]
                 .linarith only[hf,hp,dt,ii,a1,c1,K2,b1,sL,ABM,q1z1x1,q2z2,q3z0,q4z1x0,q9z0,q10z1,q17z0,q18z1]
                .linarith only[hf,hp,ii,bn,a0,c1,K2,b1,ABM,K3,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q9z0,q10z1,q13z0,q17z1]
               .rcases UM ds (0) with q17z0|q17z1
                .linarith only[hf,hp,a1,c1,K2,b1,sL,ABM,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q9z0,q10z1,q15z1,q16z2,q17z0]
                .linarith only[hf,hp,bn,a1,c1,K2,b1,ABM,K3,q1z1x1,q2z2,q3z0,q4z1x0,q9z0,q10z1,q11z3,q13z0,q16z2,q17z1]
             .linarith only[hf,hp,bn,a1,c1,K2,b1,s0,ABM,K3,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q9z0,q10z1,q11z3,q13z1]
          .rcases UM A (2) with q10z0|q10z1
           .rcases UM C (0) with q11z0|q11z1
            .linarith only[hf,K4,q9z1x0,q9z1x1,q11z0]
            .rcases UM S (0) with q12z0|q12z1
             .rcases UM ds (0) with q13z0|q13z1
              .rcases UM C (1) with q14z0|q14z1
               .rcases UM Lq (8) with q15z0|q15z1
                .rcases UM B (3) with q16z0|q16z1
                 .rcases UM G (2) with q17z0|q17z1
                  .linarith only[hf,hp,dt,bn,so,an,eqG,K4,b1,ABM,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x1,q11z1,q13z0,q17z0]
                  .linarith only[hf,hp,dt,bn,so,an,eqG,K4,K2,b1,ABM,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q11z1,q13z0,q16z0,q17z1]
                 .linarith only[hf,hp,dt,bn,so,an,K4,K2,ABM,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x1,q11z1,q13z0,q15z0,q16z1]
                .linarith only[hf,hp,vn,a1,K4,c1,K2,b1,ABM,zlo,q1z1x1,q2z2,q4z1x0,q4z1x1,q10z0,q13z0,q14z0,q15z1]
               .linarith only[hf,hp,dt,bn,so,an,K4,c1,b1,ABM,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x1,q13z0,q14z1]
              .linarith only[hf,hp,dt,bn,K4,c1,b1,ABM,af,K3,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q11z1,q12z0,q13z1]
             .linarith only[hf,dt,s0,q10z0,q12z1]
           .linarith only[hf,hp,d0,bn,a0,b1,s0,ABM,K3,zlo,q1z1x1,q2z2,q3z0,q4z1x0,q4z1x2,q9z1x1,q10z1]
    .linarith only[hf,q0z1,q1z1x0,q3z1]
    .rcases high with q4z0|⟨q4z1x0,q4z1x1,q4z1x2⟩
     .rcases gp with q5z0|⟨q5z1x0,q5z1x1,q5z1x2,q5z1x3⟩|⟨q5z2x0,q5z2x1,q5z2x2,q5z2x3⟩|⟨q5z3x0,q5z3x1,q5z3x2⟩
      .linarith only[hf,q0z1,q1z1x0,q5z0]
      .linarith only[hf,hp,dt,bn,iv,so,cn,b1,s0,ABM,K3,q0z1,q1z1x0,q1z1x1,q2z2,q3z2,q4z0,q5z1x0]
      .rcases q5z2x3 with q6z0|q6z1
       .linarith only[hf,hp,dt,d0,bn,iv,rn,cn,K5,a0,s0,K3,q0z1,q1z1x0,q1z1x1,q2z2,q3z2,q5z2x0,q6z0]
       .rcases UM N (0) with q7z0|q7z1
        .linarith only[hf,hp,dt,d0,bn,iv,cn,K5,s0,K3,q0z1,q1z1x0,q1z1x1,q2z2,q3z2,q5z2x0,q6z1,q7z0]
        .linarith only[hf,hp,dt,d0,bn,iv,rn,cn,K5,c1,s0,K3,q1z1x1,q2z2,q3z2,q5z2x0,q7z1]
      .linarith only[hf,hp,dt,d0,bn,iv,cn,a0,b1,s0,ABM,K3,q0z1,q1z1x0,q1z1x1,q2z2,q3z2,q4z0,q5z3x0]
     .rcases UM Lq (1) with q5z0|q5z1
      .linarith only[hf,hp,dt,d0,bn,iv,a0,c1,K2,b1,s0,ABM,K3,q0z1,q1z1x0,q1z1x1,q2z2,q3z2,q4z1x0,q5z0]
      .rcases UM B (0) with q6z0|q6z1
       .linarith only[hf,b1,q5z1,q6z0]
       .rcases UM R (4) with q7z0|q7z1
        .linarith only[hf,dt,d0,vn,eu,a0,sL,q0z1,q1z1x0,q2z2,q4z1x0,q4z1x1,q7z0]
        .rcases size with q8z0|q8z1
         .linarith only[hf,q0z1,q1z1x0,q8z0]
         .rcases UM Lq (2) with q10z0|q10z1
          .rcases UM R (5) with q11z0|q11z1
           .linarith only[hf,d0,bn,vn,eu,an,K2,sL,s0,K3,q0z1,q1z1x0,q2z2,q4z1x0,q10z0,q11z0]
           .rcases UM A (0) with q12z0|q12z1
            .rcases q8z1 with q13z0|⟨q13z1x0,q13z1x1⟩
             .linarith only[hf,hp,dt,iv,a1,c1,K2,sL,ABM,q1z1x1,q2z2,q3z2,q4z1x0,q5z1,q6z1,q10z0,q11z1,q12z0,q13z0]
             .linarith only[hf,hp,dt,bn,iv,so,an,c1,K2,ABM,q1z1x1,q2z2,q3z2,q4z1x0,q6z1,q10z0,q12z0,q13z1x0]
            .linarith only[hf,hp,d0,bn,iv,a0,c1,K2,s0,ABM,K3,q0z1,q1z1x0,q1z1x1,q2z2,q3z2,q4z1x0,q6z1,q10z0,q12z1]
          .rcases sh with q11z0|q11z1|q11z2|q11z3
           .rcases q8z1 with q12z0|⟨q12z1x0,q12z1x1⟩
            .rcases UM A (0) with q13z0|q13z1
             .linarith only[hf,hp,iv,cn,a1,K2,sL,ABM,q1z1x1,q2z2,q3z2,q4z1x0,q6z1,q7z1,q10z1,q11z0,q12z0,q13z0]
             .rcases UM R (5) with q14z0|q14z1
              .linarith only[hf,eu,a0,sL,q0z1,q1z1x0,q2z2,q4z1x0,q4z1x2,q13z1,q14z0]
              .rcases UM A (2) with q15z0|q15z1
               .linarith only[hf,hp,iv,cn,a1,K2,b1,sL,ABM,q1z1x1,q2z2,q3z2,q4z1x0,q10z1,q11z0,q12z0,q14z1,q15z0]
               .linarith only[hf,hp,iv,cn,a0,K2,b1,ABM,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x2,q10z1,q11z0,q12z0,q15z1]
            .rcases UM C (0) with q14z0|q14z1
             .linarith only[hf,K4,q12z1x0,q12z1x1,q14z0]
             .rcases UM G (2) with q15z0|q15z1
              .linarith only[hf,hp,dt,bn,iv,so,an,eqG,K4,b1,ABM,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x1,q11z0,q14z1,q15z0]
              .rcases UM Lq (7) with q16z0|q16z1
               .linarith only[hf,hp,dt,bn,iv,so,an,eqG,c1,K2,b1,ABM,q1z1x1,q2z2,q3z2,q4z1x0,q11z0,q15z1,q16z0]
               .rcases UM B (3) with q17z0|q17z1
                .linarith only[hf,b1,q16z1,q17z0]
                .rcases UM C (1) with q18z0|q18z1
                 .linarith only[hf,hp,dt,bn,vn,so,a1,K4,c1,K2,ABM,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x1,q11z0,q17z1,q18z0]
                 .linarith only[hf,hp,dt,bn,iv,so,an,K4,c1,b1,ABM,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x1,q11z0,q18z1]
           .linarith only[hf,hp,dt,bn,iv,so,a1,c1,K2,b1,s0,ABM,det,q1z1x1,q2z2,q3z2,q4z1x0,q10z1,q11z1]
           .linarith only[hf,hp,d0,bn,iv,a1,c1,b1,s0,ABM,K3,q0z1,q1z1x0,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x1,q11z2]
           .rcases q8z1 with q12z0|⟨q12z1x0,q12z1x1⟩
            .rcases UM A (0) with q13z0|q13z1
             .linarith only[hf,hp,dt,iv,a1,c1,K2,b1,sL,ABM,q1z1x1,q2z2,q3z2,q4z1x0,q7z1,q10z1,q12z0,q13z0]
             .rcases UM S (0) with q14z0|q14z1
              .rcases UM R (5) with q15z0|q15z1
               .linarith only[hf,eu,a0,sL,q0z1,q1z1x0,q2z2,q4z1x0,q4z1x2,q13z1,q15z0]
               .rcases UM ds (0) with q16z0|q16z1
                .rcases UM A (2) with q17z0|q17z1
                 .linarith only[hf,hp,iv,a1,c1,K2,b1,sL,ABM,q1z1x1,q2z2,q3z2,q4z1x0,q10z1,q12z0,q15z1,q16z0,q17z0]
                 .linarith only[hf,hp,iv,a0,c1,K2,b1,ABM,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x2,q10z1,q12z0,q16z0,q17z1]
                .linarith only[hf,hp,bn,iv,a1,c1,K2,b1,ABM,K3,q1z1x1,q2z2,q3z2,q4z1x0,q10z1,q11z3,q12z0,q14z0,q16z1]
              .linarith only[hf,hp,bn,iv,a1,c1,K2,b1,s0,ABM,K3,q1z1x1,q2z2,q3z2,q4z1x0,q10z1,q11z3,q12z0,q14z1]
            .rcases UM C (0) with q13z0|q13z1
             .linarith only[hf,K4,c1,q12z1x0,q13z0]
             .rcases UM G (2) with q14z0|q14z1
              .linarith only[hf,hp,dt,d0,bn,iv,an,eqG,K4,b1,s0,ABM,K3,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x1,q13z1,q14z0]
              .rcases UM Lq (7) with q15z0|q15z1
               .linarith only[hf,hp,dt,d0,bn,iv,an,eqG,c1,K2,b1,s0,ABM,K3,q1z1x1,q2z2,q3z2,q4z1x0,q14z1,q15z0]
               .rcases UM B (3) with q16z0|q16z1
                .linarith only[hf,b1,q15z1,q16z0]
                .rcases UM C (1) with q17z0|q17z1
                 .linarith only[hf,hp,dt,bn,vn,a1,K4,c1,K2,b1,s0,ABM,K3,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x1,q16z1,q17z0]
                 .linarith only[hf,hp,dt,d0,bn,iv,an,K4,c1,b1,s0,ABM,K3,q1z1x1,q2z2,q3z2,q4z1x0,q4z1x1,q17z1]
end
set_option maxHeartbeats 12000000 in
theorem S2c (data:A.AFC B r) (input:AaX A r)
  (MG Qw tP:K[X]) (cn:MG≠0) (pn:Qw≠0) (tn:tP≠0) (AT3:um0 data MG Qw tP)
  (j:ℕ) (level:4<=j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) (hdr:Ou f=0):
  u9W (SV A B r)
   ((uby.Px (D.gj 2)).natDegree:ℚ) \/
  u9V (SV A B r)
   ((uby.Px (D.gj 2)).natDegree:ℚ) MG.natDegree Qw.natDegree
   (ujD D MG Qw) tP.natDegree:=by
 have fn:f≠0:=by
  intro z
  exact CW2 data (by rw[hf,z,zero_pow (by positivity)])
 have he:E1y data j:=by
  have fe:∀ x:L,ord x f % 2=0:=
   (utr f fn).2.2.2.2.2.1 hdr
  intro x m kind pr
  dsimp only
  have hr:=EqF data x m pr
  dsimp only at hr
  have pow:(2:ℕ)^j=2^(j-2)*4:=by
   rw[<-show (2:ℕ)^2=4 by decide,<-pow_add,Nat.sub_add_cancel (by omega)]
  obtain ⟨v,hv⟩:=Int.dvd_iff_emod_eq_zero.mpr (fe x)
  rw[<-hr,hf,Vj x fn,pow,hv]
  exact ⟨v,by push_cast;ring⟩
 have ge:16<=((2^j:ℕ):ℤ):=by
  have h:(2:ℕ)^4<=2^j:=Nat.pow_le_pow_right (by decide) level
  exact_mod_cast h
 by_cases sm:j=4
 .subst j
  obtain ⟨f₈,sq⟩:=(uh9 f).mp hdr
  have LI:f₈≠0:=by intro z;apply fn;rw[sq,z];simp
  have LL:rho data=f₈^8:=by rw[hf,sq,<-pow_mul];rfl
  have Euf:=SB1 data input (Or.inr ge) J e Jn en df lB Zm he f₈ LI LL
  by_cases dz:Ou f₈=0
  .left;left
   exact Euf false (by simp [dz]) 202568 113359 84205 16375 54000 25000 44250 0 18125 0 0 (by decide) (by simp)
    (by decide) (by decide) 0 0 (fun _=>by simp)
    (fun st=>by simpa only[sub_eq_add_neg,neg_mul,one_mul,zero_mul,neg_zero,add_zero,zero_add] using SB7 st)
  by_cases AYf:LV (SV A B r)<=9170
  .right;left
   have AAO:=Pek data input (Or.inr ge) J e Jn en df lB Zm he f₈ LI LL dz MG Qw tP cn pn tn AT3
   refine ⟨AYf,?_,?_,?_,?_,?_,?_,?_⟩
   .have t:=AAO 10000 0 11534 5818 2959 (-797) 4182 1010 1273 1123 8990 0 16800 1200
     (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp) (fun st _ _=>by linarith only[Ctq st])
    simpa using t
   .have t:=AAO 10000 0 9810 5214 2799 (-511) 3765 738 1158 1093 8751 34 16991 0
     (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp) (fun st _ _=>by linarith only[As3 st])
    simpa using t
   .exact Euf true (by simp [dz]) 17 0 22 10 5 0 7 1 2 2 16 (by decide) (by simp)
     (by decide) (by decide) 0 0 (fun _=>by simp) (fun st=>by linarith only[OoQ st])
   .have t:=AAO 96 (-91) (-56) 50 30 (-80) 46 48 21 6 48 0 104 160
     (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp) (fun st _ _=>by linarith only[Ojl st])
    simpa using t
   .have t:=AAO 1000000 0 655756 443544 263233 (-110551) 335355 91338 113583 99764 798112 7370 1485671 0
     (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp) (fun st _ _=>by linarith only[Ojm st])
    simpa using t
   .have t:=AAO 12594303 2403926 10553164 5505962 3138453 (-2070700) 4016432 665358 1263453 1249999 10000000 76199 18166796 7716679
     (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp) (fun st mv lit=>by linarith only[priceFlare78 st mv lit])
    simpa using t
   .by_cases lo:LV (SV A B r)<=4500
    .left
     refine ⟨lo,?_,?_⟩
     .have t:=AAO 157059470456 0 275329741528 73681085305 63983785459 (-15589253852) 83378385151 17491926772 29091899538 0 0 0 0 184432632320
       (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp)
       (fun st mv _=>by linarith only[OXd st mv])
      simpa using t
     .have t:=AAO 1544955347800117440890194786775 0 2492233244922202014384310422450 812315270204039148395823074050 433801352257061858796332137175 (-73716579080112758929121600400) 585206919435852774636128511925 112561073129451837384458987575 179049284333833200438216974900 169834711948819105572076774850 1358677695590552844576614198800 4914438605340850595274773360 1034269887440470346149046565012 1319833201541213766121276811625
       (by decide) (by decide) (by decide) (by decide) 0 0 (fun _=>by simp)
       (fun st mv _=>by linarith only[OXf st mv])
      simpa using t
    right
    have row:=Euf true (by simp [dz])
    have num:2^4*J.natDegree=524288+B.den.natDegree:=by
     have d:=(A.uln B input.bn input.width).2
     rw[lB,natDegree_pow] at d
     exact d
    let U:=ACN (C A.eta) B.num B.den
    let M:ℕ:=(2097152+2131*U.natDegree)/4096
    have L9:4500<=U.natDegree:=by
     rw[<-umx (A:=A) (B:=B) (r:=r)] at lo
     exact_mod_cast (lt_of_not_ge lo).le
    have L8:U.natDegree<17248:=by
     rw[<-umx (A:=A) (B:=B) (r:=r)] at AYf
     exact lt_of_le_of_lt (by exact_mod_cast AYf:U.natDegree<=9170) (by decide)
    have mb (ON:Finset L):ucG.AM7 (A.WT B) U ON<=(M:ℤ):=by
     rcases ucG.ImM A B 4 J e Jn en lB Zm num ON (by decide) with Yw|small|WW
     .exact (not_le_of_gt L8 (by exact_mod_cast Yw)).elim
     .exact (not_lt_of_ge L9 (by exact_mod_cast small)).elim
     change 4096*ucG.AM7 (A.WT B) U ON<=2097152+2131*(U.natDegree:ℤ) at WW
     unfold M
     omega
    have upper (z:ℤ) (zp:0<=z) (ON:Finset L):
      (z:ℚ)*ucG.AM7 (A.WT B) U ON<=(z:ℚ)*(M:ℚ):=by
     have q:=Int.cast_le (R:=ℚ).mpr (mb ON)
     push_cast at q
     exact mul_le_mul_of_nonneg_left q (by exact_mod_cast zp)
    refine ⟨M,(lt_of_not_ge lo).le,?_,?_,?_,?_,?_⟩
    .rw[<-umx (A:=A) (B:=B) (r:=r)]
     change 4096*(M:ℚ)<=2097152+2131*U.natDegree
     exact_mod_cast (show 4096*M<=2097152+2131*U.natDegree by unfold M;omega)
    .refine row 10000000 (-1053452) 10851970 5807199 2961673 6306616 4192801 1080152 1289202 1114981 8919848 (by decide) (by simp) (by decide) (by decide)
       7235792 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using LHf st)
     intro ON
     simpa only[Int.cast_ofNat] using upper 7235792 (by decide) ON
    .refine row 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 3726608 (by decide) (by simp) (by decide) (by decide)
       2886696 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using Mxq st)
     intro ON
     simpa only[Int.cast_ofNat] using upper 2886696 (by decide) ON
    .have t:=AAO 41777892656867970424 0 73167884274484477912 19590458698527552345 16993483438714686611 17392159557774143844 22187433958340418079 4967662019763612788 7790925779438597202 0 0 0 0 50808062696946721280
      (by decide) (by decide) (by decide) (by decide) 22133533077675637952 _ (upper 22133533077675637952 (by decide))
      (fun st mv _=>by linarith only[OXe st mv])
     simpa using t
    .have t:=AAO 513200406377687587941652037 0 835041973176773561224145610 272227257742983454238377050 145293728845403326373695755 315974163470322678320327769 196067140404435377519568273 37626839078064824578945899 59953511532943650400379748 56893478208306450648877338 455147825666451605191018704 1632017773139839867467952 0 382284398877998811484207424
      (by decide) (by decide) (by decide) (by decide) 344508955031346716172678895 _ (upper 344508955031346716172678895 (by decide))
      (fun st mv _=>by linarith only[OXg st mv])
     simpa using t
  left;right
  have row:=Euf true (by simp [dz])
  by_cases ZU:33033<=LV (SV A B r)
  .right;right
   refine ⟨ZU,?_⟩
   exact row 3205167044 1602654522 1526070290 882150250 374611750 1063414000 471285750 48337000 90631875 229600750 1836806000 (by decide) (by simp) (by decide) (by decide)
     0 0 (fun _=>by simp)
     (fun st=>by simpa only[sub_eq_add_neg,neg_mul,one_mul,zero_mul,neg_zero,add_zero] using SB2 st)
  have num:2^4*J.natDegree=524288+B.den.natDegree:=by
   have d:=(A.uln B input.bn input.width).2
   rw[lB,natDegree_pow] at d
   exact d
  by_cases mid:17248<=LV (SV A B r)
  .right
   left
   refine ⟨mid,?_⟩
   refine row 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 3726608 (by decide) (by simp) (by decide) (by decide)
     2886696 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using Mxq st)
   intro ON
   rw[<-umx (A:=A) (B:=B) (r:=r)] at ZU mid ⊢
   rcases ucG.Icb A B J e Jn en lB Zm num ON with high|⟨_,low|WW⟩
   .exact False.elim (ZU (by exact_mod_cast (le_trans (by decide:(33033:ℤ)<=36000) high)))
   .exact False.elim ((not_lt_of_ge mid) (by exact_mod_cast low))
   have LC:=Int.cast_le (R:=ℚ).mpr WW
   push_cast at LC ⊢
   linarith only[LC]
  left
  let U:=ACN (C A.eta) B.num B.den
  let M:ℕ:=(2097152+2131*U.natDegree)/4096
  have L9:9170<=U.natDegree:=by
   rw[<-umx (A:=A) (B:=B) (r:=r)] at AYf
   exact_mod_cast (lt_of_not_ge AYf).le
  have L8:U.natDegree<17248:=by
   rw[<-umx (A:=A) (B:=B) (r:=r)] at mid
   exact_mod_cast (lt_of_not_ge mid)
  have mb (ON:Finset L):ucG.AM7 (A.WT B) U ON<=(M:ℤ):=by
   rcases ucG.ImM A B 4 J e Jn en lB Zm num ON (by decide) with Yw|small|WW
   .exact (not_le_of_gt L8 (by exact_mod_cast Yw)).elim
   .exact (not_lt_of_ge (le_trans (by decide:(4500:ℕ)<=9170) L9) (by exact_mod_cast small)).elim
   change 4096*ucG.AM7 (A.WT B) U ON<=2097152+2131*(U.natDegree:ℤ) at WW
   unfold M
   omega
  have upper (z:ℤ) (zp:0<=z) (ON:Finset L):
    (z:ℚ)*ucG.AM7 (A.WT B) U ON<=(z:ℚ)*(M:ℚ):=by
   have q:=Int.cast_le (R:=ℚ).mpr (mb ON)
   push_cast at q
   exact mul_le_mul_of_nonneg_left q (by exact_mod_cast zp)
  refine ⟨M,?_,?_⟩
  .rw[<-umx (A:=A) (B:=B) (r:=r)]
   change 9170<=(U.natDegree:ℚ)/\ 4096*(M:ℚ)<=2097152+2131*U.natDegree
   exact_mod_cast (show 9170<=U.natDegree/\ 4096*M<=2097152+2131*U.natDegree by
    unfold M
    omega)
  .refine row 10000000 (-1053452) 10851970 5807199 2961673 6306616 4192801 1080152 1289202 1114981 8919848 (by decide) (by simp) (by decide) (by decide)
     7235792 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using LHf st)
   intro ON
   simpa only[Int.cast_ofNat] using upper 7235792 (by decide) ON
 have lvl:32<=((2^j:ℕ):ℤ):=by
  have hp:(32:ℕ)<=2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 5<=j by omega)
  exact_mod_cast hp
 have L6:Ou (rho data)=0:=by
  have eq:(2:ℕ)^(j-2)=2^(j-3)*2:=by rw[<-pow_succ,show j-3+1=j-2 by omega]
  rw[hf,eq,pow_mul,uhJ]
 exact Or.inr (SBL data input MG Qw tP cn pn tn AT3 j level lvl J e Jn en df lB Zm he L6)
end
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitNativeEven53
section UnitStrong53
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitStrong53
