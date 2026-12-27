import ProximityPrize.Benchmark.BinaryTargetLower
import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.ActiveShape68
import ProximityPrize.SubmissionBinaryLower.FourthCuts62
import ProximityPrize.SubmissionBinaryLower.FourthPrRate48
set_option Elab.async false

set_option linter.all false
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem quarticCash60 (t n m v b u z i a J τ tags ℓ hG limit l o:ℤ)
  (low71:1000000*t+2446384*n+1223102*m-1143624*v-74742*τ<293073000000)
  (mu:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<288293000000)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a)
  (jp:0≤ J) (jt:J≤ z) (ln:0≤ l) (lm:l≤ n) (gn:0≤ limit) (hp:0≤ hG)
  (ql:ℓ≤l+9) (qn:ℓ≤ n)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J+5*hG≤7*t-2097166+8*(n+m))
  (wide:12*b+7*u+18*z+18*i+2*a+10*v+o+5*J+5*hG≤7*t-2097166+8*(n+m))
  (on0:0≤o) (hz0:hG≤z) (rl:limit≤b) (ml:0≤ℓ) (tn:0≤tags) (jm:J≤m) (sh:1000*t+1300*(2*n+m)≤315865000+1197*v)
  (sh41:1000*t+1278*(2*n+m)≤315050000+1210*v)
  (du:u≤ b) (jG:J≤ hG)
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<292812000000)
  (dτ:τ+4*z+4*i+a≤ t)
  (bad:820250000*n+1400000000*(z-hG)+5070000000000+12000000000*limit+2580250000*J≤
    330408028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+
    8100000000*(2001+l+J))
  (gate:(100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+81673*(6262*l)≤
   31547371000000+120384304*v∧b≤36) ∨
   (100000000*t+138298658*n+129266102*m+218679125*J+148440476*z+159122765*i+81673*(6262*l)≤
   31547371000000+120384304*v∧limit=b) ∨
   (b+n≤3300∧36≤ b∧100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
   81673*(6262*l+10240*b-8192*limit)≤ 31547371000000+120384304*v+6555046127+660427630*b) ∨
   (3301≤b+n∧36≤ b∧100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
   81673*(6262*l+8880*b-7104*limit)≤ 31547371000000+120384304*v+6000000000+555046128*b)) (cold:t≤292800):
  191000≤t∧t≤361400∧b≤9030∧z≤4280∧i≤4180∧b+z≤9030∧4*b+17*z+13*i+191500≤t∧
  4487180905+38900*v+4850*o+202575*i+285442*b+54248*u+
    369075*z+63848*hG+216596*ℓ+216596*J<19027*t+17054*m+401784*limit+20254*n∧
  21*(ℓ+J)+8*(u+z)+2*z+4≤110500∧
  21*(ℓ+J)+8*(u+z)+2*z+4+t+4*n+2*m+2*J+4*b+u+z≤449600∧
  7156000+4*n+2*m+2*J+4*b+u+z≤7148420+t∧
  t+2*(4*n+2*m+2*J+4*b+u+z)+4*b+17*z+i≤665340:=by
  rcases gate with ⟨g,h⟩|⟨g,h⟩|⟨ht,h,g⟩|⟨ht,h,g⟩
  all_goals refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>linarith
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 300000
set_option maxRecDepth 1200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open Anchor47 Roof47 B6430Wall1R Sphere47
variable (u:v.Equiv w)
open Projective47
local notation "L₀" => AlgebraicClosure K
theorem primitive50 (ct:ChartNative47 D) (E:K[X])
  (div:∀B:K[X],E∣liftC D B 1):IsUnit E:=by
 apply isCoprime_zero_right.mp
 apply (zcop _ _).mpr
 intro ξ
 left
 intro ex
 have vanish (B:K[X]):zmap ξ (D.f0.eval B+B.derivative*D.f1.eval B)=0:=by
  obtain ⟨W,h⟩:=div B
  rw[cOne] at h
  rw[h,map_mul,ex,zero_mul]
 have van (B:K[X]):=vanish B
 simp only[map_add,map_mul,←eval_map_apply] at van
 have fz:D.f0.map (zmap ξ)=0:=by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
   (algebraMap K L₀).injective
  ·intro a
   have c:=van (C a)
   rw[derivative_C,map_zero,zero_mul,add_zero] at c
   rwa [show zmap ξ (C a)=algebraMap K L₀ a by simp[zapply]] at c
  ·exact lt_of_le_of_lt (natDegree_map_le.trans D.f0_natDegree_le)
    (by rw[BF64.card_ext3];decide)
 apply (nat_prim ct ξ).resolve_left (not_not.mpr fz)
 let f:K→ L₀:=fun a=> zmap ξ X+algebraMap K L₀ a
 have inj:Function.Injective f:=fun a b e=>(algebraMap K L₀).injective (add_left_cancel e)
 apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
 ·intro a
  have c:=van (X+C a)
  rw[derivative_add,derivative_X,derivative_C,add_zero,map_one,fz,eval_zero,
   one_mul,zero_add,map_add,show zmap ξ (C a)=algebraMap K L₀ a by simp[zapply]] at c
  exact c
 ·exact lt_of_le_of_lt (natDegree_map_le.trans D.f1_natDegree_eq.le)
   (by rw[BF64.card_ext3];decide)
theorem u_dvd50 (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B)
  {y:K} (a:u.Admit B g y) {U V:K[X]} (hu:j.h u.z=U*V) {expR:ℕ} (ur:U∣p.r u.z^expR):
  U∣p.r u.z:=by
 obtain ⟨c,E,R,cn,hU,hR,cp⟩:=reduce47 U (p.r u.z) (.inr u.hz.rn)
 have pr:IsCoprime U (p.xh y*p.r y^4*v.t^6):=
  ((a.rx.mul_right a.sr.symm.pow_right).mul_right ch.rt.pow_right).pow_left.of_isCoprime_of_dvd_left ur
 have im:IsUnit E:=by
  apply primitive50 (x.chart u.z u.hz.mem)
  intro P
  rw[←x.cform p u.z u.hz.mem]
  have eq:=u.pull y a.mem P 1
  rw[show p.xh u.z=j.h u.z*p.r u.z from rfl] at eq
  have div (h r l m t A W:K[X]) (hn:h≠0) (hh:h=U*V)
    (e:h^2*A=h*r*l*m^4*t^6*W):U∣l*m^4*t^6*(r*W):=by
   have e1:h*A=l*m^4*t^6*(r*W):=by
    apply mul_left_cancel₀ hn
    linear_combination e
   rw[←e1,hh];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have d:U∣p.r u.z*p.con w u.z P 1:=pr.dvd_of_dvd_mul_left
   (div _ _ _ _ _ _ _ (j.hn u.z u.hz.mem) hu eq)
  rw[hU,hR,mul_assoc] at d
  exact cp.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left cn).mp d)
 rw[hU,hR]
 exact mul_dvd_mul_left _ im.dvd
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open Anchor47 Roof47 B6430Wall1R Sphere47
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
theorem selectInitial51 {ℓ:ℕ} (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (pa:Span47.Param47 S 84 f.a)
  (gap65:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<80501)
  (lmass:∀y∈W,Motion48.mass g Az y≤ℓ)
  (all:∀y∈W,u.Admit B g y) (many:90000010000<(W.image u.tag47).card)
  (wh:g.WF≤5607050) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V):
  let D:=(x.d u.z u.hz.mem).D
  ∃A:Finset K,A⊆u.V∧A⊆W∧60000000000≤ A.card∧(W.image u.tag47).card≤A.card+31000000∧Set.InjOn u.tag47 A ∧
   (∀n:Projective47.Normal D v.t,Power52 D v.t n.G) ∧
   Projective47 D A u.numer p.r (p.r u.z) v.t U (excess v u.z) (2001+D.n0+Tloss47 D v.t) ∧
   Projective47 D A u.numer p.r (p.r u.z) v.t U (excess v u.z) (2001+ℓ+Tloss47 D v.t) ∧
   (∀i∈A,∀l∈A,i≠l→ IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i)) ∧
   ((p.r₀*p.r₁).derivative≠0→∀y∈A,(p.r u.z).natDegree≤(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree) ∧
   (∀y∈A,IsCoprime (p.r y) D.ResY) ∧
   (∀y∈A,4*1477060+cost D≤(∑i∈fitsProjective47 D (u.numer y) (p.r y*v.t) v.t,Crop51.unitFee60 D i)+
      4*(ℓ+Tloss47 D v.t)+(317381+2*D.n3)) ∧
   ∀y∈A,1477060≤(fitsProjective47 D (u.numer y) (p.r y*v.t) v.t \
     (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D v.t:=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨L,sl,inj,eq,_⟩:=Layer47.select u.tag47 W 0 (fun _=>0)
 simp[Layer47.hits] at eq
 let dR:=(p.r₀*p.r₁).derivative
 let z:=if dR=0 then (1:K[X]) else dR
 have zn:z≠0:=by unfold z;split_ifs with h;exact one_ne_zero;exact h
 have zd:z.natDegree≤364176:=by unfold z;split; simp; exact Motion48.derivative_size (p:=p)
 obtain ⟨A,sa,sz,cl0⟩:=p.clean hq L _ (mul_ne_zero d.D.ResY_ne_zero zn)
 have cl(y:K) (h:y∈A):IsCoprime (p.r y) d.D.ResY:=(cl0 y h).of_mul_right_left
 have cz:=natDegree_mul_le (p:=d.D.ResY) (q:=z)
 have ub:=d.D.natDegree_ResY_le
 rw[d.weight] at ub
 norm_num[wY] at ub
 have big:60000000000≤ A.card:=by omega
 have ok:∀y∈A,u.Admit B g y:=fun y hy=>all y (sl (sa hy))
 have inj':Set.InjOn u.tag47 A:=inj.mono (by intro a ha;exact sa ha)
 have six:6≤ A.card:=by omega
 have ls (y:K) (hy:y∈A):
   (u.lost x y).card≤ Motion48.mass g Az y+Tloss47 d.D v.t:=by
  have:=u.lost_sharp x hq ch ok six y hy
  rw[Motion48.mass_eq (P:=P) (Az:=Az) (x.d y (ok y hy).good.mem)] at this
  exact this
 have lm (y:K):Motion48.mass g Az y≤ d.D.n0:=by
  have cp:=x.kcap u.z u.hz.mem
  have cap:∀i,g.k i≤3:=fun i=>by rw[←d.orders];exact cp i
  exact (Motion48.mass_low (g:=g) (y:=y) Az).trans (B6407GateOrdinary.same_counts d cap).1.ge
 have data:=u.pr_data x hq ch ok six inj' hu ur hc (loss:=2001+d.D.n0+Tloss47 d.D v.t)
  (fun y hy=>by have:=ls y hy;have:=lm y;lia)
 have tight:=u.pr_data x hq ch ok six inj' hu ur hc (loss:=2001+ℓ+Tloss47 d.D v.t)
  (fun y hy=>by have:=ls y hy;have:=lmass y (sl (sa hy));lia)
 have pair:∀i∈A,∀l∈A,i≠l→ IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i):=
  fun _ _ _ _ ne=>u.pr_cop hq ch ne
 obtain ⟨σ,_⟩:=x.route u.z u.hz.mem
 refine ⟨A,fun _ hy=>(ok _ hy).mem,sa.trans sl,big,by omega,inj',fun n=>AbForce48.t_power52 σ n (u.jet50 x hq ch.rt)
  (u.pr_t x hq ch) (x.chart u.z u.hz.mem) (u.nodesReady50 x hq ch.rt pa (u.pr_t x hq ch)),data,tight,pair,?_,cl,?_,?_⟩
 ·intro nz y hy
  have hyz:IsCoprime (p.r y) dR:=by simpa only[z,if_neg (show dR≠0 from nz)] using (cl0 y hy).of_mul_right_right
  exact (Motion48.full_gap u x (ok y hy) hyz).ge
 ·intro y hy
  have h:=(u.cleanBoth65 x hq ch ok six y hy).2 (gap65 y (sl (sa hy)))
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (lmass y (sl (sa hy))) _)) _) _)
 intro y hy
 have hh:=u.clean_fit50 x hq ch ok six y hy
 have e:=(x.d u.z u.hz.mem).orders
 rw[e]
 exact le_trans hh (Nat.add_le_add_right (Nat.add_le_add_left (lmass y (sl (sa hy))) _) _)
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open Field44
open B6430Wall1R AbForce48 Roof47
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
set_option maxHeartbeats 2000000
def seekPacket71 {D:KerD45Data} (s:KerD45Syzygy D) (t r U:K[X]) (i limit ℓ bonus:ℕ) (out:Prop):Prop:=
  ∀f:Twin s,f.C0.derivative=0→
    Ready44 s r t U i limit ℓ bonus →
    Criteria60 (cost D) (317381+2*D.n3) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree limit →
    limit≤r.natDegree →
    GateLast71 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit →
    out
def research44 {D:KerD45Data} (s:KerD45Syzygy D) (t r U:K[X]) (i limit ℓ:ℕ):Prop:=
  ∀f:Twin s,f.C0.derivative=0→
    Ready44 s r t U i limit ℓ →
    Criteria60 (cost D) (317381+2*D.n3) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree limit →
    limit≤r.natDegree →
    Gate60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit →
    False
def researchShort71 {D:KerD45Data} (s:KerD45Syzygy D) (t r U:K[X]) (i limit ℓ:ℕ):Prop:=
  ∀f:Twin s,f.C0.derivative=0→
    Ready44 s r t U i limit ℓ →
    Criteria60 (cost D) (317381+2*D.n3) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree limit →
    limit≤r.natDegree →
    GateShort71 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit →
    False
theorem activate44 {ℓ:ℕ} (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (lmass:∀y∈W,Motion48.mass g Az y≤ℓ)
  (all:∀y∈W,u.Admit B g y) (many:90000010000<(W.image u.tag47).card)
  (ltop:ℓ≤(x.d u.z u.hz.mem).D.n0) (limit:ℕ) (cut:∀y∈W,limit≤(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
  (wh:g.WF≤5607050) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (pa:Span47.Param47 S 84 f.a)
  (s:KerD45Syzygy (x.d u.z u.hz.mem).D)
  (tp:TInput47 (x.d u.z u.hz.mem).D v.t)
  (un:U≠0) (du:U.natDegree≤(p.r u.z).natDegree)
  (cp:IsCoprime (p.r u.z) (loc (nativeHighSites (x.d u.z u.hz.mem).D)))
  (dsp:∀t:Twin s,p.r u.z^12*U^7∣t.E*t.C0^2)
  (gap65:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<80501):
  research44 s v.t (p.r u.z) U (excess v u.z) limit ℓ:=by
  intro t fc ok price db gate
  have fund:=ok.funds
  obtain ⟨d,N⟩:=FifthJet.native_exists K
  obtain ⟨dL,NL⟩:=FifthJet.native_exists L
  have selected65:=u.selectInitial51 x hq ch pa gap65 lmass all many wh hu ur hc
  dsimp only at selected65
  obtain ⟨Z₀,sub,sw,sz,lsz,inj,res50,pr,tight,pair,full,clean,weighted,strong⟩:=selected65
  have ct:=x.chart u.z u.hz.mem
  have cap:=x.kcap u.z u.hz.mem
  have H:=Roof47.roof48 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
  have mir:=Roof47.mirror_lift49 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
  have costs:=roofCost60 ct cap t fc tp (u.jet50 x hq ch.rt) (u.nodesReady50 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir
  obtain ⟨Y₁,sv,num,numKeep,A,a,recov,ad,bd,sm,szmix,szbeta⟩:=u.recover60 N NL (bonus:=0) x ch Z₀ sub sz inj U ct tp s cap
   res50 tight pair clean limit (fun y hy=>cut y (sw hy)) price costs weighted (by
      dsimp only
      intro y hy
      exact Nat.add_le_add (Nat.mul_le_mul_left 5 (tight.many y hy))
        (Nat.mul_le_mul_left 8 (cut y (sw hy)))) ok
  obtain ⟨y68,hy68⟩:=Finset.card_pos.mp (show 0<Z₀.card by omega)
  have ur68:=u.u_dvd50 x ch (all y68 (sw hy68)) hu ur
  obtain ⟨t₀,sd,short⟩:=u.survey60 N NL x ltop Z₀ sub inj U ur68 limit (fun y hy=>cut y (sw hy))
    pr tp pair (fund.zlo.trans (by decide)) strong Y₁ sv num A a recov hq ad bd ⟨sm,szmix⟩ fund.thi ct cap t
  have aux:∃V':K[X],(x.d u.z u.hz.mem).D.gj 2=U*V'∧IsCoprime (p.r u.z) V':=by
   refine ⟨V*j.A,?_,hc.mul_right ch.ra⟩
   rw[←x.a _ u.hz.mem,j.ea _ u.hz.mem,hu];ring
  exact t₀.solve60 (gift:=0) NL (.inl (by norm_num)) sd (fun he=>Survey.leadingDiv60 t₀ t recov he) t fc tp (u.jet50 x hq ch.rt) (u.nodesReady50 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir aux fund price.1 db gate
theorem activateShort71 {ℓ:ℕ} (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (lmass:∀y∈W,Motion48.mass g Az y≤ℓ)
  (all:∀y∈W,u.Admit B g y) (many:90000010000<(W.image u.tag47).card)
  (ltop:ℓ≤(x.d u.z u.hz.mem).D.n0) (limit:ℕ) (cut:∀y∈W,limit≤(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
  (wh:g.WF≤5607050) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (pa:Span47.Param47 S 84 f.a)
  (s:KerD45Syzygy (x.d u.z u.hz.mem).D)
  (tp:TInput47 (x.d u.z u.hz.mem).D v.t)
  (un:U≠0) (du:U.natDegree≤(p.r u.z).natDegree)
  (cp:IsCoprime (p.r u.z) (loc (nativeHighSites (x.d u.z u.hz.mem).D)))
  (dsp:∀t:Twin s,p.r u.z^12*U^7∣t.E*t.C0^2)
  (gap65:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<80501)
  (fl:(p.r₀*p.r₁).derivative=0) (wz:wedge71 p=0):
  researchShort71 s v.t (p.r u.z) U (excess v u.z) limit ℓ:=by
  intro t fc ok price db gate
  have fund:=ok.funds
  obtain ⟨d,N⟩:=FifthJet.native_exists K
  obtain ⟨dL,NL⟩:=FifthJet.native_exists L
  have selected65:=u.selectInitial51 x hq ch pa gap65 lmass all many wh hu ur hc
  dsimp only at selected65
  obtain ⟨Z₀,sub,sw,sz,lsz,inj,res50,pr,tight,pair,full,clean,weighted,strong⟩:=selected65
  have ct:=x.chart u.z u.hz.mem
  have cap:=x.kcap u.z u.hz.mem
  have H:=Roof47.roof48 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
  have mir:=Roof47.mirror_lift49 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
  have costs:=roofCost60 ct cap t fc tp (u.jet50 x hq ch.rt) (u.nodesReady50 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir
  obtain ⟨Y₁,sv,num,numKeep,A,a,recov,ad,bd,sm,szmix,szbeta⟩:=u.recover60 N NL (bonus:=0) x ch Z₀ sub sz inj U ct tp s cap
   res50 tight pair clean limit (fun y hy=>cut y (sw hy)) price costs weighted (by
      dsimp only
      intro y hy
      exact Nat.add_le_add (Nat.mul_le_mul_left 5 (tight.many y hy))
        (Nat.mul_le_mul_left 8 (cut y (sw hy)))) ok
  obtain ⟨y68,hy68⟩:=Finset.card_pos.mp (show 0<Z₀.card by omega)
  have ur68:=u.u_dvd50 x ch (all y68 (sw hy68)) hu ur
  obtain ⟨t₀,sd,short⟩:=u.survey60 N NL x ltop Z₀ sub inj U ur68 limit (fun y hy=>cut y (sw hy))
    pr tp pair (fund.zlo.trans (by decide)) strong Y₁ sv num A a recov hq ad bd ⟨sm,szmix⟩ fund.thi ct cap t
  have aux:∃V':K[X],(x.d u.z u.hz.mem).D.gj 2=U*V'∧IsCoprime (p.r u.z) V':=by
   refine ⟨V*j.A,?_,hc.mul_right ch.ra⟩
   rw[←x.a _ u.hz.mem,j.ea _ u.hz.mem,hu];ring
  exact t₀.solveShort71 (gift:=0) NL (.inl (by norm_num)) sd (fun he=>Survey.leadingDiv60 t₀ t recov he) t fc tp (u.jet50 x hq ch.rt) (u.nodesReady50 x hq ch.rt pa tp)
      u.hz.rn un ur ch.rt cp (dsp t) H mir aux fund price.1 db (short (.inl (zeroFourth71 fl wz))) gate
theorem activatePacket71 {ℓ bonus:ℕ} (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (lmass:∀y∈W,Motion48.mass g Az y≤ℓ)
  (all:∀y∈W,u.Admit B g y) (many:90000010000<(W.image u.tag47).card)
  (ltop:ℓ≤(x.d u.z u.hz.mem).D.n0) (limit:ℕ) (cut:∀y∈W,limit≤(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
  (wh:g.WF≤5607050) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (pa:Span47.Param47 S 84 f.a)
  (s:KerD45Syzygy (x.d u.z u.hz.mem).D)
  (tp:TInput47 (x.d u.z u.hz.mem).D v.t)
  (un:U≠0) (du:U.natDegree≤(p.r u.z).natDegree)
  (cp:IsCoprime (p.r u.z) (loc (nativeHighSites (x.d u.z u.hz.mem).D)))
  (dsp:∀t:Twin s,p.r u.z^12*U^7∣t.E*t.C0^2)
  (gap65:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<80501)
  (back:∀y∈W,8*(limit+bonus)+5*Motion48.mass g Az y≤8*(Motion48.gap u y).natDegree+5*ℓ):
  (p.r₀*p.r₁).derivative=0 → wedge71 p≠0 →
  let D:=(x.d u.z u.hz.mem).D
  let i:=excess v u.z
  let t:=v.t
  let r:=p.r u.z
  ∀f:Twin s,f.C0.derivative=0→
    Ready44 s r t U i limit ℓ bonus →
    Criteria60 (cost D) (317381+2*D.n3) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree limit →
    limit≤r.natDegree →
    GateLast71 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit →
    ∃V⊆W,W.card≤V.card+40000000∧Motion48.ResiduePacket71 u V:=by
  intro flat cw
  dsimp only
  intro t fc ok price db gate
  have fund:=ok.funds
  obtain ⟨d,N⟩:=FifthJet.native_exists K
  obtain ⟨dL,NL⟩:=FifthJet.native_exists L
  have selected65:=u.selectInitial51 x hq ch pa gap65 lmass all many wh hu ur hc
  dsimp only at selected65
  obtain ⟨Z₀,sub,sw,sz,lsz,inj,res50,pr,tight,pair,full,clean,weighted,strong⟩:=selected65
  have ct:=x.chart u.z u.hz.mem
  have cap:=x.kcap u.z u.hz.mem
  have H:=Roof47.roof48 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
  have mir:=Roof47.mirror_lift49 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
  have costs:=roofCost60 ct cap t fc tp (u.jet50 x hq ch.rt) (u.nodesReady50 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir
  obtain ⟨Y₁,sv,num,numKeep,A,a,recov,ad,bd,sm,szmix,szbeta⟩:=u.recover60 N NL (bonus:=bonus) x ch Z₀ sub sz inj U ct tp s cap
   res50 tight pair clean limit (fun y hy=>cut y (sw hy)) price costs weighted (by
      dsimp only
      intro y hy
      have sz6:6≤W.card:=by have:=Finset.card_image_le (s:=W) (f:=u.tag47);omega
      have hh:=u.clean_fit50 x hq ch all sz6 y (sw hy)
      have zz:=back y (sw hy)
      have cnt:=Finset.card_le_card (Finset.sdiff_subset (s:=fitsProjective47 (x.d u.z u.hz.mem).D (u.numer y) (u.denom y) v.t)
       (t:=Finset.univ.filter fun i=>g.k i=0))
      clear * - hh zz cnt
      unfold Motion48.gap at zz
      unfold loss44

      unfold denom at hh cnt
      omega) ok
  obtain ⟨y68,hy68⟩:=Finset.card_pos.mp (show 0<Z₀.card by omega)
  have ur68:=u.u_dvd50 x ch (all y68 (sw hy68)) hu ur
  obtain ⟨t₀,sd,short⟩:=u.survey60 N NL x ltop Z₀ sub inj U ur68 limit (fun y hy=>cut y (sw hy))
    pr tp pair (fund.zlo.trans (by decide)) strong Y₁ sv num A a recov hq ad bd ⟨sm,szmix⟩ fund.thi ct cap t
  have aux:∃V':K[X],(x.d u.z u.hz.mem).D.gj 2=U*V'∧IsCoprime (p.r u.z) V':=by
   refine ⟨V*j.A,?_,hc.mul_right ch.ra⟩
   rw[←x.a _ u.hz.mem,j.ea _ u.hz.mem,hu];ring
  by_cases top:t₀.tier.e=15
  ·exact (t₀.solveLast71 (gift:=0) NL top (.inl (by norm_num)) sd (fun he=>Survey.leadingDiv60 t₀ t recov he) t fc tp (u.jet50 x hq ch.rt) (u.nodesReady50 x hq ch.rt pa tp)
      u.hz.rn un ur ch.rt cp (dsp t) H mir aux fund price.1 db gate).elim
  have hi:=t₀.tier.high
  have hb:=t₀.tier.bd
  rw[natDegree_map_eq_of_injective (Polynomial.map_injective ι (ι).injective)] at hb
  have ba:A.natDegree≤14:=by omega
  obtain ⟨m,n⟩:=Motion48.split_flat flat
  obtain ⟨W₀,sw₀,c₀,pk⟩:=u.packet71 N hq sub inj sv A a ad ba recov sm szbeta fund.zlo fund.blo fund.ilo fund.thi ct m n cw
  obtain ⟨V₀,ss,cs,ps⟩:=u.extend71 hq (W:=W) (fun y hy=>(all y hy).mem) (sw₀.trans sw) pk
  rw[Finset.card_image_of_injOn (inj.mono (show (↑W₀:Set K)⊆↑Z₀ from sw₀))] at cs
  exact ⟨V₀,ss,by omega,ps⟩

end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 950000
variable {s:KerD45Syzygy D} {t:K[X]}
open B6407Prefix.Sphere47 Family47.LinearJet.Pencil.Reduced.Roof47
open Twin.Cool.Link.Root Darboux51.Sections51.Move51
open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)

section
open Darboux51.Push (Criteria60 rates60)
open B6407Prefix.Sphere47.Crop51
open Family47.LinearJet.Pencil.Reduced.Equiv
set_option maxHeartbeats 2000000
theorem offerAll60 (hc:cost D≤292800) (unpaid:AbInput47 s) (tp:TInput47 D t) (r U:K[X]) (i l c ℓ:ℕ)
  (du:U.natDegree≤r.natDegree) (jG:Tloss47 D t≤(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:JetRoof48 D i) (lm:l≤D.n0) (lim:c≤r.natDegree) (elm:ℓ≤D.n0) (elp:ℓ≤l+9)
  (wide:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+10*D.n3+(off s).card+
   5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (extra:research44 s t r U i c ℓ)
  {packet:ℕ→ℕ→Prop} (liftPacket:∀c₂ bonus:ℕ,(researchShort71 s t r U i c ℓ→False) →
    seekPacket71 s t r U i c₂ D.n0 bonus (packet c₂ bonus))
  (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+11*D.n3+
    5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (win:((¬Pulse51 D t (6262*l) 0 0 i 0)∧r.natDegree≤36 ∨
   (¬Pulse51 D t (6262*l) 0 0 i 1)∧c=r.natDegree ∨
   (36≤r.natDegree∧Denied51 D t r.natDegree i (decide (r.natDegree+D.n0≤3300)) l c)))
  (bad:¬Graph47.Ledger.shade49 D r t U i (2001+l+Tloss47 D t) c 507):
  AlternativeCold71 D t r.natDegree i r U (decide (r.natDegree+D.n0≤3300)) packet l c:=by
 have l71:=unpaid.low65.2
 have mu63:=unpaid.mu63
 obtain ⟨f,fc,_,high,short,_,sh41,tail,r71a,r71b,_⟩:=unpaid
 have lo:=D.hWF_lo
 norm_num[wY] at lo
 have n:cost D=D.W_F-5242874:=by unfold cost;rw[show wY=1048575 from rfl];omega
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by omega
 have gT:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) tp.tn
 have jt:=Tloss47_t D tp.tn
 obtain ⟨_,_,a0,_,e0,_⟩:=tp.charges
 have ht:=Family47.LinearJet.Pencil.move_core47 (D:=D) (T₀:=t) ⟨a0,e0⟩
 have rt:=H.1
 have g:(100000000*((D.W_F:ℤ)-5242874)+138298658*D.n0+129266102*D.n1+
   251046638*Tloss47 D t+160568235*t.natDegree+176824320*i+81673*(6262*l)≤
   31547371000000+120384304*(D.n3:ℤ)∧r.natDegree≤36) ∨
   (100000000*((D.W_F:ℤ)-5242874)+138298658*D.n0+129266102*D.n1+
   218679125*Tloss47 D t+148440476*t.natDegree+159122765*i+81673*(6262*l)≤
   31547371000000+120384304*(D.n3:ℤ)∧c=r.natDegree) ∨
   (r.natDegree+D.n0≤3300∧36≤ r.natDegree∧100000000*((D.W_F:ℤ)-5242874)+138298658*D.n0+129266102*D.n1+
   251046638*Tloss47 D t+160568235*t.natDegree+176824320*i+81673*(6262*l+10240*r.natDegree-8192*c)≤
   31547371000000+120384304*(D.n3:ℤ)+6555046127+660427630*r.natDegree) ∨
   (3301≤r.natDegree+D.n0∧36≤ r.natDegree∧100000000*((D.W_F:ℤ)-5242874)+138298658*D.n0+129266102*D.n1+
   251046638*Tloss47 D t+160568235*t.natDegree+176824320*i+81673*(6262*l+8880*r.natDegree-7104*c)≤
   31547371000000+120384304*(D.n3:ℤ)+6000000000+555046128*r.natDegree):=by
  clear * - win lo lim
  rcases win with ⟨s,h⟩|⟨s,h⟩|⟨lb,old,alt⟩
  ·apply Or.inl
   unfold Pulse51 B6430StrongFourthGates.Motion48.Pressure51 at s
   norm_num at s
   exact ⟨by omega,by omega⟩
  ·apply Or.inr;apply Or.inl
   unfold Pulse51 B6430StrongFourthGates.Motion48.Pressure51 at s
   norm_num at s
   exact ⟨by omega,by omega⟩
  have rn:r.natDegree≠0:=by omega
  clear alt
  unfold Pulse51 B6430StrongFourthGates.Motion48.Pressure51 at old
  by_cases tier:r.natDegree+D.n0≤3300
  ·apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨by omega,by omega,?_⟩
   norm_num [Pole48.Count.factor53,Pole48.Count.charged53,rn,tier] at old
   omega
  ·apply Or.inr; apply Or.inr; apply Or.inr; refine ⟨by omega,by omega,?_⟩
   norm_num [Pole48.Count.factor53,Pole48.Count.charged53,rn,tier] at old
   omega
 have tags:(tags47 D).card≤B6407H16Total.nativeExceptional D+D.n3:=by
  unfold B6407H16Total.nativeExceptional n3
  rw[←nativeExceptionalTwoSites_fibre]
  have sub:tags47 D ⊆ nativeExceptionalTwoSites D ∪ Finset.univ.filter (fun i=>3≤D.k i):=by
   intro i hi
   obtain ⟨_,two,ne⟩:=Finset.mem_filter.mp hi
   apply Finset.mem_union.mpr
   by_cases h:3≤D.k i
   ·exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,ne⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le (nativeExceptionalTwoSites D) (Finset.univ.filter (fun i=>3≤D.k i)))
 have gx:(100000000*((D.W_F:ℤ)-5242874)+138298658*(D.n0:ℤ)+129266102*(D.n1:ℤ)+251046638*(Tloss47 D t:ℤ)+160568235*(t.natDegree:ℤ)+176824320*(i:ℤ)+81673*(6262*(l:ℤ))≤
   31547371000000+120384304*(D.n3:ℤ)∧(r.natDegree:ℤ)≤36) ∨
   (100000000*((D.W_F:ℤ)-5242874)+138298658*(D.n0:ℤ)+129266102*(D.n1:ℤ)+218679125*(Tloss47 D t:ℤ)+148440476*(t.natDegree:ℤ)+159122765*(i:ℤ)+81673*(6262*(l:ℤ))≤
   31547371000000+120384304*(D.n3:ℤ)∧(c:ℤ)=(r.natDegree:ℤ)) ∨
   ((r.natDegree:ℤ)+(D.n0:ℤ)≤3300∧36≤ (r.natDegree:ℤ)∧100000000*((D.W_F:ℤ)-5242874)+2298235*(((tags47 D).card:ℤ)-(D.n3:ℤ))+138041932*(D.n0:ℤ)+129266907*(D.n1:ℤ)+249619562*(Tloss47 D t:ℤ)+160517726*(t.natDegree:ℤ)+176774920*(i:ℤ)+
   81673*(6262*(l:ℤ)+10240*(r.natDegree:ℤ)-8192*(c:ℤ))≤ 31549431071574+120384519*(D.n3:ℤ)+9362682251+660566222*(r.natDegree:ℤ)) ∨
   (3301≤(r.natDegree:ℤ)+(D.n0:ℤ)∧36≤ (r.natDegree:ℤ)∧100000000*((D.W_F:ℤ)-5242874)+2298235*(((tags47 D).card:ℤ)-(D.n3:ℤ))+138041932*(D.n0:ℤ)+129266907*(D.n1:ℤ)+249619562*(Tloss47 D t:ℤ)+160517726*(t.natDegree:ℤ)+176774920*(i:ℤ)+
   81673*(6262*(l:ℤ)+8880*(r.natDegree:ℤ)-7104*(c:ℤ))≤ 31549431071574+120384519*(D.n3:ℤ)+8807519647+555162605*(r.natDegree:ℤ)) ∨
   ((r.natDegree:ℤ)+(D.n0:ℤ)≤3300∧36≤ (r.natDegree:ℤ)∧(c:ℤ)≤(r.natDegree:ℤ)∧27767483*(D.n0:ℤ)+44000000*(D.n3:ℤ)+11248380175964 ≤35706270*((D.W_F:ℤ)-5242874)+36332517*(D.n1:ℤ)+98307696*(r.natDegree:ℤ)+27439096*(t.natDegree:ℤ)+11391458*(i:ℤ)+67452644*(Tloss47 D t:ℤ)+164452644*(D.n0:ℤ)∧100000000*((D.W_F:ℤ)-5242874)+138298658*(D.n0:ℤ)+129266102*(D.n1:ℤ)+251046638*(Tloss47 D t:ℤ)+160568235*(t.natDegree:ℤ)+176824320*(i:ℤ)+
   81673*(6262*(l:ℤ)+10860*(r.natDegree:ℤ)-8812*(c:ℤ))≤ 31547371000000+120384304*(D.n3:ℤ)+24555046127+660427630*(r.natDegree:ℤ)) ∨
   (3301≤(r.natDegree:ℤ)+(D.n0:ℤ)∧36≤ (r.natDegree:ℤ)∧(c:ℤ)≤(r.natDegree:ℤ)∧27767483*(D.n0:ℤ)+44000000*(D.n3:ℤ)+11248380175964 ≤35706270*((D.W_F:ℤ)-5242874)+36332517*(D.n1:ℤ)+98307696*(r.natDegree:ℤ)+27439096*(t.natDegree:ℤ)+11391458*(i:ℤ)+67452644*(Tloss47 D t:ℤ)+164452644*(D.n0:ℤ)∧100000000*((D.W_F:ℤ)-5242874)+138298658*(D.n0:ℤ)+129266102*(D.n1:ℤ)+251046638*(Tloss47 D t:ℤ)+160568235*(t.natDegree:ℤ)+176824320*(i:ℤ)+
   81673*(6262*(l:ℤ)+9500*(r.natDegree:ℤ)-7724*(c:ℤ))≤ 31547371000000+120384304*(D.n3:ℤ)+24000000000+555046128*(r.natDegree:ℤ)):=by
  clear * - win lo lim tags
  rcases win with ⟨s,h⟩|⟨s,h⟩|⟨lb,old,alt⟩
  ·apply Or.inl
   unfold Pulse51 B6430StrongFourthGates.Motion48.Pressure51 at s
   norm_num at s
   exact ⟨by omega,by omega⟩
  ·apply Or.inr;apply Or.inl
   unfold Pulse51 B6430StrongFourthGates.Motion48.Pressure51 at s
   norm_num at s
   exact ⟨by omega,by omega⟩
  have rn:r.natDegree≠0:=by omega
  rcases alt with alt|⟨weak,alt⟩
  ·clear old
   unfold PulseExc51 B6430StrongFourthGates.Motion48.Exc73.Pressure51 at alt
   by_cases tier:r.natDegree+D.n0≤3300
   ·apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨by omega,by omega,?_⟩
    norm_num [Pole48.Count.factor53,Pole48.Count.charged53,rn,tier] at alt
    omega
   ·apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨by omega,by omega,?_⟩
    norm_num [Pole48.Count.factor53,Pole48.Count.charged53,rn,tier] at alt
    omega
  ·clear old
   unfold Weak51 at weak
   unfold Pulse51 B6430StrongFourthGates.Motion48.Pressure51 at alt
   by_cases tier:r.natDegree+D.n0≤3300
   ·apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨by omega,by omega,by omega,by omega,?_⟩
    norm_num [Pole48.Count.factor53,Pole48.Count.charged53,rn,tier] at alt
    omega
   ·apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; refine ⟨by omega,by omega,by omega,by omega,?_⟩
    norm_num [Pole48.Count.factor53,Pole48.Count.charged53,rn,tier] at alt
    omega
 have p:=moveCuts60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i)
   (Tloss47 D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast Tloss47_n D t) (Int.natCast_nonneg _) mu63 (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by rw[nc];exact tail)
   (by rw[nc];exact r71a) (by rw[nc];exact r71b)
   (by rw[nc];clear * - ht rt;unfold HeightSlack47;lia)
   (by rw[nc];unfold Graph47.Ledger.shade49 Graph47.Ledger.tCut50 at bad;clear * - bad gT;lia)
   (by rw[nc];exact gx) (by exact_mod_cast hc)
 have due:GateShort71 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t)
   (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c:=by
  unfold GateShort71
  exact_mod_cast p
 have cash:=quarticCash60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i)
   (Tloss47 D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card l71 mu63
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast Tloss47_n D t) (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear * - ht rt;unfold HeightSlack47;lia)
   (by rw[nc];unfold Graph47.Ledger.shade49 Graph47.Ledger.tCut50 at bad;clear * - bad gT;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
 have cuts:=blendCuts60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i)
   (Tloss47 D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast Tloss47_n D t) (by exact_mod_cast short)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear * - ht rt;unfold HeightSlack47;lia)
   (by rw[nc];unfold Graph47.Ledger.shade49 Graph47.Ledger.tCut50 at bad;clear * - bad gT;lia)
   (by rw[nc];clear * - g;lia)
 obtain ⟨tlo,thi,blo,zlo,ilo,mix,room65,reserve,bound,time⟩:=cash
 have fund:Funds44 (cost D) r.natDegree t.natDegree i:=
  ⟨by exact_mod_cast tlo,by exact_mod_cast thi,by exact_mod_cast blo,
   by exact_mod_cast zlo,by exact_mod_cast ilo,by exact_mod_cast mix,by exact_mod_cast room65⟩
 have rd:Ready44 s r t U i c ℓ:=
  ⟨elm,du,fund,by rw [Nat.mul_zero,Nat.add_zero];exact_mod_cast reserve,by exact_mod_cast bound,by exact_mod_cast time,Or.inr H⟩
 have price₀:Criteria60 (cost D) (317381+2*D.n3) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree c:=by
  obtain ⟨j,price⟩:=rates60 (cost D) (317381+2*(D.n3:ℤ)) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t) ℓ
    (EuclideanDomain.gcd t (D.gj 0)).natDegree c cuts
  refine ⟨by exact_mod_cast j,?_⟩
  push_cast at price ⊢
  exact price
 have blocked:researchShort71 s t r U i c ℓ→False:=fun r0=>r0 f fc rd price₀ lim due
 by_cases ng:Gate60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t)
   (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c
 ·exact (extra f fc rd price₀ lim ng).elim
 have pair:=pairedCash60x71 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i)
   (Tloss47 D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast Tloss47_n D t) (Int.natCast_nonneg _) mu63 (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by rw[nc];exact tail)
   (by rw[nc];exact r71a) (by rw[nc];exact r71b)
   (by rw[nc];clear * - ht rt;unfold HeightSlack47;lia)
   (by rw[nc];unfold Graph47.Ledger.shade49 Graph47.Ledger.tCut50 at bad;clear * - bad gT;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
   wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _) l71 (by
    intro mid
    apply ng
    unfold Gate60
    simp only[mul_zero,add_zero]
    refine ⟨?_,?_,?_⟩
    ·exact_mod_cast p.1
    ·exact_mod_cast mid
    ·exact_mod_cast p.2.2)
 obtain ⟨db,cp,ok,go⟩:=pair
 have bd:36<r.natDegree:=by exact_mod_cast db
 have wk73:Weak51 D t r.natDegree i:=by
  by_contra bad73
  apply ng
  unfold Gate60
  refine ⟨?_,?_,?_⟩
  ·simpa only[mul_zero,add_zero] using due.1
  ·unfold Weak51 at bad73
   clear * - bad73 n elm
   omega
  ·exact due.2.2
 refine ⟨⟨bd,wk73⟩,by exact_mod_cast cp,?_,?_⟩
 ·unfold Pulse51 B6430StrongFourthGates.Motion48.Pressure51
  clear * - ok n bd lim
  by_cases tier:r.natDegree+D.n0≤3300
  ·simp only[Pole48.Count.factor53,Pole48.Count.charged53,decide_eq_true tier,if_true]
   split_ifs <;>lia
  simp only[Pole48.Count.factor53,Pole48.Count.charged53,decide_eq_false tier,Bool.false_eq_true,if_false]
  split_ifs <;>lia
 intro l₂ c₂ lm₂ lim₂ _ fail c₀ l₀ ord₀ fail₀
 have gates:=go l₂ c₂ (Int.natCast_nonneg _) (by exact_mod_cast lm₂) (Int.natCast_nonneg _) (by exact_mod_cast lim₂)
 obtain ⟨payments,criteria,gate₁₅,sep⟩:=gates (by
  unfold Pulse51 B6430StrongFourthGates.Motion48.Pressure51 at fail
  clear * - fail n bd lim₂
  by_cases tier:r.natDegree+D.n0≤3300
  ·simp only[Pole48.Count.factor53,Pole48.Count.charged53,decide_eq_true tier,if_true] at fail
   split_ifs at fail<;>lia
  simp only[Pole48.Count.factor53,Pole48.Count.charged53,decide_eq_false tier,Bool.false_eq_true,if_false] at fail
  split_ifs at fail<;>lia) c₀ (Int.natCast_nonneg _) (by exact_mod_cast ord₀) (by
  have lim₀:=ord₀.trans lim₂
  unfold Pulse51 B6430StrongFourthGates.Motion48.Pressure51 at fail₀
  clear * - fail₀ n bd lim₀
  by_cases tier:r.natDegree+D.n0≤3300
  ·simp only[Pole48.Count.factor53,Pole48.Count.charged53,decide_eq_true tier,if_true] at fail₀
   split_ifs at fail₀<;>lia
  simp only[Pole48.Count.factor53,Pole48.Count.charged53,decide_eq_false tier,Bool.false_eq_true,if_false] at fail₀
  split_ifs at fail₀<;>lia)
 refine ⟨?_,?_⟩
 ·obtain ⟨_,_,_,_,_,_,_,reserve₂,bound₂,time₂⟩:=payments
  have res73:4487180905+38900*D.n3+4850*(off s).card+202575*i+285442*r.natDegree+54248*U.natDegree+
     369075*t.natDegree+63848*(EuclideanDomain.gcd t (D.gj 0)).natDegree+216596*D.n0+216596*Tloss47 D t <
     19027*cost D+17054*D.n1+401784*c₀+20254*D.n0+302400*((5*(D.n0-l₂)+8*(c₂-c₀))/8):=by
    clear * - reserve₂ lm₂ ord₀
    omega
  refine liftPacket c₀ _ blocked f fc ⟨le_rfl,du,fund,res73,by exact_mod_cast bound₂,by exact_mod_cast time₂,Or.inr H⟩ ?_ (ord₀.trans lim₂) ?_
  ·obtain ⟨j,price⟩:=rates60 (cost D) (317381+2*(D.n3:ℤ)) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t) D.n0
     (EuclideanDomain.gcd t (D.gj 0)).natDegree c₀ criteria
   refine ⟨by exact_mod_cast j,?_⟩
   push_cast at price ⊢
   exact price
  ·unfold GateLast71
   exact_mod_cast gate₁₅
 ·intro pos
  have hh:((c₂:ℤ)+360≤(r.natDegree:ℤ)):=by
   apply sep
   unfold Pulse51 B6430StrongFourthGates.Motion48.Pressure51 at pos
   clear * - pos n bd lim₂
   by_cases tier:r.natDegree+D.n0≤3300
   ·simp only[Pole48.Count.factor53,Pole48.Count.charged53,decide_eq_true tier,if_true] at pos
    split_ifs at pos<;>lia
   simp only[Pole48.Count.factor53,Pole48.Count.charged53,decide_eq_false tier,Bool.false_eq_true,if_false] at pos
   split_ifs at pos<;>lia
  exact_mod_cast hh

end
section
open Darboux51.Push (Criteria60 rates60)
open B6407Prefix.Sphere47.Crop51
open Family47.LinearJet.Pencil.Reduced.Equiv
set_option maxHeartbeats 2000000
theorem offerHot68 (hc:292800≤cost D) (unpaid:AbInput47 s) (tp:TInput47 D t) (r U:K[X]) (i l c ℓ:ℕ)
  (du:U.natDegree≤r.natDegree) (jG:Tloss47 D t≤(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:JetRoof48 D i) (lm:l≤D.n0) (lim:c≤r.natDegree) (elm:ℓ≤D.n0) (elp:ℓ≤l+9)
  (wide:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+10*D.n3+(off s).card+
   5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (extra:research44 s t r U i c ℓ)
  {packet:ℕ→ℕ→Prop} (liftPacket:∀c₂ bonus:ℕ,(researchShort71 s t r U i c ℓ→False) →
    seekPacket71 s t r U i c₂ D.n0 bonus (packet c₂ bonus))
  (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+11*D.n3+
    5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (win:((¬Pulse68 D t (5580*l) 0 0 i 0)∧r.natDegree≤36 ∨
   (¬Pulse68 D t (5580*l) 0 0 i 1)∧c=r.natDegree ∨
   (36≤r.natDegree∧Denied68 D t r.natDegree i false l c)))
  (bad:¬Graph47.Ledger.shade49 D r t U i (2001+l+Tloss47 D t) c 507):
  AlternativeHot71 D t r.natDegree i r U false packet l c:=by
 have mu63:=unpaid.mu63
 obtain ⟨f,fc,_,high,short,_,sh41,tail,r71a,r71b,_⟩:=unpaid
 have lo:=D.hWF_lo
 norm_num[wY] at lo
 have n:cost D=D.W_F-5242874:=by unfold cost;rw[show wY=1048575 from rfl];omega
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by omega
 have gT:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) tp.tn
 have jt:=Tloss47_t D tp.tn
 obtain ⟨_,_,a0,_,e0,_⟩:=tp.charges
 have ht:=Family47.LinearJet.Pencil.move_core47 (D:=D) (T₀:=t) ⟨a0,e0⟩
 have rt:=H.1
 have g:(100000000*((D.W_F:ℤ)-5242874)+129726556*D.n0+125922957*D.n1+
   272443669*Tloss47 D t+206131760*t.natDegree+226998501*i+91946*(5580*l)≤
   31539876000000+121346492*(D.n3:ℤ)∧r.natDegree≤36) ∨
   (100000000*((D.W_F:ℤ)-5242874)+129726556*D.n0+125922957*D.n1+
   230893104*Tloss47 D t+190563209*t.natDegree+204274803*i+91946*(5580*l)≤
   31539876000000+121346492*(D.n3:ℤ)∧c=r.natDegree) ∨
   (236000≤((D.W_F:ℤ)-5242874)∧36≤ r.natDegree∧100000000*((D.W_F:ℤ)-5242874)+129726556*D.n0+125922957*D.n1+
   272443669*Tloss47 D t+206131760*t.natDegree+226998501*i+91946*(5580*l+8210*r.natDegree-6568*c)≤
   31539876000000+121346492*(D.n3:ℤ)+5453247159+542499863*r.natDegree) ∨
   (((D.W_F:ℤ)-5242874)≤236000∧36≤ r.natDegree∧100000000*((D.W_F:ℤ)-5242874)+129726556*D.n0+125922957*D.n1+
   272443669*Tloss47 D t+206131760*t.natDegree+226998501*i+91946*(5580*l+8210*r.natDegree-6568*c)≤
   31539876000000+121346492*(D.n3:ℤ)+5453247159+542499863*r.natDegree):=by
  clear * - win lo lim
  rcases win with ⟨s,h⟩|⟨s,h⟩|⟨lb,old,alt⟩
  ·apply Or.inl
   unfold Pulse68 B6430StrongFourthGates.Motion68.Pressure51 at s
   norm_num at s
   exact ⟨by omega,by omega⟩
  ·apply Or.inr;apply Or.inl
   unfold Pulse68 B6430StrongFourthGates.Motion68.Pressure51 at s
   norm_num at s
   exact ⟨by omega,by omega⟩
  have rn:r.natDegree≠0:=by omega
  clear alt
  unfold Pulse68 B6430StrongFourthGates.Motion68.Pressure51 at old
  by_cases tier:236000≤(D.W_F:ℤ)-5242874
  ·apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨by omega,by omega,?_⟩
   norm_num [Pole48.Count68.factor53,Pole48.Count68.charged53,rn] at old
   omega
  ·apply Or.inr; apply Or.inr; apply Or.inr; refine ⟨by omega,by omega,?_⟩
   norm_num [Pole48.Count68.factor53,Pole48.Count68.charged53,rn] at old
   omega
 have tags:(tags47 D).card≤B6407H16Total.nativeExceptional D+D.n3:=by
  unfold B6407H16Total.nativeExceptional n3
  rw[←nativeExceptionalTwoSites_fibre]
  have sub:tags47 D ⊆ nativeExceptionalTwoSites D ∪ Finset.univ.filter (fun i=>3≤D.k i):=by
   intro i hi
   obtain ⟨_,two,ne⟩:=Finset.mem_filter.mp hi
   apply Finset.mem_union.mpr
   by_cases h:3≤D.k i
   ·exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,ne⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le (nativeExceptionalTwoSites D) (Finset.univ.filter (fun i=>3≤D.k i)))
 have gx:(100000000*((D.W_F:ℤ)-5242874)+129726556*(D.n0:ℤ)+125922957*(D.n1:ℤ)+272443669*(Tloss47 D t:ℤ)+206131760*(t.natDegree:ℤ)+226998501*(i:ℤ)+91946*(5580*(l:ℤ))≤
   31539876000000+121346492*(D.n3:ℤ)∧(r.natDegree:ℤ)≤36) ∨
   (100000000*((D.W_F:ℤ)-5242874)+129726556*(D.n0:ℤ)+125922957*(D.n1:ℤ)+230893104*(Tloss47 D t:ℤ)+190563209*(t.natDegree:ℤ)+204274803*(i:ℤ)+91946*(5580*(l:ℤ))≤
   31539876000000+121346492*(D.n3:ℤ)∧(c:ℤ)=(r.natDegree:ℤ)) ∨
   (236000≤((D.W_F:ℤ)-5242874)∧36≤ (r.natDegree:ℤ)∧100000000*((D.W_F:ℤ)-5242874)+1448987*(((tags47 D).card:ℤ)-(D.n3:ℤ))+129816120*(D.n0:ℤ)+125923647*(D.n1:ℤ)+270814051*(Tloss47 D t:ℤ)+206073207*(t.natDegree:ℤ)+226940200*(i:ℤ)+
   91946*(5580*(l:ℤ)+8210*(r.natDegree:ℤ)-6568*(c:ℤ))≤ 31541749832769+121346560*(D.n3:ℤ)+9857893944+542612421*(r.natDegree:ℤ)) ∨
   (((D.W_F:ℤ)-5242874)≤236000∧36≤ (r.natDegree:ℤ)∧100000000*((D.W_F:ℤ)-5242874)+1448987*(((tags47 D).card:ℤ)-(D.n3:ℤ))+129816120*(D.n0:ℤ)+125923647*(D.n1:ℤ)+270814051*(Tloss47 D t:ℤ)+206073207*(t.natDegree:ℤ)+226940200*(i:ℤ)+
   91946*(5580*(l:ℤ)+8210*(r.natDegree:ℤ)-6568*(c:ℤ))≤ 31541749832769+121346560*(D.n3:ℤ)+9857893944+542612421*(r.natDegree:ℤ)) ∨
   (236000≤((D.W_F:ℤ)-5242874)∧36≤ (r.natDegree:ℤ)∧(c:ℤ)≤(r.natDegree:ℤ)∧27767483*(D.n0:ℤ)+44000000*(D.n3:ℤ)+11248380175964 ≤35706270*((D.W_F:ℤ)-5242874)+36332517*(D.n1:ℤ)+98307696*(r.natDegree:ℤ)+27439096*(t.natDegree:ℤ)+11391458*(i:ℤ)+67452644*(Tloss47 D t:ℤ)+164452644*(D.n0:ℤ)∧100000000*((D.W_F:ℤ)-5242874)+129726556*(D.n0:ℤ)+125922957*(D.n1:ℤ)+272443669*(Tloss47 D t:ℤ)+206131760*(t.natDegree:ℤ)+226998501*(i:ℤ)+
   91946*(5580*(l:ℤ)+10410*(r.natDegree:ℤ)-8768*(c:ℤ))≤ 31539876000000+121346492*(D.n3:ℤ)+9805747159+565235863*(r.natDegree:ℤ)) ∨
   (((D.W_F:ℤ)-5242874)≤236000∧36≤ (r.natDegree:ℤ)∧(c:ℤ)≤(r.natDegree:ℤ)∧27767483*(D.n0:ℤ)+44000000*(D.n3:ℤ)+11248380175964 ≤35706270*((D.W_F:ℤ)-5242874)+36332517*(D.n1:ℤ)+98307696*(r.natDegree:ℤ)+27439096*(t.natDegree:ℤ)+11391458*(i:ℤ)+67452644*(Tloss47 D t:ℤ)+164452644*(D.n0:ℤ)∧100000000*((D.W_F:ℤ)-5242874)+129726556*(D.n0:ℤ)+125922957*(D.n1:ℤ)+272443669*(Tloss47 D t:ℤ)+206131760*(t.natDegree:ℤ)+226998501*(i:ℤ)+
   91946*(5580*(l:ℤ)+10410*(r.natDegree:ℤ)-8768*(c:ℤ))≤ 31539876000000+121346492*(D.n3:ℤ)+9805747159+565235863*(r.natDegree:ℤ)):=by
  clear * - win lo lim tags
  rcases win with ⟨s,h⟩|⟨s,h⟩|⟨lb,old,alt⟩
  ·apply Or.inl
   unfold Pulse68 B6430StrongFourthGates.Motion68.Pressure51 at s
   norm_num at s
   exact ⟨by omega,by omega⟩
  ·apply Or.inr;apply Or.inl
   unfold Pulse68 B6430StrongFourthGates.Motion68.Pressure51 at s
   norm_num at s
   exact ⟨by omega,by omega⟩
  have rn:r.natDegree≠0:=by omega
  rcases alt with alt|⟨weak,alt⟩
  ·clear old
   unfold PulseExc68 B6430StrongFourthGates.Motion68.Exc73.Pressure51 at alt
   by_cases tier:236000≤(D.W_F:ℤ)-5242874
   ·apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨by omega,by omega,?_⟩
    norm_num [Pole48.Count68.factor53,Pole48.Count68.charged53,rn] at alt
    omega
   ·apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨by omega,by omega,?_⟩
    norm_num [Pole48.Count68.factor53,Pole48.Count68.charged53,rn] at alt
    omega
  ·clear old
   unfold Weak68 at weak
   unfold Pulse68 B6430StrongFourthGates.Motion68.Pressure51 at alt
   by_cases tier:236000≤(D.W_F:ℤ)-5242874
   ·apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨by omega,by omega,by omega,by omega,?_⟩
    norm_num [Pole48.Count68.factor53,Pole48.Count68.charged53,rn] at alt
    omega
   ·apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; refine ⟨by omega,by omega,by omega,by omega,?_⟩
    norm_num [Pole48.Count68.factor53,Pole48.Count68.charged53,rn] at alt
    omega
 have p:=moveCuts68 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i)
   (Tloss47 D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast Tloss47_n D t) (Int.natCast_nonneg _) mu63 (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by rw[nc];exact tail)
   (by rw[nc];exact r71a) (by rw[nc];exact r71b)
   (by rw[nc];clear * - ht rt;unfold HeightSlack47;lia)
   (by rw[nc];unfold Graph47.Ledger.shade49 Graph47.Ledger.tCut50 at bad;clear * - bad gT;lia)
   (by rw[nc];exact gx) (by exact_mod_cast hc)
 have due:GateShort71 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t)
   (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c:=by
  unfold GateShort71
  exact_mod_cast p
 have cash:=quarticCash68 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i)
   (Tloss47 D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card mu63
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast Tloss47_n D t) (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear * - ht rt;unfold HeightSlack47;lia)
   (by rw[nc];unfold Graph47.Ledger.shade49 Graph47.Ledger.tCut50 at bad;clear * - bad gT;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
 have cuts:=blendCuts68 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i)
   (Tloss47 D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast Tloss47_n D t) (by exact_mod_cast short)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear * - ht rt;unfold HeightSlack47;lia)
   (by rw[nc];unfold Graph47.Ledger.shade49 Graph47.Ledger.tCut50 at bad;clear * - bad gT;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
 obtain ⟨tlo,thi,blo,zlo,ilo,mix,room65,reserve,bound,time⟩:=cash
 have fund:Funds44 (cost D) r.natDegree t.natDegree i:=
  ⟨by exact_mod_cast tlo,by exact_mod_cast thi,by exact_mod_cast blo,
   by exact_mod_cast zlo,by exact_mod_cast ilo,by exact_mod_cast mix,by exact_mod_cast room65⟩
 have rd:Ready44 s r t U i c ℓ:=
  ⟨elm,du,fund,by rw [Nat.mul_zero,Nat.add_zero];exact_mod_cast reserve,by exact_mod_cast bound,by exact_mod_cast time,Or.inr H⟩
 have price₀:Criteria60 (cost D) (317381+2*D.n3) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree c:=by
  obtain ⟨j,price⟩:=rates60 (cost D) (317381+2*(D.n3:ℤ)) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t) ℓ
    (EuclideanDomain.gcd t (D.gj 0)).natDegree c cuts
  refine ⟨by exact_mod_cast j,?_⟩
  push_cast at price ⊢
  exact price
 have blocked:researchShort71 s t r U i c ℓ→False:=fun r0=>r0 f fc rd price₀ lim due
 by_cases ng:Gate60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t)
   (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c
 ·exact (extra f fc rd price₀ lim ng).elim
 have pair:=pairedCash68x71 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i)
   (Tloss47 D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast Tloss47_n D t) (Int.natCast_nonneg _) mu63 (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by rw[nc];exact tail)
   (by rw[nc];exact r71a) (by rw[nc];exact r71b)
   (by rw[nc];clear * - ht rt;unfold HeightSlack47;lia)
   (by rw[nc];unfold Graph47.Ledger.shade49 Graph47.Ledger.tCut50 at bad;clear * - bad gT;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
   wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _) (by
    intro mid
    apply ng
    unfold Gate60
    simp only[mul_zero,add_zero]
    refine ⟨?_,?_,?_⟩
    ·exact_mod_cast p.1
    ·exact_mod_cast mid
    ·exact_mod_cast p.2.2)
 obtain ⟨db,cp,ok,go⟩:=pair
 have bd:36<r.natDegree:=by exact_mod_cast db
 have wk73:Weak68 D t r.natDegree i:=by
  by_contra bad73
  apply ng
  unfold Gate60
  refine ⟨?_,?_,?_⟩
  ·simpa only[mul_zero,add_zero] using due.1
  ·unfold Weak68 at bad73
   clear * - bad73 n elm
   omega
  ·exact due.2.2
 refine ⟨⟨bd,wk73⟩,by exact_mod_cast cp,?_,?_⟩
 ·unfold Pulse68 B6430StrongFourthGates.Motion68.Pressure51
  clear * - ok n bd lim
  simp only[Pole48.Count68.factor53,Pole48.Count68.charged53,Bool.false_eq_true,if_false]
  split_ifs <;>lia
 intro l₂ c₂ lm₂ lim₂ _ fail c₀ l₀ ord₀ fail₀
 have gates:=go l₂ c₂ (Int.natCast_nonneg _) (by exact_mod_cast lm₂) (Int.natCast_nonneg _) (by exact_mod_cast lim₂)
 obtain ⟨payments,criteria,gate₁₅,sep⟩:=gates (by
  unfold Pulse68 B6430StrongFourthGates.Motion68.Pressure51 at fail
  clear * - fail n bd lim₂
  simp only[Pole48.Count68.factor53,Pole48.Count68.charged53,Bool.false_eq_true,if_false] at fail
  split_ifs at fail<;>lia) c₀ (Int.natCast_nonneg _) (by exact_mod_cast ord₀) (by
  have lim₀:=ord₀.trans lim₂
  unfold Pulse68 B6430StrongFourthGates.Motion68.Pressure51 at fail₀
  clear * - fail₀ n bd lim₀
  simp only[Pole48.Count68.factor53,Pole48.Count68.charged53,Bool.false_eq_true,if_false] at fail₀
  split_ifs at fail₀<;>lia)
 refine ⟨?_,?_⟩
 ·obtain ⟨_,_,_,_,_,_,_,reserve₂,bound₂,time₂⟩:=payments
  have res73:4487180905+38900*D.n3+4850*(off s).card+202575*i+285442*r.natDegree+54248*U.natDegree+
     369075*t.natDegree+63848*(EuclideanDomain.gcd t (D.gj 0)).natDegree+216596*D.n0+216596*Tloss47 D t <
     19027*cost D+17054*D.n1+401784*c₀+20254*D.n0+302400*((5*(D.n0-l₂)+8*(c₂-c₀))/8):=by
    clear * - reserve₂ lm₂ ord₀
    omega
  refine liftPacket c₀ _ blocked f fc ⟨le_rfl,du,fund,res73,by exact_mod_cast bound₂,by exact_mod_cast time₂,Or.inr H⟩ ?_ (ord₀.trans lim₂) ?_
  ·obtain ⟨j,price⟩:=rates60 (cost D) (317381+2*(D.n3:ℤ)) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Tloss47 D t) D.n0
     (EuclideanDomain.gcd t (D.gj 0)).natDegree c₀ criteria
   refine ⟨by exact_mod_cast j,?_⟩
   push_cast at price ⊢
   exact price
  ·unfold GateLast71
   exact_mod_cast gate₁₅
 ·intro pos
  have hh:(4352500000+22736000*(r.natDegree:ℤ)<202281200*((r.natDegree:ℤ)-c₂)):=by
   apply sep
   unfold Pulse68 B6430StrongFourthGates.Motion68.Pressure51 at pos
   clear * - pos n bd lim₂
   simp only[Pole48.Count68.factor53,Pole48.Count68.charged53,Bool.false_eq_true,if_false] at pos
   split_ifs at pos<;>lia
  clear * - hh
  omega

end
section
theorem aledger49 (unpaid:AbInput47 s) (tp:TInput47 D t)
  (r U:K[X]) (i:ℕ) (du:U.natDegree≤ r.natDegree) (jG:Tloss47 D t≤(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (qual:ℕ→ℕ→Prop) (H:JetRoof48 D i)
  (extra:∀l limit ℓ:ℕ,qual l limit→ℓ=min D.n0 (l+9)→
   Family47.LinearJet.Pencil.Reduced.Equiv.research44 s t r U i limit ℓ)
  (packet:ℕ→ℕ→Prop)
  (packetProof:∀l limit ℓ:ℕ,qual l limit→ℓ=min D.n0 (l+9)→
    ∀c bonus:ℕ,(Family47.LinearJet.Pencil.Reduced.Equiv.researchShort71 s t r U i limit ℓ→False) →
    Family47.LinearJet.Pencil.Reduced.Equiv.seekPacket71 s t r U i c D.n0 bonus (packet c bonus))
  (wide:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+10*D.n3+(off s).card+
   5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+11*D.n3+
   5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
  D.n0+D.n1+D.n3≤95486∧JoinedLedger68 D t r.natDegree U.natDegree i r U (fun l c=>c≤r.natDegree∧qual l c) false packet:=by
 rcases le_total (cost D) 292800 with hc|hc
 ·obtain ⟨ct,rm,sm,few,active⟩:=active60 hc unpaid tp r U i jG H cap
  refine ⟨ct,rm,sm,few,.inl ⟨rm,sm,few,active,?_⟩⟩
  intro l c lm lc win
  obtain ⟨lim,lc⟩:=lc
  let ℓ:=min D.n0 (l+9)
  have elm:ℓ≤D.n0:=min_le_left _ _
  have elp:ℓ≤l+9:=min_le_right _ _
  apply or_iff_not_imp_left.mpr
  intro bad
  exact offerAll60 hc unpaid tp r U i l c ℓ du jG H lm lim elm elp wide (extra l c ℓ lc rfl) (packetProof l c ℓ lc rfl) cap win bad
 ·obtain ⟨ct,rm,sm,few,active⟩:=active68 hc unpaid tp r U i jG H cap
  refine ⟨ct,rm,sm,few,.inr ⟨rm,sm,few,active,?_⟩⟩
  intro l c lm lc win
  obtain ⟨lim,lc⟩:=lc
  let ℓ:=min D.n0 (l+9)
  have elm:ℓ≤D.n0:=min_le_left _ _
  have elp:ℓ≤l+9:=min_le_right _ _
  apply or_iff_not_imp_left.mpr
  intro bad
  exact offerHot68 hc unpaid tp r U i l c ℓ du jG H lm lim elm elp wide (extra l c ℓ lc rfl) (packetProof l c ℓ lc rfl) cap win bad
