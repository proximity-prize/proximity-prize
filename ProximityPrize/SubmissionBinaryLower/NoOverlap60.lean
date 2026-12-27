import ProximityPrize.SubmissionBinaryLower.FourthPrRate48

local instance pricingForNoOverlap60 : ProximityPrize.SubmissionBinaryLower.Darboux51.Push.Pricing72 := ⟨false⟩

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 800000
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
open Anchor47 Roof47 B6430Wall1R
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
open Sphere47 Sphere47.Graph47 Sphere47.Graph47.Ledger N47 Affine60
open Projective47 (zcop zmap zapply)
local notation "L" => AlgebraicClosure K
variable {A R:K→ K[X]} {a b c i l:K} {n:ℕ} {o:L}
theorem det_low60 (ea:u.Express60 A R a i) (eb:u.Express60 A R b l)
 (ok:i≠l→n+Graph47.ord o (p.r u.z)≤Graph47.ord o (dif A R i l)):
 u.det47 a b≠0→n≤Graph47.ord o (u.det47 a b):=by
 intro nz
 obtain ⟨_,d,pa,sa⟩:=ea
 obtain ⟨_,e,pb,sb⟩:=eb
 have mul:=u.det_mul60 pa sa pb sb
 have nd:(d*e)*dif A R i l≠0:=mul ▸ mul_ne_zero u.hz.rn nz
 have il:i≠l:=by
  rintro rfl
  exact right_ne_zero_of_mul nd (by rw[dif,CharTwo.add_self_eq_zero])
 have hh:=congrArg (Graph47.ord o) mul
 rw[Graph47.ord_add o (mul_ne_zero u.hz.rn nz),Graph47.ord_add o nd] at hh
 have:=ok il
 omega
theorem det_top_all60 (hq:q=1∨q=2) (ea:u.Express60 A R a i) (eb:u.Express60 A R b l)
 (nn:0<n) (ok:i≠l→n≤width R v.t (excess v u.z) i l-(dif A R i l).natDegree):
 u.det47 a b≠0→(u.det47 a b).natDegree+n≤1048575+(p.r u.z).natDegree+v.t.natDegree:=by
 by_cases h:a=b
 ·subst b
  rw[u.detexpr60,sub_self,sub_self,map_zero,zero_mul,add_zero]
  exact fun z=>False.elim (z rfl)
 exact u.det_top60 hq ea eb h nn ok
theorem triple_top60 (ha:a∈u.V)
 (ab:u.det47 a b≠0→(u.det47 a b).natDegree+n≤1048575+(p.r u.z).natDegree+v.t.natDegree)
 (ac:u.det47 a c≠0→(u.det47 a c).natDegree+n≤1048575+(p.r u.z).natDegree+v.t.natDegree):
 (X:L[X])^n∣localP60 ((triple60 (fun y=>y^q) w.P a b c).map N47.ι) none:=by
 apply Ledger.top60
 intro nz
 have nd:=mul_ne_zero (u.dn ha) nz
 have ub:(u.denom a*triple60 (fun y=>y^q) w.P a b c).natDegree+n≤1048575+(p.r u.z).natDegree+v.t.natDegree:=by
  rw[u.tri_id60] at nd ⊢
  by_cases z:u.det47 a b=0
  ·rw[z,mul_zero,sub_zero] at nd ⊢
   exact (Nat.add_le_add_right (natDegree_C_mul_le _ _) _).trans (ac (right_ne_zero_of_mul nd))
  have u1:=(Nat.add_le_add_right (natDegree_C_mul_le (c^q-a^q) _) _).trans (ab z)
  by_cases t:u.det47 a c=0
  ·rw[t,mul_zero,zero_sub,natDegree_neg]
   exact u1
  have u2:=(Nat.add_le_add_right (natDegree_C_mul_le (b^q-a^q) _) _).trans (ac t)
  exact (Nat.add_le_add_right (natDegree_sub_le _ _) _).trans (by omega)
 rw[natDegree_mul (u.dn ha) nz,denom,natDegree_mul (u.good _ ha).rn v.tn] at ub
 rw[u.same a ha] at ub
 omega
theorem triple_low60 (hq:q=1∨q=2) (ch:Chosen u g B)
 (ha:a∈u.V) (ne:a≠b) (nn:0<n) (rn:zmap o (p.r a)≠0)
 (ab:u.det47 a b≠0→n≤Graph47.ord o (u.det47 a b))
 (ac:u.det47 a c≠0→n≤Graph47.ord o (u.det47 a c)):
 (X:L[X])^n∣localP60 ((triple60 (fun y=>y^q) w.P a b c).map N47.ι) (some o):=by
 have tn:zmap o v.t≠0:=by
  have e:=((zcop _ _).mp (u.pr_cop hq ch ne)) o
  rw[u.det_id,map_mul] at e
  refine e.resolve_right ?_
  intro h
  have:=ab (fun t=>right_ne_zero_of_mul h (by rw[t,map_zero]))
  rw[Graph47.ord_zero (right_ne_zero_of_mul h)] at this
  omega
 have den:zmap o (u.denom a)≠0:=by rw[denom,map_mul];exact mul_ne_zero rn tn
 have aux (x:K) (h:u.det47 a x≠0→n≤Graph47.ord o (u.det47 a x)):
  (X-C o)^n∣(u.det47 a x).map N47.ι:=by
  by_cases e:u.det47 a x=0
  ·simp[e]
  exact (le_rootMultiplicity_iff (Graph47.mapped e)).mp (h e)
 apply Ledger.finite60
 intro nz
 have ht:n≤Graph47.ord o (u.denom a*triple60 (fun y=>y^q) w.P a b c):=by
  apply (le_rootMultiplicity_iff (Graph47.mapped (mul_ne_zero (u.dn ha) nz))).mpr
  rw[u.tri_id60,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul]
  exact dvd_sub (dvd_mul_of_dvd_right (aux c ac) _) (dvd_mul_of_dvd_right (aux b ab) _)
 rwa [Graph47.ord_add o (mul_ne_zero (u.dn ha) nz),Graph47.ord_zero den,zero_add] at ht
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end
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
open Anchor47 Roof47 B6430Wall1R
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
open Sphere47 Sphere47.Graph47 Sphere47.Graph47.Ledger N47 Affine60
open Projective47 (zcop zmap zapply)
local notation "L" => AlgebraicClosure K
variable {A R:K→ K[X]} {a b c i l:K} {n:ℕ} {o:L}
section
theorem express_fit60 (e:u.Express60 A R a i)
 {k:I} (h:k∈fitsProjective47 D (A i) (R i*v.t) v.t):
 k∈fitsProjective47 D (u.numer a) (u.denom a) v.t:=by
 obtain ⟨_,d,ha,hb⟩:=e
 obtain ⟨m,t,y⟩:=Finset.mem_filter.mp h
 refine Finset.mem_filter.mpr ⟨m,t,?_⟩
 rw[ha,denom,hb,mul_assoc,eval_mul,y]
 simp only[eval_mul]
 ring
theorem regular_fit60 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (e:u.Express60 A R a i) {k:I}
 (lowk:1≤(x.d u.z u.hz.mem).D.k k)
 (hit:k∈fitsProjective47 (x.d u.z u.hz.mem).D (A i) (R i*v.t) v.t):
 (w.P a).eval (BinaryIRSProfile.domain k)=u₀ k+a^q*u₁ k:=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨_,t,r⟩:=Finset.mem_filter.mp (u.express_fit60 e hit)
 have yn (y:K) (h:y∈W):(u.denom y).eval (BinaryIRSProfile.domain k)≠0:=by
  rw[denom,eval_mul];exact mul_ne_zero (grid_unit47 (all _ h).sn k) t
 have zn:(u.denom u.z).eval (BinaryIRSProfile.domain k)≠0:=by
  rw[denom,eval_mul];exact mul_ne_zero (grid_unit47 ch.rn k) t
 have low:1≤g.k k:=by rw[←d.orders];exact lowk
 have h:=u.rigid x hq (fun y h=>(all y h).mem) sz k low yn zn a
 have r':(u.denom u.z).eval (BinaryIRSProfile.domain k)*(w.P a).eval (BinaryIRSProfile.domain k)+
  (v.u u.z a).eval (BinaryIRSProfile.domain k)=
  (u₀ k+u.z^q*u₁ k)*(u.denom a).eval (BinaryIRSProfile.domain k):=by
  rw[numer,eval_add,eval_mul,d.received] at r
  exact r
 apply mul_left_cancel₀ zn
 rw[mul_comm _ (u₀ k+a^q*u₁ k),←h,mul_comm _ (u₀ k+u.z^q*u₁ k),←r',add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem mark_fit60 {Y₀:Finset K} {Z₀:Finset I} {r t m h:K[X]} {s:ℕ}
 (b:Ledger Y₀ D A R r t m h s Z₀) {k:I} (reg:k∈Sphere47.regular D)
 (hi:i∈Y₀) (score:(b.d (some (N47.x k))).scored i [N47.y D k]):
 k∈fitsProjective47 D (A i) (R i*t) t:=by
 obtain ⟨_,hw,p⟩:=b.mark k reg
 have e:=p i hi
 by_contra hn
 have ne:k∉fitsProjective47 D (A i) (R i*t) t\Z₀:=fun h=>hn (Finset.mem_sdiff.mp h).1
 norm_num[Slot47.value,score,hw,kept50,flag,ne] at e
end
section
local notation "μ" => N47.ι
variable {M:Finset L} {Z₀:Finset I} {E H:Finset K} {G:K[X]} {ρ:K→ K}
section
theorem eval_map60 {a:K} {k:I} (hit:(w.P a).eval (BinaryIRSProfile.domain k)=u₀ k+a^q*u₁ k):
 ((w.P a).map μ).eval (N47.x k)=μ (u₀ k)+μ (a^q)*μ (u₁ k):=by
 rw[N47.x,eval_map_apply,hit,map_add,map_mul]
theorem joint_align60 (hq:q=1∨q=2) (ch:Chosen u g B)
 (b:Ledger H D A R (p.r u.z) v.t U G (excess v u.z) Z₀)
 (real:∀a∈E,ρ a∈H∧u.Express60 A R a (ρ a))
 (avoid:∀a∈E,∀o∈b.active60 M,zmap o (p.r a)≠0)
 (s:Option L) (k:List L) (hs:s∈places M) (hk:k∈(b.d s).d.keys):
 ∃d e:L[X],∀a∈E,(b.d s).scored (ρ a) k→
   (X:L[X])^(((b.d s).past k).card+1)∣localP60 ((w.P a).map μ) s-(d+C (μ (a^q))*e):=by
 have inj:Function.Injective (fun a:K=>μ (a^q)):=by
  intro a b h
  by_contra ne
  exact pow_ne60 hq ne (N47.ι.injective h)
 let q0 a:=a∈E∧(b.d s).scored (ρ a) k
 let n:=((b.d s).past k).card+1
 obtain ⟨d,e,match0⟩:=triple_fit60 _ (fun a=>localP60 ((w.P a).map μ) s) q0 n inj (by
  rintro a i j ⟨ha,sa⟩ ⟨hi,si⟩ ⟨hj,sj⟩ ne
  rw[←triple_local60 (fun y=>y^q) w.P]
  have step (l:K) (sl:(b.d s).scored (ρ l) k):n≤(b.d s).cnt (ρ a) (ρ l):=
   (b.d s).past_cnt hk sa sl
  have ra:=real a ha
  have ri:=real i hi
  have rj:=real j hj
  have nn:0<n:=Nat.succ_pos _
  cases s with
  | none=>
   apply u.triple_top60 ra.2.1
   ·exact u.det_top_all60 hq ra.2 ri.2 nn (fun h=>(step i si).trans (b.inp _ ra.1 _ ri.1 h))
   exact u.det_top_all60 hq ra.2 rj.2 nn (fun h=>(step j sj).trans (b.inp _ ra.1 _ rj.1 h))
  | some o=>
   have hm:o∈M:=by simpa [places] using hs
   have rn:=avoid a ha o (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,k,hk⟩))
   have on (j:K) (hj:j∈H) (h:ρ a≠j):
    (b.d (some o)).cnt (ρ a) j+Graph47.ord o (p.r u.z)≤Graph47.ord o (dif A R (ρ a) j):=by
    by_cases grid:o∈Finset.univ.image N47.x
    ·obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp grid
     exact b.atp k _ ra.1 _ hj h
    exact (b.out _ grid).2.2 _ ra.1 _ hj h
   apply u.triple_low60 hq ch ra.2.1 ne nn rn
   ·exact u.det_low60 ra.2 ri.2 (fun h=>(Nat.add_le_add_right (step i si) _).trans (on _ ri.1 h))
   exact u.det_low60 ra.2 rj.2 (fun h=>(Nat.add_le_add_right (step j sj) _).trans (on _ rj.1 h)))
 exact ⟨d,e,fun a ha sa=>match0 _ ⟨ha,sa⟩⟩
end
section
def markLive60 (D:KerD45Data) (t:K[X]) (k:I):Prop:=
 D.k k=2∨(t.eval (BinaryIRSProfile.domain k)≠0∧(D.k k=1∨D.k k=3))
theorem place60 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) Z₀)
 (real:∀a∈E,ρ a∈H∧u.Express60 A R a (ρ a))
 (avoid:∀a∈E,∀o∈b.active60 M,zmap o (p.r a)≠0):
 ∃d e:Option L→List L→ L[X],
  (∀k:I,markLive60 (x.d u.z u.hz.mem).D v.t k →
    d (some (N47.x k)) [N47.y (x.d u.z u.hz.mem).D k]=C (μ (u₀ k)) ∧
    e (some (N47.x k)) [N47.y (x.d u.z u.hz.mem).D k]=C (μ (u₁ k))) ∧
  ∀a∈E,b.Across60 d e M (ρ a) (μ (a^q)) ((w.P a).map μ):=by
 let D:=(x.d u.z u.hz.mem).D
 have loc (s:Option L) (k:List L):
  ∃d e:L[X],(∀j:I,markLive60 D v.t j→s=some (N47.x j)→k=[N47.y D j]→
    d=C (μ (u₀ j))∧e=C (μ (u₁ j))) ∧
    (s∈places M→k∈(b.d s).d.keys→∀a∈E,(b.d s).scored (ρ a) k→
     (X:L[X])^(((b.d s).past k).card+1)∣localP60 ((w.P a).map μ) s-(d+C (μ (a^q))*e)):=by
  by_cases m:∃j:I,markLive60 D v.t j∧s=some (N47.x j)∧k=[N47.y D j]
  ·obtain ⟨j,hj,rfl,rfl⟩:=m
   refine ⟨C (μ (u₀ j)),C (μ (u₁ j)),?_,?_⟩
   ·intro l _ eq _
    have:=x_inj (Option.some.inj eq)
    subst l
    exact ⟨rfl,rfl⟩
   intro _ _ a ha score
   have fit:j∈fitsProjective47 D (A (ρ a)) (R (ρ a)*v.t) v.t:=by
    rcases hj with h2|⟨ht,h1|h3⟩
    ·exact mark_fit60 b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩) (real a ha).1 score
    ·exact ((b.mark13 j ht).2 h1).2.2 _ (real a ha).1 score
    ·exact ((b.mark13 j ht).1 h3).2.2 _ (real a ha).1 score
   have lowk:1≤D.k j:=by rcases hj with h2|⟨_,h1|h3⟩<;>omega
   have ht:=u.regular_fit60 x hq ch all sz (real a ha).2 lowk fit
   rw[Slot47.past_single,Finset.card_empty,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,
     eval_sub,localP60,taylor_eval,zero_add,eval_map60 ht]
   simp
  have off (d e:L[X]):
   ∀j:I,markLive60 D v.t j→s=some (N47.x j)→k=[N47.y D j]→
    d=C (μ (u₀ j))∧e=C (μ (u₁ j)):=
   fun j hj hs hk=>False.elim (m ⟨j,hj,hs,hk⟩)
  by_cases ok:s∈places M∧k∈(b.d s).d.keys
  ·obtain ⟨d,e,p⟩:=u.joint_align60 hq ch b real avoid s k ok.1 ok.2
   exact ⟨d,e,off _ _,fun _ _=>p⟩
  exact ⟨0,0,off _ _,fun hs hk=>False.elim (ok ⟨hs,hk⟩)⟩
 choose d e mark cert using loc
 exact ⟨d,e,fun k hk=>mark _ _ k hk rfl rfl,fun a ha s hs k hk=>cert _ _ hs hk _ ha⟩
end
end
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end
section
set_option maxHeartbeats 450000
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
open Anchor47 Roof47 B6430Wall1R
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
open Sphere47 Sphere47.Graph47 Sphere47.Graph47.Ledger N47 Affine60
open Projective47 (zcop zmap zapply)
local notation "L" => AlgebraicClosure K
variable {A R:K→ K[X]} {a b c i l:K} {n:ℕ} {o:L}
local notation "μ" => N47.ι
variable {M:Finset L} {Z₀:Finset I} {E H:Finset K} {G:K[X]} {ρ:K→ K}
theorem zero_native60 {z:K} {A:K[X]} {T:Finset I} (d:NativeAt g z A T) (i:I)
 (zero:d.D.k i=0):¬Fibre47.val d.D i (d.D.y i):=by
 intro e
 have no:=lowEnds47 d i
 rw[zero,mul_zero,zero_add,sfMap,shMap,ordLift47,ordLift47] at no
 let a:=BinaryIRSProfile.domain i
 let b:=d.D.y i
 have ok (F:BiPoly K) (h:(F.map (evalRingHom a)).eval b=0):
  OrdinaryOrder (shiftBi a b F) 1:=by
  intro j k l
  obtain rfl:j=0:=by omega
  obtain rfl:k=0:=by omega
  have v:(F.eval (C b)).comp (C a+X)=(shiftBi a b F).coeff 0:=by
   rw[coeff_zero_eq_eval_zero]
   unfold shiftBi
   rw[eval_comp,eval_add,eval_C,eval_X,add_zero]
   have g:=(Polynomial.eval_map_apply (f:=compRingHom (C a+X)) (p:=F) (C b)).symm
   simpa only [coe_compRingHom,C_comp] using g
  rw[←v,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero,Fibre47.evalbi,eval_C,h]
 exact no.elim (fun n=>n (ok _ e.1)) (fun n=>n (ok _ e.2))
theorem fibre_low60 (D:KerD45Data) (i:I) (P Q:K[X]) (c:K)
 (n:Q.eval (BinaryIRSProfile.domain i)≠0)
 (fit:P.eval (BinaryIRSProfile.domain i)=c*Q.eval (BinaryIRSProfile.domain i))
 (graph:liftC D P Q=0) (hit:0<Graph47.ord (N47.x i) (liftH D P Q)):
 Fibre47.val D i c:=by
 let a:=BinaryIRSProfile.domain i
 have v:(liftH D P Q).eval a=0:=by
  by_contra ne
  have nx:zmap (N47.x i) (liftH D P Q)≠0:=by
   rw[zapply,N47.x,eval_map_apply]
   exact fun h=>ne (N47.ι.injective (h.trans (map_zero μ).symm))
  exact (Nat.ne_of_gt hit) (Graph47.ord_zero nx)
 have y:(liftF D P Q).eval a=0:=by
  have h:=congrArg (Polynomial.eval a) graph
  rw[liftC,eval_add,eval_mul,eval_mul,v,mul_zero,add_zero,eval_zero] at h
  exact (mul_eq_zero.mp h).resolve_left n
 change P.eval a=c*Q.eval a at fit
 have h:(liftH D P Q).eval a=(Q.eval a)^4*(liftH D (C c) 1).eval a:=by
  simp only[liftH,eval_mul,eval_add,eval_pow,eval_C,eval_one,fit]
  ring
 have f:(liftF D P Q).eval a=(Q.eval a)^5*(liftF D (C c) 1).eval a:=by
  simp only[liftF,eval_mul,eval_add,eval_pow,eval_C,eval_one,fit]
  ring
 rw[f,fOne,Fibre47.evalbi,eval_C] at y
 rw[h,hOne,Fibre47.evalbi,eval_C] at v
 exact ⟨(mul_eq_zero.mp y).resolve_left (pow_ne_zero _ n),(mul_eq_zero.mp v).resolve_left (pow_ne_zero _ n)⟩
def atValue60 (x:Pin f w g P Az) (i:I) (z c:K):Prop:=
 (u.denom z).eval (BinaryIRSProfile.domain i)*c+(v.u u.z z).eval (BinaryIRSProfile.domain i)=
 (u₀ i+z^q*u₁ i)*(u.denom u.z).eval (BinaryIRSProfile.domain i)
theorem single60 (x:Pin f w g P Az) (hq:q=1∨q=2) (i:I) (zn:(u.denom u.z).eval (BinaryIRSProfile.domain i)≠0)
 (ha:u.atValue60 x i a c) (hb:u.atValue60 x i b c) (ne:a≠b):
 c=(x.d u.z u.hz.mem).D.y i:=by
 let k:=BinaryIRSProfile.domain i
 let A:=p.r₀.eval k*v.t.eval k*c+u.z^q*v.V.eval k-u₀ i*(u.denom u.z).eval k
 let B:=p.r₁.eval k*v.t.eval k*c+v.V.eval k-u₁ i*(u.denom u.z).eval k
 have id0 (t:K):u.atValue60 x i t c↔A+t^q*B=0:=by
  unfold atValue60
  rw[←sub_eq_zero]
  apply iff_of_eq
  apply congrArg (·=(0:K))
  unfold A B
  change ((p.r₀+C (t^q)*p.r₁)*v.t).eval k*c+((C (u.z^q)+C (t^q))*v.V).eval k-_=_
  simp only[eval_add,eval_mul,eval_C]
  ring
 have m:=(id0 a).mp ha
 have n:=(id0 b).mp hb
 have bz:B=0:=(mul_eq_zero.mp (show (a^q-b^q)*B=0 by linear_combination m-n)).resolve_left
   (sub_ne_zero.mpr (pow_ne60 hq ne))
 have e:=(id0 u.z).mpr (by linear_combination m+(u.z^q-a^q)*bz)
 have vz:v.u u.z u.z=0:=by
  unfold Reduced.u
  rw[CharTwo.add_self_eq_zero,zero_mul]
 unfold atValue60 at e
 rw[vz,eval_zero,add_zero,mul_comm (u₀ i+u.z^q*u₁ i)] at e
 rw[(x.d u.z u.hz.mem).received]
 exact mul_left_cancel₀ zn e
