import ProximityPrize.SubmissionBinaryLower.PriceAccount65
import ProximityPrize.SubmissionBinaryLower.HeightCount65
import ProximityPrize.SubmissionBinaryLower.FourthABBill49
import ProximityPrize.SubmissionBinaryLower.FourthCollision48
import ProximityPrize.SubmissionBinaryLower.NoOverlap60
import ProximityPrize.SubmissionBinaryLower.BlockInfNatPartition51





set_option Elab.async false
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
def cohort53 {α β:Type} [DecidableEq β] (W:Finset α) (tag:α→β) (gap mass:α→ℕ) (l c:ℕ):Prop:=
  ∃cohortSet⊆W,90000010000<(cohortSet.image tag).card∧(∀y∈cohortSet,c≤gap y)∧(∀y∈cohortSet,mass y≤l+9)
theorem ab_ledger49 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
  (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<72501)
  (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card)
  (wh:g.WF≤5588298)
  (side:AbSide47 x p B) (pa:Span47.Param47 S 84 f.a)
  (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V):
  let D:=(x.d u.z u.hz.mem).D
  D.n0+D.n1+D.n3≤68768∧D.n0+Tloss47 D v.t≤7634 ∧
  Window63 (N47.H D) D.n0 D.n1 D.n3 (3*((p.r u.z).natDegree+v.t.natDegree+excess v u.z)+2*(1361+D.n0+Tloss47 D v.t)) ∧
  AlphaTerminalLog6430.Ledger52 D v.t (p.r u.z).natDegree U.natDegree (excess v u.z) (p.r u.z) U
   (fun l c=>c≤(p.r u.z).natDegree∧cohort53 W u.tag47 (fun y=>(Motion48.gap u y).natDegree) (Motion48.mass g Az) l c) (AlphaTerminalLog6430.choose65 D v.t (p.r u.z).natDegree U.natDegree (excess v u.z)):=by
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< W.card)
 have a:=all y hy
 obtain ⟨s,t⟩:=side.1 u.z u.hz.mem
 obtain ⟨s',_,bt⟩:=side.2 y a.good
 have b:Agree w u.z s:=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
 have b':Agree w y s':=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
 have cop:IsCoprime (p.r u.z) (delta s'*p.r y*v.t):=by
  rw[←bt]
  exact (a.rb.mul_right a.sr.symm).mul_right ch.rt
 have tp:=u.pr_t x hq ch
 let d:=x.d u.z u.hz.mem
 have H:=Roof47.roof48 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
 have cp:=u.hz.cop
 rw[x.high u.z u.hz.mem] at cp
 have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn u.z u.hz.mem)
 have mir:=Roof47.mirror_lift49 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
 obtain ⟨_,rfl,_,jG,_⟩:=AbForce48.g_factor50 tp (x.chart u.z u.hz.mem)
 have du:=natDegree_le_of_dvd (u.u_dvd50 x ch a hu ur) u.hz.rn
 have dsp (f:Twin s):p.r u.z^12*U^3∣f.E*f.C0^2:=
  u.op_special48 b a.mem b' f (x.high u.z u.hz.mem) cop hu ur
 let qual:=cohort53 W u.tag47 (fun y=>(Motion48.gap u y).natDegree) (Motion48.mass g Az)
 have extra (l limit ℓ:ℕ) (hc53:qual l limit) (le:ℓ=min d.D.n0 (l+9)):
   research44 s v.t (p.r u.z) U (excess v u.z) limit ℓ:=by
  obtain ⟨cohortSet,sub,many,cut,mass⟩:=hc53
  have cap:∀i,g.k i≤3:=fun i=>by rw[←d.orders];exact x.kcap u.z u.hz.mem i
  have lm (y:K) (hy:y∈cohortSet):Motion48.mass g Az y≤ℓ:=by
    rw[le]
    exact le_min ((Motion48.mass_low (g:=g) (y:=y) Az).trans (B6407GateOrdinary.same_counts d cap).1.ge) (mass y hy)
  exact u.activate44 x hq ch (fun i hi=>gap52 i (sub hi)) lm (fun i hi=>all i (sub hi)) many
    (le.trans_le (min_le_left _ _)) limit cut wh hu ur hc pa s tp un du cp dsp
 obtain ⟨sm,led⟩:=AbForce48.aledger49 t tp (p.r u.z) U (excess v u.z) du jG qual H extra (by
  obtain ⟨f,fc,_⟩:=t
  exact AbForce48.nodeLimit51 f fc tp (u.jet50 x hq ch.rt) (x.chart u.z u.hz.mem)
   (u.nodesReady50 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir) (by
  obtain ⟨f,fc,_⟩:=t
  exact AbForce48.nodeLimit50 f fc tp (u.jet50 x hq ch.rt) (x.chart u.z u.hz.mem)
   (u.nodesReady50 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir)
 have jsmall:=Tloss47_t (x.d u.z u.hz.mem).D tp.tn
 have rsmall:=led.few
 refine ⟨sm,by omega,?_,led⟩
 obtain ⟨f,fc,_,_,sh,_⟩:=t
 have nd:=AbForce48.nodeLimit50 f fc tp (u.jet50 x hq ch.rt) (x.chart u.z u.hz.mem)
   (u.nodesReady50 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir
 have eq:N47.H d.D=cost d.D+4194300:=by
  have z:=d.D.hWF_lo
  norm_num[wY] at z
  unfold N47.H cost wY
  omega
 change Window63 (N47.H d.D) d.D.n0 d.D.n1 d.D.n3 (3*((p.r u.z).natDegree+v.t.natDegree+excess v u.z)+2*(1361+d.D.n0+Tloss47 d.D v.t))
 rw[eq]
 apply window_nodes63 _ _ _ _ _ _ _ _ _ _ jsmall
 ·clear * - sh
  unfold d
  omega
 ·clear * - nd
  unfold d
  omega
end LinearJet.Pencil.Reduced.Equiv
section
open Sphere47
open LinearJet.Pencil.Reduced.Roof47
open B6430Wall1R
open AlphaTerminalLog6430
namespace LinearJet.Pencil
def Funding48:Prop:=
 ∀{D:KerD45Data} {S:Finset K} {q:ℕ} {f:Family47 S q} {j:f.LinearJet} {p:j.Pencil}
  {z y:K} {m:K[X]} {s:KerD45Syzygy D} {wR:f.Rich},
  Reduced.Equiv.Agree wR y s→GTame47 s→p.Good y→p.Spec47 z m →
  p.d z y=0→IsCoprime (p.r y) (p.wj47 z m) →
  ∀{T₀ U V:K[X]},TInput47 D T₀→IsCoprime (p.r y) T₀ →
  j.h y=U*V→IsCoprime (p.r y) V→U∣p.r y^98000 →U.natDegree≤(p.r y).natDegree →
  ∀ix:ℕ,JetRoof48 D ix→Account65 D (p.r y) T₀ U ix
end LinearJet.Pencil
end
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
section
theorem choose_small60 {α:Type} (T:Finset α) (P:α→K→Prop)
 (h:∀i∈T,∀a b,P i a→P i b→a=b):
 ∃F:Finset K,F.card≤T.card∧∀a∉F,∀i∈T,¬P i a:=by
 let w (i:α):K:=if e:∃a,P i a then e.choose else 0
 refine ⟨T.image w,Finset.card_image_le,?_⟩
 intro a ha i hi p
 have e:∃a,P i a:=⟨a,p⟩
 exact ha (Finset.mem_image.mpr ⟨i,hi,h i hi _ _ (by simpa only [w,dif_pos e] using e.choose_spec) p⟩)
theorem many_small60 {α:Type} (T:Finset α) (P:α→K→Prop) (n:ℕ)
 (h:∀i∈T,∃F:Finset K,F.card≤n∧∀a∉F,¬P i a):
 ∃F:Finset K,F.card≤T.card*n∧∀a∉F,∀i∈T,¬P i a:=by
 choose! F small ok using h
 refine ⟨T.biUnion F,Finset.card_biUnion_le.trans ?_,?_⟩
 ·exact (Finset.sum_le_sum small).trans (by rw[Finset.sum_const,smul_eq_mul])
 intro a ha i hi
 exact ok i hi a (fun h=>ha (Finset.mem_biUnion.mpr ⟨_,hi,h⟩))
def wrong60 (x:Pin f w g P Az) (i:I) (a:K):Prop:=
 v.t.eval (BinaryIRSProfile.domain i)≠0 ∧
 ∃c:K,Fibre47.val (x.d u.z u.hz.mem).D i c∧u.atValue60 x i a c
theorem trimZero60 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B):
 ∃F:Finset K,F.card≤(x.d u.z u.hz.mem).D.n0*5 ∧
  ∀a∉F,∀i∈(Finset.univ.filter fun i=>g.k i=0),¬u.wrong60 x i a:=by
 let d:=x.d u.z u.hz.mem
 unfold KerD45Data.n0
 rw[d.orders]
 apply many_small60
 intro k hk
 have zero:d.D.k k=0:=by rw[d.orders];exact (Finset.mem_filter.mp hk).2
 obtain ⟨T,sz,ok⟩:=Fibre47.few d k
 obtain ⟨F,sm,free⟩:=choose_small60 T
  (fun c a=>v.t.eval (BinaryIRSProfile.domain k)≠0∧Fibre47.val d.D k c∧u.atValue60 x k a c)
  (by
   rintro c _ a b ⟨tn,val,ea⟩ ⟨_,_,eb⟩
   by_contra ne
   have zn:(u.denom u.z).eval (BinaryIRSProfile.domain k)≠0:=by
    rw[denom,eval_mul];exact mul_ne_zero (grid_unit47 ch.rn k) tn
   have ev:=u.single60 x hq k zn ea eb ne
   rw[ev] at val
   exact zero_native60 d k zero val)
 refine ⟨F,sm.trans sz,?_⟩
 rintro a ha ⟨tn,c,hc,ec⟩
 exact free a ha c (ok _ hc) ⟨tn,hc,ec⟩
theorem free_zero60 (x:Pin f w g P Az) {s:ℕ}
 (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) Z₀)
 (real:u.Express60 A R a i) (hi:i∈H)
 {k:I} (hk:k∈Z₀) (hit:k∈Az a) (free:¬u.wrong60 x k a):
 (b.d (some (N47.x k))).value60 i=0:=by
 by_cases t:v.t.eval (BinaryIRSProfile.domain k)=0
 ·rw[b.dry _ t,Slot47.value60]
  have e:Slot47.blank.pack60 i=∅:=by
   apply Finset.eq_empty_of_forall_notMem
   intro k hk
   exact (Finset.mem_filter.mp hk).2.1
  rw[e,Finset.sum_empty]
 apply Slot47.zero_value
 by_contra! pos
 let Q:=R i*v.t
 let o:=BinaryIRSProfile.domain k
 have n:Q.eval o≠0:=by
  rw[show Q=R i*v.t from rfl,eval_mul]
  exact mul_ne_zero (grid_unit47 (graph.base _ hi).2.2.1 k) t
 let c:=(A i).eval o/Q.eval o
 have fit:(A i).eval o=c*Q.eval o:=(div_mul_cancel₀ _ n).symm
 have fibre:=fibre_low60 _ k _ _ _ n fit (graph.graph i hi).1 (pos.trans_le (b.low k hk i hi))
 apply free
 refine ⟨t,c,fibre,?_⟩
 obtain ⟨ha,d,na,ra⟩:=real
 have e:(u.numer a).eval o=c*(u.denom a).eval o:=by
  rw[na,denom,ra,mul_assoc,eval_mul,fit]
  change _=c*(d*Q).eval o
  simp only[Q,eval_mul]
  ring
 rw[numer,eval_add,eval_mul,u.msg_receiver47 x ha k hit] at e
 change (u.denom u.z).eval o*(u₀ k+a^q*u₁ k)+(v.u u.z a).eval o=c*(u.denom a).eval o at e
 unfold atValue60
 change (u.denom a).eval o*c+(v.u u.z a).eval o=(u₀ k+a^q*u₁ k)*(u.denom u.z).eval o
 rw[mul_comm _ c,←e,add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
end
section
def shift60 (hq:q=1∨q=2) (F n j reg n3:ℕ):
 Motion L (crate F n j (p.r u.z).natDegree reg n3):=by
 have v0:v.V.natDegree≤1048575+((p.r u.z).natDegree+v.t.natDegree+excess v u.z):=by
  unfold excess wY
  omega
 exact ⟨p.r₀.map μ,p.r₁.map μ,(u.denom u.z).map μ,(C (u.z^q)*v.V).map μ,v.V.map μ,
   6800,(p.r u.z).natDegree,(p.r u.z).natDegree+v.t.natDegree+excess v u.z,
   natDegree_map_le.trans (Motion48.valence u hq).1,natDegree_map_le.trans (Motion48.valence u hq).2,
   natDegree_map_le.trans (natDegree_mul_le.trans (Nat.le_add_right _ _)),
   natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans v0),natDegree_map_le.trans v0⟩
theorem shift_works60 (hq:q=1∨q=2) (F n j reg n3:ℕ) (ad:u.Admit B g a):
 let N:=u.shift60 hq F n j reg n3
 let G:=(Motion48.gap u a).map μ
 G∣N.cut (μ (a^q))∧IsCoprime G N.u∧IsCoprime G N.v ∧
 G∣N.v*((w.P a).map μ)-N.num (μ (a^q)):=by
 intro N G
 have da:Motion48.gap u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have db:Motion48.gap u a∣u.numer a:=EuclideanDomain.gcd_dvd_right _ _
 have cu:IsCoprime (p.r a) p.r₁:=p.cop.add_mul_right_left (C (a^q))
 refine ⟨?_,(cu.of_isCoprime_of_dvd_left da).map (mapRingHom μ),
    ((ad.sr.mul_right ad.st).of_isCoprime_of_dvd_left da).map (mapRingHom μ),?_⟩
 ·have h:=Polynomial.map_dvd μ da
  rw[Pencil.r,LinearJet.x,Polynomial.map_add,Polynomial.map_mul,map_C] at h
  exact h
 have eq:N.v*((w.P a).map μ)-N.num (μ (a^q))=(u.numer a).map μ:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  change ((p.r u.z*v.t).map μ)*((w.P a).map μ)+
    ((C (u.z^q)*v.V).map μ+C (μ (a^q))*(v.V.map μ))=_
  simp only[numer,Reduced.u,LinearJet.x,Polynomial.map_add,Polynomial.map_mul,map_C,add_mul]
 rw[eq]
 exact Polynomial.map_dvd μ db
theorem pole_clear60 (a:K) (x:L) (ok:zmap x (p.r a)≠0):
 IsCoprime (X-C x) ((Motion48.gap u a).map μ):=by
 have h:IsCoprime (X-C x) ((p.r a).map μ):=
   (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (fun h=>ok (dvd_iff_isRoot.mp h))
 exact h.of_isCoprime_of_dvd_right (Polynomial.map_dvd μ (EuclideanDomain.gcd_dvd_left _ _))
theorem prune_poles60 (p:j.Pencil) (hq:q=1∨q=2) (M:Finset L):
 ∃F:Finset K,F.card≤M.card∧∀a∉F,∀o∈M,zmap o (p.r a)≠0:=by
 apply choose_small60 M (fun o a=>zmap o (p.r a)=0)
 intro o _ a b ha hb
 by_contra ne
 exact (((zcop _ _).mp (p.pair_r hq ne) o).resolve_left (not_not.mpr ha)) hb
theorem site_hit60 (x:Pin f w g P Az) (hq:q=1∨q=2) (ad:u.Admit B g a)
 (sz:6≤W.card) (i:I) (hi:i∈J60 (x.d u.z u.hz.mem).D v.t):i∈Az a:=by
 have h:=(Finset.mem_filter.mp hi).2
 rw[(x.d u.z u.hz.mem).orders] at h
 have t:i∈Motion48.sites g (normalize v.t):=by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,?_⟩
  change (normalize v.t).IsRoot _
  rw[←Polynomial.dvd_iff_isRoot,dvd_normalize_iff,Polynomial.dvd_iff_isRoot]
  exact h.2
 exact (Motion48.at_sites (x.d a ad.good.mem) (Motion48.charges u x hq ad.mem ad.st) i t W sz).1
end
section
theorem tag_factor60 {j:K} (ha:a∈u.V) (hi:i∈u.V)
 (tag:u.tag47 a=u.tag47 i) (cop:IsCoprime (A j) (R j))
 (pr:∃d:K[X],u.numer i=d*A j∧p.r i=d*R j):u.Express60 A R a j:=by
 obtain ⟨d,na,ra⟩:=pr
 have nd:d*R j≠0:=ra ▸ (u.good i hi).rn
 have dn:=left_ne_zero_of_mul nd
 have rn:=right_ne_zero_of_mul nd
 have e:=(u.tags ha hi).mp tag
 rw[denom,denom,ra,na] at e
 have z:u.numer a*R j=A j*p.r a:=by
  apply mul_left_cancel₀ (mul_ne_zero dn v.tn)
  linear_combination e
 have dvd:R j∣p.r a:=cop.symm.dvd_of_dvd_mul_left (by rw[←z];exact dvd_mul_left _ _)
 obtain ⟨r,hr⟩:=dvd
 refine ⟨ha,r,?_,hr.trans (mul_comm _ _)⟩
 apply mul_right_cancel₀ rn
 rw[z,hr]
 ring
theorem lower_degree65 (e:u.Express60 A R a i) (cop:IsCoprime (A i) (R i)):
 (Motion48.gap u a).natDegree+(R i).natDegree≤(p.r u.z).natDegree:=by
 obtain ⟨ha,d,na,ra⟩:=e
 have n:=(u.good _ ha).rn
 have m:d*R i≠0:=ra ▸ n
 have gc:Motion48.gap u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have gn:Motion48.gap u a∣u.numer a:=EuclideanDomain.gcd_dvd_right _ _
 have dvd:Motion48.gap u a∣d:=by
  obtain ⟨x,y,h⟩:=cop
  have eq:d=x*u.numer a+y*p.r a:=by rw[na,ra];linear_combination -d*h
  exact eq.symm ▸ dvd_add (dvd_mul_of_dvd_right gn _) (dvd_mul_of_dvd_right gc _)
 rw[u.same a ha,ra,natDegree_mul (left_ne_zero_of_mul m) (right_ne_zero_of_mul m)]
 exact Nat.add_le_add_right (natDegree_le_of_dvd dvd (left_ne_zero_of_mul m)) _
theorem actual_degree60 (e:u.Express60 A R a i):
 (Motion48.gap u a).natDegree≤(p.r u.z).natDegree ∧
 (p.r u.z).natDegree≤(Motion48.gap u a).natDegree+(R i).natDegree:=by
 obtain ⟨ha,d,na,ra⟩:=e
 have n:=(u.good _ ha).rn
 have m:d*R i≠0:=ra ▸ n
 have gc:Motion48.gap u a∣p.r a:=EuclideanDomain.gcd_dvd_left _ _
 have dn:Motion48.gap u a≠0:=by rintro h;rw[h,zero_dvd_iff] at gc;exact n gc
 have dvd:d∣Motion48.gap u a:=EuclideanDomain.dvd_gcd ⟨_,ra⟩ ⟨_,na⟩
 rw[u.same a ha]
 refine ⟨natDegree_le_of_dvd gc n,?_⟩
 rw[ra,natDegree_mul (left_ne_zero_of_mul m) (right_ne_zero_of_mul m)]
 exact Nat.add_le_add_right (natDegree_le_of_dvd dvd dn) _
theorem fit_tag60 (D:KerD45Data) (ad:u.Admit B g a) (e:u.Express60 A R a i):
 fitsProjective47 D (u.numer a) (u.denom a) v.t⊆fitsProjective47 D (A i) (R i*v.t) v.t:=by
 obtain ⟨_,d,na,ra⟩:=e
 intro k hk
 obtain ⟨m,w,h⟩:=Finset.mem_filter.mp hk
 have n:=grid_unit47 (ad.sn.of_isCoprime_of_dvd_left (show d∣p.r a from ⟨_,ra⟩)) k
 refine Finset.mem_filter.mpr ⟨m,w,?_⟩
 rw[denom,na,ra,mul_assoc,eval_mul,eval_mul] at h
 apply mul_left_cancel₀ n
 rw[h]
 ring
def zeros60 (g:Model u₀ u₁ q):=Finset.univ.filter fun i=>g.k i=0
theorem zeros_card60 {a:K} {P:K[X]} {A:Finset I} (d:NativeAt g a P A):
 (zeros60 g).card=d.D.n0:=by unfold KerD45Data.n0;rw[d.orders];rfl
theorem label_budget60 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:Account65 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.Express60 A R a i)
 (alt:alt65 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z) (Motion48.mass g Az a) (Motion48.gap u a).natDegree)
 (no:¬Motion48.Bill u x U (excess v u.z) a):
 b.Room60 M∧5*(b.box60 M).W<b.reward M i+5*(10600*Motion48.mass g Az a+
  20000*Tloss47 (x.d u.z u.hz.mem).D v.t+6800*(Motion48.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.actual_degree60 e
 refine b.rebate65 ground graph (x.chart u.z u.hz.mem) pay (zeros_card60 d) hi _ _ ?_ kg deg ?_ alt no
 ·rw[←zeros_card60 d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.clean_fit50 x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.fit_tag60 _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
end
section
theorem shape60 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (big:5000000000000000≤W.card)
 (pa:Span47.Param47 S 84 f.a) (bad:∀z∈S,B6407HybridP64.BadOn6407 u₀ u₁ (Az z))
 (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
 (pay:Account65 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z)):
 ∃E⊆W,W.card≤E.card+1600919045∧∃(H:Finset K) (A R:K→ K[X]) (G:K[X]) (ρ:K→ K),
 Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) (1361+2097152) ∧
 (∀a∈W,u.tag47 (ρ a)=u.tag47 a) ∧ ∀a∈E,ρ a∈H∧u.Express60 A R a (ρ a):=by
 have pick (t:RatK) (h:t∈W.image u.tag47):∃y∈W,u.tag47 y=t:=Finset.mem_image.mp h
 choose! rep sr er using pick
 let ρ:=fun a=>rep (u.tag47 a)
 let J:=W.image ρ
 have eq (a:K) (ha:a∈W):u.tag47 (ρ a)=u.tag47 a:=er _ (Finset.mem_image_of_mem _ ha)
 have sub:J⊆W:=by
  intro b hb
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
  exact sr _ (Finset.mem_image_of_mem _ ha)
 have inj:Set.InjOn u.tag47 J:=by
  intro b hb c hc h
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
  obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hc
  rw[eq _ ha,eq _ hm] at h
  exact congrArg rep h
 have sz:6≤J.card:=by
  by_contra! small
  have se:W.image u.tag47⊆J.image u.tag47:=by
   intro t ht
   obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
   exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem ρ ha,eq _ ha⟩
  have k:=u.pool60 (N:=5) x hq bad ch all
    ((Finset.card_le_card se).trans (Finset.card_image_le.trans (by omega)))
  omega
 have d:=u.pr_data x hq ch (W:=J) (fun y hy=>all _ (sub hy)) sz inj hu ur hc
   (loss:=1361+2097152) (by
    intro y hy
    have h:=Finset.card_le_univ (u.lost x y)
    rw[BinaryIRSProfile.card_index] at h
    omega)
 obtain ⟨σ,_⟩:=x.route u.z u.hz.mem
 have tp:=u.pr_t x hq ch
 obtain ⟨H,sH,hH,A,R,G,graph,expr,_⟩:=normalizeGraph48 (x.chart u.z u.hz.mem) tp
   (fun n=>AbForce48.t_power52 σ n (u.jet50 x hq ch.rt) tp (x.chart u.z u.hz.mem)
     (u.nodesReady50 x hq ch.rt pa tp)) d (fun _ _ _ _ ne=>u.pr_cop hq ch ne)
 let E:=W.filter fun a=>ρ a∈H
 have sE:E⊆W:=Finset.filter_subset _ _
 have miss:(W\E).image u.tag47⊆(J\H).image u.tag47:=by
  intro t ht
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
  obtain ⟨m,n⟩:=Finset.mem_sdiff.mp ha
  exact Finset.mem_image.mpr ⟨ρ a,Finset.mem_sdiff.mpr
    ⟨Finset.mem_image_of_mem ρ m,fun h=>n (Finset.mem_filter.mpr ⟨m,h⟩)⟩,eq _ m⟩
 -- At most four tags per degree of t. Each tag costs at most 68768.
 have cap:((W\E).image u.tag47).card ≤23280:=by
  apply (Finset.card_le_card miss).trans
  apply Finset.card_image_le.trans
  rw[Finset.card_sdiff_of_subset sH]
  have:=pay.bounds.1
  omega
 have few:=u.pool60 x hq bad ch (fun _ h=>all _ (Finset.mem_sdiff.mp h).1) cap
 rw[Finset.card_sdiff_of_subset sE] at few
 refine ⟨E,sE,by omega,H,A,R,G,ρ,graph,eq,?_⟩
 intro a ha
 obtain ⟨ma,h⟩:=Finset.mem_filter.mp ha
 exact ⟨h,u.tag_factor60 (all _ ma).mem (all _ (sub (sH h))).mem
   (eq a ma).symm (graph.cop _ h) (expr _ h)⟩
end
section
theorem close_affine60 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:Account65 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.Express60 A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬Motion48.Bill u x U (excess v u.z) a)
 (alt:∀a∈E,alt65 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z) (Motion48.mass g Az a) (Motion48.gap u a).natDegree)
 (avoid:∀a∈E,∀o∈b.active60 M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈zeros60 g,¬u.wrong60 x i a)
 (room:b.Room60 M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.place60 x hq ch all sz b real avoid
 let N:=u.shift60 hq (b.funds M) d.D.n0 (Tloss47 d.D v.t) (Sphere47.regular d.D).card d.D.n3
 let p₀:=b.marks60 f₁ f₂ u₀ u₁ M
 have enough:Affine60.billT (b.box60 M).T p₀+Fintype.card (TriangleW N.m N.cap (b.box60 M).w)<Fintype.card (Col (b.box60 M)):=
   b.price60 ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (zeros_card60 d) room
 have size:q*(b.box60 M).T<Fintype.card K:=by
  change q*364799000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.box60 M)→ L) (ok:Meets p₀ c) (tests:Affine60.tests c N.matrix) (a:K) (ha:a∈E):
   sectionValue c (μ (a^q)) ((P a).map μ)=0:=by
  have ad:=all _ (sub ha)
  have nd:=no _ (sub ha)
  obtain ⟨hi,ex⟩:=real _ ha
  let T:=(Az a).filter fun i=>g.k i=0
  have st:T⊆zeros60 g:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have ck:b.Proof60 f₁ f₂ u₀ u₁ M (ρ a) (μ (a^q)) ((w.P a).map μ) T:=by
   refine ⟨across a ha,st,?_,?_⟩
   ·intro i h
    refine ⟨?_,u.free_zero60 x graph b ex hi (st h) (Finset.mem_filter.mp h).1 (clear a ha i (st h))⟩
    rw[d.orders];exact (Finset.mem_filter.mp h).2
   intro i h
   apply eval_map60
   apply u.msg_receiver47 x ad.mem
   rcases Finset.mem_union.mp h with l|l
   ·exact (Finset.mem_filter.mp l).1
   exact u.site_hit60 x hq ad sz i l
  rw[←(x.d a ad.good.mem).message,←x.msg a ad.good.mem]
  obtain ⟨cut,cu,cv,gap⟩:=u.shift_works60 hq (b.funds M) d.D.n0 (Tloss47 d.D v.t) (Sphere47.regular d.D).card d.D.n3 ad
  refine b.sweep60 ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((Motion48.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.pole_clear60 a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.label_budget60 x hq ch all sz pay graph b ground (sub ha) hi ex (alt _ ha) nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=Affine60.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (zeros60 g) (oneLive60 d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.pay60 hq room (zeros60 g) (zeros_card60 d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.insured0_60 f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.insured1_60 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.insuredJ_60 f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 14100≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.insured60 ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.insured3_60 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 14100≤20000 by decide).trans hj
end
section
theorem direct60 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y)
 (pa:Span47.Param47 S 84 f.a) (bad:∀z∈S,B6407HybridP64.BadOn6407 u₀ u₁ (Az z))
 (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
 (pay:Account65 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 (no:∀a∈W,¬Motion48.Bill u x U (excess v u.z) a):
 ∃E⊆W,W.card≤E.card+5000000000000000∧FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q):=by
 by_cases big:5000000000000000≤W.card
 case neg=>exact ⟨W,Finset.Subset.refl _,by omega,small_payment47 (by omega)⟩
 have sz:6≤W.card:=by omega
 obtain ⟨T₀,sub₀,szT,H,A,R,G,ρ,graph,tag,real₀⟩:=u.shape60 x hq ch all big pa bad hu ur hc pay
 let d:=x.d u.z u.hz.mem
 have ct:=x.chart u.z u.hz.mem
 obtain ⟨ha,hb⟩:=u.pr_ha x ch
 have lim:=pay.bounds.1
 have few:=pay.bounds.2
 obtain ⟨b⟩:=graph.ledger ct (x.kcap u.z u.hz.mem)
   (Graph47.infReady47 ct (by omega) ha hb) (zeros60 g)
   (by intro i hi;rw[d.orders];exact (Finset.mem_filter.mp hi).2)
 obtain ⟨M,ground⟩:=Graph47.ground (D:=d.D) (U:=H) (P:=A) (S:=R)
  (r:=p.r u.z) (t:=v.t) (u:=U) (g:=G)
 let Q:=fun a=>alt65 d.D (p.r u.z) v.t U (excess v u.z) (Motion48.mass g Az a) (Motion48.gap u a).natDegree
 let B₀:=T₀.filter fun a=>¬Q a
 have bs:B₀⊆T₀:=Finset.filter_subset _ _
 have cap:(B₀.image ρ).card≤20000400000:=by
  apply b.count65 graph ground (zeros_card60 d) (x.area u.z u.hz.mem) lim ha hb
  ·intro i hi
   obtain ⟨a,h,rfl⟩:=Finset.mem_image.mp hi
   exact (real₀ _ (bs h)).1
  intro i hi
  obtain ⟨a,h,rfl⟩:=Finset.mem_image.mp hi
  obtain ⟨m,ex⟩:=real₀ _ (bs h)
  refine ⟨Motion48.mass g Az a,(Motion48.gap u a).natDegree,?_,u.lower_degree65 ex (graph.cop _ m),?_,(Finset.mem_filter.mp h).2⟩
  ·rw[←zeros_card60 d]
   exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
  have ja:=sub₀ (bs h)
  have fit:=u.clean_fit50 x hq ch all sz a ja
  exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.fit_tag60 _ (all _ ja) ex) (Finset.Subset.refl _))) _) _)
 have miss:B₀.image u.tag47⊆(B₀.image ρ).image u.tag47:=by
  intro t ht
  obtain ⟨a,h,rfl⟩:=Finset.mem_image.mp ht
  exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem ρ h,tag _ (sub₀ (bs h))⟩
 have loss:=u.pool60 x hq bad ch (fun _ h=>all _ (sub₀ (bs h)))
    ((Finset.card_le_card miss).trans (Finset.card_image_le.trans cap))
 let T:=T₀\B₀
 have sz':T.card=T₀.card-B₀.card:=Finset.card_sdiff_of_subset bs
 have sub:T⊆W:=Finset.Subset.trans Finset.sdiff_subset sub₀
 have real:∀a∈T,ρ a∈H∧u.Express60 A R a (ρ a):=fun a h=>real₀ a (Finset.mem_sdiff.mp h).1
 have alt (a:K) (h:a∈T):Q a:=by
  by_contra f
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h).1,f⟩)
 obtain ⟨a,h⟩:=Finset.card_pos.mp (show 0<T.card by omega)
 have room:=(u.label_budget60 x hq ch all sz pay graph b ground (sub h) (real _ h).1
   (real _ h).2 (alt _ h) (no _ (sub h))).1
 obtain ⟨F,hF,free⟩:=u.trimZero60 x hq ch
 obtain ⟨J,hJ,clear⟩:=prune_poles60 p hq (b.active60 M)
 have small:=b.active_size60 M room
 let E:=T\(F∪J)
 have lost:T.card≤E.card+(F∪J).card:=by
  have:=Finset.card_le_card (show T⊆E∪(F∪J) by
   intro a ha
   by_cases h:a∈F∪J
   ·exact Finset.mem_union_right _ h
   exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,h⟩))
  exact this.trans (Finset.card_union_le _ _)
 have both:=Finset.card_union_le F J
 have sE:E⊆T:=Finset.sdiff_subset
 refine ⟨E,sE.trans sub,by omega,?_⟩
 refine u.close_affine60 x hq ch all sz pay graph b ground (fun a h=>real a (sE h))
   (sE.trans sub) no (fun a h=>alt a (sE h)) ?_ ?_ room (by omega)
 ·intro a ha
  exact clear a (fun h=>(Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ h))
 intro a ha
 exact free a (fun h=>(Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ h))
end
end LinearJet.Pencil.Reduced.Equiv
namespace LinearJet.Pencil.Reduced.Equiv
open Anchor47 Roof47 B6430Wall1R Sphere47
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
theorem gapBound52 {y:K} (hy:y∈u.V):
  (Motion48.gap u y).natDegree≤(p.r u.z).natDegree:=by
 rw[u.same y hy]
 exact natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) (u.good _ hy).rn
theorem pickG48 (price:LayerPrice48) (finance:LinearJet.Pencil.Funding48)
  (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g) (ch:Chosen u g B)
  (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<72501)
  (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (side:SideG x p B)
  (pa:Span47.Param47 S 84 f.a) (bad:∀z∈S,B6407HybridP64.BadOn6407 u₀ u₁ (Az z)):
  ∃E⊆W,FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q) ∧
   ∃A⊆W\E,W.card≤ A.card+E.card+1335000000000000000 ∧
    (A.image u.tag47).card≤90000010000:=by
 obtain ⟨U,V,hu,ur0,hc⟩:=separate (p.r u.z) (j.h u.z) (j.hn u.z u.hz.mem) _ u.hz.hw
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< W.card)
 have a:=all y hy
 obtain ⟨s,t⟩:=side.1 u.z u.hz.mem
 obtain ⟨m,sp,bt⟩:=side.2 y a.good
 have b:Agree w u.z s:=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
 have c:IsCoprime (p.r u.z) (p.wj47 y m):=bt ▸ a.rb
 have flat:p.d y u.z=0:=by
  unfold LinearJet.Pencil.d
  rw[mul_comm]
  exact u.flat y a.mem
 have H:=Roof47.roof48 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
 have ur:U∣p.r u.z^98000:=dvd_trans (u.u_dvd50 x ch (all y hy) hu ur0) (dvd_pow_self _ (by decide))
 have degree:=natDegree_le_of_dvd (u.u_dvd50 x ch (all y hy) hu ur0) u.hz.rn
 have led:=finance b t u.hz sp flat c (u.pr_t x hq ch) ch.rt hu hc ur degree _ H
 let M:=W.filter (Motion48.Bill u x U (excess v u.z))
 have sm:M⊆W:=Finset.filter_subset _ _
 have fee:∀z∈M,Motion48.Bill u x U (excess v u.z) z:=fun y h=>(Finset.mem_filter.mp h).2
 have no:∀z∈W\M,¬Motion48.Bill u x U (excess v u.z) z:=by
  intro z hz e
  obtain ⟨m,n⟩:=Finset.mem_sdiff.mp hz
  exact n (Finset.mem_filter.mpr ⟨m,e⟩)
 obtain ⟨E,subE,sizeE,pay⟩:=u.direct60 x hq ch (fun _ h=>all _ (Finset.mem_sdiff.mp h).1)
   pa bad hu ur hc led no
 have subM:M⊆W\E:=by
  intro z h
  exact Finset.mem_sdiff.mpr ⟨sm h,fun e=>(Finset.mem_sdiff.mp (subE e)).2 h⟩
 rw[Finset.card_sdiff_of_subset sm] at sizeE
 have aw:∀z∈M,u.Admit B g z:=fun _ h=>all _ (sm h)
 have diag:let D:=(x.d u.z u.hz.mem).D
   Window63 (N47.H D) D.n0 D.n1 D.n3 (3*((p.r u.z).natDegree+v.t.natDegree+excess v u.z)+2*(1361+D.n0+Tloss47 D v.t)):=by
  have small:=t.1.weighted52.2.1
  have few:=t.1.weighted52.2.2.1
  have hits:=Tloss47_t (x.d u.z u.hz.mem).D (u.pr_t x hq ch).tn
  have room:=led.bounds.1
  exact .inl ⟨by omega,by omega⟩
 have first:∀Lw⊆M,Set.InjOn u.tag47 Lw→Lw.card≤162300000000000000:=by
  intro Lw sub inj
  by_cases big:6≤ Lw.card
  ·exact (u.g_small48 x hq ch pa (fun _ h=>aw _ (sub h)) big inj hu ur hc (led.bounds.1.trans (by decide)) diag (fun _ h=>fee _ (sub h))).trans (by decide)
  omega
 obtain ⟨A,sa,sn,im⟩:=collisionAffine48 price x hq u ch M aw bad (fun y h=>gap52 y (sm h)) first
 exact ⟨E,subE.trans Finset.sdiff_subset,pay,A,sa.trans subM,by omega,im⟩
private theorem splitCohort53 {α β:Type} [DecidableEq α] [DecidableEq β]
  (W:Finset α) (tag:α→β) (gap mass:α→ℕ) (bound:∀y∈W,mass y≤7634):
  ∃U⊆W,(∀y∈U,cohort53 W tag gap mass (mass y) (gap y)) ∧
     ((W\U).image tag).card≤100000000000000:=by
 let U:=W.filter fun y=>cohort53 W tag gap mass (mass y) (gap y)
 refine ⟨U,Finset.filter_subset _ _,fun _ h=>(Finset.mem_filter.mp h).2,?_⟩
 let H (i:ℕ):=(W\U).filter fun y=>mass y/10=i
 have small (i:ℕ) (hi:i∈Finset.range 764):((H i).image tag).card≤90000010000:=by
  by_contra! hm
  obtain ⟨y,hy,le⟩:=Finset.exists_min_image (H i) gap
   (Finset.card_pos.mp (lt_of_lt_of_le (lt_trans (by decide) hm) Finset.card_image_le))
  obtain ⟨hy,eq⟩:=Finset.mem_filter.mp hy
  obtain ⟨hw,nu⟩:=Finset.mem_sdiff.mp hy
  apply nu
  refine Finset.mem_filter.mpr ⟨hw,H i,(Finset.filter_subset _ _).trans Finset.sdiff_subset,hm,le,?_⟩
  intro z hz
  have he:mass z/10=i:=(Finset.mem_filter.mp hz).2
  omega
 have sub:(W\U).image tag⊆(Finset.range 764).biUnion fun i=>(H i).image tag:=by
  intro v hv
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hv
  have:=bound y (Finset.mem_sdiff.mp hy).1
  exact Finset.mem_biUnion.mpr ⟨mass y/10,Finset.mem_range.mpr (by omega),
   Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy,rfl⟩)⟩
 have up:=Finset.sum_le_sum small
 rw[Finset.sum_const,Finset.card_range,smul_eq_mul] at up
 exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (up.trans (by decide)))
private theorem addSmallTags52 {α β:Type} [DecidableEq α] [DecidableEq β]
  {M R:Finset α} {tag:α→β} (small:(R.image tag).card≤100000000000000)
  (first:∀A⊆M,Set.InjOn tag A→A.card≤162200000000000000):
  ∀A⊆M∪R,Set.InjOn tag A→A.card≤162300000000000000:=by
 intro A sub inj
 have h:=first (A∩M) Finset.inter_subset_right
  (fun _ hx _ hy=>inj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1)
 have rs:A\M⊆R:=by
  intro y hy
  obtain ⟨ay,my⟩:=Finset.mem_sdiff.mp hy
  exact (Finset.mem_union.mp (sub ay)).resolve_left my
 have ir:Set.InjOn tag ↑(A\M):=fun _ hx _ hy=>inj (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
 have b:(A\M).card≤100000000000000:=by
  rw[←Finset.card_image_of_injOn ir]
  exact (Finset.card_le_card (Finset.image_mono tag rs)).trans small
 have:=Finset.card_inter_add_card_sdiff A M
 omega
private theorem joinByGap52 {α β:Type} [DecidableEq α] [DecidableEq β]
  {M E U W:Finset α} {tag:α→β} (incl:U⊆W) (inclE:E⊆U) (inclM:M⊆U\E)
  (size:U.card≤M.card+E.card+31000000)
  (small:((W\U).image tag).card≤100000000000000)
  (first:∀A⊆M,Set.InjOn tag A→A.card≤162200000000000000):
  ∃joined⊆W\E,W.card≤joined.card+E.card+31000000 ∧
   ∀A⊆joined,Set.InjOn tag A→A.card≤162300000000000000:=by
 refine ⟨M∪(W\U),?_,?_,addSmallTags52 small first⟩
 ·intro y hy
  rcases Finset.mem_union.mp hy with a|a
  ·obtain ⟨b,c⟩:=Finset.mem_sdiff.mp (inclM a)
   exact Finset.mem_sdiff.mpr ⟨incl b,c⟩
  ·obtain ⟨b,c⟩:=Finset.mem_sdiff.mp a
   exact Finset.mem_sdiff.mpr ⟨b,fun e=>c (inclE e)⟩
 ·have dis:Disjoint M (W\U):=Finset.disjoint_left.mpr fun _ a b=>
   (Finset.mem_sdiff.mp b).2 (Finset.mem_sdiff.mp (inclM a)).1
  rw[Finset.card_union_of_disjoint dis]
  have:=Finset.card_sdiff_add_card_eq_card incl
  omega
theorem pickA48 (price:LayerPrice48)
  (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g) (ch:Chosen u g B)
  (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<72501)
  (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (side:AbSide47 x p B)
  (pa:Span47.Param47 S 84 f.a) (bad:∀z∈S,B6407HybridP64.BadOn6407 u₀ u₁ (Az z)):
  ∃E⊆W,FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q) ∧
   ∃A⊆W\E,W.card≤ A.card+E.card+1335000000000000000 ∧
    (A.image u.tag47).card≤90000010000:=by
 by_cases many:90000010000<(W.image u.tag47).card
 case neg=>
  refine ⟨∅,Finset.empty_subset _,?_,W,by simp,by omega,le_of_not_gt many⟩
  exact ⟨∅,0,fun _=>∅,fun _=>0,fun i=>Fin.elim0 i,Finset.empty_subset _,fun i=>Fin.elim0 i,by simp⟩
 obtain ⟨U,V,hu,ur0,hc⟩:=separate (p.r u.z) (j.h u.z) (j.hn u.z u.hz.mem) _ u.hz.hw
 have wh:g.WF≤5588298:=by
  obtain ⟨_,input⟩:=side.1 u.z u.hz.mem
  have gg:=(input.narrow).1
  rw[(x.d u.z u.hz.mem).weight] at gg
  omega
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0<W.card)
 have ur:U∣p.r u.z^98000:=dvd_trans (u.u_dvd50 x ch (all y hy) hu ur0) (dvd_pow_self _ (by decide))
 obtain ⟨sm,lo,diag,led⟩:=u.ab_ledger49 x hq ch gap52 all sz wh side pa hu ur hc
 let d:=x.d u.z u.hz.mem
 have cap:∀i,g.k i≤3:=fun i=>by rw[←d.orders];exact x.kcap u.z u.hz.mem i
 have bound (y:K) (_:y∈W):Motion48.mass g Az y≤7634:=by
  apply ((Motion48.mass_low (g:=g) (y:=y) Az).trans (B6407GateOrdinary.same_counts d cap).1.ge).trans
  exact (Nat.le_add_right _ _).trans lo
 obtain ⟨Low,lowSub,lowCut,small⟩:=splitCohort53 W u.tag47 (fun y=>(Motion48.gap u y).natDegree)
  (Motion48.mass g Az) bound
 obtain ⟨E,subE,M,subM,ms,pay,fee⟩:=Motion48.slice51 u x led hq win wh
  (fun y h=>⟨u.gapBound52 (all y (lowSub h)).mem,lowCut y h⟩)
  (fun y h=>gap52 y (lowSub h)) (fun y h=>all y (lowSub h)) pa rfl
 have mW:M⊆W:=subM.trans (Finset.sdiff_subset.trans lowSub)
 have first:∀Lw⊆M,Set.InjOn u.tag47 Lw→Lw.card≤162200000000000000:=by
  intro Lw sub inj
  by_cases big:6≤ Lw.card
  ·exact u.g_small48 x hq ch pa (fun _ h=>all _ (mW (sub h))) big inj hu ur hc (led.room.trans (by decide)) diag (fun _ h=>fee _ (sub h))
  omega
 obtain ⟨joined,sy,ny,iy⟩:=joinByGap52 lowSub subE subM ms small first
 have yW:joined⊆W:=sy.trans Finset.sdiff_subset
 obtain ⟨A,sa,sn,im⟩:=collisionAffine48 price x hq u ch joined (fun _ h=>all _ (yW h)) bad (fun y h=>gap52 y (yW h)) iy
 exact ⟨E,subE.trans lowSub,pay,A,sa.trans sy,by omega,im⟩
