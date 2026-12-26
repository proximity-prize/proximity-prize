import ProximityPrize.SubmissionBinaryLower.LineG68
import ProximityPrize.SubmissionBinaryLower.LineE68
import ProximityPrize.SubmissionBinaryLower.FourthABBill49
import ProximityPrize.SubmissionBinaryLower.FourthCollision48
import ProximityPrize.SubmissionBinaryLower.NoOverlap60
import ProximityPrize.SubmissionBinaryLower.SplitShape68
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthLinearJet47
import ProximityPrize.SubmissionBinaryLower.QuadraticCase6410

set_option Elab.async false
section Batch68ScalarTickets65
set_option linter.all false

section UnitFourthPrSelect48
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
  (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card)
  (wh:g.WF≤5595422)
  (side:AbSide47 x p B) (pa:Span47.Param47 S 84 f.a)
  (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (gap65:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<75501):
  let D:=(x.d u.z u.hz.mem).D
  D.n0+D.n1+D.n3≤78697∧D.n0+Tloss47 D v.t≤8900 ∧
  Window63 (N47.H D) D.n0 D.n1 D.n3 (3*((p.r u.z).natDegree+v.t.natDegree+excess v u.z)+2*(1601+D.n0+Tloss47 D v.t)) ∧
  (∀ l c:ℕ,l≤D.n0 → 76700≤D.n0+D.n1+D.n3 →
   Graph47.Ledger.shade49 D (p.r u.z) v.t U (excess v u.z)
    (1601+l+Tloss47 D v.t) c 489) ∧
  AlphaTerminalLog6430.JoinedLedger68 D v.t (p.r u.z).natDegree U.natDegree (excess v u.z) (p.r u.z) U
   (fun l c=>c≤(p.r u.z).natDegree∧cohort53 W u.tag47 (fun y=>(Motion48.gap u y).natDegree) (Motion48.mass g Az) l c) false:=by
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
  exact u.activate44 x hq ch lm (fun i hi=>all i (sub hi)) many
    (le.trans_le (min_le_left _ _)) limit cut wh hu ur hc pa s tp un du cp dsp (fun y h=>gap65 y (sub h))
 obtain ⟨sm,led⟩:=AbForce48.aledger49 t tp (p.r u.z) U (excess v u.z) du jG qual H extra (by
  obtain ⟨f,fc,_⟩:=t
  exact AbForce48.nodeLimit51 f fc tp (u.jet50 x hq ch.rt) (x.chart u.z u.hz.mem)
   (u.nodesReady50 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir) (by
  obtain ⟨f,fc,_⟩:=t
  exact AbForce48.nodeLimit50 f fc tp (u.jet50 x hq ch.rt) (x.chart u.z u.hz.mem)
   (u.nodesReady50 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir)
 have jsmall:=Tloss47_t (x.d u.z u.hz.mem).D tp.tn
 have rsmall:=led.few
 obtain ⟨dt65,lo65⟩:=t.low65
 obtain ⟨f,fc,_,_,sh,_⟩:=t
 have nd:=AbForce48.nodeLimit50 f fc tp (u.jet50 x hq ch.rt) (x.chart u.z u.hz.mem)
   (u.nodesReady50 x hq ch.rt pa tp) u.hz.rn un ur ch.rt cp (dsp f) H mir
 have eq:N47.H d.D=cost d.D+4194300:=by
  have z:=d.D.hWF_lo
  norm_num[wY] at z
  unfold N47.H cost wY
  omega
 let δ:=(denominator (d.D.gj 2)).natDegree
 let r:=(p.r u.z).natDegree
 let h:=v.t.natDegree
 let i:=excess v u.z
 let j:=Tloss47 d.D v.t
 have nd65:12*(r:ℤ)+18*h+18*i+11*d.D.n3+5*j+2097166≤
   7*(cost d.D:ℤ)+8*((d.D.n0:ℤ)+d.D.n1):=by
  clear * - nd
  unfold r h i j d
  omega
 have js65:(j:ℤ)≤h:=by exact_mod_cast jsmall
 have dt':(δ:ℤ)≤cost d.D:=by exact_mod_cast dt65
 refine ⟨sm,by omega,?_,?_,led⟩
 ·change Window63 (N47.H d.D) d.D.n0 d.D.n1 d.D.n3 (3*(r+h+i)+2*(1601+d.D.n0+j))
  rw[eq]
  right
  have ok:=Next65.diag65 (cost d.D) d.D.n0 d.D.n1 d.D.n3 δ r h i j nd65 js65 dt' lo65
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  clear * - ok
  omega
 ·intro l c le hi
  have hs:=Next65.shadeHigh65 (cost d.D) d.D.n0 d.D.n1 d.D.n3 δ r U.natDegree h i j c l
    (B6407NativePlace.back49 d.D (p.r u.z) v.t U) (Graph47.Ledger.tCut50 d.D v.t)
    nd65 (by exact_mod_cast du) js65 (by exact_mod_cast le) dt' lo65 (by exact_mod_cast hi)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have wt:(cost d.D:ℤ)=(d.D.W_F:ℤ)-5242874:=by
   have z:=d.D.hWF_lo
   unfold cost wY
   norm_num[wY] at z
   omega
  rw[wt] at hs
  unfold Graph47.Ledger.shade49
  push_cast
  exact hs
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
  ∀ix:ℕ,JetRoof48 D ix→Account60 D (p.r y) T₀ U ix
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
def shift68 (hq:q=1∨q=2) (box:Affine60.Box) (bw:box.w=1048575):
 Motion L box:=by
 have v0:v.V.natDegree≤box.w+((p.r u.z).natDegree+v.t.natDegree+excess v u.z):=by
  rw[bw]
  unfold excess wY
  omega
 exact ⟨p.r₀.map μ,p.r₁.map μ,(u.denom u.z).map μ,(C (u.z^q)*v.V).map μ,v.V.map μ,
   2790,(p.r u.z).natDegree,(p.r u.z).natDegree+v.t.natDegree+excess v u.z,
   natDegree_map_le.trans (Motion48.valence u hq).1,natDegree_map_le.trans (Motion48.valence u hq).2,
   natDegree_map_le.trans (natDegree_mul_le.trans (Nat.le_add_right _ _)),
   natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans v0),natDegree_map_le.trans v0⟩
theorem shift_works68 (hq:q=1∨q=2) (box:Affine60.Box) (bw:box.w=1048575) (ad:u.Admit B g a):
 let N:=u.shift68 hq box bw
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
 (pay:AccountB68 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.Express60 A R a i)
 (no:¬Motion48.Bill u x U (excess v u.z) a):
 b.Room60 M∧5*(b.box60 M).W<b.reward M i+5*(11150*Motion48.mass g Az a+
  20000*Tloss47 (x.d u.z u.hz.mem).D v.t+2790*(Motion48.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.actual_degree60 e
 refine b.rebate60 ground graph (x.chart u.z u.hz.mem) pay (zeros_card60 d) hi _ _ ?_ kg deg ?_ no
 ·rw[←zeros_card60 d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.clean_fit50 x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.fit_tag60 _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem label_budgetG68 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountG68 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.Express60 A R a i)
 (no:¬Motion48.Bill u x U (excess v u.z) a):
 b.RoomG68 M∧5*(b.boxG68 M).W<b.rewardG68 M i+5*(10000*Motion48.mass g Az a+
  20000*Tloss47 (x.d u.z u.hz.mem).D v.t+2790*(Motion48.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.actual_degree60 e
 refine b.rebateG68 ground graph (x.chart u.z u.hz.mem) pay (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (zeros_card60 d) hi _ _ ?_ kg deg ?_ no
 ·rw[←zeros_card60 d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.clean_fit50 x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.fit_tag60 _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem label_budgetE68 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountE68 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.Express60 A R a i)
 (no:¬Motion48.Bill u x U (excess v u.z) a):
 b.RoomE68 M∧5*(b.boxE68 M).W<b.reward M i+5*(10000*Motion48.mass g Az a+
  20000*Tloss47 (x.d u.z u.hz.mem).D v.t+2790*(Motion48.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.actual_degree60 e
 refine b.rebateE68 ground graph (x.chart u.z u.hz.mem) pay (zeros_card60 d) hi _ _ ?_ kg deg ?_ no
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
 (pay:Account60 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z)):
 ∃E⊆W,W.card≤E.card+2014643205∧∃(H:Finset K) (A R:K→ K[X]) (G:K[X]) (ρ:K→ K),
 Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) (1601+2097152) ∧
 ∀a∈E,ρ a∈H∧u.Express60 A R a (ρ a):=by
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
   (loss:=1601+2097152) (by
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
 have cap:((W\E).image u.tag47).card ≤25600:=by
  apply (Finset.card_le_card miss).trans
  apply Finset.card_image_le.trans
  rw[Finset.card_sdiff_of_subset sH]
  have:=pay.bounds.1
  omega
 have few:=u.pool60 x hq bad ch (fun _ h=>all _ (Finset.mem_sdiff.mp h).1) cap
 rw[Finset.card_sdiff_of_subset sE] at few
 refine ⟨E,sE,by omega,H,A,R,G,ρ,graph,?_⟩
 intro a ha
 obtain ⟨ma,h⟩:=Finset.mem_filter.mp ha
 exact ⟨h,u.tag_factor60 (all _ ma).mem (all _ (sub (sH h))).mem
   (eq a ma).symm (graph.cop _ h) (expr _ h)⟩
end
section
theorem close_affine60 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountB68 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.Express60 A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬Motion48.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.active60 M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈zeros60 g,¬u.wrong60 x i a)
 (room:b.Room60 M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.place60 x hq ch all sz b real avoid
 let N:=u.shift68 hq (b.box60 M) rfl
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
  obtain ⟨cut,cu,cv,gap⟩:=u.shift_works68 hq (b.box60 M) rfl ad
  refine b.sweep60 ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((Motion48.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.pole_clear60 a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.label_budget60 x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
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
theorem close_affineG68 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountG68 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.Express60 A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬Motion48.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.active60 M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈zeros60 g,¬u.wrong60 x i a)
 (room:b.RoomG68 M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.place60 x hq ch all sz b real avoid
 let N:=u.shift68 hq (b.boxG68 M) rfl
 let p₀:=b.marksG68 f₁ f₂ u₀ u₁ M
 have enough:Affine60.billT (b.boxG68 M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxG68 M).w)<Fintype.card (Col (b.boxG68 M)):=
   b.priceG68 ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (zeros_card60 d) room
 have size:q*(b.boxG68 M).T<Fintype.card K:=by
  change q*364799000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxG68 M)→ L) (ok:Meets p₀ c) (tests:Affine60.tests c N.matrix) (a:K) (ha:a∈E):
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
  obtain ⟨cut,cu,cv,gap⟩:=u.shift_works68 hq (b.boxG68 M) rfl ad
  refine b.sweepG68 ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((Motion48.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.pole_clear60 a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.label_budgetG68 x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=Affine60.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (zeros60 g) (oneLive60 d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payG68 hq room (zeros60 g) (zeros_card60 d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.insured0_G68 f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.insured1_G68 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.insuredJ_G68 f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 12950≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.insuredG68 ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.insured3_G68 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 12950≤18850 by decide).trans hj
theorem close_affineE68 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountE68 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.Express60 A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬Motion48.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.active60 M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈zeros60 g,¬u.wrong60 x i a)
 (room:b.RoomE68 M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.place60 x hq ch all sz b real avoid
 let N:=u.shift68 hq (b.boxE68 M) rfl
 let p₀:=b.marksE68 f₁ f₂ u₀ u₁ M
 have enough:Affine60.billT (b.boxE68 M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxE68 M).w)<Fintype.card (Col (b.boxE68 M)):=
   b.priceE68 ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (zeros_card60 d) room
 have size:q*(b.boxE68 M).T<Fintype.card K:=by
  dsimp only[boxE68,Affine60.crateE68]
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxE68 M)→ L) (ok:Meets p₀ c) (tests:Affine60.tests c N.matrix) (a:K) (ha:a∈E):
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
  obtain ⟨cut,cu,cv,gap⟩:=u.shift_works68 hq (b.boxE68 M) rfl ad
  refine b.sweepE68 ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((Motion48.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.pole_clear60 a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.label_budgetE68 x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=Affine60.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (zeros60 g) (oneLive60 d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payE68 hq room (zeros60 g) (zeros_card60 d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.insured0_E68 f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.insured1_E68 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.insuredJ_E68 f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 14100≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.insuredE68 ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.insured3_E68 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 14100≤20000 by decide).trans hj
end
section
theorem direct60 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y)
 (pa:Span47.Param47 S 84 f.a) (bad:∀z∈S,B6407HybridP64.BadOn6407 u₀ u₁ (Az z))
 (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
 (pay:Account60 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 (no:∀a∈W,¬Motion48.Bill u x U (excess v u.z) a):
 ∃E⊆W,W.card≤E.card+5000000000000000∧FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q):=by
 by_cases big:5000000000000000≤W.card
 case neg=>exact ⟨W,Finset.Subset.refl _,by omega,small_payment47 (by omega)⟩
 have sz:6≤W.card:=by omega
 obtain ⟨T,sub,szT,H,A,R,G,ρ,graph,real⟩:=u.shape60 x hq ch all big pa bad hu ur hc pay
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
 obtain ⟨a,h⟩:=Finset.card_pos.mp (show 0<T.card by omega)
 have ready:(b.active60 M).card≤200000000 ∧ ∀E:Finset K,E⊆T →
    (∀a∈E,∀o∈b.active60 M,zmap o (p.r a)≠0) →
    (∀a∈E,∀i∈zeros60 g,¬u.wrong60 x i a) → 1000000000≤E.card →
    FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q):=by
  rcases pay.split68 graph.tn with ac|ac|ac
  ·have room:=(u.label_budget60 x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.active_size60 M room,fun E sE avoid clear bigE=>
     u.close_affine60 x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
  ·have room:=(u.label_budgetG68 x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.active_sizeG68 M room,fun E sE avoid clear bigE=>
     u.close_affineG68 x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
  ·have room:=(u.label_budgetE68 x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.active_sizeE68 M room,fun E sE avoid clear bigE=>
     u.close_affineE68 x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
 obtain ⟨small,finish⟩:=ready
 obtain ⟨F,hF,free⟩:=u.trimZero60 x hq ch
 obtain ⟨J,hJ,clear⟩:=prune_poles60 p hq (b.active60 M)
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
 refine finish E sE ?_ ?_ (by omega)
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
  (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<75501)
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
   Window63 (N47.H D) D.n0 D.n1 D.n3 (3*((p.r u.z).natDegree+v.t.natDegree+excess v u.z)+2*(1601+D.n0+Tloss47 D v.t)):=by
  have small:=t.1.weighted52.2.1
  have few:=t.1.weighted52.2.2.1
  have hits:=Tloss47_t (x.d u.z u.hz.mem).D (u.pr_t x hq ch).tn
  have room:=led.bounds.1
  exact .inl ⟨by omega,by omega⟩
 have first:∀Lw⊆M,Set.InjOn u.tag47 Lw→Lw.card≤166600000000000000:=by
  intro Lw sub inj
  by_cases big:6≤ Lw.card
  ·exact (u.g_small48 x hq ch pa (fun _ h=>aw _ (sub h)) big inj hu ur hc (by have:=led.bounds.1;omega) diag
    (by
     have small:=t.1.weighted52.2.1
     have few:=t.1.weighted52.2.2.1
     dsimp only
     intro l c _ hi
     clear * - small few hi
     omega)
    (fun _ h=>fee _ (sub h))).trans (by decide)
  omega
 obtain ⟨A,sa,sn,im⟩:=collisionAffine48 price x hq u ch M aw bad (fun y h=>gap52 y (sm h)) first
 exact ⟨E,subE.trans Finset.sdiff_subset,pay,A,sa.trans subM,by omega,im⟩
private theorem splitCohort53 {α β:Type} [DecidableEq α] [DecidableEq β]
  (W:Finset α) (tag:α→β) (gap mass:α→ℕ) (bound:∀y∈W,mass y≤8900):
  ∃U⊆W,(∀y∈U,cohort53 W tag gap mass (mass y) (gap y)) ∧
     ((W\U).image tag).card≤100000000000000:=by
 let U:=W.filter fun y=>cohort53 W tag gap mass (mass y) (gap y)
 refine ⟨U,Finset.filter_subset _ _,fun _ h=>(Finset.mem_filter.mp h).2,?_⟩
 let H (i:ℕ):=(W\U).filter fun y=>mass y/10=i
 have small (i:ℕ) (hi:i∈Finset.range 891):((H i).image tag).card≤90000010000:=by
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
 have sub:(W\U).image tag⊆(Finset.range 891).biUnion fun i=>(H i).image tag:=by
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
  (first:∀A⊆M,Set.InjOn tag A→A.card≤166500000000000000):
  ∀A⊆M∪R,Set.InjOn tag A→A.card≤166600000000000000:=by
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
  (first:∀A⊆M,Set.InjOn tag A→A.card≤166500000000000000):
  ∃joined⊆W\E,W.card≤joined.card+E.card+31000000 ∧
   ∀A⊆joined,Set.InjOn tag A→A.card≤166600000000000000:=by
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
  (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<75501)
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
 have wh:g.WF≤5595422:=by
  obtain ⟨_,input⟩:=side.1 u.z u.hz.mem
  have gg:=(input.narrow).1
  rw[(x.d u.z u.hz.mem).weight] at gg
  omega
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0<W.card)
 have ur:U∣p.r u.z^98000:=dvd_trans (u.u_dvd50 x ch (all y hy) hu ur0) (dvd_pow_self _ (by decide))
 obtain ⟨sm,lo,diag,cheap,led⟩:=u.ab_ledger49 x hq ch all sz wh side pa hu ur hc gap52
 let d:=x.d u.z u.hz.mem
 have cap:∀i,g.k i≤3:=fun i=>by rw[←d.orders];exact x.kcap u.z u.hz.mem i
 have bound (y:K) (_:y∈W):Motion48.mass g Az y≤8900:=by
  apply ((Motion48.mass_low (g:=g) (y:=y) Az).trans (B6407GateOrdinary.same_counts d cap).1.ge).trans
  exact (Nat.le_add_right _ _).trans lo
 obtain ⟨Low,lowSub,lowCut,small⟩:=splitCohort53 W u.tag47 (fun y=>(Motion48.gap u y).natDegree)
  (Motion48.mass g Az) bound
 obtain ⟨E,subE,M,subM,ms,pay,fee⟩:=Motion48.sliceBoth68 u x led hq win wh
  (fun y h=>⟨u.gapBound52 (all y (lowSub h)).mem,lowCut y h⟩)
  (fun y h=>gap52 y (lowSub h)) (fun y h=>all y (lowSub h)) pa rfl
 have mW:M⊆W:=subM.trans (Finset.sdiff_subset.trans lowSub)
 have first:∀Lw⊆M,Set.InjOn u.tag47 Lw→Lw.card≤166500000000000000:=by
  intro Lw sub inj
  by_cases big:6≤ Lw.card
  ·exact u.g_small48 x hq ch pa (fun _ h=>all _ (mW (sub h))) big inj hu ur hc (by have:=led.room;omega) diag cheap (fun _ h=>fee _ (sub h))
  omega
 obtain ⟨joined,sy,ny,iy⟩:=joinByGap52 lowSub subE subM ms small first
 have yW:joined⊆W:=sy.trans Finset.sdiff_subset
 obtain ⟨A,sa,sn,im⟩:=collisionAffine48 price x hq u ch joined (fun _ h=>all _ (yW h)) bad (fun y h=>gap52 y (yW h)) iy
 exact ⟨E,subE.trans lowSub,pay,A,sa.trans sy,by omega,im⟩
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFourthPrSelect48

section UnitGroupOfFourthPrMain47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open B6407ScaledShearPullback (denominator)
open B6407Prefix.Sphere47 (Account60)
set_option maxHeartbeats 2000000
open Fourth47 Fourth47.Family47 Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
theorem move_core_cap48 (cut T₀ U:K[X]) (cn:cut≠0) (tn:T₀≠0) (un:U≠0)
  (input:NativeInputs A r)
  (low:D.n0+D.n1≤18600)
  (short39:1000*((D.W_F:ℤ)-5242874)+1308*(2*(D.n0:ℤ)+(D.n1:ℤ))≤313142000+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤315700000+1145*(D.n3:ℤ))
  (fit65:Fits60 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (extra65:StableGuard63 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (bad:¬CrossObjective6430 D) (zero:A.secondPhi B=0) (moved:∀data:A.TerminalData B r,TSupport51 data cut (T₀^2*U) T₀)
  (degree:U.natDegree≤cut.natDegree)
  (ix sl:ℕ) (e:JetRoof48 D ix) (si:sl ≤ ix)
  (ht:(denominator (D.gj 2)).natDegree+4*T₀.natDegree≤(D.gj 2).natDegree)
  (ha:(D.gj 2).natDegree+4*ix+sl+5242874≤ D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+sl+2+5242874≤2097152+D.W_F)
  (hm:spatialDegree (nativeDeterminantValue p q r)+4*(ix:ℤ)+(sl:ℤ)+5≤2*((D.W_F:ℤ)-5242874))
  (tail:1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(B6407H16Total.nativeExceptional D:ℤ)<289811000000)
  :
  Account60 D cut T₀ U ix:=by
 have no:¬ terminalPrices (terminalCoordinates A B r)
   ((denominator (D.gj 2)).natDegree:ℚ):=by
  intro obj
  apply bad
  unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
  simp only[terminalCoordinates] at obj
  unfold CrossObjective6430
  rcases obj with h₁ | h₂ | h₃
  ·left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₁ ⊢
   linarith only[h₁]
  ·right; left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₂ ⊢
   linarith only[h₂]
  ·iterate 10 right
   left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₃ ⊢
   linarith only[h₃]
 obtain ⟨cor,extra⟩:=(terminal_move_reduction47 cut (T₀^2*U) T₀ tn cn (mul_ne_zero (pow_ne_zero _ tn) un) moved input zero short39 tight42 extra65 (by by_contra h;exact bad (eighth_or_paid64 A B r h))).resolve_left no
 have cheap:evenObjective47 (terminalCoordinates A B r)
   ((denominator (D.gj 2)).natDegree:ℚ)<287844 :=
  lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
 obtain ⟨data⟩:=A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=native_degree_rows data input
 have hz:=reduced_leading_coordinate (A:=A) (B:=B) (r:=r)
 have hshort:let x:=terminalCoordinates A B r
        1000*x 1+1308*(2*x 4+x 5)≤313142000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have htight:let x:=terminalCoordinates A B r
        1000*x 1+1317*(x 4+x 5)≤315700000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 rw[natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow] at extra
 push_cast at extra
 have core:Core48 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ):=
  ⟨rows,hz,hshort,htight,cor,cheap,lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
   lt_of_not_ge (fun h=>no (Or.inl h))⟩
 have ta:Move48.tail51 (terminalCoordinates A B r)
   ((denominator (D.gj 2)).natDegree:ℚ) (B6407H16Total.nativeExceptional D):=by
  refine ⟨by positivity,?_⟩
  have c:=Int.cast_lt (R:=ℚ).mpr tail
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have mv:Move48 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)
   (B6407H16Total.nativeExceptional D) cut.natDegree T₀.natDegree U.natDegree ix sl (rebate49 D cut (T₀^2*U)):=
  ⟨core,ta,native_roof_rows48 e data input,by positivity,by positivity,by positivity,
   by positivity,by exact_mod_cast si,
   by simp only[terminalCoordinates];exact_mod_cast ht,
   by simp only[terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr ha;push_cast at xx;linarith only[xx],
   by simp only[terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr hb;push_cast at xx;linarith only[xx],
   by simp only[terminalCoordinates];have xx:=Int.cast_le (R:=ℚ) |>.mpr hm;push_cast at xx ⊢;exact xx,
   by positivity⟩
 have cross3:1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((denominator (D.gj 2)).natDegree:ℤ)<279222000000:=by
  by_contra! h
  apply bad
  unfold CrossObjective6430
  iterate 3 right
  left
  have ee:=Int.natCast_nonneg (B6407H16Total.nativeExceptional D)
  linarith only[h,ee]
 have spend:=spend60 (x:=terminalCoordinates A B r)
   (z:=((denominator (D.gj 2)).natDegree:ℚ))
   extra65 fit65 (by simp only[terminalCoordinates];exact_mod_cast low)
   (by simp only[terminalCoordinates];exact_mod_cast cross3) mv (by exact_mod_cast degree) extra
 refine ⟨?_,?_,?_,?_⟩
 ·simpa only [terminalCoordinates,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] using spend
 ·simpa only [terminalCoordinates] using fit65.area
 ·simpa only [terminalCoordinates] using fit65.low
 ·simpa only [terminalCoordinates,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] using fit65.range
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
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
section
set_option maxHeartbeats 900000
open B6407Prefix.Sphere47 (Account60 UnitPriceG60)
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
open AlphaTerminalLog6430 AlphaTerminalLog6430.Motion47
local notation "L₀" => AlgebraicClosure K
open B6430Wall1R
variable {p} {z y:K} {m n:K[X]}
private theorem step48 (a b w i:ℕ)
  (ha:a+4*i+5242874≤ w) (hb:b+2*i+2+5242874≤2097152+w):
  let sl:=min i (min (w-(a+4*i+5242874)) (2097152+w-(b+2*i+2+5242874)))
  a+4*i+sl+5242874≤ w∧b+2*i+sl+2+5242874≤2097152+w:=by
 dsimp only
 omega
open Reduced.Roof47
theorem Spec47.ledger48 {s:KerD45Syzygy D} {wR:f.Rich}
  (b:Reduced.Equiv.Agree wR y s) (h:GInput47 s) (g:p.Good y)
  (a:p.Spec47 z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.wj47 z m))
  {T₀ U V:K[X]} (tp:TInput47 D T₀) (cp:IsCoprime (p.r y) T₀)
  (hu:j.h y=U*V) (cv:IsCoprime (p.r y) V) (du:U∣p.r y^98000)
  (degree:U.natDegree≤(p.r y).natDegree)
  (ix:ℕ) (e:JetRoof48 D ix)
  (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
  (tail:1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(B6407H16Total.nativeExceptional D:ℤ)<289811000000)
  :Account60 D (p.r y) T₀ U ix:=by
 obtain ⟨u,v,w,R,T,A,B,input,sh,tg,bad,zero,extra65,fit65,⟨data⟩⟩:=move_fit47 h
 have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn y g.mem)
 have moved (d:A.TerminalData B w):TSupport51 d (p.r y) (T₀^2*U) T₀:=by
  apply a.support47 b input d g flat c tp.tn cp hu cv du
  intro x h kind site pr hx
  exact tp.price d input.p0 input.bn input.qn input.p2 input.q2 input.r2 x h kind site pr
 obtain ⟨_,_,a0,b0,e0,_⟩:=tp.charges
 have ht:=move_core47 (D:=D) (T₀:=T₀) ⟨a0,e0⟩
 let sl:=HeightSlack47 D ix
 obtain ⟨la,lb⟩:=step48 _ _ _ _ ha hb
 have det:=det_cap input data ix sl la lb
 exact move_core_cap48 _ _ _ g.rn tp.tn un input (by have:=h.weighted52.2.1;omega) sh tg fit65 extra65 bad zero moved
  degree ix sl e (min_le_left _ _) ht la lb det tail
theorem priceG60:UnitPriceG60:=by
 intro D s h
 obtain ⟨p,q,r,R,T,A,B,input,sh,tg,bad,zero,extra65,fit65,⟨data⟩⟩:=move_fit47 h.1
 have moved (d:A.TerminalData B r):TSupport51 d 1 (1^2*1) 1:=by
  intro x m kind site pr
  left
  simp[planeMap]
 have e:=(Plain60.unitRoof60 D).1
 obtain ⟨la,lb⟩:=step48 _ _ _ 0 e.1 e.2.1
 have det:=det_cap input data _ _ la lb
 have ht:=(move_core47 (D:=D) (T₀:=1) (by simp))
 exact (move_core_cap48 _ _ _ one_ne_zero one_ne_zero one_ne_zero input
  (by have:=h.1.weighted52.2.1;omega) sh tg fit65 extra65 bad zero moved
  le_rfl 0 _ e (min_le_left _ _) ht la lb det h.2).paid
end Pencil
end LinearJet
end
end Family47
end
section
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}
namespace Equiv
variable {U:Finset K}
open Span47
private theorem split_hasse49 {k:ℕ} {u:K→ K[X]} (h:Param47 S k u):
  Param47 S k (fun z=>hasseDeriv 2 (u z)):=by
 intro n
 obtain ⟨p,hp,e⟩:=h (n+2)
 refine ⟨C (((n+2).choose 2:ℕ):K)*p,natDegree_mul_le.trans (by simpa using hp),?_⟩
 intro z hz
 simp only[hasseDeriv_coeff,eval_mul,eval_C,e z hz]
private noncomputable def split_row49 (κ a b c r s:K[X]):=
 op a κ (Ndom*(b*(a*r+b*s)^2+c*((a*b).derivative)^2))
private theorem split_param49 {a b c r s:K→ K[X]} (κ:K[X])
  (ha:Param47 S 84 a) (hb:Param47 S 84 b) (hc:Param47 S 84 c)
  (hr:Param47 S 84 r) (hs:Param47 S 84 s):
  Param47 S 588 (fun z=>split_row49 κ (a z) (b z) (c z) (r z) (s z)):=by
 have K0:=Param47.const (S:=S) κ
 have D0:=Param47.const (S:=S) Ndom
 have uq:=(ha.mul hb).deriv
 have l:=(ha.mul hr).add (hb.mul hs)
 have w:=D0.mul ((hb.mul (l.pow 2)).add (hc.mul (uq.pow 2)))
 exact (((ha.pow 2).mul (split_hasse49 w)).add
  (((ha.mul ha.deriv).add (K0.mul (ha.pow 2))).mul w.deriv)).add
  ((((ha.mul (split_hasse49 ha)).add (ha.deriv.pow 2)).add ((K0.mul ha).mul ha.deriv)).mul w)
private theorem split_num49 (σ:KerD45Syzygy D):
  (D.gj 2*D.gj 1).derivative*σ.R =
   (σ.p.comp (X^2))*(D.gj 2*Mi D 1+D.gj 1*Mi D 2):=by
 have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
 have a:=syzygy_derivative σ 1
 have b:=syzygy_derivative σ 2
 rw[derivative_mul] at a b ⊢
 unfold Mi
 linear_combination D.gj 2*a+D.gj 1*b-two*(D.gj 1*D.gj 2*σ.R.derivative)
private theorem split_shift49 (σ:KerD45Syzygy D) (κ:K[X]):
  ((σ.p.comp (X^2))^2)*split_row49 κ (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 1) (Mi D 2) =
   ((D.gj 2*D.gj 1).derivative)^2*OpSite σ κ:=by
 unfold split_row49 OpSite
 rw[←op_mul_flat _ _ _ _ (derivative_square _)
    (by rw[hasse2_square,derivative_comp_square,zero_pow (by decide:2≠0)]),
   ←op_mul_flat _ _ _ _ (derivative_square _)
    (by rw[hasse2_square,derivative_twice_zero,zero_pow (by decide:2≠0)])]
 apply congrArg (op _ _)
 have he:=congrArg (fun x:K[X]=>x^2) (split_num49 σ)
 linear_combination -Ndom*(D.gj 1)*he
private noncomputable def split_poly49 (g:Model u₀ u₁ q) (κ:K[X]) (t:K):=
 split_row49 κ (((g.F.coeff 1).coeff 4).map (evalRingHom t))
  (((g.F.coeff 1).coeff 2).map (evalRingHom t))
  (((g.F.coeff 1).coeff 0).map (evalRingHom t))
  (((g.F.coeff 0).coeff 2).map (evalRingHom t))
  (((g.F.coeff 0).coeff 4).map (evalRingHom t))
private theorem split_spec49 {z:K} {V:K[X]} {A:Finset I} (d:NativeAt g z V A)
  (σ:KerD45Syzygy d.D) (κ:K[X]):
  ((σ.p.comp (X^2))^2)*split_poly49 g κ z =
   ((d.D.gj 2*d.D.gj 1).derivative)^2*OpSite σ κ:=by
 have E:=split_shift49 σ κ
 rw[(joint_special47 d 2).1,(joint_special47 d 1).1,(joint_special47 d 0).1,
  (joint_special47 d 1).2,(joint_special47 d 2).2] at E
 rw[(joint_special47 d 2).1,(joint_special47 d 1).1]
 exact E
theorem split_ab49 (hq:q=1∨q=2) (win:ResidualWindow g) (many:1000≤ U.card)
  (gs:∀y∈U,Labels47 g P Az (@GTame47) y) (z:K):
  ¬ Labels47 g P Az (@AbInput47) z:=by
 rintro ⟨d,σ,f,_⟩
 have vanish (y:K) (hy:y∈U):split_poly49 g f.κ y=0:=by
  obtain ⟨dy,sy,⟨p,q,r,R,T,A,B,inp,_⟩,_⟩:=gs y hy
  have H:=Span47.clear_normal47 sy f.κ f.mh R T inp.norm
  have e:=split_spec49 dy sy f.κ
  rw[H,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 (delta_nonzero sy))
 let T:=insert z U
 have par:Param47 T 588 (split_poly49 g f.κ):=
  split_param49 f.κ (joint_param47 hq win 1 4 T) (joint_param47 hq win 1 2 T)
   (joint_param47 hq win 1 0 T) (joint_param47 hq win 0 2 T) (joint_param47 hq win 0 4 T)
 have pz:=par.interpolate (Finset.subset_insert z U) (by omega) z (Finset.mem_insert_self _ _)
 have ez:split_poly49 g f.κ z=0:=pz.trans (Finset.sum_eq_zero fun y hy=>by rw[vanish y hy,mul_zero])
 have e:=split_spec49 d σ f.κ
 rw[ez,mul_zero,←f.q2,f.oe] at e
 exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ f.qn))
  (mul_ne_zero (pow_ne_zero _ (loc_nonzero _)) f.en) e.symm
end Equiv
end LinearJet.Pencil.Reduced
section
open LinearJet.Pencil.Reduced
theorem close_side48 (price:Equiv.LayerPrice48) (finance:LinearJet.Pencil.Funding48)
  (hq:q=1∨q=2) (win:ResidualWindow g) (rate cap:ℕ)
  (W:Finset K) (large:10000000000000000≤ W.card)
  (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<75501)
  (bad:∀z∈W,B6407HybridP64.BadOn6407 u₀ u₁ (Az z))
  (stable49:∃nn:ℕ,∀ z∈W,∀ d:NativeAt g z (P z) (Az z),
   (B6407ScaledShearPullback.denominator (d.D.gj 2)).natDegree=nn)
  (side:((∀z∈W,Labels47 g P Az (@GTame47) z) ∧
    rate=1700000000000000000∧cap=5929000000000000000) ∨
   ((∀z∈W,Labels47 g P Az (@AbInput47) z)∧rate=280000000000000000∧cap=5929000000000000000)):
  FamilyPayment u₀ u₁ q W P Az (cap*q):=by
 obtain ⟨A,card,clean⟩:=N47.clean47 g win.lower win.weightCap
 let T:=W \ A
 have t:T⊆W:=Finset.sdiff_subset
 have tc:W.card≤ T.card+21000000000:=by
  have:=Finset.le_card_sdiff A W
  unfold T
  omega
 have lab:((∀z∈T,Labels47 g P Az (@GTame47) z)∧rate=1700000000000000000) ∨
   ((∀z∈T,Labels47 g P Az (@AbInput47) z)∧rate=280000000000000000):=
  side.imp (fun a=>⟨fun z h=>a.1 z (t h),a.2.1⟩) (fun a=>⟨fun z h=>a.1 z (t h),a.2.1⟩)
 obtain ⟨f,hard,wide,l,w,x,al⟩:=pinnedRate47 hq win (Finset.card_pos.mp (by omega:0< T.card))
  (fun z hz=>clean z (Finset.mem_sdiff.mp hz).2) rate lab
 obtain ⟨nn,stable⟩:=stable49
 have uni49: ∃den:ℕ,∀z∈T,(B6407ScaledShearPullback.denominator (f.a z)).natDegree=den:=by
  refine ⟨nn,?_⟩
  intro z hz
  rw[x.a z hz]
  exact stable z (t hz) (x.d z hz)
 have lin:=f.fullLinear47 hard wide l hq (by omega) uni49
 obtain ⟨U,sub,k,loss,⟨j⟩⟩:=f.linearJet hq (by omega) lin
 have hd:=hard.restrict sub
 have wd:=wide.restrict sub
 let a:=x.restrict sub
 obtain ⟨p⟩:=j.pencil hd (by omega)
 have pa:Span47.Param47 U 84 (f.restrict sub).a:=
  l.elim (fun h=>(h.restrict sub).1) (fun h=>(h.restrict sub).1)
 obtain ⟨u⟩:=p.flatFamily hd pa hq (by omega)
 obtain ⟨v⟩:=p.reduced
 obtain ⟨B,hb,hside⟩:=reserve a p rate
  (al.imp (fun g=>⟨fun z h=>g.1 z (sub h),g.2⟩) (fun g=>⟨fun z h=>g.1 z (sub h),g.2⟩))
 obtain ⟨r,ch⟩:=v.choose_anchor47 _ wd hq u a pa B hb
 obtain ⟨M,subm,d,ok⟩:=r.admit hq wd ch
 have wu:M⊆U:=fun z h=>(r.good z (subm h)).mem
 have ws:M⊆W:=(wu.trans sub).trans t
 have cut:W.card≤ M.card+1000000000000:=by have:=r.loss;omega
 have pay {D F:Finset K} (sb:D⊆M)
   (e:F.card≤D.card+1335000000000000000+1000000000000)
   (pool:(D.image r.tag47).card≤90000010000):
   FamilyPayment u₀ u₁ q F P Az (1647000000000000000*q):=by
  have h:=r.pool60 a hq (fun z hz=>bad z (t (sub hz))) ch (fun y hy=>ok y (sb hy)) pool
  apply small_payment47
  clear * - h e hq
  rcases hq with rfl|rfl<;>omega
 rcases hside with ⟨gs,rg⟩|⟨az,ra⟩
 ·have bc:cap=5929000000000000000:=by rcases side with h|h<;>omega
  rw[bc,show 5929000000000000000*q=4282000000000000000*q+1647000000000000000*q by omega]
  by_cases sz:6≤ M.card
  case neg=>
   apply small_payment47
   rcases hq with rfl|rfl<;>omega
  obtain ⟨E,subE,pE,D,sb,skin,pool⟩:=r.pickG48 price finance a hq win ch (fun z hz=>gap52 z (ws hz)) ok sz gs pa (fun z hz=>bad z (t (sub hz)))
  have ew:E⊆W:=subE.trans ws
  refine combine47 ew pE (pay (sb.trans Finset.sdiff_subset) ?_ pool)
  have:=Finset.card_sdiff_add_card_eq_card ew
  omega
 ·have bc:cap=5929000000000000000:=by rcases side with h|h<;>omega
  rw[bc,show 5929000000000000000*q=4282000000000000000*q+1647000000000000000*q by omega]
  by_cases sz:6≤ M.card
  case neg=>
   apply small_payment47
   rcases hq with rfl|rfl<;>omega
  obtain ⟨E,subE,pE,D,sb,skin,pool⟩:=r.pickA48 price a hq win ch (fun z hz=>gap52 z (ws hz)) ok sz az pa (fun z hz=>bad z (t (sub hz)))
  have ew:E⊆W:=subE.trans ws
  refine combine47 ew pE (pay (sb.trans Finset.sdiff_subset) ?_ pool)
  have:=Finset.card_sdiff_add_card_eq_card ew
  omega
end
section
open LinearJet.Pencil.Reduced Sphere47
theorem live_finance48:LinearJet.Pencil.Funding48:=by
 intro D S q f j p z y m s w b h g sp flat c T₀ U V tp cp hu cv du degree ix H
 exact sp.ledger48 b h.1 g flat c tp cp hu cv du degree _ H H.1 H.2.1 h.2
theorem close_main47:Close47:=by
 constructor
 ·intro u₀ u₁ q hq g win P Az V n gs
  exact Equiv.split_ab49 hq win n gs
 refine ⟨Sphere47.scalar51 LinearJet.Pencil.priceG60,?_⟩
 intro u₀ u₁ q hq g win S P Az _ gap52 ⟨nn,stable⟩ bad W sub large cap side
 rcases side with ⟨gl,rfl⟩|⟨ab,rfl⟩
 ·exact close_side48 (@Sphere47.layered51 LinearJet.Pencil.priceG60) live_finance48 hq win
   1700000000000000000 5929000000000000000 W large (fun z hz=>gap52 z (sub hz)) (fun z hz=>bad z (sub hz)) ⟨nn,fun z hz=> stable z (sub hz)⟩ (Or.inl ⟨gl,rfl,rfl⟩)
 ·exact close_side48 (@Sphere47.layered51 LinearJet.Pencil.priceG60) live_finance48 hq win
   280000000000000000 5929000000000000000 W large (fun z hz=>gap52 z (sub hz)) (fun z hz=>bad z (sub hz)) ⟨nn,fun z hz=> stable z (sub hz)⟩ (Or.inr ⟨ab,rfl,rfl⟩)
end
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitGroupOfFourthPrMain47

section UnitScalarTickets65
section EarlierProof
/- In the scalar projection an increase of H adds to the diagonal and
   reduces the rate at the same time. First test the low rate directly.
   On failure, eliminate H from the rate inequality and recover a smaller
   diagonal. The coordinates of order zero and three cost less than those
   of order one in this elimination. We bound all three by the latter. -/
/- Retain the off-diagonal correction in units of 1/10000 through the
   application of Sphere51.scale. Only the rate itself is integral. -/
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
section
set_option maxHeartbeats 350000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
def quote66 (D:KerD45Data) (span:ℕ) (s:ℤ) (B:ℕ):Prop :=
 ∃ (N:ℕ),(targets D).card≤N ∧
 ∃ (l m e:ℤ) (h k p:ℝ),m≤725000∧s≤516∧2*l+(bad D:ℤ)≤871000 ∧
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+s≤ m+2*1479061+1048575 ∧
  s*10000≤e+7*(bad D:ℤ) ∧
  Sphere51.level B l ((e:ℝ)/10000) m h k p N
include a b w
theorem mass66 (ct:ChartNative47 D) (s:ℤ) (B:ℕ)
  (qt:quote66 D (3*(r.natDegree+t.natDegree+ix)+2*loss) s B)
  (fm:∀j∈U,1479061≤good D P S t j C+loss)
  (ok:rate D r t u ix loss s C.card) :
  U.card≤B+7251:=by
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=qt
 let V:=U.filter fun j=>good D P S t j C≤1480000
 let W:=U.filter fun j=>¬good D P S t j C≤1480000
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) b.row j j≤ m*10000000000:=by
  have jp:=b.fee_bound a w ct ok fm j hj
  have js:1479061≤good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold bill width at jp
  unfold heightH cover at er
  rw[gs]
  clear * - jp js er sd tl
  omega
 have edge:=b.side a w ct ok fm
 have hi:W.card≤7251:=by
  apply Quintic47.high W (b.sites M) b.row
  ·intro i hi
   exact le_trans (up i (Finset.mem_filter.mp hi).1) (by clear * - ml; omega)
  intro i hi j hj ne
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  exact (edge i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
 have lo:V.card≤B:=by
  apply Sphere51.scale V _ b.row _ (b.sub w) bound (l*10000000000) (e*1000000)
    (m*10000000000) B (a:=h) (b:=k) (p:=p)
  ·push_cast
   rw[show (e:ℝ)*1000000/10000000000=(e:ℝ)/10000 by ring]
   simpa only[mul_div_cancel_right₀ _ (by norm_num:(10000000000:ℝ)≠0)] using lv
  ·intro i hi
   exact le_trans (by clear * - dl; omega) (b.diag i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
  ·exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear * - el; omega)
 omega
end Ledger
end
end Graph47
theorem scalarLayer66 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
  (U:Finset K) (P:K→ K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
  (loss:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479061≤((fitsProjective47 D (P y) 1 1)\C).card+loss)
  (s:ℤ) (B:ℕ) (qt:Graph47.Ledger.quote66 D (2*loss) s B)
  (ok:Graph47.Ledger.rate D 1 1 1 0 loss s C.card) :
  U.card≤ B+7251:=by
 have a:=Graph47.scalar inj deg graph (loss:=loss) (fun y hy=>(fits y hy).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
 obtain ⟨e⟩:=a.ledger ct cap (Graph47.ready_zero ct) C loC
 obtain ⟨M,w⟩:=Graph47.ground (U:=U) (D:=D) (P:=P) (S:=fun _=>1)
  (r:=1) (t:=1) (u:=1) (g:=1)
 exact e.mass66 a w ct s B (by simpa only [natDegree_one,zero_add,mul_zero] using qt)
  (by simpa only [Graph47.Ledger.good,one_mul] using fits) (by simpa only [natDegree_one] using ok)
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6407Table4Common N47 B6407NativePlace B6407NativePlace.Fourth47
open B6407NativePlace.Fourth47.Family47
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

private def band65 (cheap : Bool) (z s m : ℤ) : Prop :=
 if cheap then s = 335 ∧ m = 725000
 else ((if z≤7707 then 440000 else 430000):ℤ)-z ≤ 1000*s ∧
      549911628000000 + 2987000000*z < 1100000000*(m-s+1)

private def chain65 (cheap : Bool) (lo : ℤ) : Prop :=
 ∀ z : ℤ, lo ≤ z → z ≤ 78697 →
 ∃ (N : ℕ), 2097152 ≤ (N:ℤ)+z ∧ ∃ (s d m e : ℤ) (x y p : ℝ),
   m ≤ 725000 ∧ s ≤ 516 ∧ 2*d+z ≤ 871000 ∧
   10000*s ≤ e+7*z ∧ band65 cheap z s m ∧
   Sphere51.level 6599999999992749 d ((e:ℝ)/10000) m x y p N

open Sphere51 (level cap c1 c2 c3 c4)
private def ScalarCheck66 (N:ℕ) (d m e a b p:ℤ):Prop:=
 0<d∧0≤e∧0 ≤ m∧0≤a∧0 ≤ b∧(N+2:ℤ)*p≤3*d^2∧
 0≤2*a*10000-e∧0≤(a^2+2*b+p)*10000-2*a*e∧
 0≤2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e)∧
 0 ≤ b^2*10000-2*a*b*e+p*((a^2+2*b+p)*10000-2*a*e)∧
 (N:ℤ)*(m*(m^2+a*m+b)^2)*10000<6599999999992749*
   ((2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e))*d^2-N*e*b^2)
private theorem scalarCheck66 (N:ℕ) (d m e a b p:ℤ) (h:ScalarCheck66 N d m e a b p):
 level 6599999999992749 d ((e:ℝ)/10000) m a b p N:=by
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩:=h
 unfold level cap c1 c2 c3 c4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast h0
 ·exact div_nonneg (by exact_mod_cast h1) (by norm_num)
 ·exact_mod_cast h2
 ·exact_mod_cast h3
 ·exact_mod_cast h4
 ·exact_mod_cast h5
 ·have hc:=Int.cast_nonneg (R:=ℝ) h6
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) h7
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) h8
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) h9
  push_cast at hc
  linarith only[hc]
 ·have hc:=(Int.cast_lt (R:=ℝ)).mpr h10
  push_cast at hc
  norm_num
  linarith only[hc]
private def check65 (cheap : Bool) (N : ℕ) (lo hi s d m e x y p : ℤ) : Prop :=
 2097152≤(N:ℤ)+lo ∧ m≤725000 ∧ s≤516 ∧ 2*d+hi≤871000 ∧
 10000*s≤e+7*lo ∧
 (if cheap then s=335 ∧ m=725000 else
   ((if lo≤7707 then 440000 else 430000):ℤ)-lo≤1000*s ∧ 549911628000000+2987000000*hi<1100000000*(m-s+1)) ∧
 ScalarCheck66 N d m e x y p
private theorem step65 {cheap : Bool} {lo : ℤ} (N : ℕ) (hi s d m e x y p : ℤ)
  (v : check65 cheap N lo hi s d m e x y p)
  (t : chain65 cheap (hi+1)) : chain65 cheap lo := by
 intro z hz zu
 by_cases h:z≤hi
 case neg => exact t z (by omega) zu
 obtain ⟨u0,u1,u2,u3,u4,bd,lv⟩:=v
 refine ⟨N,by omega,s,d,m,e,x,y,p,u1,u2,by omega,by omega,?_,scalarCheck66 N d m e x y p lv⟩
 · unfold band65
   split_ifs at bd ⊢ <;> omega
private theorem end65 {cheap : Bool} : chain65 cheap 78698 := by
 intro z a b
 omega

private theorem lowChain65 : chain65 true 0 := by
 refine step65 2097152 15466 335 427767 725000 3350000 2335 520918 261761 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2081685 36962 335 417019 725000 3241731 2506 562263 250621 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2060189 67752 335 401624 725000 3091259 2794 629363 234883 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2029399 78697 335 396151 725000 2875729 8196 2126650 231993 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 exact end65

private theorem highChain65 : chain65 false 0 := by
 refine step65 2097152 3096 440 433952 508766 4400000 761 65510 269385 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2094055 5534 437 432733 515383 4348321 780 70984 268270 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2091617 7288 435 431856 520144 4311255 794 75050 267495 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2089863 8783 433 431108 524202 4278977 808 78998 266793 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2088368 13983 422 428508 538311 4158512 860 93908 263773 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2083168 18030 417 426485 549296 4072112 905 106735 261941 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2079121 21690 412 424655 559229 3993783 951 119798 260203 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2075461 24382 409 423309 566536 3938163 988 130265 259012 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2072769 26742 406 422129 572942 3889319 1023 140153 257905 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2070409 28557 404 421221 577868 3852799 1051 148074 257089 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2068594 30180 402 420410 582274 3820094 1078 155668 256325 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2066971 31748 400 419626 586529 3788733 1105 163271 255570 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2065403 32844 399 419078 589505 3767757 1124 168637 255097 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2064307 33760 398 418620 591991 3750085 1141 173400 254675 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2063391 34609 397 418195 594295 3733673 1157 177890 254271 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2062542 35437 396 417781 596543 3717730 1173 182378 253872 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2061714 36264 395 417368 598787 3701934 1189 186880 253472 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2060887 37096 394 416952 601046 3686145 1205 191404 253068 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2060055 37939 393 416530 603334 3670321 1223 196412 252658 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2059212 38296 393 416352 604303 3664420 1230 198384 252546 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2058855 38946 392 416027 606067 3651921 1244 202297 252195 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2058205 39225 392 415887 606825 3647371 1249 203734 252105 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2057926 39848 391 415576 608516 3635418 1263 207634 251763 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2057303 40118 391 415441 609249 3631057 1269 209298 251675 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2057033 40744 390 415128 610948 3619167 1283 213213 251329 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2056407 41017 390 414991 611689 3614785 1288 214655 251240 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2056134 41650 389 414675 613407 3602874 1303 218824 250891 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2055501 41930 389 414535 614167 3598443 1309 220510 250798 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2055221 42053 389 414473 614501 3596483 1312 221337 250757 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2055098 42629 388 414185 616064 3585622 1325 224991 250424 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2054522 42886 388 414057 616762 3581590 1331 226660 250340 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2054265 43000 388 414000 617072 3579791 1334 227481 250302 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2054151 43578 387 413711 618640 3568993 1348 231384 249966 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2053573 43838 387 413581 619346 3564947 1354 233063 249880 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2053313 43956 387 413522 619667 3563127 1357 233889 249840 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2053195 44010 387 413495 619813 3562301 1358 234179 249822 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2053141 44568 386 413216 621328 3551923 1372 238073 249491 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2052583 44822 386 413089 622017 3548017 1378 239751 249406 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2052329 44938 386 413031 622332 3546239 1380 240344 249367 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2052213 44991 386 413004 622476 3545427 1382 240869 249348 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2052160 45016 386 412992 622544 3545056 1382 240895 249340 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2052135 45568 385 412716 624042 3534881 1396 244795 249010 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2051583 45822 385 412589 624732 3531017 1403 246714 248924 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2051329 45940 385 412530 625052 3529239 1405 247310 248883 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2051211 45994 385 412503 625199 3528413 1407 247839 248865 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2051157 46020 385 412490 625269 3528035 1407 247866 248856 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2051131 46580 384 412210 626789 3517853 1422 252021 248521 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2050571 46842 384 412079 627500 3513933 1429 253953 248431 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2050309 46964 384 412018 627832 3512099 1432 254793 248389 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2050187 47021 384 411989 627987 3511245 1433 255090 248369 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2050130 47604 383 411698 629569 3500846 1449 259518 248025 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2049547 47880 383 411560 630318 3496765 1456 261471 247930 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2049271 48010 383 411495 630671 3494833 1459 262323 247885 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2049141 48636 382 411182 632370 3483923 1476 267046 247523 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2048515 48936 382 411032 633185 3479541 1484 269269 247418 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2048215 49080 382 410960 633576 3477441 1488 270375 247368 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2048071 49722 381 410639 635318 3466433 1506 275365 246999 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2047429 50034 381 410483 636165 3461939 1515 277846 246889 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2047117 50768 380 410116 638157 3449755 1536 283663 246485 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2046383 51130 380 409935 639140 3444617 1546 286444 246356 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2046021 51900 379 409550 641230 3432083 1568 292555 245937 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2045251 52285 379 409357 642276 3426693 1579 295609 245798 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2044866 53080 378 408960 644433 3413998 1603 302242 245367 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2044071 54094 377 408453 647186 3398433 1634 310811 244855 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2043057 55238 376 407881 650291 3381335 1670 320744 244290 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2041913 56470 375 407265 653636 3363327 1710 331764 243690 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2040681 57773 374 406613 657173 3344703 1753 343612 243057 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2039378 59140 373 405930 660884 3325582 1800 356531 242395 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2038011 61253 371 404873 666620 3296013 1876 377367 241297 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2035898 63877 369 403561 673743 3261222 1974 404210 239984 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2033274 66925 367 402037 682018 3222854 2097 437748 238482 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2030226 71197 364 399901 693615 3171518 2284 488499 236309 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2025954 78420 359 396290 713224 3091614 2645 585671 232550 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2018731 78697 352 396151 713969 2971053 4361 1063347 233218 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 exact end65

private theorem failedRate65 {D : KerD45Data} {loss : ℕ}
    (hl : loss ≤ 1601)
    (failed : ¬Graph47.Ledger.rate D 1 1 1 0 loss 335 0) :
    1100000000*((H D:ℤ)+4*((D.n0:ℤ)+D.n1)+↑(2*loss)-4006697) <
    549911628000000 + 2987000000*((D.n0:ℤ)+D.n1+D.n3) := by
 have hx : HeightSlack47 D 0=0 := by unfold HeightSlack47; omega
 unfold Graph47.Ledger.rate at failed
 simp only [hx,natDegree_one] at failed
 have hlow := D.hWF_lo
 norm_num [B6401Params.wY] at hlow
 unfold N47.H
 omega

private theorem jointBranch65 {D : KerD45Data} {loss : ℕ}
    (ex : D.n0+D.n1+D.n3 ≤ 78697) (cheap : Bool)
    (rate : ∀ s m : ℤ, band65 cheap ((D.n0:ℤ)+D.n1+D.n3) s m →
     (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+↑(2*loss)+s ≤ m+2*1479061+1048575 ∧
     Graph47.Ledger.rate D 1 1 1 0 loss s 0) :
    ∃ s : ℤ, Graph47.Ledger.quote66 D (2*loss) s 6599999999992749 ∧
      Graph47.Ledger.rate D 1 1 1 0 loss s 0 := by
 have chain : chain65 cheap 0 := by
   cases cheap
   · exact highChain65
   · exact lowChain65
 obtain ⟨N,hN,s,d,m,e,x,y,p,u1,u2,u3,u4,bd,lv⟩ :=
   chain ((D.n0:ℤ)+D.n1+D.n3) (by positivity) (by omega)
 have bound : (targets D).card ≤ N := by
   have u : (targets D).card ≤ (regular D).card := Finset.card_image_le
   have v := sumsR D
   clear * - hN u v
   omega
 obtain ⟨size,ok⟩ := rate s m bd
 unfold Graph47.Ledger.quote66 Graph47.Ledger.bad
 refine ⟨s,⟨N,bound,d,m,e,x,y,p,u1,u2,?_,size,?_,lv⟩,ok⟩
 · clear * - u3; omega
 · clear * - u4; omega

/-- The rate implication is needed only when the direct test at 335 fails. -/
theorem jointQuote65 {D : KerD45Data} {loss : ℕ}
    (hl : loss ≤ 1601) (ex : D.n0+D.n1+D.n3 ≤ 78697)
    (diag : H D + 4*(D.n0+D.n1) ≤ 4720000)
    (pay : ∀ s : ℤ, ((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 then 440000 else 430000):ℤ)-((D.n0:ℤ)+D.n1+D.n3) ≤ 1000*s →
     Graph47.Ledger.rate D 1 1 1 0 loss s 0) :
    ∃ s : ℤ, Graph47.Ledger.quote66 D (2*loss) s 6599999999992749 ∧
      Graph47.Ledger.rate D 1 1 1 0 loss s 0 := by
 by_cases ok : Graph47.Ledger.rate D 1 1 1 0 loss 335 0
 · apply jointBranch65 ex true
   intro s m bd
   change s=335 ∧ m=725000 at bd
   obtain ⟨rfl,rfl⟩ := bd
   exact ⟨by clear * - diag hl; omega,ok⟩
 apply jointBranch65 ex false
 intro s m bd
 simp only [band65,Bool.false_eq_true,ite_false] at bd
 refine ⟨?_,pay s bd.1⟩
 have upper := failedRate65 hl ok
 clear * - upper bd
 omega
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end EarlierProof

/- Specialize the projection to no erased coordinates. In this case
   the diagonal and the fee can be priced together by jointQuote65. -/
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6407NativeLabelAssembly B6407NativePlace B6407NativePlace.Fourth47
open B6401QuotInterp B6402HardFactor B6407GradedShear
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
variable {D:KerD45Data}
set_option maxHeartbeats 2000000
open Family47
private theorem scalarLayer65 (gprice:UnitPriceG60) {D:KerD45Data} (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (rt:Route47 D)
  (U:Finset K) (P:K→ K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
  (l:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479061≤((fitsProjective47 D (P y) 1 1)\C).card+(l+1601))
  (signal:∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1))
  (sm:C.card≤D.n0) (none:C.card=0) (nl:l=0):
  U.card≤6600000000000000:=by
 have buy:Credit54 0 l C.card:=by rw[none,nl];simp[Credit54]
 by_cases many:59000000000≤U.card
 case neg=>omega
 obtain ⟨s,side⟩:=rt
 have pair:Area D∧(Paid60 D ∨ PaidSubset64 D C.card):=by
  rcases side with t|t
  ·exact ⟨Area.g47 t.1 t.2,Or.inl (gprice t)⟩
  refine ⟨Area.ab47 t,Or.inr ?_⟩
  have qq:=buy.1
  have h:=buy.2.1
  have p:=Plain60.priceAB60 (ℓ:=l) ct cap t inj deg graph C loC (by omega) h sm (by omega) (by omega) fits signal many
  unfold PaidSubset64
  clear * - p
  split_ifs at * <;> omega

 have ex:=pair.1.exc
 have ht:=pair.1.ok.2
 have pay (s:ℤ) (ka:((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 then 440000 else 430000):ℤ)-((D.n0:ℤ)+D.n1+D.n3)≤1000*s) :
     Graph47.Ledger.rate D 1 1 1 0 (l+1601) s 0:=by
   have hx:HeightSlack47 D 0=0:=Nat.min_eq_left (Nat.zero_le _)
   unfold Graph47.Ledger.rate
   simp only [hx,natDegree_one]
   rcases pair.2 with ps|ps
   ·unfold Paid60 at ps
    clear * - ps ka nl
    split_ifs at ps ka <;> omega
   unfold PaidSubset64 at ps
   clear * - ps ka none nl
   split_ifs at ps ka <;> omega
 obtain ⟨s',q,b⟩:=jointQuote65 (D:=D) (loss:=l+1601) (by omega) (by clear * - ex;omega) (by clear * - ht ex;omega) pay
 have b' : Graph47.Ledger.rate D 1 1 1 0 (l+1601) s' C.card:=by rw[none];exact b
 exact (scalarLayer66 ct cap U P inj deg graph _ C loC fits _ _ q b').trans (by decide)

open B6401FactorBound (G_val)
open B6407NativePlace in
def ScalarLaw65:Prop:=
 ∀ {u:I→ K} (f:Model u (fun _=>0) 1) (U:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
  5242874≤f.WF → (∀z y,evalZContact f.F z=evalZContact f.F y) → 21000000000<U.card →
  (∀z∈U,G_val f.WF f.k (Az z)<75501) →
  (∀z∈U,∃d:NativeAt f z (P z) (Az z),∃s:KerD45Syzygy d.D,
   (∀i,d.D.k i≤3)∧(GTame47 s∨AbInput47 s)) →
  (U.image P).card<6600000000000001
theorem scalar65 (gprice:UnitPriceG60):ScalarLaw65:=by
 intro u g U P Az low same many gap63 live
 have cap:g.WF≤5651500:=by
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<U.card)
  obtain ⟨d,s,_,t⟩:=live j hj
  have ar:Area d.D:=by
   rcases t with t|t
   ·exact Area.g47 t.1 t.2
   exact Area.ab47 t
  have ht:=ar.cap
  unfold N47.H at ht
  rw[d.weight] at ht
  omega
 obtain ⟨A,b,c⟩:=N47.clean47 g low cap
 obtain ⟨z,hz,cz⟩:∃z∈U,z∉A:=by
  by_contra! h
  have:=Finset.card_le_card (show U⊆A from fun z hz=>h z hz)
  omega
 obtain ⟨d,s,ds,side⟩:=live z hz
 have ct:=N47.chart47 d (c z cz)
 have each (y:K) (hy:y∈U):
   (P y).natDegree≤1048575 ∧
   (d.D.f0.eval (P y)=d.D.f1.eval (P y)*(P y).derivative∧d.D.f1.eval (P y)≠0) ∧
   1479061≤((fitsProjective47 d.D (P y) 1 1)\(∅:Finset I)).card+1601:=by
  obtain ⟨e,_,_⟩:=live y hy
  rw[←e.message]
  have hh:d.D.F=e.D.F:=d.contact.trans ((same z y).trans e.contact.symm)
  refine ⟨e.D.hPdeg,?_,?_⟩
  ·have h0:d.D.f0=e.D.f0:=by
    unfold KerD45Data.f0
    rw[hh]
   have h1:d.D.f1=e.D.f1:=by
    unfold KerD45Data.f1
    rw[hh]
   rw[h0,h1]
   refine ⟨?_,e.D.f1_eval_P_ne_zero⟩
   have h:=Projective47.at_real47 e.D
   rw[mul_comm]
   exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  ·have sub:e.D.Az⊆fitsProjective47 d.D e.D.P 1 1:=by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
     rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
   rw[Finset.sdiff_empty]
   have ha:1477460≤e.D.Az.card:=e.D.hAz_card
   have:=Finset.card_le_card sub
   omega
 let T:=U.image P
 choose! r hr he using show ∀Q∈T,∃y∈U,P y=Q from fun Q h=>Finset.mem_image.mp h
 let V:=T.image r
 have sub:V⊆U:=by
  intro y hy
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hy
  exact hr Q hQ
 have inj:Set.InjOn P V:=by
  intro x hx y hy e
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨R,hR,rfl⟩:=Finset.mem_image.mp hy
  rw[he Q hQ,he R hR] at e
  exact congrArg r e
 have sur:T⊆V.image P:=fun Q hQ=>Finset.mem_image.mpr ⟨r Q,Finset.mem_image_of_mem _ hQ,he Q hQ⟩
 have sig63:∀y∈V,FullSignal67 d.D (fitsProjective47 d.D (P y) 1 1):=by
  intro y hy
  obtain ⟨e,_,_⟩:=live y (sub hy)
  refine gapSignal63 d.D (Az y) _ ?_ ?_ ?_
  ·rw[←e.fitSet];exact e.D.hAz_card
  ·rw[d.weight,d.orders];exact gap63 y (sub hy)
  intro i hi _
  rw[←e.message]
  rw[←e.fitSet] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
    rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
 have bnd:=scalarLayer65 gprice ct ds ⟨s,side⟩ V P inj (fun y h=>(each y (sub h)).1)
  (fun y h=>(each y (sub h)).2.1) 0 ∅ (by simp) (fun y h=>(each y (sub h)).2.2)
  sig63 (by simp) (by simp) rfl
 exact ((Finset.card_le_card sur).trans Finset.card_image_le).trans_lt (bnd.trans_lt (by decide))
theorem scalarLawBound65 : ScalarLaw65 :=
 scalar65 B6407NativePlace.Fourth47.Family47.LinearJet.Pencil.priceG60
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitScalarTickets65
end Batch68ScalarTickets65

section Batch68GroupOfScalarListDeg23_6410
set_option linter.all false

section
section
/-! The scalar specialization of the Large interpolation. The height bound
and forced-fit proof are adapted from `ScalarListHelpers6410`. -/
namespace ProximityPrize.SubmissionBinaryLower.BUltra0X42
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ)
open B6407HybridP64 (A eval_linePow)
open B6407HardScalarResidual (fits)
open B6407LabelFibre (exceptional order_three_exceptional leading leading_ne leading_seed_cap order_three_fits)
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem scalar_mixed_le_five {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀):
  mixed 1 f.F≤5:=by
 have zero:wYZ 0 f.F=0:=by rw[lift];exact B6402ScalarLift.constant_height F₀
 have coeff: ∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree≤0:=
  natDegree_Z_le_of_wYZ zero.le
 rw[mixed_le_iff]
 intro k j i hne
 have hkj:f.F.coeff k≠0:=fun h0=> hne (by simp[h0])
 have hk:k≤1:=(Polynomial.le_natDegree_of_ne_zero hkj).trans f.slope.le
 have hja:(f.F.coeff k).coeff j≠0:=fun h0=> hne (by simp[h0])
 have hj:j≤5:=(Polynomial.le_natDegree_of_ne_zero hja).trans (f.degree k)
 have hdeg0:=coeff k j i
 have h4:k=1→j≤4:=by
  intro hk1;subst hk1
  exact (Polynomial.le_natDegree_of_ne_zero hja).trans f.quartic.le
 rcases (show k=0∨k=1 by omega) with rfl | rfl
 ·omega
 ·have:=h4 rfl;omega
private theorem scalar_order_three_fits {u:I→K} {F₀:ContactPoly K} (f:Model u (fun _=> 0) 1)
  (lift:f.F=cLiftZ F₀) (i:I) (h3:f.k i=3)
  (P:K[X]) (root:evalContact F₀ P=0):P.eval (BinaryIRSProfile.domain i)=u i:=by
 have hex:exceptional f i:=order_three_exceptional f i h3
 have hne:leading f i≠0:=leading_ne f i hex
 have hdeg:(leading f i).natDegree≤106*1:=
  leading_seed_cap f ((scalar_mixed_le_five f lift).trans (by decide)) i
 have hlt:(leading f i).roots.toFinset.card<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)).trans_lt (by norm_num)
 obtain ⟨z,hz⟩: ∃ z:K,z ∉ (leading f i).roots.toFinset:=by
  by_contra hall;push Not at hall
  have:=Finset.card_le_card (show (Finset.univ:Finset K) ⊆ (leading f i).roots.toFinset from fun x _=> hall x)
  rw[Finset.card_univ] at this;omega
 have hsafe:(leading f i).eval z≠0:=fun h0=>
  hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0))
 have hvan:evalContact (evalZContact f.F z) P=0:=by rw[lift,evalZContact_cLiftZ];exact root
 simpa using order_three_fits f i h3 z hsafe P hvan
theorem scalar_card_le_ordinate {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀)
  (lo:5242874≤ f.WF) (hi:f.WF<5872020)
  (charge:B6407LabelAlphabet.charge f<255600) (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree≤ wY)
  (many: ∀ P∈S,A≤(fits u P).card)
  (roots: ∀ P∈S,evalContact F₀ P=0)
  (hl:5242874≤ f.WF) (hu:f.WF<5872020)
  (profile:540000+0*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
  (gap: ∀ P∈S,((36000-((min 8300 (3*((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)-540000)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)≤ G_val f.WF f.k (fits u P)+(((fits u P).card-1477460:ℕ):ℤ)):
  S.card≤5304:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨P₀,hP₀⟩:=nonempty
  have forced (P:K[X]) (hP:P∈S) (i:I) (h:f.k i=3):i∈fits u P:=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,scalar_order_three_fits f lift i h P (roots P hP)⟩
  have cap3:orderCount f.k 3≤85200:=by
   change (B6407LabelAlphabet.exceptions f).card+3*orderCount f.k 3<255600 at charge
   omega
  obtain ⟨Q,cert⟩:=capture (Or.inl rfl) f lo hi hl hu
   ((scalar_mixed_le_five f lift).trans (by decide)) cap3 profile
  have vanish (z:K) (_:z ∉ (∅ :Finset K)) (P:K[X]) (hP:P∈S):
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
   have onF:evalContact (evalZContact f.F z) P=0:=by
    rw[lift,evalZContact_cLiftZ]
    exact roots P hP
   exact cert.roots z P (fits u P) (deg P hP) onF
    (fun i=> by rw[eval_linePow];simp[fits]) (many P hP) (forced P hP) (gap P hP)
  have room:(∅ :Finset K).card+3317136*1<Fintype.card K:=by
   rw[BF64.card_ext3]
   norm_num
  exact (B6402ScalarEquation.count Q cert.nonzero _ cert.seed ∅ room S vanish).trans (cert.degree.trans (by decide))
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.BUltra0X42
end
namespace ProximityPrize.SubmissionBinaryLower.B6410ScalarListHelpers
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A linePow eval_linePow arklibBoundPowQ)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ)
open B6407HardScalarResidual (fits)
open B6407NativeLabelAssembly
open BCHKSSubstitutionVanish
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem arklibBoundPowQ_one_ge {deg height:ℕ} (hdeg:1≤ deg):
  ((1048576*deg:ℕ):ℚ)≤ arklibBoundPowQ 1 deg height:=by
 unfold arklibBoundPowQ
 have h1:(0:ℚ)≤2*(deg:ℚ)-1:=by
  have:(1:ℚ)≤(deg:ℚ):=by exact_mod_cast hdeg
  linarith
 have h2:(0:ℚ)≤(height:ℚ):=by positivity
 have h3:(0:ℚ)≤((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ):=by positivity
 have h4:(0:ℚ)≤1+(2*(wY:ℚ)-1)*(2*(deg:ℚ)-1)+2*((deg-(2*wY+1):ℕ):ℚ):=by
  have hw:(0:ℚ)≤2*(wY:ℚ)-1:=by norm_num[wY]
  have hrem:(0:ℚ)≤2*((deg-(2*wY+1):ℕ):ℚ):=by positivity
  nlinarith
 have hterm1:(0:ℚ)≤(2*(deg:ℚ)-1)*(height:ℚ):=mul_nonneg h1 h2
 have hterm2:(0:ℚ)≤(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) *
   ((1:ℚ)*(deg:ℚ)+(height:ℚ) *
    (1+(2*(wY:ℚ)-1)*(2*(deg:ℚ)-1)+2*((deg-(2*wY+1):ℕ):ℚ))):=by
  apply mul_nonneg h3
  have hd0:(0:ℚ)≤(deg:ℚ):=by positivity
  nlinarith
 have htail:((1048576*deg:ℕ):ℚ)=(1:ℚ)*((N-wY-1:ℕ):ℚ)*(deg:ℚ):=by
  have hval:N-wY-1=1048576:=by decide
  rw[hval];push_cast;ring
 linarith
private theorem ticket_scalar_bounds {u₀ u₁:I→K} {S:Finset K}
  {P:K→K[X]} {Az:K→Finset I} {budget:ℕ}
  (t:SliceTicket u₀ u₁ 1 S P Az budget):
  ∃ (Q:BiPoly (Polynomial K)) (deg height:ℕ),
   Q≠0∧Q.natDegree≤ deg∧(∀ j a,((Q.coeff j).coeff a).natDegree≤ height) ∧
   (∀ z∈S,triEval Q z (P z)=0)∧height≤ budget∧1048576*deg≤ budget:=by
 cases t with
 | ordinary Q deg height nonzero hdeg hseed hcap hpaid=>
  have hH:height≤ budget:=by
   exact_mod_cast (le_max_left (height:ℚ) _).trans hpaid
  have hD:1048576*deg≤ budget:=by
   rcases Nat.eq_zero_or_pos deg with rfl | hpos
   ·simp
   ·have h1:=arklibBoundPowQ_one_ge (height:=height) hpos
    exact_mod_cast (h1.trans ((le_max_right (height:ℚ) _).trans hpaid))
  exact ⟨Q,deg,height,nonzero,hdeg,hseed,hcap,hH,hD⟩
 | lineOrder Q m deg height weight gap wit chk nonzero hdeg hseed _ hcap _=>
  by_cases hp64:wit.useP64=true
  ·simp only[Binary6407NativeCaps.allowance,hp64,ite_true,Bool.and_eq_true,decide_eq_true_eq] at chk
   have hside:=chk.1
   have hle:=chk.2
   unfold B6407IntFarkas.checkSideP64 at hside
   simp only[Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hside
   have hCd_c6:16*((A-wY)+gap)*N+N*10000^2≤ wit.Cd*10000^2:=
    hside.1.1.1.1.2
   clear hside
   have hCd_ge:1048576≤ wit.Cd:=by
    have h1:N*10000^2≤ wit.Cd*10000^2:=le_trans (Nat.le_add_left _ _) hCd_c6
    have h2:N≤ wit.Cd:=Nat.le_of_mul_le_mul_right h1 (by decide:0<10000^2)
    exact (by decide:1048576≤ N).trans h2
   have hH:height≤ budget:=by
    have h1:1≤ wit.Cd+max (4*weight/1048575) (4*deg)+deg+1:=Nat.le_add_left 1 _
    have h2:height≤(wit.Cd+max (4*weight/1048575) (4*deg)+deg+1)*height:=
     Nat.le_mul_of_pos_left height h1
    exact h2.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hle))
   have hD:1048576*deg≤ budget:=by
    have h1:1048576*deg≤(wit.Cd+max (4*weight/1048575) (4*deg)+deg)*1*deg:=by
     rw[mul_one]
     exact Nat.mul_le_mul_right deg (hCd_ge.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    exact h1.trans ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hle))
   exact ⟨Q,deg,height,nonzero,hdeg,hseed,hcap,hH,hD⟩
  ·simp only[Binary6407NativeCaps.allowance,ite_eq_right hp64,decide_eq_true_eq] at chk
   rcases chk with ⟨hdeg1,hprice⟩
   set den:ℕ:=1477460-1048575
   have hden_pos:0<den:=by decide
   have hH:height≤ budget:=by
    have h1:1≤2*deg-1:=by omega
    have h2:height*den≤((2*deg-1)*den+(2097152-1048575) *
      (1+(2*1048575-1)*(2*deg-1)+2*(deg-(2*1048575+1))))*height:=by
     rw[Nat.mul_comm height den]
     exact Nat.mul_le_mul_right height (Nat.le_trans (Nat.le_mul_of_pos_left den h1) (Nat.le_add_right _ _))
    exact Nat.le_of_mul_le_mul_right (h2.trans (by omega)) hden_pos
   have hD:1048576*deg≤ budget:=by
    have hval:1*(2097152-1048575-1)*deg*den=(1048576*deg)*den:=by ring
    have h1:(1048576*deg)*den≤ budget*den:=by
     rw[← hval];omega
    exact Nat.le_of_mul_le_mul_right h1 hden_pos
   exact ⟨Q,deg,height,nonzero,hdeg,hseed,hcap,hH,hD⟩
private theorem coeff_mul_map_C_natDegree_le {R:Type*} [CommRing R]
  (A:Polynomial (Polynomial R)) (B:Polynomial R) (H:ℕ)
  (hA: ∀ a,(A.coeff a).natDegree≤ H) (a:ℕ):
  ((A*B.map Polynomial.C).coeff a).natDegree≤ H:=by
 rw[Polynomial.coeff_mul]
 refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun ab _=> ?_)
 dsimp only[Function.comp_apply]
 rw[Polynomial.coeff_map]
 exact (Polynomial.natDegree_mul_le).trans (by rw[Polynomial.natDegree_C,add_zero];exact hA ab.1)
private theorem eval_lift_natDegree_le
  (Q:BiPoly (Polynomial K)) (P:Polynomial K) (H:ℕ)
  (hH: ∀ j a,((Q.coeff j).coeff a).natDegree≤ H) (a:ℕ):
  ((Q.eval (P.map Polynomial.C)).coeff a).natDegree≤ H:=by
 rw[Polynomial.eval_eq_sum,Polynomial.sum_def,finsetSum_coeff]
 refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
 dsimp only[Function.comp_apply]
 rw[← Polynomial.map_pow]
 exact coeff_mul_map_C_natDegree_le (Q.coeff j) (P^j) H (hH j) a
private theorem map_eval_lift_eq_triEval
  (Q:BiPoly (Polynomial K)) (P:Polynomial K) (z:K):
  (Q.eval (P.map Polynomial.C)).map (Polynomial.evalRingHom z)=triEval Q z P:=by
 unfold triEval
 have h1:=Polynomial.eval_map_apply (p:=Q) (Polynomial.mapRingHom (Polynomial.evalRingHom z)) (P.map Polynomial.C)
 have h2:(Polynomial.mapRingHom (Polynomial.evalRingHom z)) (P.map Polynomial.C)=P:=by
  rw[Polynomial.coe_mapRingHom,Polynomial.map_map]
  have hid:(Polynomial.evalRingHom z).comp Polynomial.C=RingHom.id K:=by ext c;simp
  rw[hid,Polynomial.map_id]
 rw[h2] at h1
 exact h1.symm
private theorem triEval_all_z_of_many
  (Q:BiPoly (Polynomial K)) (P:Polynomial K) (H:ℕ)
  (hH: ∀ j a,((Q.coeff j).coeff a).natDegree≤ H)
  (Tz:Finset K) (hmany:H<Tz.card)
  (hvan: ∀ z∈Tz,triEval Q z P=0):
  ∀ z:K,triEval Q z P=0:=by
 have hzero:Q.eval (P.map Polynomial.C)=0:=by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro a
  change (Q.eval (P.map Polynomial.C)).coeff a=0
  set c:Polynomial K:=(Q.eval (P.map Polynomial.C)).coeff a
  by_contra hc
  have hroots:Tz ⊆ c.roots.toFinset:=by
   intro z hz
   rw[Multiset.mem_toFinset,Polynomial.mem_roots hc,Polynomial.IsRoot.def]
   have h1:=congrArg (fun p:Polynomial K=> p.coeff a) (map_eval_lift_eq_triEval Q P z)
   rw[Polynomial.coeff_map,Polynomial.coe_evalRingHom,hvan z hz,Polynomial.coeff_zero] at h1
   exact h1
  have hle:=(Finset.card_le_card hroots).trans
   ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' c).trans
    (eval_lift_natDegree_le Q P H hH a)))
  omega
 intro z
 rw[← map_eval_lift_eq_triEval,hzero,Polynomial.map_zero]
theorem scalar_card_of_single_Q
  (Q:BiPoly (Polynomial K)) (deg H:ℕ)
  (hQ:Q≠0) (hdeg:Q.natDegree≤ deg)
  (hH: ∀ j a,((Q.coeff j).coeff a).natDegree≤ H)
  (hroom:H<Fintype.card K)
  (T:Finset (Polynomial K)):
  (T.filter fun P=> ∃ Tz:Finset K,H<Tz.card∧∀ z∈Tz,triEval Q z P=0).card≤ deg:=by
 classical
 let j:=Q.natDegree
 let a:=(Q.coeff j).natDegree
 let c:=(Q.coeff j).coeff a
 have hQj:Q.coeff j≠0:=by simpa only [j,Polynomial.coeff_natDegree] using Polynomial.leadingCoeff_ne_zero.mpr hQ
 have hc:c≠0:=by simpa only [c,a,Polynomial.coeff_natDegree] using Polynomial.leadingCoeff_ne_zero.mpr hQj
 have hbad:c.roots.toFinset.card<(Finset.univ:Finset K).card:=by
  rw[Finset.card_univ]
  exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' c).trans (hH j a))).trans_lt hroom
 obtain ⟨z₀,_,hz₀⟩:=Finset.exists_mem_notMem_of_card_lt_card hbad
 have hcz:c.eval z₀≠0:=fun h0=>
  hz₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hc).mpr h0))
 let q:=specializeZ Q z₀
 have hq:q≠0:=by
  intro eq0
  have h1:=congrArg (fun g:BiPoly K=> (g.coeff j).coeff a) eq0
  apply hcz
  simpa only [q,specializeZ,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
   Polynomial.coe_evalRingHom,Polynomial.coeff_zero,c] using h1
 let F:=T.filter fun P=> ∃ Tz:Finset K,H<Tz.card∧∀ z∈Tz,triEval Q z P=0
 have hsub:F ⊆ q.roots.toFinset:=by
  intro P hP
  rw[Multiset.mem_toFinset,Polynomial.mem_roots hq,Polynomial.IsRoot.def]
  obtain ⟨Tz,hmany,hvan⟩:=(Finset.mem_filter.mp hP).2
  exact triEval_all_z_of_many Q P H hH Tz hmany hvan z₀
 calc
  F.card≤ q.roots.toFinset.card:=Finset.card_le_card hsub
  _≤ q.roots.card:=Multiset.toFinset_card_le _
  _≤ q.natDegree:=Polynomial.card_roots' _
  _≤ Q.natDegree:=Polynomial.natDegree_map_le
  _≤ deg:=hdeg
theorem scalar_card_of_family_payment
  {u:I→K} {budget:ℕ} (hbudget:budget<Fintype.card K)
  (T:Finset (Polynomial K)) (U:Polynomial K→Finset K)
  (hsize: ∀ P∈T,budget<(U P).card)
  (P_map:K→Polynomial K) (hconst: ∀ P∈T,∀ z∈U P,P_map z=P)
  (Az:K→Finset I)
  (pay:FamilyPayment u (fun _=> 0) 1 (T.biUnion U) P_map Az budget):
  1048576*T.card≤ budget:=by
 classical
 obtain ⟨E,n,parts,cost,_,cov,tickets,total⟩:=pay
 choose Q deg height hQ hdeg hH hcap hHcost hDcost using fun i:Fin n=>
  ticket_scalar_bounds (tickets i)
 have hcoverT:T ⊆ Finset.univ.biUnion (fun i:Fin n=>
   T.filter fun P=> ∃ Tz:Finset K,height i<Tz.card∧∀ z∈Tz,triEval (Q i) z P=0):=by
  intro P hP
  have hex: ∃ i:Fin n,height i<(U P ∩ parts i).card:=by
   by_contra hno
   push Not at hno
   have hsubU:U P ⊆ (U P ∩ E) ∪ Finset.univ.biUnion (fun i:Fin n=> U P ∩ parts i):=by
    intro z hz
    have hzS:z∈T.biUnion U:=Finset.mem_biUnion.mpr ⟨P,hP,hz⟩
    rcases Finset.mem_union.mp (cov hzS) with hE | hparts
    ·exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz,hE⟩)
    ·obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hparts
     exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_inter.mpr ⟨hz,hi⟩⟩)
   have hcardU:(U P).card≤ budget:=by
    calc
     (U P).card
      ≤ ((U P ∩ E) ∪ Finset.univ.biUnion (fun i:Fin n=> U P ∩ parts i)).card:=
       Finset.card_le_card hsubU
     _≤(U P ∩ E).card+(Finset.univ.biUnion (fun i:Fin n=> U P ∩ parts i)).card:=
       Finset.card_union_le _ _
     _≤ E.card + ∑ i:Fin n,(U P ∩ parts i).card:=
       Nat.add_le_add (Finset.card_le_card Finset.inter_subset_right) Finset.card_biUnion_le
     _≤ E.card + ∑ i:Fin n,height i:=
       Nat.add_le_add_left (Finset.sum_le_sum fun i _=> hno i) _
     _≤ E.card + ∑ i:Fin n,cost i:=
       Nat.add_le_add_left (Finset.sum_le_sum fun i _=> hHcost i) _
     _≤ budget:=total
   exact (not_le_of_gt (hsize P hP)) hcardU
  obtain ⟨i,hi⟩:=hex
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hP,U P ∩ parts i,hi, ?_⟩⟩
  intro z hz
  rw[← hconst P hP z (Finset.mem_inter.mp hz).1]
  exact hcap i z (Finset.mem_inter.mp hz).2
 have hTcard:T.card ≤ ∑ i:Fin n,deg i:=by
  calc
   T.card
    ≤ (Finset.univ.biUnion (fun i:Fin n=>
      T.filter fun P=> ∃ Tz:Finset K,height i<Tz.card∧∀ z∈Tz,triEval (Q i) z P=0)).card:=
     Finset.card_le_card hcoverT
   _ ≤ ∑ i:Fin n,(T.filter fun P=> ∃ Tz:Finset K,height i<Tz.card∧∀ z∈Tz,triEval (Q i) z P=0).card:=
     Finset.card_biUnion_le
   _ ≤ ∑ i:Fin n,deg i:=by
     apply Finset.sum_le_sum;intro i _
     have hHi:height i<Fintype.card K:=by
      have hci:cost i≤ budget:=by
       have h1:cost i ≤ ∑ j:Fin n,cost j:=
        Finset.single_le_sum (fun _ _=> Nat.zero_le _) (Finset.mem_univ i)
       omega
      exact (hHcost i).trans_lt (hci.trans_lt hbudget)
     exact scalar_card_of_single_Q (Q i) (deg i) (height i) (hQ i) (hdeg i) (hH i) hHi T
 calc
  1048576*T.card
   ≤ 1048576 * ∑ i:Fin n,deg i:=Nat.mul_le_mul_left _ hTcard
  _ = ∑ i:Fin n,1048576*deg i:=Finset.mul_sum _ _ _
  _ ≤ ∑ i:Fin n,cost i:=Finset.sum_le_sum fun i _=> hDcost i
  _≤ budget:=by omega
theorem exists_disjoint_blocks {α:Type*} [DecidableEq α] [Nonempty α]
  (T:Finset α) (M:ℕ) (hroom:T.card*M≤ Fintype.card K):
  ∃ (B:α→Finset K) (inv:K→α),
   (∀ x∈T,(B x).card=M) ∧
   (∀ x∈T,∀ z∈B x,inv z=x):=by
 classical
 let eT: ↥T ≃ Fin T.card:=Fintype.equivFinOfCardEq (Fintype.card_coe T)
 let eK:K ≃ Fin (Fintype.card K):=Fintype.equivFin K
 let idx (x:α):ℕ:=if h:x∈T then (eT ⟨x,h⟩).val else 0
 have hlt (x:α) (hx:x∈T) (j:Fin M):idx x*M+j.val<Fintype.card K:=by
  have hi:idx x<T.card:=by simp only[idx,dite_eq_left hx];exact (eT ⟨x,hx⟩).isLt
  have h1:idx x*M+j.val<(idx x+1)*M:=by
   rw[Nat.add_mul,one_mul];exact Nat.add_lt_add_left j.isLt _
  have h2:(idx x+1)*M≤ T.card*M:=Nat.mul_le_mul_right M hi
  exact h1.trans_le (h2.trans hroom)
 let B (x:α):Finset K:=
  if hx:x∈T then
   Finset.univ.image fun j:Fin M=> eK.symm ⟨idx x*M+j.val,hlt x hx j⟩
  else ∅
 have hBcard (x:α) (hx:x∈T):(B x).card=M:=by
  simp only[B,dite_eq_left hx]
  rw[Finset.card_image_of_injective]
  ·simp
  ·intro j1 j2 heq
   have h1:=eK.symm.injective heq
   have h2:idx x*M+j1.val=idx x*M+j2.val:=congrArg Fin.val h1
   exact Fin.ext (by omega)
 by_cases hTne:T.Nonempty
 ·obtain ⟨x0,_⟩:=hTne
  let inv (z:K):α:=
   if h:(eK z).val/M<T.card then (eT.symm ⟨(eK z).val/M,h⟩).val else x0
  refine ⟨B,inv,hBcard, ?_⟩
  intro x hx z hz
  simp only[B,dite_eq_left hx,Finset.mem_image,Finset.mem_univ,true_and] at hz
  obtain ⟨j,rfl⟩:=hz
  have hdiv:(eK (eK.symm ⟨idx x*M+j.val,hlt x hx j⟩)).val/M=idx x:=by
   rw[eK.apply_symm_apply];dsimp only
   have hM:0<M:=Nat.pos_of_ne_zero (fun h0=> by rw[h0] at j;exact Fin.elim0 j)
   rw[Nat.mul_comm,Nat.mul_add_div hM,Nat.div_eq_of_lt j.isLt,add_zero]
  have hi:idx x<T.card:=by simp only[idx,dite_eq_left hx];exact (eT ⟨x,hx⟩).isLt
  simp only[inv,hdiv,dite_eq_left hi]
  have hidx:(⟨idx x,hi⟩:Fin T.card)=eT ⟨x,hx⟩:=by
   apply Fin.ext;simp only[idx,dite_eq_left hx]
  rw[hidx,eT.symm_apply_apply]
 ·have hem:T = ∅ :=Finset.not_nonempty_iff_eq_empty.mp hTne
  subst hem
  exact ⟨fun _=> ∅,fun _=> Classical.arbitrary _,fun _ h=> (Finset.notMem_empty _ h).elim,
   fun _ h=> (Finset.notMem_empty _ h).elim⟩
theorem card_le_of_degZ_zero_surplus_6410 (u:I→K)
  {d m s W_F cHiNum cHiDen δNum δDen:ℕ}
  (hchk:B6410PointSurplus.checkPrice d m s cHiNum cHiDen δNum δDen 1=true)
  (hd1:1≤ d) (hds:d≤ s) (hm:0 < m)
  (hcHiD:0<cHiDen) (hWF_lo:d*(wY-1)≤ W_F)
  (hWF_hi:(W_F:ℚ)/(wY:ℚ)≤(cHiNum:ℚ)/(cHiDen:ℚ))
  (f_coord:KerDIdx wY W_F d→K)
  (hirr:Irreducible (liftCRat (∑ e:KerDIdx wY W_F d,cC (Polynomial.C (f_coord e))*kerDBasisPoly e.1)))
  (hFdeg:(∑ e:KerDIdx wY W_F d,cC (Polynomial.C (f_coord e))*kerDBasisPoly e.1).natDegree=d)
  (hFwdeg:wdeg wY (∑ e:KerDIdx wY W_F d,cC (Polynomial.C (f_coord e))*kerDBasisPoly e.1)=W_F)
  (k:I→ℕ)
  (hk_exact: ∀ i:I,
   let Fi:= ∑ e:KerDIdx wY W_F d,locC (Polynomial.C (f_coord e)) *
    kerDLocalPoly (C (BinaryIRSProfile.domain i)) (C (u i)) e.1
   twOrdGE Fi (k i)∧(k i < m → ∃ p q,p+q=k i∧twCoeff Fi p q≠0))
  (hsurp:(0:ℚ)<B6410PointSurplus.vquotLbQ d m s ((W_F:ℚ)/(wY:ℚ)) -
   (∑ i:I,B6407IntFarkas.rankDiffQ d m s (k i))/(N:ℚ))
  (T:Finset (K[X]))
  (hT: ∀ P∈T,P.natDegree≤ wY∧A≤(fits u P).card ∧
   evalContact (∑ e:KerDIdx wY W_F d,cC (f_coord e)*kerDBasisPoly e.1) P=0):
  T.card≤1_500_000_000_000:=by
 classical
 let fc:KerDIdx wY W_F d→K[X]:=fun e=> Polynomial.C (f_coord e)
 let Fpoly:ContactPoly (Polynomial K):= ∑ e:KerDIdx wY W_F d,cC (fc e)*kerDBasisPoly e.1
 have hFne:Fpoly≠0:=fun h0=> hirr.ne_zero (by change liftCRat Fpoly=0;rw[h0,map_zero])
 have hf_wYZ:wYZ 0 Fpoly≤0:=by
  apply wYZ_sum_kerDBasisPoly_le (by decide:0<wY) fc
  intro e _;simp[fc]
 let W:ℕ:=2*A*m-1
 have hN:Fintype.card I=N:=BinaryIRSProfile.card_index
 have hwYQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
 let k_cap:I→ℕ:=fun i=> min (k i) m
 have hrk_eq: ∀ i,B6407IntFarkas.rankDiffQ d m s (k_cap i) =
   B6407IntFarkas.rankDiffQ d m s (k i):=by
  intro i;unfold B6407IntFarkas.rankDiffQ k_cap
  rw[show m-min (k i) m=m-k i by omega]
 have hsurp_cap:(0:ℚ)<B6410PointSurplus.vquotLbQ d m s ((W_F:ℚ)/(wY:ℚ)) -
   (∑ i:I,B6407IntFarkas.rankDiffQ d m s (k_cap i))/(N:ℚ):=by
  simpa only [hrk_eq] using hsurp
 have hexact:=B6410PointSurplus.vquotLbQ_le_exact_any d m s W_F hm
  (c:=(W_F:ℚ)/wY) (by rw[div_mul_cancel₀ _ hwYQ.ne'])
 have hposN:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by
  have:(0:ℚ)<(m:ℚ):=by exact_mod_cast hm
  have:(0:ℚ)<(N:ℚ):=by decide
  positivity
 have hdiff_pos:(∑ i:I,B6407IntFarkas.rankDiffQ d m s (k_cap i))/(N:ℚ) <
   ((varsKerDExact wY W s-varsKerDExact wY (W-W_F) (s-d):ℕ):ℚ)/((N:ℚ)*m*m):=
  lt_of_lt_of_le (by linarith only[hsurp_cap]) hexact
 have hsum_lt:(∑ i:I,((rankKerD m s-rankKerD (m-k_cap i) (s-d):ℕ):ℚ)) <
   ((varsKerDExact wY W s-varsKerDExact wY (W-W_F) (s-d):ℕ):ℚ):=by
  have hmul:=mul_lt_mul_of_pos_right hdiff_pos hposN
  have h1:(∑ i:I,B6407IntFarkas.rankDiffQ d m s (k_cap i))/(N:ℚ)*((N:ℚ)*m*m) =
    ∑ i:I,((rankKerD m s-rankKerD (m-k_cap i) (s-d):ℕ):ℚ):=by
   unfold B6407IntFarkas.rankDiffQ
   have hmne:(m:ℚ)≠0:=by exact_mod_cast hm.ne'
   have hNne:(N:ℚ)≠0:=by decide
   have hm2:(m:ℚ)*(m:ℚ)≠0:=mul_ne_zero hmne hmne
   rw[div_mul_eq_mul_div,Finset.sum_mul]
   calc
    (∑ i:I,((rankKerD m s-rankKerD (m-k_cap i) (s-d):ℕ):ℚ)/((m:ℚ)*m)*((N:ℚ)*m*m))/(N:ℚ)
     = (∑ i:I,((rankKerD m s-rankKerD (m-k_cap i) (s-d):ℕ):ℚ)*(N:ℚ))/(N:ℚ):=
      congrArg (fun x:ℚ=> x/(N:ℚ)) (Finset.sum_congr rfl fun i _=> by
       rw[show (N:ℚ)*(m:ℚ)*(m:ℚ)=((m:ℚ)*(m:ℚ))*(N:ℚ) by ring,
        ← mul_assoc,div_mul_cancel₀ _ hm2])
    _=_:=by rw[← Finset.sum_mul,mul_div_cancel_right₀ _ hNne]
  rw[h1,div_mul_cancel₀ _ hposN.ne'] at hmul
  exact hmul
 have hsum_nat:(∑ i:I,(rankKerD m s-rankKerD (m-k_cap i) (s-d))) <
   varsKerDExact wY W s-varsKerDExact wY (W-W_F) (s-d):=by
  rw[← Nat.cast_sum] at hsum_lt
  exact_mod_cast hsum_lt
 have hrk_le (i:I):rankKerD (m-k_cap i) (s-d)≤ rankKerD m s:=
  (rankKerD_mono_left (s-d) (Nat.sub_le m (k_cap i))).trans (rankKerD_mono_right m (Nat.sub_le s d))
 have hsurp_int:Fintype.card I*rankKerD m s*(0+1)+0*(varsKerDExact wY W s-varsKerDExact wY (W-W_F) (s-d))*(W/wY) <
   (varsKerDExact wY W s-varsKerDExact wY (W-W_F) (s-d))*(0+1) +
    (∑ i:I,rankKerD (m-k_cap i) (s-d))*(0-0+1):=by
  have hsplit:(∑ i:I,(rankKerD m s-rankKerD (m-k_cap i) (s-d))) +
    (∑ i:I,rankKerD (m-k_cap i) (s-d))=Fintype.card I*rankKerD m s:=by
   rw[← Finset.sum_add_distrib]
   calc
    ∑ i:I,((rankKerD m s-rankKerD (m-k_cap i) (s-d))+rankKerD (m-k_cap i) (s-d))
     = ∑ _i:I,rankKerD m s:=Finset.sum_congr rfl fun i _=> Nat.sub_add_cancel (hrk_le i)
    _=Fintype.card I*rankKerD m s:=by simp
  omega
 have hk_cap_ex: ∀ i:I,
   let Fi:= ∑ e:KerDIdx wY W_F d,locC (fc e)*kerDLocalPoly (C (BinaryIRSProfile.domain i)) (C (u i)) e.1
   k_cap i≤ m∧(k_cap i < m→twOrdGE Fi (k_cap i)∧∃ p q,p+q=k_cap i∧twCoeff Fi p q≠0):=by
  intro i;dsimp only[k_cap]
  refine ⟨Nat.min_le_right _ _,fun hlt=> ?_⟩
  have hkm:k i < m:=by omega
  rw[Nat.min_eq_left hkm.le]
  exact ⟨(hk_exact i).1,(hk_exact i).2 hkm⟩
 obtain ⟨G,hGne,_,hGdeg,hGwdeg,_,hGZ,hndvd,hGvan,_,_,_,_⟩:=
  B6401QuotBridge.exists_quotient_contact_interpolant_wtd_any BinaryIRSProfile.domain (fun i=> C (u i))
   (dy:=0) (D_ZF:=0) (D_Z':=0) (by norm_num[wY]) hds le_rfl (by simp)
   (fun _=> by simp) fc hf_wYZ hFne hFdeg hFwdeg k_cap hk_cap_ex hsurp_int
 let Φ:BiPoly (Polynomial K):=Polynomial.resultant Fpoly G d s
 have hΦne:Φ≠0:=resultant_ne_zero_of_not_dvd Fpoly G d s hirr hFdeg hd1 hGdeg hGne hndvd
 have hWF_cHi:W_F≤ B6407IntFarkas.ceilDivNat (cHiNum*wY) cHiDen:=by
  have hmulQ:(W_F:ℚ)*(cHiDen:ℚ)≤(cHiNum:ℚ)*(wY:ℚ):=by
   have hdpos:(0:ℚ)<(cHiDen:ℚ):=by exact_mod_cast hcHiD
   exact (div_le_div_iff₀ hwYQ hdpos).mp hWF_hi
  have hmul:W_F*cHiDen≤ cHiNum*wY:=by exact_mod_cast hmulQ
  unfold B6407IntFarkas.ceilDivNat
  exact (Nat.le_div_iff_mul_le hcHiD).mpr (by omega)
 have hWΦ:P64Caps.Weighted.weightedSupportDegree Φ wY ≤
   d*W+s*(B6407IntFarkas.ceilDivNat (cHiNum*wY) cHiDen-d*(wY-1)):=
  (weightedSupportDegree_resultant_le Fpoly G wY W_F W d s hFwdeg.le hGwdeg hWF_lo).trans
   (Nat.add_le_add_left (Nat.mul_le_mul_left s (Nat.sub_le_sub_right hWF_cHi _)) _)
 have hB:Φ.natDegree≤ B6410PointSurplus.resultantDegree d m s cHiNum cHiDen:=by
  unfold B6410PointSurplus.resultantDegree B6410PointSurplus.interpolationWeight
  exact (natDegree_le_weightedSupportDegree_div Φ wY (by norm_num[wY])).trans (Nat.div_le_div_right hWΦ)
 have hHZ: ∀ j a,((Φ.coeff j).coeff a).natDegree≤0:=fun j a=> by
  have h:=degZ_resultant_le Fpoly G d s 0 0 (natDegree_Z_le_of_wYZ hf_wYZ) hGZ j a
  omega
 have hdeg_cap:B6410PointSurplus.resultantDegree d m s cHiNum cHiDen≤1_500_000_000_000:=by
  exact (B6410PointSurplus.checkPrice_sound67 hchk).2
 have hroom:(∅ :Finset K).card+0<Fintype.card K:=by
  rw[Finset.card_empty,BF64.card_ext3];norm_num
 have hvan: ∀ z ∉ (∅ :Finset K),∀ P∈T,triEval Φ z P=0:=by
  intro z _ P hP
  have hFP:evalContact (evalZContact Fpoly z) P=0:=by
   have heq:evalZContact Fpoly z = ∑ e:KerDIdx wY W_F d,cC (f_coord e)*kerDBasisPoly e.1:=by
    simpa [Fpoly,fc] using B6401PointSurplus.evalZContact_sum_kerD fc z
   rw[heq];exact (hT P hP).2.2
  have hGz:evalContact (evalZContact G z) P=0:=by
   refine hGvan A (by unfold W A;have h1:1≤2*1477460*m:=Nat.le_trans (by decide) (Nat.mul_le_mul_left _ hm);omega)
    z P (hT P hP).1 (fits u P) (hT P hP).2.1 (fun i hi=> by simpa [fits] using (Finset.mem_filter.mp hi).2) hFP
  exact triEval_resultant_eq_zero Fpoly G d s hFdeg.le hGdeg (by omega) z P hFP hGz
 exact (B6402ScalarEquation.count Φ hΦne 0 hHZ ∅ hroom T hvan).trans (hB.trans hdeg_cap)
end ProximityPrize.SubmissionBinaryLower.B6410ScalarListHelpers
namespace ProximityPrize.SubmissionBinaryLower.B6412ScalarAlphabet
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A linePow eval_linePow arklibBoundPowQ)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ
 PjZ CjZ BjZ degZ_PjZ_le degZ_CjZ_le degZ_BjZ_le
 degZ_prod_poly_le degZ_mul_poly_le card_evalZ_poly_eq_zero_le
 makeEscapeUZ makeEscapeUZ_ne_zero makeEscapeUZ_natDegree_le makeEscapeUZ_degZ_le triEval_makeEscapeUZ)
open B6407HardScalarResidual (fits)
open BCHKSSubstitutionVanish
open B6407LabelFibre
open B6407GradedTailBox (InBox)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem scalar_mixed_le_five {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀):
  mixed 1 f.F≤5:=by
 have zero:wYZ 0 f.F=0:=by rw[lift];exact B6402ScalarLift.constant_height F₀
 have coeff: ∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree≤0:=
  natDegree_Z_le_of_wYZ zero.le
 rw[mixed_le_iff]
 intro k j i hne
 have hkj:f.F.coeff k≠0:=fun h0=> hne (by simp[h0])
 have hk:k≤1:=(Polynomial.le_natDegree_of_ne_zero hkj).trans f.slope.le
 have hja:(f.F.coeff k).coeff j≠0:=fun h0=> hne (by simp[h0])
 have hj:j≤5:=(Polynomial.le_natDegree_of_ne_zero hja).trans (f.degree k)
 have hdeg0:=coeff k j i
 have h4:k=1→j≤4:=by
  intro hk1;subst hk1
  exact (Polynomial.le_natDegree_of_ne_zero hja).trans f.quartic.le
 rcases (show k=0∨k=1 by omega) with rfl | rfl
 ·omega
 ·have:=h4 rfl;omega
theorem scalar_wYZ_le_192 {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀):
  wYZ 1 f.F≤192:=by
 have h5:=scalar_mixed_le_five f lift
 rw[wYZ_le_iff]
 intro k j i hne
 have h:=(mixed_le_iff 1 5 f.F).mp h5 k j i hne
 omega
theorem grouped_alphabet_scalar_6412 {u:I→K} {F₀:ContactPoly K}
  (f:Model u (fun _=> 0) 1) (lift:f.F=cLiftZ F₀)
  (big:511200≤ B6410GroupedAlphabet.twiceCharge f)
  (S:Finset (K[X])) (deg: ∀ P∈S,P.natDegree≤ wY)
  (many: ∀ P∈S,1477460≤(fits u P).card)
  (roots: ∀ P∈S,evalContact F₀ P=0):
  S.card≤31942:=by
 classical
 have Hcap:mixed 1 f.F≤120*1:=(scalar_mixed_le_five f lift).trans (by decide)
 obtain ⟨E,F,B,half,sE,sF,sB,cF,charge⟩:=
  B6410GroupedAlphabet.select (B6407LabelAlphabet.exceptions f) (B6407BetaMarked.finiteOnes f)
   (B6407LabelAlphabet.forced f) big
 have two (i:I) (hi:i∈E):f.k i=2:=(Finset.mem_filter.mp (sE hi)).2.1
 have eex (i:I) (hi:i∈E):exceptional f i:=(Finset.mem_filter.mp (sE hi)).2.2
 have one (i:I) (hi:i∈F):f.k i=1∧exceptional f i:=by
  have p:=sF hi
  change i∈Finset.univ.filter (fun j=> f.k j=1∧exceptional f j) at p
  exact (Finset.mem_filter.mp p).2
 have three_mem (i:I) (hi:i∈B):f.k i=3:=(Finset.mem_filter.mp (sB hi)).2
 have bex (i:I) (hi:i∈B):exceptional f i:=order_three_exceptional f i (three_mem i hi)
 have ef:Disjoint E F:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(2:ℕ)≠1) ((two i e).symm.trans (one i h).1)
 have eb:Disjoint E B:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(2:ℕ)≠3) ((two i e).symm.trans (three_mem i h))
 have fb:Disjoint F B:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(1:ℕ)≠3) ((one i e).1.symm.trans (three_mem i h))
 let tails:=E ∪ F
 have tex (i:I) (hi:i∈tails):exceptional f i:=
  (Finset.mem_union.mp hi).elim (eex i) (fun h=> (one i h).2)
 choose tail tdegree tlead tform twitness using fun i:tails=> ordinate_alternative f i.1 (tex i.1 i.2)
 let Tfun (i:I):Polynomial K[X]:=if h:i∈tails then tail ⟨i,h⟩ else 1
 have lookup (i:I) (h:i∈tails):Tfun i=tail ⟨i,h⟩:=dite_eq_left h
 have tn (i:I) (hi:i∈tails):Tfun i≠0:=by
  rw[lookup i hi];apply Polynomial.leadingCoeff_ne_zero.mp
  rw[tlead ⟨i,hi⟩];exact leading_ne f i (tex i hi)
 have tb (i:I) (hi:i∈tails):InBox (Tfun i) (B6410GroupedAlphabet.degreeCap E i) (120*1):=by
  rw[lookup i hi]
  refine ⟨?_,tail_seed_cap f i Hcap (tex i hi) _ (tform ⟨i,hi⟩)⟩
  by_cases e:i∈E
  ·simpa [B6410GroupedAlphabet.degreeCap,e,two i e] using tdegree ⟨i,hi⟩
  ·have ff:i∈F:=(Finset.mem_union.mp hi).resolve_left e
   simpa [B6410GroupedAlphabet.degreeCap,e,(one i ff).1] using tdegree ⟨i,hi⟩
 have seedRoom:1*B6410GroupedAlphabet.dG≤ B6410GroupedAlphabet.seedG 1:=by decide
 have width (i:I) (_:i∈tails):B6410GroupedAlphabet.degreeCap E i*B6410GroupedAlphabet.tailDepth E i≤ B6410GroupedAlphabet.dG:=by
  unfold B6410GroupedAlphabet.degreeCap B6410GroupedAlphabet.tailDepth;split_ifs<;>decide
 have heightRoom (i:I) (_:i∈tails):120*1*B6410GroupedAlphabet.tailDepth E i≤ B6410GroupedAlphabet.seedG 1:=by
  unfold B6410GroupedAlphabet.tailDepth;split_ifs<;>decide +kernel
 have fee:=B6410GroupedAlphabet.dimension BinaryLargeGap.index_card 1 (Or.inl rfl) E F B ef eb fb half cF charge
 obtain ⟨G,Gn,Gd,Gz,Gspace,_,Gord,Gjet⟩:=
  B6407GroupedTail.interpolate BinaryIRSProfile.domain (linePow u (fun _=> 0) 1)
   (B6407HybridP64.linePow_natDegree_le _ _ _) (B6410GroupedAlphabet.primary E F B) tails Tfun
   (B6410GroupedAlphabet.degreeCap E) (B6410GroupedAlphabet.tailDepth E) tn tb
   (by decide:1048575*B6410GroupedAlphabet.dG≤ B6410GroupedAlphabet.WG) seedRoom width heightRoom fee
 let sites:=tails ∪ B
 let Ebad:=sites.biUnion fun i=> (leading f i).roots.toFinset
 have hEbad:Ebad.card≤511200*(120*1):=by
  calc
   Ebad.card
    ≤ ∑ i∈sites,(leading f i).roots.toFinset.card:=Finset.card_biUnion_le
   _ ≤ ∑ _i∈sites,(120*1):=by
     apply Finset.sum_le_sum;intro i hi
     exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (leading_seed_cap f Hcap i))
   _=sites.card*(120*1):=by simp
   _≤511200*(120*1):=Nat.mul_le_mul_right _
     ((Finset.card_union_le tails B).trans ((Nat.add_le_add_right (Finset.card_union_le E F) _).trans
      (by rcases charge with h | ⟨he,hh,hb⟩<;>omega)))
 have hroom:Ebad.card+B6410GroupedAlphabet.seedG 1<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact (Nat.add_le_add_right hEbad _).trans_lt (by norm_num)
 have tailLoad:1600*255600≤(∑ i∈tails,B6410GroupedAlphabet.tailDepth E i)+4800*B.card:=by
  change 1600*255600≤(∑ i∈E ∪ F,B6410GroupedAlphabet.tailDepth E i)+4800*B.card
  rw[Finset.sum_union ef]
  have ee:(∑ i∈E,B6410GroupedAlphabet.tailDepth E i)=1600*E.card:=by
   rw[show 1600*E.card = ∑ _i∈E,1600 by simp[nsmul_eq_mul,Nat.mul_comm]]
   exact Finset.sum_congr rfl fun i h=> by simp[B6410GroupedAlphabet.tailDepth,h]
  have ff:(∑ i∈F,B6410GroupedAlphabet.tailDepth E i)=800*F.card:=by
   rw[show 800*F.card = ∑ _i∈F,800 by simp[nsmul_eq_mul,Nat.mul_comm]]
   apply Finset.sum_congr rfl;intro i hi
   have n:i ∉ E:=fun h=> Finset.disjoint_left.mp ef h hi
   simp[B6410GroupedAlphabet.tailDepth,n]
  rw[ee,ff]
  rcases charge with h | ⟨he,hh,hb⟩<;>omega
 have hvan: ∀ z ∉ Ebad,∀ P∈S,triEval G z P=0:=by
  intro z hz P hP
  have safe (i:I) (hi:i∈sites):(leading f i).eval z≠0:=by
   intro h0
   have hex:exceptional f i:=(Finset.mem_union.mp hi).elim (tex i) (bex i)
   exact hz (Finset.mem_biUnion.mpr ⟨i,hi,
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (leading_ne f i hex)).mpr h0)⟩)
  have vanz:evalContact (evalZContact f.F z) P=0:=by
   rw[lift,evalZContact_cLiftZ];exact roots P hP
  have on (i:I) (hi:i∈fits u P):
    P.eval (BinaryIRSProfile.domain i)=(linePow u (fun _=> 0) 1 i).eval z:=by
   rw[eval_linePow];simpa using (Finset.mem_filter.mp hi).2
  have bfit:B ⊆ fits u P:=by
   intro i hi
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
   simpa using order_three_fits f i (three_mem i hi) z (safe i (Finset.mem_union_right _ hi)) P vanz
  have miss (i:I) (hi:i∈tails) (no:i ∉ fits u P):
    ((Tfun i).map (evalRingHom z)).eval (P.eval (BinaryIRSProfile.domain i)-(linePow u (fun _=> 0) 1 i).eval z)=0:=by
   rw[lookup i hi,eval_linePow]
   rcases (twitness ⟨i,hi⟩ z (safe i (Finset.mem_union_left _ hi))).2 P vanz with matchFit | bad
   ·exact False.elim (no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using matchFit⟩))
   ·exact bad
  have load:B6410GroupedAlphabet.WG<B6410GroupedAlphabet.mG*(fits u P).card +
    (∑ i∈tails,B6410GroupedAlphabet.tailDepth E i)+4800*B.card:=by
   rw[add_assoc]
   exact (by decide:B6410GroupedAlphabet.WG<B6410GroupedAlphabet.mG*1477460+1600*255600).trans_le
    (Nat.add_le_add (Nat.mul_le_mul_left B6410GroupedAlphabet.mG (many P hP)) tailLoad)
  exact B6407GroupedTail.capture BinaryIRSProfile.domain (linePow u (fun _=> 0) 1) G z P
   B6410GroupedAlphabet.mG 4800 B6410GroupedAlphabet.WG (fits u P) tails B bfit Tfun
   (B6410GroupedAlphabet.tailDepth E) on Gord Gjet miss (Gspace z P (deg P hP)) load
 exact ((B6402ScalarEquation.count G Gn (B6410GroupedAlphabet.seedG 1) Gz Ebad hroom S hvan).trans Gd).trans (by decide)
end ProximityPrize.SubmissionBinaryLower.B6412ScalarAlphabet
section
/-! The constant-family scalar escape and seed-block arguments from the 64.19
scalar-list proof,using the 64.30 gate and representative interfaces. -/
namespace ProximityPrize.SubmissionBinaryLower.B6410ScalarListHelpers
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A linePow eval_linePow arklibBoundPowQ)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ
 PjZ CjZ BjZ degZ_PjZ_le degZ_CjZ_le degZ_BjZ_le
 degZ_prod_poly_le degZ_mul_poly_le card_evalZ_poly_eq_zero_le
 makeEscapeUZ makeEscapeUZ_ne_zero makeEscapeUZ_natDegree_le makeEscapeUZ_degZ_le triEval_makeEscapeUZ)
open B6407HardScalarResidual (fits)
open B6407NativeLabelAssembly
open B6407Table4Common
open B6407TerminalResultant (planeMap planeValue)
open BCHKSSubstitutionVanish B6407TangentInterpolation
open B6407LabelFibre
open B6407GradedTailBox (InBox)
open B6412ScalarAlphabet (scalar_mixed_le_five scalar_wYZ_le_192)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private lemma syzygy_prop_of_minor_ne_zero' {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  {P1 C1 B1 P2 C2 B2 p1 c1 b1 p2 c2 b2:R}
  (h11:p1*P1+c1*C1+b1*B1=0) (h12:p1*P2+c1*C2+b1*B2=0)
  (h21:p2*P1+c2*C1+b2*B1=0) (h22:p2*P2+c2*C2+b2*B2=0)
  (hΔ:C1*B2+C2*B1≠0):
  p1*c2=p2*c1∧p1*b2=p2*b1:=by
 have h2:(2:R)=0:=CharTwo.two_eq_zero
 have hc1:c1*(C1*B2+C2*B1)=p1*(P1*B2+P2*B1):=by
  linear_combination B2*h11+B1*h12-(p1*(P1*B2+P2*B1)+b1*B1*B2)*h2
 have hc2:c2*(C1*B2+C2*B1)=p2*(P1*B2+P2*B1):=by
  linear_combination B2*h21+B1*h22-(p2*(P1*B2+P2*B1)+b2*B1*B2)*h2
 have hb1:b1*(C1*B2+C2*B1)=p1*(P1*C2+P2*C1):=by
  linear_combination C2*h11+C1*h12-(p1*(P1*C2+P2*C1)+c1*C1*C2)*h2
 have hb2:b2*(C1*B2+C2*B1)=p2*(P1*C2+P2*C1):=by
  linear_combination C2*h21+C1*h22-(p2*(P1*C2+P2*C1)+c2*C1*C2)*h2
 constructor
 ·apply mul_right_cancel₀ hΔ
  calc
   p1*c2*(C1*B2+C2*B1)=p1*(c2*(C1*B2+C2*B1)):=by ring
   _=p1*(p2*(P1*B2+P2*B1)):=by rw[hc2]
   _=p2*(p1*(P1*B2+P2*B1)):=by ring
   _=p2*(c1*(C1*B2+C2*B1)):=by rw[← hc1]
   _=p2*c1*(C1*B2+C2*B1):=by ring
 ·apply mul_right_cancel₀ hΔ
  calc
   p1*b2*(C1*B2+C2*B1)=p1*(b2*(C1*B2+C2*B1)):=by ring
   _=p1*(p2*(P1*C2+P2*C1)):=by rw[hb2]
   _=p2*(p1*(P1*C2+P2*C1)):=by ring
   _=p2*(b1*(C1*B2+C2*B1)):=by rw[← hb1]
   _=p2*b1*(C1*B2+C2*B1):=by ring
private lemma char2_det3_cofactor_syzygy' {R:Type*} [CommRing R] [CharP R 2]
  (P0 P1 P2 C0 C1 C2 B0 B1 B2:R)
  (hdet:P0*C1*B2+C0*B1*P2+B0*P1*C2+P2*C1*B0+C2*B1*P0+B2*P1*C0=0):
  let P:Fin 3→R:= ![P0,P1,P2]
  let C:Fin 3→R:= ![C0,C1,C2]
  let B:Fin 3→R:= ![B0,B1,B2]
  ∀ r1 r2 j:Fin 3,
   (C r1*B r2+C r2*B r1)*P j +
   (P r1*B r2+P r2*B r1)*C j +
   (P r1*C r2+P r2*C r1)*B j=0:=by
 have h2:(2:R)=0:=CharTwo.two_eq_zero
 intro P C B r1 r2 j
 by_cases h12:r1=r2
 ·subst h12;simp only[CharTwo.add_self_eq_zero,zero_mul]
 ·by_cases hj1:j=r1
  ·rw[hj1];linear_combination (P r1*C r1*B r2+P r1*C r2*B r1+P r2*C r1*B r1)*h2
  ·by_cases hj2:j=r2
   ·rw[hj2];linear_combination (P r2*C r1*B r2+P r2*C r2*B r1+P r1*C r2*B r2)*h2
   ·fin_cases r1<;>fin_cases r2<;>fin_cases j <;>
     try (exfalso;first | exact h12 rfl | exact hj1 rfl | exact hj2 rfl)
    all_goals (dsimp[P,C,B];linear_combination hdet)
private lemma char2_det3_eq_sum' {R:Type*} [CommRing R] [CharP R 2] (M:Matrix (Fin 3) (Fin 3) R):
  M.det =
   M 0 0*M 1 1*M 2 2+M 0 1*M 1 2*M 2 0+M 0 2*M 1 0*M 2 1 +
   M 2 0*M 1 1*M 0 2+M 2 1*M 1 2*M 0 0+M 2 2*M 1 0*M 0 1:=by
 rw[Matrix.det_fin_three]
 have h2:(2:R)=0:=CharTwo.two_eq_zero
 linear_combination -(M 0 0*M 1 2*M 2 1+M 0 1*M 1 0*M 2 2+M 0 2*M 1 1*M 2 0)*h2
private theorem native_minor_exists' (D:KerD45Data)
  (load:2*D.W_F-6*wY+2 < ∑ i∈D.Az,2*D.k i):
  ∃ j:Fin 3,D.Cj j*D.Bj 2+D.Cj 2*D.Bj j≠0:=by
 by_contra! h
 have h2ne:D.Bj 2≠0∨D.Cj 2≠0:=by
  by_contra! hall;apply D.g2_ne_zero;unfold KerD45Data.gj
  rw[hall.1,hall.2,Polynomial.zero_comp,mul_zero,add_zero]
 let g:=EuclideanDomain.gcd (D.Bj 2) (D.Cj 2)
 have hg_ne:g≠0:=fun hz=> h2ne.elim (fun x=> x (EuclideanDomain.gcd_eq_zero_iff.mp hz).1)
  (fun x=> x (EuclideanDomain.gcd_eq_zero_iff.mp hz).2)
 obtain ⟨c,hc⟩:=EuclideanDomain.gcd_dvd_left (D.Bj 2) (D.Cj 2)
 obtain ⟨b,hb⟩:=EuclideanDomain.gcd_dvd_right (D.Bj 2) (D.Cj 2)
 have ne:c≠0∨b≠0:=by
  rcases h2ne with hB | hC
  ·left;intro z;exact hB (by rw[hc,z,mul_zero])
  ·right;intro z;exact hC (by rw[hb,z,mul_zero])
 have cop: ∀ d:K[X],d∣c→d∣b→IsUnit d:=by
  intro d dc db
  have d1:g*d∣D.Bj 2:=by rw[hc];exact mul_dvd_mul_left g dc
  have d2:g*d∣D.Cj 2:=by rw[hb];exact mul_dvd_mul_left g db
  obtain ⟨v,hv⟩:=EuclideanDomain.dvd_gcd d1 d2
  exact isUnit_iff_exists_inv.mpr ⟨v,mul_left_cancel₀ hg_ne (by
   calc
    g*(d*v)=g*d*v:=by ring
    _=g:=hv.symm
    _=g*1:=(mul_one g).symm)⟩
 have syz: ∀ j:Fin 3,c*D.Cj j+b*D.Bj j=0:=by
  intro j;apply mul_left_cancel₀ hg_ne;rw[mul_zero]
  calc
   _=(g*c)*D.Cj j+(g*b)*D.Bj j:=by ring
   _=D.Cj j*D.Bj 2+D.Cj 2*D.Bj j:=by rw[← hc,← hb];ring
   _=0:=h j
 exact B6407QuarticPencil.zero_first_impossible D load ne cop syz
private theorem escape_equation_of_large {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902) (upper:f.WF<5872020)
  (S:Finset K) (hSbig:5706<S.card) (P:K→K[X]) (Az:K→Finset I)
  (d: ∀ z∈S,NativeAt f z (P z) (Az z))
  (detLoad:3*f.WF-8*wY+1<2*(∑ i:I,KerD45Data.detOrd (f.k i)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<75501):
  ∃ (Q:BiPoly (Polynomial K)) (E₀:Finset K),
   Q≠0∧Q.natDegree≤1∧(∀ j a,((Q.coeff j).coeff a).natDegree≤3804) ∧
   E₀.card≤3804 ∧
   ∀ z (hz:z∈S),z ∉ E₀→EscapeUZero (d z hz).D→triEval Q z (P z)=0:=by
 classical
 let MZ:Matrix (Fin 3) (Fin 3) (K[X][X]):=Matrix.of fun j c=>
  match c with
  | ⟨0,_⟩=> PjZ f.fc j
  | ⟨1,_⟩=> CjZ f.fc j
  | ⟨2,_⟩=> BjZ f.fc j
 have cc: ∀ e:KerDIdx wY f.WF 1,(f.fc e).natDegree≤1902:=by
  intro e
  by_cases nz:f.fc e=0
  ·simp[nz]
  have h:=coord_wYZ_le_of_wYZ_ne (by decide:0<wY) f.fc
   (show wYZ q (∑ e,cC (f.fc e)*kerDBasisPoly e.1)≤1902 by rw[← f.eq];exact seed) e nz
  omega
 have pmap (z:K) (hz:z∈S) (j:Fin 3):=map_PjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have cmap (z:K) (hz:z∈S) (j:Fin 3):=map_CjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have bmap (z:K) (hz:z∈S) (j:Fin 3):=map_BjZ f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have mmap (z:K) (hz:z∈S):MZ.det.map (evalRingHom z)=(d z hz).D.detM:=by
  rw[← Polynomial.coe_mapRingHom,RingHom.map_det (mapRingHom (evalRingHom z)) MZ]
  unfold KerD45Data.detM KerD45Data.coeffMat
  congr 1;apply Matrix.ext;intro i j
  fin_cases j
  ·exact pmap z hz i
  ·exact cmap z hz i
  ·exact bmap z hz i
 have allDet (z:K) (hz:z∈S):(d z hz).D.detM=0:=by
  apply B6407QuarticPencil.det_excess;rwa [(d z hz).weight,(d z hz).orders]
 have detZ:MZ.det=0:=by
  by_contra det
  have cap (a:ℕ):(MZ.det.coeff a).natDegree≤3*1902:=by
   rw[Matrix.det_apply,finsetSum_coeff]
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
   dsimp only[Function.comp_apply]
   have sm (v:ℤˣ) (p:K[X][X]):((v • p).coeff a).natDegree≤(p.coeff a).natDegree:=by
    rw[Units.smul_def];rcases Int.units_eq_one_or v with rfl | rfl<;>simp
   refine (sm _ _).trans ?_
   refine (degZ_prod_poly_le Finset.univ (fun i=> MZ (σ i) i) 1902 (fun i _ b=> ?_) a).trans (by simp)
   dsimp only[MZ,Matrix.of_apply]
   fin_cases i
   ·exact degZ_PjZ_le f.fc cc _ b
   ·exact degZ_CjZ_le f.fc cc _ b
   ·exact degZ_BjZ_le f.fc cc _ b
  have cnt:=card_evalZ_poly_eq_zero_le MZ.det det cap S
  have same:(S.filter fun z=> MZ.det.map (evalRingHom z)=0)=S:=by
   ext z;simp only[Finset.mem_filter,and_iff_left_iff_imp]
   intro hz;exact (mmap z hz).trans (allDet z hz)
  rw[same] at cnt;omega
 obtain ⟨z₀,hz₀⟩:=Finset.card_pos.mp (by omega:0<S.card)
 have rep:2*(d z₀ hz₀).D.W_F-6*wY+2 < ∑ i∈(d z₀ hz₀).D.Az,2*(d z₀ hz₀).D.k i:=by
  apply fit_load_of_low_gap
  ·rw[(d z₀ hz₀).weight];exact upper
  ·rw[(d z₀ hz₀).weight,(d z₀ hz₀).orders,(d z₀ hz₀).fitSet];exact gap z₀ hz₀
 obtain ⟨r₁,minor⟩:=native_minor_exists' (d z₀ hz₀).D rep
 let pZ:=CjZ f.fc r₁*BjZ f.fc 2+CjZ f.fc 2*BjZ f.fc r₁
 let cZ:=PjZ f.fc r₁*BjZ f.fc 2+PjZ f.fc 2*BjZ f.fc r₁
 let bZ:=PjZ f.fc r₁*CjZ f.fc 2+PjZ f.fc 2*CjZ f.fc r₁
 have map_p (z:K) (hz:z∈S):pZ.map (evalRingHom z) =
   (d z hz).D.Cj r₁*(d z hz).D.Bj 2+(d z hz).D.Cj 2*(d z hz).D.Bj r₁:=by
  simp only[pZ,Polynomial.map_add,Polynomial.map_mul,cmap z hz,bmap z hz]
 have pn:pZ≠0:=fun z=> by
  have e:=map_p z₀ hz₀;rw[z,Polynomial.map_zero] at e;exact minor e.symm
 have pb (i:ℕ):(pZ.coeff i).natDegree≤2*1902:=by
  unfold pZ;rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (degZ_mul_poly_le (degZ_CjZ_le f.fc cc r₁) (degZ_BjZ_le f.fc cc 2) i)
   (degZ_mul_poly_le (degZ_CjZ_le f.fc cc 2) (degZ_BjZ_le f.fc cc r₁) i))
 have cb (i:ℕ):(cZ.coeff i).natDegree≤2*1902:=by
  unfold cZ;rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (degZ_mul_poly_le (degZ_PjZ_le f.fc cc r₁) (degZ_BjZ_le f.fc cc 2) i)
   (degZ_mul_poly_le (degZ_PjZ_le f.fc cc 2) (degZ_BjZ_le f.fc cc r₁) i))
 have bb (i:ℕ):(bZ.coeff i).natDegree≤2*1902:=by
  unfold bZ;rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (degZ_mul_poly_le (degZ_PjZ_le f.fc cc r₁) (degZ_CjZ_le f.fc cc 2) i)
   (degZ_mul_poly_le (degZ_PjZ_le f.fc cc 2) (degZ_CjZ_le f.fc cc r₁) i))
 have syz (j:Fin 3):pZ*PjZ f.fc j+cZ*CjZ f.fc j+bZ*BjZ f.fc j=0:=by
  have sum:=char2_det3_eq_sum' MZ;rw[detZ] at sum
  have h:=char2_det3_cofactor_syzygy'
   (PjZ f.fc 0) (PjZ f.fc 1) (PjZ f.fc 2)
   (CjZ f.fc 0) (CjZ f.fc 1) (CjZ f.fc 2)
   (BjZ f.fc 0) (BjZ f.fc 1) (BjZ f.fc 2) (by simpa [MZ] using sum.symm) r₁ 2
  have pe (i:Fin 3):(![PjZ f.fc 0,PjZ f.fc 1,PjZ f.fc 2]:Fin 3→_) i=PjZ f.fc i:=by fin_cases i<;>rfl
  have ce (i:Fin 3):(![CjZ f.fc 0,CjZ f.fc 1,CjZ f.fc 2]:Fin 3→_) i=CjZ f.fc i:=by fin_cases i<;>rfl
  have be (i:Fin 3):(![BjZ f.fc 0,BjZ f.fc 1,BjZ f.fc 2]:Fin 3→_) i=BjZ f.fc i:=by fin_cases i<;>rfl
  simpa [pZ,cZ,bZ,pe,ce,be] using h j
 let Q:=makeEscapeUZ pZ cZ bZ
 let E₀:=S.filter fun z=> pZ.map (evalRingHom z)=0
 have ep:E₀.card≤3804:=card_evalZ_poly_eq_zero_le pZ pn pb S
 refine ⟨Q,E₀,makeEscapeUZ_ne_zero pn,makeEscapeUZ_natDegree_le pZ cZ bZ,
  makeEscapeUZ_degZ_le pb cb bb,ep, ?_⟩
 intro z hz out es
 obtain ⟨p,c,b,pne,_,s,zero⟩:=es
 have pzn:pZ.map (evalRingHom z)≠0:=fun h=> out (Finset.mem_filter.mpr ⟨hz,h⟩)
 change triEval (makeEscapeUZ pZ cZ bZ) z (P z)=0
 rw[triEval_makeEscapeUZ]
 have ms (j:Fin 3):pZ.map (evalRingHom z)*(d z hz).D.Pj j +
   cZ.map (evalRingHom z)*(d z hz).D.Cj j+bZ.map (evalRingHom z)*(d z hz).D.Bj j=0:=by
  have h:=congrArg (Polynomial.map (evalRingHom z)) (syz j)
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_zero,pmap z hz,cmap z hz,bmap z hz] using h
 have ⟨cp,bp⟩:=syzygy_prop_of_minor_ne_zero' (ms r₁) (ms 2) (s r₁) (s 2) (by rwa [map_p z hz] at pzn)
 have n:p.comp (X^2)≠0:=fun e=> pne ((comp_X_sq_eq_zero_iff _).mp e)
 apply mul_left_cancel₀ n;rw[mul_zero]
 have c2:(pZ.map (evalRingHom z)).comp (X^2)*c.comp (X^2) =
   p.comp (X^2)*(cZ.map (evalRingHom z)).comp (X^2):=by rw[← mul_comp,← mul_comp,cp]
 have b2:(pZ.map (evalRingHom z)).comp (X^2)*b.comp (X^2) =
   p.comp (X^2)*(bZ.map (evalRingHom z)).comp (X^2):=by rw[← mul_comp,← mul_comp,bp]
 have e:p.comp (X^2)*P z+b.comp (X^2)+X*c.comp (X^2)=0:=by
  rw[← (d z hz).message];exact zero
 linear_combination (pZ.map (evalRingHom z)).comp (X^2)*e-b2-X*c2
def LowFits6410 (u:I→K) (P:K[X]):Prop:=(fits u P).card<1483005
-- A supporting line for the number of ordered pairs. The two adjacent
-- integers give equality. Summing this bound keeps the diagonal correction.
private theorem integer_pair_support63 (m : ℕ) :
    4556 * m ≤ m * (m-1) + 2278 * 2279 := by
  rcases le_or_gt m 2278 with h | h
  · have hline := Nat.mul_le_mul_right (2279-m) h
    rw [Nat.mul_sub, Nat.mul_sub] at hline
    have hm : m * m ≤ 2278 * m := Nat.mul_le_mul_right m h
    have hswap : m * 2279 = 2279 * m := Nat.mul_comm _ _
    rw [Nat.mul_sub_one]
    omega
  · have hmul := Nat.mul_le_mul_right (m-2279) (show 2278 ≤ m by omega)
    rw [Nat.mul_sub, Nat.mul_sub] at hmul
    have hm : 2279 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
    have hswap : m * 2279 = 2279 * m := Nat.mul_comm _ _
    rw [Nat.mul_sub_one]
    omega
theorem high_list_johnson (u:I→K) (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree≤ wY) (many: ∀ P∈S,1483005≤(fits u P).card):
  S.card≤3221:=by
 classical
 -- Any larger set contains exactly 3222 words, so only one slope is needed.
 by_contra h
 obtain ⟨U, sub, size⟩ := Finset.exists_subset_card_eq (s:=S) (show 3222 ≤ S.card by omega)
 have degU : ∀ P∈U,P.natDegree≤ wY := fun P hP => deg P (sub hP)
 have manyU : ∀ P∈U,1483005≤(fits u P).card := fun P hP => many P (sub hP)
 clear h deg many sub S

 let m (i:I):ℕ:=(U.filter fun P=> P.eval (BinaryIRSProfile.domain i)=u i).card
 have hsum_m: ∑ i:I,m i = ∑ P∈U,(fits u P).card:=by
  simp only[m,fits,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw[Finset.sum_comm]
 have hT_ge:1483005*U.card ≤ ∑ i:I,m i:=by
  rw[hsum_m]
  calc
   1483005*U.card = ∑ _P∈U,1483005:=by simp[Nat.mul_comm]
   _ ≤ ∑ P∈U,(fits u P).card:=Finset.sum_le_sum manyU
 have hpair_each (P Q:K[X]) (hP:P∈U) (hQ:Q∈U) (hne:P≠Q):
   (Finset.univ.filter fun i:I=> P.eval (BinaryIRSProfile.domain i)=u i ∧
    Q.eval (BinaryIRSProfile.domain i)=u i).card≤ wY:=by
  have hDne:P-Q≠0:=sub_ne_zero.mpr hne
  have hDdeg:(P-Q).natDegree≤ wY:=
   (Polynomial.natDegree_sub_le P Q).trans (max_le (degU P hP) (degU Q hQ))
  let F:=Finset.univ.filter fun i:I=> P.eval (BinaryIRSProfile.domain i)=u i ∧
   Q.eval (BinaryIRSProfile.domain i)=u i
  have himg:F.image BinaryIRSProfile.domain ⊆ (P-Q).roots.toFinset:=by
   intro x hx
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
   have ⟨hp,hq⟩:=(Finset.mem_filter.mp hi).2
   rw[Multiset.mem_toFinset,Polynomial.mem_roots hDne,Polynomial.IsRoot.def,
    Polynomial.eval_sub,hp,hq,sub_self]
  calc
   F.card=(F.image BinaryIRSProfile.domain).card:=
     (Finset.card_image_of_injective F BinaryIRSProfile.domain.injective).symm
   _≤(P-Q).roots.toFinset.card:=Finset.card_le_card himg
   _≤(P-Q).roots.card:=Multiset.toFinset_card_le _
   _≤(P-Q).natDegree:=Polynomial.card_roots' _
   _≤ wY:=hDdeg
 have hpair_sum: ∑ i:I,m i*(m i-1)≤ U.card*(U.card-1)*wY:=by
  let offDiag:=U.offDiag
  have h1 (i:I):m i*(m i-1) =
    (offDiag.filter fun pq=> pq.1.eval (BinaryIRSProfile.domain i)=u i ∧
     pq.2.eval (BinaryIRSProfile.domain i)=u i).card:=by
   let Fi:=U.filter fun P=> P.eval (BinaryIRSProfile.domain i)=u i
   have hcard:Fi.offDiag.card=m i*m i-m i:=Finset.offDiag_card (s:=Fi)
   have heq:Fi.offDiag=offDiag.filter fun pq=>
     pq.1.eval (BinaryIRSProfile.domain i)=u i∧pq.2.eval (BinaryIRSProfile.domain i)=u i:=by
    ext ⟨P,Q⟩
    simp only[Fi,offDiag,Finset.mem_offDiag,Finset.mem_filter]
    constructor
    ·rintro ⟨⟨hP,hp⟩,⟨hQ,hq⟩,hne⟩;exact ⟨⟨hP,hQ,hne⟩,hp,hq⟩
    ·rintro ⟨⟨hP,hQ,hne⟩,hp,hq⟩;exact ⟨⟨hP,hp⟩,⟨hQ,hq⟩,hne⟩
   rw[← heq,hcard,Nat.mul_sub_one]
  simp_rw[h1]
  have hswap:(∑ i:I,(offDiag.filter fun pq=>
     pq.1.eval (BinaryIRSProfile.domain i)=u i∧pq.2.eval (BinaryIRSProfile.domain i)=u i).card) =
    ∑ pq∈offDiag,(Finset.univ.filter fun i:I=>
     pq.1.eval (BinaryIRSProfile.domain i)=u i∧pq.2.eval (BinaryIRSProfile.domain i)=u i).card:=by
   simp only[Finset.card_eq_sum_ones,Finset.sum_filter];rw[Finset.sum_comm]
  rw[hswap]
  calc
   ∑ pq∈offDiag,(Finset.univ.filter fun i:I=>
      pq.1.eval (BinaryIRSProfile.domain i)=u i∧pq.2.eval (BinaryIRSProfile.domain i)=u i).card
    ≤ ∑ _pq∈offDiag,wY:=Finset.sum_le_sum fun pq hpq=> by
     obtain ⟨h1',h2',hne⟩:=Finset.mem_offDiag.mp hpq
     exact hpair_each pq.1 pq.2 h1' h2' hne
   _=offDiag.card*wY:=by simp
   _=U.card*(U.card-1)*wY:=by rw[Finset.offDiag_card (s:=U),Nat.mul_sub_one]
 have budget := Finset.sum_le_sum (s:=Finset.univ) fun i _ => integer_pair_support63 (m i)
 rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, BinaryIRSProfile.card_index,
     smul_eq_mul, ← Finset.mul_sum] at budget
 rw [size] at hT_ge hpair_sum
 change (∑ i:I,m i*(m i-1)) ≤ 3222*(3222-1)*1048575 at hpair_sum
 omega
theorem small_gap_scalar_6430 (core:JetStabilizedPricing)
  {u:I→K} {F₀:ContactPoly K} (f:Model u (fun _=> 0) 1)
  (lift:f.F=cLiftZ F₀)
  (lo:5242874≤ f.WF) (hi:f.WF<5872020)
  (charge:B6407LabelAlphabet.charge f<255600)
  (S:Finset (K[X]))
  (deg: ∀ P∈S,P.natDegree≤ wY)
  (many: ∀ P∈S,A≤(fits u P).card)
  (roots: ∀ P∈S,evalContact F₀ P=0)
  (gap: ∀ P∈S,G_val f.WF f.k (fits u P)<(if BLarge0X42.shortBand f.WF f.k then 75501 else 83501))
  (gap49:429000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 → ∀ P∈S,G_val f.WF f.k (fits u P)+(((fits u P).card-1477460:ℕ):ℤ)<((if 540000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 then (36000-((min 8300 (3*((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-540000)/10):ℕ):ℤ)-(B6407GateOrdinary.count f.k 3:ℤ)/204) else (54600-(B6407GateOrdinary.count f.k 3:ℤ)/40-((min 17300 (((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-429000)/5):ℕ):ℤ)))-(B6407GateOrdinary.count f.k 3:ℤ)/3))
  (shell: ∀ P∈S,LowFits6410 u P):
  S.card≤6_600_000_000_000_001:=by
 classical
 have seed:wYZ 1 f.F≤1902:=(scalar_wYZ_le_192 f lift).trans (by decide)
 have ht:mixed 1 f.F<42*1:=(scalar_mixed_le_five f lift).trans_lt (by decide)
 have ht106:mixed 1 f.F<106*1:=ht.trans_le (by decide)
 by_contra hbig
 obtain ⟨T,hTsub,hTcard⟩:=Finset.exists_subset_card_eq (show 6_600_000_000_000_002≤ S.card by omega)
 let M:ℕ:=6_000_000_000_000_000_000
 have hroomK:T.card*M≤ Fintype.card K:=by rw[hTcard,BF64.card_ext3];norm_num[M]
 obtain ⟨B,P_map,hBcard,hBconst⟩:=exists_disjoint_blocks T M hroomK
 let Sz:Finset K:=T.biUnion B
 let Az:K→Finset I:=fun z=> fits u (P_map z)
 have hmemT (z:K) (hz:z∈Sz):P_map z∈T:=by
  obtain ⟨P,hP,hzB⟩:=Finset.mem_biUnion.mp hz;rwa [hBconst P hP z hzB]
 have hmemS (z:K) (hz:z∈Sz):P_map z∈S:=hTsub (hmemT z hz)
 have hpd (z:K) (hz:z∈Sz):(P_map z).natDegree≤ wY:=deg _ (hmemS z hz)
 have hvan (z:K) (hz:z∈Sz):evalContact (evalZContact f.F z) (P_map z)=0:=by
  rw[lift,evalZContact_cLiftZ];exact roots _ (hmemS z hz)
 have hpa (z:K) (hz:z∈Sz):A≤(Az z).card:=many _ (hmemS z hz)
 have hagree (z:K) (_:z∈Sz) (i:I):
   i∈Az z↔(P_map z).eval (BinaryIRSProfile.domain i)=u i+z^1*0:=by simp[Az,fits]
 have hgapz (z:K) (hz:z∈Sz):G_val f.WF f.k (Az z)<(if BLarge0X42.shortBand f.WF f.k then 75501 else 83501):=gap _ (hmemS z hz)
 have hlowfit (z:K) (hz:z∈Sz):(Az z).card<1483005:=
  shell _ (hmemS z hz)
 obtain ⟨E_ret,hEret_card,hsupply⟩:=
  retained_supply (Or.inl rfl) f lo hi.le seed (by omega) Sz P_map Az hpd hvan hpa hagree
 let B1 (P:K[X]):Finset K:=B P \ E_ret
 have hS1eq:T.biUnion B1=Sz \ E_ret:=by
  ext z;simp only[B1,Sz,Finset.mem_biUnion,Finset.mem_sdiff]
  constructor
  ·rintro ⟨P,hP,hzB,hzE⟩;exact ⟨⟨P,hP,hzB⟩,hzE⟩
  ·rintro ⟨⟨P,hP,hzB⟩,hzE⟩;exact ⟨P,hP,hzB,hzE⟩
 let bud6410:ℕ:=5_940_000_000_000_000_000*1-500_000_000*1
 have hB1size (P:K[X]) (hP:P∈T):bud6410<(B1 P).card:=by
  have h1:(B P).card≤(B1 P).card+E_ret.card:=Finset.card_le_card_sdiff_add_card
  have h2:=hBcard P hP
  unfold bud6410 M at *;omega
 have lowGap44 (z:K) (hz:z∈Sz \ E_ret):G_val f.WF f.k (Az z)<(if BLarge0X42.shortBand f.WF f.k then 75501 else 83501):=
  hgapz z (Finset.mem_sdiff.mp hz).1
 rcases gates_or_payment_6430 (Or.inl rfl) f lo hi seed ht.le charge
   (Sz \ E_ret) P_map Az hsupply lowGap44 with paid | ⟨lowGap,window,geometry,derivativeGate,plane⟩
 ·rw[← hS1eq] at paid
  have hbudK:bud6410<Fintype.card K:=by rw[BF64.card_ext3];unfold bud6410;norm_num
  have hbound:=scalar_card_of_family_payment hbudK T B1 hB1size P_map
   (fun P hP z hz=> hBconst P hP z (Finset.mem_sdiff.mp hz).1) Az paid
  unfold bud6410 at hbound;omega
 ·let D (z:K) (hz:z∈Sz \ E_ret):=Classical.choice (hsupply z hz)
  obtain ⟨P1,hP1⟩:=Finset.card_pos.mp (by omega:0<T.card)
  have dense (z:K) (hz:z∈Sz \ E_ret):=
   dense_after_gates_6430 (D z hz) derivativeGate (lowGap z hz)
  have hS1big:5706<(Sz \ E_ret).card:=by
   have hsub:B1 P1 ⊆ Sz \ E_ret:=by rw[← hS1eq];exact Finset.subset_biUnion_of_mem B1 hP1
   have:=hB1size P1 hP1;have:=Finset.card_le_card hsub;unfold bud6410 at *;omega
  obtain ⟨Q_esc,E₀,hQesc_ne,hQesc_deg,hQesc_H,hE0_card,hEsc_van⟩:=
   escape_equation_of_large f seed hi (Sz \ E_ret) hS1big P_map Az D geometry.determinant
    lowGap
  obtain ⟨den,ED,red,hED_card,stays⟩:=stable_denominator_small f window.weightCap ht106
  obtain ⟨EJ,hEJ_card,cleanJet⟩:=B6407LowTangent.stable_cubic_jets f ht106.le
  obtain ⟨EM,hEM_card,cleanMid⟩:=stable_middle f ht106.le
  let E_bad:Finset K:=E_ret ∪ (ED ∪ (EJ ∪ (EM ∪ E₀)))
  have hEbad_card:E_bad.card≤2_100_000_000:=by
   have h1:=(Finset.card_union_le E_ret _).trans
    (Nat.add_le_add_left ((Finset.card_union_le ED _).trans
     (Nat.add_le_add_left ((Finset.card_union_le EJ _).trans
      (Nat.add_le_add_left (Finset.card_union_le EM E₀) EJ.card)) ED.card)) E_ret.card)
   change E_bad.card≤_ at h1;omega
  let E₁:Finset K:=(Sz \ E_ret).filter fun z=> triEval Q_esc z (P_map z)=0
  let T_esc:Finset (K[X]):=T.filter fun P=> 3804<(B P ∩ E₁).card
  have hTesc_le:T_esc.card≤1:=by
   have hsub:T_esc ⊆ T.filter fun P=> ∃ Tz:Finset K,3804<Tz.card∧∀ z∈Tz,triEval Q_esc z P=0:=by
    intro P hP;obtain ⟨hPT,hcnt⟩:=Finset.mem_filter.mp hP
    refine Finset.mem_filter.mpr ⟨hPT,B P ∩ E₁,hcnt, ?_⟩
    intro z hz;rw[← hBconst P hPT z (Finset.mem_inter.mp hz).1]
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
   exact (Finset.card_le_card hsub).trans
    (scalar_card_of_single_Q Q_esc 1 3804 hQesc_ne hQesc_deg hQesc_H (by rw[BF64.card_ext3];norm_num) T)
  let T':Finset (K[X]):=T \ T_esc
  have hT'card:6_600_000_000_000_001≤ T'.card:=by
   have h1:=Finset.card_le_card_sdiff_add_card (s:=T) (t:=T_esc)
   change T.card≤ T'.card+T_esc.card at h1;omega
  let U_P (P:K[X]):Finset K:=(B P \ E_bad) \ E₁
  let capJet:ℕ:=5_940_000_000_000_000_000*1-500_000_000*1-escapeReserve 1-denominatorReserve 1
  have hUP_size (P:K[X]) (hP:P∈T'):capJet<(U_P P).card:=by
   have hPT:P∈T:=(Finset.mem_sdiff.mp hP).1
   have hPnot:P ∉ T_esc:=(Finset.mem_sdiff.mp hP).2
   have hE1le:(B P ∩ E₁).card≤3804:=by
    by_contra hgt;push Not at hgt;exact hPnot (Finset.mem_filter.mpr ⟨hPT,hgt⟩)
   have hsubB:B P ⊆ U_P P ∪ (E_bad ∪ (B P ∩ E₁)):=by
    intro z hz
    by_cases h1:z∈E_bad
    ·exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
    ·by_cases h2:z∈E₁
     ·exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz,h2⟩))
     ·exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz,h1⟩,h2⟩)
   have hc:=(Finset.card_le_card hsubB).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
   have hb:=hBcard P hPT
   unfold capJet escapeReserve denominatorReserve M at *;omega
  let U:Finset K:=T'.biUnion U_P
  have hU_sub_S1:U ⊆ Sz \ E_ret:=by
   intro z hz;obtain ⟨P,hP,hzU⟩:=Finset.mem_biUnion.mp hz
   have hPT:P∈T:=(Finset.mem_sdiff.mp hP).1
   have hzB:z∈B P:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).1
   have hzNotBad:z ∉ E_bad:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
   exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨P,hPT,hzB⟩,fun h=> hzNotBad (Finset.mem_union_left _ h)⟩
  have hU_not_ED (z:K) (hz:z∈U):z ∉ ED:=by
   obtain ⟨P,_,hzU⟩:=Finset.mem_biUnion.mp hz
   have hzNotBad:z ∉ E_bad:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
   exact fun h=> hzNotBad (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hU_not_EJ (z:K) (hz:z∈U):z ∉ EJ:=by
   obtain ⟨P,_,hzU⟩:=Finset.mem_biUnion.mp hz
   have hzNotBad:z ∉ E_bad:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
   exact fun h=> hzNotBad (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
  have hU_not_EM (z:K) (hz:z∈U):z ∉ EM:=by
   obtain ⟨P,_,hzU⟩:=Finset.mem_biUnion.mp hz
   have hzNotBad:z ∉ E_bad:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
   exact fun h=> hzNotBad (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ h))))
  have hU_not_E0 (z:K) (hz:z∈U):z ∉ E₀:=by
   obtain ⟨P,_,hzU⟩:=Finset.mem_biUnion.mp hz
   have hzNotBad:z ∉ E_bad:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
   exact fun h=> hzNotBad (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ h))))
  have hU_not_E1 (z:K) (hz:z∈U):z ∉ E₁:=by
   obtain ⟨P,_,hzU⟩:=Finset.mem_biUnion.mp hz;exact (Finset.mem_sdiff.mp hzU).2
  have paidU:FamilyPayment u (fun _=> 0) 1 U P_map Az capJet:=by
   by_contra no
   refine absurd ?_ (not_lt_of_ge hT'card)
   have cover:T' ⊆ U.image P_map:=by
    intro P hP
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (Nat.zero_le capJet |>.trans_lt (hUP_size P hP))
    exact Finset.mem_image.mpr ⟨z,Finset.mem_biUnion.mpr ⟨P,hP,hz⟩,
     hBconst P (Finset.mem_sdiff.mp hP).1 z (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1⟩
   have width:21000000000<U.card:=by
    have i:=(Finset.card_le_card cover).trans Finset.card_image_le
    omega
   apply (Finset.card_le_card cover).trans_lt
   apply B6407Prefix.Sphere47.scalarLawBound65 f U P_map Az lo (by intro z y;rw[lift,evalZContact_cLiftZ,evalZContact_cLiftZ]) width
    (fun z hz=> lowGap z (hU_sub_S1 hz))
   intro z2 hz2U
   have hz2S1:z2∈Sz \ E_ret:=hU_sub_S1 hz2U
   have hz2Sz:z2∈Sz:=(Finset.mem_sdiff.mp hz2S1).1
   let r:=D z2 hz2S1
   have rLow:=make_low_representative window r (hlowfit z2 hz2Sz) (lowGap z2 hz2S1) (dense z2 hz2S1)
   have dt:3*r.D.W_F-8*wY+1<2*(∑ i:I,KerD45Data.detOrd (r.D.k i)):=by
    rw[r.weight,r.orders];exact geometry.determinant
   have ft:2*r.D.W_F-6*wY+2 < ∑ i∈r.D.Az,2*r.D.k i:=
    fit_load_of_low_gap r.D (r.weight.symm ▸ window.upper)
     (by rw[r.weight,r.orders,r.fitSet];exact lowGap z2 hz2S1)
   have hnoEsc: ¬EscapeUZero r.D:=fun hEsc=>
    hU_not_E1 z2 hz2U (Finset.mem_filter.mpr ⟨hz2S1,hEsc_van z2 hz2S1 (hU_not_E0 z2 hz2U) hEsc⟩)
   obtain ⟨s⟩:=(native_plane_or_escape r.D dt ft).resolve_left hnoEsc
   have cap (i:I):f.k i≤3:=r.orders ▸ rLow.orderCap i
   have cs:=B6407GateOrdinary.same_counts r cap
   have affineLoad:r.D.W_F+1-5*wY+2*(r.D.n0+r.D.n1)<510261:=by
    rw[r.weight,cs.1,cs.2.1];have pl:=geometry.plane;norm_num[wY];omega
   refine ⟨r,s,rLow.orderCap,Or.resolve_left ?_ no⟩
   exact core.1 (Or.inl rfl) f window geometry derivativeGate plane
     U P_map Az (fun z hz=> hsupply z (hU_sub_S1 hz))
     (fun z hz=> lowGap z (hU_sub_S1 hz))
     (fun wide z hz=> gap49 wide _ (hmemS z (Finset.mem_sdiff.mp (hU_sub_S1 hz)).1))
     (fun z hz=> dense z (hU_sub_S1 hz))
     z2 hz2U r rLow s
     (fun bn=> B6407NativePlace.native_wronskian_square_roots bn affineLoad)
     den red (fun z hz d=> stays z (hU_not_ED z hz) (P_map z) (Az z) d)
     (cleanJet z2 (hU_not_EJ z2 hz2U)) (cleanMid z2 (hU_not_EM z2 hz2U))
  have hcapK:capJet<Fintype.card K:=by
   rw[BF64.card_ext3];unfold capJet escapeReserve denominatorReserve;norm_num
  have hbound:=scalar_card_of_family_payment hcapK T' U_P hUP_size P_map
   (fun P hP z hz=> hBconst P (Finset.mem_sdiff.mp hP).1 z
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1) Az paidU
  unfold capJet escapeReserve denominatorReserve at hbound
  omega
end ProximityPrize.SubmissionBinaryLower.B6410ScalarListHelpers
end
namespace ProximityPrize.SubmissionBinaryLower.B6410ScalarListHelpers
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401KerD2 B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A linePow eval_linePow arklibBoundPowQ)
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ cLiftZ_natDegree cLiftZ_wdeg
 cLiftZ_sum_kerDBasisPoly wdegBi_ge_natDegree_mul)
open B6407HardScalarResidual (fits)
open BCHKSSubstitutionVanish
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem card_roots_biPoly_le {g:BiPoly K} (hg:g≠0) (T:Finset (Polynomial K))
  (hT: ∀ P∈T,g.eval P=0):T.card≤ g.natDegree:=by
 have hsub:T ⊆ g.roots.toFinset:=fun P hP=>
  Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr (hT P hP))
 exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' g))
private lemma finset_sum_coeff_bi {R:Type*} [Semiring R] {ι:Type*} (s:Finset ι)
  (f:ι→Polynomial R) (n:ℕ):
  (∑ i∈s,f i).coeff n = ∑ i∈s,(f i).coeff n:=by
 classical
 induction s using Finset.induction_on with
 | empty=> simp
 | insert a s ha ih=> rw[Finset.sum_insert ha,Polynomial.coeff_add,ih,Finset.sum_insert ha]
theorem not_irred_kerD2_coeff1_zero {F0:ContactPoly K}
  (hirr:Irreducible F0) (hD:contactDeriv F0=0) (hdeg:F0.natDegree=2) (hf1:F0.coeff 1=0):
  False:=by
 classical
 have ⟨hf2_d,_,_,_,hf0_d,_⟩:=B6401SmallAlg.kerD2_pde_facts hD (le_of_eq hdeg)
 have hf0_evY: ∀ j,j % 2=1→(F0.coeff 0).coeff j=0:=
  (B6401SmallAlg.deriv_eq_zero_iff_even_coeffs (F0.coeff 0)).mp (by rw[hf0_d,hf1,B6401FactorBound.dXBi_zero])
 have hf2_evY: ∀ j,j % 2=1→(F0.coeff 2).coeff j=0:=
  (B6401SmallAlg.deriv_eq_zero_iff_even_coeffs (F0.coeff 2)).mp hf2_d
 have hX_ev: ∀ k j i,i % 2=1→(((F0.coeff k).coeff j).coeff i)=0:=by
  intro k j i hi
  rcases (show k=0∨k=1∨k=2∨3≤ k by omega) with rfl | rfl | rfl | hk3
  ·have h0:=congrArg (fun Q:ContactPoly K=> ((Q.coeff 0).coeff j).coeff (i-1)) hD
   rw[coeff_contactDeriv,Polynomial.coeff_zero,Polynomial.coeff_zero,Polynomial.coeff_zero] at h0
   simp only[↓reduceIte,add_zero,coeff_dXBi,Polynomial.coeff_derivative] at h0
   have hi1:i-1+1=i:=by omega
   have hcast:((i-1:ℕ):K)+1=1:=by
    have h2:(2:K)=0:=CharTwo.two_eq_zero
    have:((i-1:ℕ):K)=0:=by
     rw[show i-1=2*((i-1)/2) by omega];push_cast;rw[h2,zero_mul]
    rw[this,zero_add]
   rw[hi1,hcast,mul_one] at h0;exact h0
  ·rw[hf1];simp
  ·have h2d:=congrArg (fun Q:ContactPoly K=> ((Q.coeff 2).coeff j).coeff (i-1)) hD
   simp only[coeff_contactDeriv,show (2:ℕ)≠0 by decide, ↓reduceIte,show (2:ℕ)-1=1 by rfl,
    hf1,Polynomial.derivative_zero,add_zero,Polynomial.coeff_zero,coeff_dXBi,
    Polynomial.coeff_derivative] at h2d
   have hi1:i-1+1=i:=by omega
   have hcast:((i-1:ℕ):K)+1=1:=by
    have h2:(2:K)=0:=CharTwo.two_eq_zero
    have:((i-1:ℕ):K)=0:=by
     rw[show i-1=2*((i-1)/2) by omega];push_cast;rw[h2,zero_mul]
    rw[this,zero_add]
   rw[hi1,hcast,mul_one] at h2d;exact h2d
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F0) (by omega),Polynomial.coeff_zero,Polynomial.coeff_zero]
 have hY_ev: ∀ k j,j % 2=1→(F0.coeff k).coeff j=0:=by
  intro k j hj
  rcases (show k=0∨k=1∨k=2∨3≤ k by omega) with rfl | rfl | rfl | hk3
  ·exact hf0_evY j hj
  ·rw[hf1];simp
  ·exact hf2_evY j hj
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F0) (by omega),Polynomial.coeff_zero]
 have hfrob_surj:Function.Surjective (frobenius K 2):=
  Finite.surjective_of_injective (frobenius_inj K 2)
 let sqrtF (a:K):K:=Classical.choose (hfrob_surj a)
 have hsqrtF: ∀ a:K,(sqrtF a)^2=a:=fun a=> Classical.choose_spec (hfrob_surj a)
 let mkBi (g:BiPoly K):BiPoly K:=
  ∑ j∈Finset.range (g.natDegree/2+1),Polynomial.monomial j
   (∑ i∈Finset.range ((g.coeff (2*j)).natDegree/2+1),
    Polynomial.monomial i (sqrtF ((g.coeff (2*j)).coeff (2*i))))
 have hmkBi_sq: ∀ g:BiPoly K,
   (∀ j,j % 2=1→ g.coeff j=0)→(∀ j i,i % 2=1→(g.coeff j).coeff i=0) →
   (mkBi g)^2=g:=by
  intro g hgY hgX
  dsimp only[mkBi]
  rw[sum_pow_char 2]
  apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  rw[finset_sum_coeff_bi,finset_sum_coeff_bi]
  by_cases hj:j % 2=0
  ·by_cases hj_le:j/2<g.natDegree/2+1
   ·rw[Finset.sum_eq_single (j/2)]
    ·rw[sq,Polynomial.monomial_mul_monomial,← sq,sum_pow_char 2,show j/2+j/2=j by omega,
      Polynomial.coeff_monomial_same,finset_sum_coeff_bi,show 2*(j/2)=j by omega]
     by_cases hi:i % 2=0
     ·by_cases hi_le:i/2<(g.coeff j).natDegree/2+1
      ·rw[Finset.sum_eq_single (i/2)]
       ·rw[sq,Polynomial.monomial_mul_monomial,← sq,hsqrtF,show i/2+i/2=i by omega,
         show 2*(i/2)=i by omega,Polynomial.coeff_monomial_same]
       ·intro i' _ hne
        rw[sq,Polynomial.monomial_mul_monomial]
        simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show i'+i'≠i by omega)]
       ·intro h;exact absurd (Finset.mem_range.mpr hi_le) h
      ·rw[Finset.sum_eq_zero]
       ·symm;exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
       ·intro i' hi';rw[sq,Polynomial.monomial_mul_monomial]
        simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
         if_neg (show i'+i'≠i by have:=Finset.mem_range.mp hi';omega)]
     ·rw[Finset.sum_eq_zero,hgX j i (by omega)]
      intro i' _;rw[sq,Polynomial.monomial_mul_monomial]
      simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show i'+i'≠i by omega)]
    ·intro j' _ hne
     rw[sq,Polynomial.monomial_mul_monomial]
     simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show j'+j'≠j by omega),Polynomial.coeff_zero]
    ·intro h;exact absurd (Finset.mem_range.mpr hj_le) h
   ·rw[Finset.sum_eq_zero]
    ·symm;rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=g) (by omega),Polynomial.coeff_zero]
    ·intro j' hj';rw[sq,Polynomial.monomial_mul_monomial]
     simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
      if_neg (show j'+j'≠j by have:=Finset.mem_range.mp hj';omega),Polynomial.coeff_zero]
  ·rw[Finset.sum_eq_zero,hgY j (by omega),Polynomial.coeff_zero]
   intro j' _;rw[sq,Polynomial.monomial_mul_monomial]
   simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show j'+j'≠j by omega),Polynomial.coeff_zero]
 let H0:ContactPoly K:=Polynomial.C (mkBi (F0.coeff 0))+Polynomial.C (mkBi (F0.coeff 2))*Polynomial.X
 have hH0_sq:H0^2=F0:=by
  have h2C:(2:ContactPoly K)=0:=CharTwo.two_eq_zero
  have hsq:H0^2=Polynomial.C ((mkBi (F0.coeff 0))^2)+Polynomial.C ((mkBi (F0.coeff 2))^2)*Polynomial.X^2:=by
   dsimp only[H0];rw[map_pow,map_pow]
   linear_combination (Polynomial.C (mkBi (F0.coeff 0))*Polynomial.C (mkBi (F0.coeff 2))*Polynomial.X)*h2C
  rw[hsq,hmkBi_sq (F0.coeff 0) (hY_ev 0) (hX_ev 0),hmkBi_sq (F0.coeff 2) (hY_ev 2) (hX_ev 2)]
  apply Polynomial.ext;intro k
  rcases (show k=0∨k=1∨k=2∨3≤ k by omega) with rfl | rfl | rfl | hk3
  ·simp[Polynomial.coeff_C_mul_X_pow]
  ·simp[hf1,Polynomial.coeff_C_mul_X_pow]
  ·simp[Polynomial.coeff_C_mul_X_pow]
  ·rw[Polynomial.coeff_add,Polynomial.coeff_C,if_neg (by omega),zero_add,
    Polynomial.coeff_C_mul_X_pow,if_neg (by omega),Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F0) (by omega)]
 have hH0_deg:H0.natDegree=1:=by
  have hH0_ne:H0≠0:=fun h0=> hirr.ne_zero (by rw[← hH0_sq,h0,zero_pow (by norm_num)])
  have h1:=Polynomial.natDegree_mul hH0_ne hH0_ne
  rw[← sq,hH0_sq,hdeg] at h1;omega
 rcases hirr.isUnit_or_isUnit (by rw[← hH0_sq,sq]:F0=H0*H0) with hu | hu <;>
  exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by omega)
private theorem scalar_wYZ1_le_194 {W s:ℕ} (hW:W≤20693413)
  (F₀:ContactPoly K) (hD:contactDeriv F₀=0) (hdeg:F₀.natDegree≤ s) (hw:wdeg wY F₀≤ W):
  wYZ 1 (cLiftZ F₀)≤194:=by
 obtain ⟨f_coord,hF0_eq,_⟩:=
  (mem_kerD_iff_exists_unique_coords (wY:=wY) (W:=W) (s:=s) (by decide) F₀).mp ⟨hD,hdeg,hw⟩
 let fc:KerDIdx wY W s→K[X]:=fun e=> Polynomial.C (f_coord e)
 have hF:cLiftZ F₀ = ∑ e,cC (fc e)*kerDBasisPoly e.1:=by
  rw[← cLiftZ_sum_kerDBasisPoly,← hF0_eq]
 rw[hF]
 apply wYZ_sum_kerDBasisPoly_le (by decide:0<wY) fc
 intro e _
 have grade:=B6402Moments.global_grade_le wY W s (by decide) e
 unfold B6402SeedCoordinates.grade at grade
 have room:W/(wY-1)≤194:=(Nat.div_le_div_right hW).trans (by decide:20693413/(wY-1)≤194)
 simp only[fc,Polynomial.natDegree_C,zero_add,one_mul]
 clear * - grade room
 omega
theorem cubic_scalar_6410 (u:I→K) (F₀:ContactPoly K)
  (hirr:Irreducible F₀) (hD:contactDeriv F₀=0)
  (hdeg:F₀.natDegree=3) (hW:wdeg wY F₀≤20693413)
  (T:Finset (K[X]))
  (hT: ∀ P∈T,P.natDegree≤ wY∧A≤(fits u P).card∧evalContact F₀ P=0):
  T.card≤50_000_000_016:=by
 classical
 let W:=wdeg wY F₀
 let f3:=F₀.coeff 3
 have hf3:f3≠0:=by
  have h1:f3=F₀.leadingCoeff:=by dsimp only[f3];rw[← hdeg,Polynomial.coeff_natDegree]
  rw[h1];exact Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
 have hf3_deriv:f3.derivative=0:=by
  have h:=congrArg (fun p:ContactPoly K=> p.coeff 4) hD
  rw[coeff_contactDeriv,Polynomial.coeff_zero,
    Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F₀) (by omega)] at h
  simpa [f3,B6401FactorBound.dXBi_zero] using h
 obtain ⟨b,hb⟩:=B6410KerD3Orders.even_natDegree_of_derivative_zero (R:=Polynomial K) hf3 hf3_deriv
 have hdb:f3.natDegree=2*b:=by omega
 have hweight:=B6401PointSurplus.wdegBi_coeff_le_of_wdeg (W:=W) (le_refl (wdeg wY F₀)) 3 hf3
 have hY:=wdegBi_ge_natDegree_mul wY f3 hf3
 have hw:wY=1048575:=rfl
 have hlo:(3+2*b)*wY-3≤ W:=by
  dsimp only[f3] at hY hdb
  rw[hw] at hweight hY ⊢;rw[hdb] at hY;omega
 have hb8:b≤8:=by change W≤20693413 at hW;rw[hw] at hlo;omega
 have hdeg3:f3.natDegree≤16:=by omega
 let Tf3:=T.filter fun P=> f3.eval P=0
 let clean:=T.filter fun P=> f3.eval P≠0
 have hTf3:Tf3.card≤16:=
  (card_roots_biPoly_le hf3 Tf3 (fun P hP=> (Finset.mem_filter.mp hP).2)).trans hdeg3
 have hclean:clean.card≤50_000_000_000:=by
  have pNonzero : CubicPolar67.polar F₀ ≠ 0 :=
   CubicPolar67.polar_ne F₀ hirr hdeg hirr.prime
  by_cases hnon:∃ P∈clean,(CubicPolar67.polar F₀).eval P ≠ 0
  ·obtain ⟨P₀,hP₀,hgood⟩:=hnon
   obtain ⟨hP₀T,hP₀ne⟩:=Finset.mem_filter.mp hP₀
   obtain ⟨f_coord,hF0_eq,_⟩:=
    (mem_kerD_iff_exists_unique_coords (wY:=wY) (W:=W) (s:=3) (by decide) F₀).mp ⟨hD,hdeg.le,le_rfl⟩
   let fc:KerDIdx wY W 3→K[X]:=fun e=> Polynomial.C (f_coord e)
   let F:ContactPoly K[X]:=cLiftZ F₀
   have hF:F = ∑ e,cC (fc e)*kerDBasisPoly e.1:=by
    rw[← cLiftZ_sum_kerDBasisPoly,← hF0_eq]
   have hirrF:Irreducible F:=B6402ScalarLift.irreducible F₀ hirr
   have hDF:F.natDegree=3:=(cLiftZ_natDegree F₀).trans hdeg
   have hWF:wdeg wY F=W:=cLiftZ_wdeg
   have hZ:wYZ 1 F≤195:=(scalar_wYZ1_le_194 hW F₀ hD hdeg.le le_rfl).trans (by decide)
   let L (i:I):= ∑ e,locC (fc e) *
    kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u (fun _=> 0) 1 i) e.1
   have hL (i:I):L i≠0:=B6401PointSurplus.localShift_ne_zero _ _ fc (hF ▸ hirrF.ne_zero)
   let k (i:I):=B6401PointSurplus.exactTwOrd (L i)
   have hk (i:I):twOrdGE (L i) (k i)∧∃ p q,p+q=k i∧twCoeff (L i) p q≠0:=
    ⟨B6401PointSurplus.twOrdGE_exactTwOrd (hL i),B6401PointSurplus.exists_twCoeff_exactTwOrd (hL i)⟩
   have hFz:f3=(∑ e:KerDIdx wY W 3,cC ((fc e).eval 0)*kerDBasisPoly e.1).coeff 3:=by
    simp only[f3,fc,Polynomial.eval_C,← hF0_eq]
   have hloc (i:I):=B6401PointSurplus.twOrdGE_evalZLocal_sum (BinaryIRSProfile.domain i) (linePow u (fun _=> 0) 1 i) fc 0 (hk i).1
   have hwt:wdegBi wY f3≤ W-3*(wY-1):=Nat.le_sub_of_add_le hweight
   have hm:=B6401KerD2.sum_biMultGE_eval_le BinaryIRSProfile.domain Finset.univ wY _ f3 P₀
    (fun i=> if i∈fits u P₀ then B6410KerD3Orders.cubicMultiplicity (k i) else B6410KerD3Orders.leadingMultiplicity b (k i)) (hT P₀ hP₀T).1 hwt hP₀ne (by
     intro i _
     by_cases hi:i∈fits u P₀
     ·rw[if_pos hi,show P₀.eval (BinaryIRSProfile.domain i)=u i from (Finset.mem_filter.mp hi).2,hFz]
      exact B6410KerD3Orders.cubic_biMultGE (by decide) _ _ _ (by simpa [eval_linePow] using hloc i)
     ·rw[if_neg hi]
      exact B6410KerD3Orders.cubicMiss54 (by decide) _ _ _ _ (hloc i) hFz hdb)
   have hdlc:f3.leadingCoeff.natDegree≤ W-3*(wY-1)-2*b*wY:=by
    have hx:=(wdegBi_le_iff _ _ _).mp hwt f3.natDegree f3.leadingCoeff.natDegree
     (by
       rw[Polynomial.coeff_natDegree,Polynomial.coeff_natDegree]
       exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf3))
    rw[hdb] at hx;omega
   have hlead:=B6401KerD2.sum_ord_univariate_le BinaryIRSProfile.domain Finset.univ f3.leadingCoeff
    (Polynomial.leadingCoeff_ne_zero.mpr hf3) (fun i=> B6410KerD3Orders.leadingMultiplicity b (k i)) (by
     intro i _
     exact B6410KerD3Orders.leadingCoeff_pow_dvd (by decide) _ _ _ (by simpa [eval_linePow] using hloc i) hFz hdb)
   have hWmin:3*(wY-1)≤ W:=by rw[hw] at hlo ⊢;omega
   have hsum : (∑ i, if i∈fits u P₀ then 4*k i-3 else 0) ≤ 2*W-3*(wY-1) := by
    refine CubicPolar67.hit_bound BinaryIRSProfile.domain u (fits u P₀) (hT P₀ hP₀T).1
      (fun i hi=> (Finset.mem_filter.mp hi).2)
      f_coord F₀ hF0_eq hdeg.le le_rfl hWmin hgood k ?_
    intro i
    simpa only [fc,eval_C,eval_linePow,pow_one,mul_zero,add_zero] using hloc i
   obtain ⟨c,hc,hcb,hcl,hcu⟩:=B6410CubicCase.interval_cover b W hb8 hlo hW
   obtain ⟨t,ht,hs,hcredit,b5⟩:=B6410CubicCase.choose65 c hc k (fits u P₀) BinaryIRSProfile.card_index (hT P₀ hP₀T).2.1
    (by
     rw [hcb]
     by_cases hb5 : b=5 ∨ b=6
     ·simpa only [B6410CubicCase.fitOrder67,B6410CubicCase.missOrder67,B6410CubicCase.cap67,if_pos hb5] using
       hsum.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hcu) (3*(wY-1)))
     ·simpa only [B6410CubicCase.fitOrder67,B6410CubicCase.missOrder67,B6410CubicCase.cap67,if_neg hb5] using
       hm.trans (Nat.sub_le_sub_right hcu (3*(wY-1)))) (by
     rw[hcb]
     exact hlead.trans (hdlc.trans (Nat.sub_le_sub_right (Nat.sub_le_sub_right hcu _) _)))
   have ht':=List.all_eq_true.mp hc.1 t ht
   have ht_valid:=ht'
   unfold B6410CubicCase.Ticket.valid at ht_valid
   obtain ⟨hm_pos,hdeg_t,hH_t,hwidth_t,hcap_t⟩:=of_decide_eq_true ht_valid
   have hN:Fintype.card I=N:=BinaryIRSProfile.card_index
   obtain ⟨Φ,hΦ,hB,hHZ,hvan⟩:=B6410CubicCase.cubicRecovery60 u (fun _=>0) fc F hF hirrF hDF hWF (hZ.trans (by decide)) k hk c t ht'
    hcl hcu hWmin hs hcredit
   have hH_le:t.resultantHeight≤ B6410CubicCase.quotCap:=by
    exact_mod_cast (le_max_left (t.resultantHeight:ℚ) _).trans hcap_t
   have hdeg_le:t.degree c.upper≤50_000_000_000:=by
    rcases Nat.eq_zero_or_pos (t.degree c.upper) with h0 | hpos
    ·omega
    ·have h1:((1048576*t.degree c.upper:ℕ):ℚ)≤(B6410CubicCase.quotCap:ℚ):=by
      have hge:=arklibBoundPowQ_one_ge (deg:=t.degree c.upper) (height:=t.resultantHeight) hpos
      have heq:arklibBoundPowQ 1 (t.degree c.upper) t.resultantHeight =
        B6410CubicCase.arklibBoundPowQ 1 (t.degree c.upper) t.resultantHeight:=rfl
      rw[heq] at hge
      exact hge.trans ((le_max_right _ _).trans hcap_t)
     have h2:1048576*t.degree c.upper≤ B6410CubicCase.quotCap:=by exact_mod_cast h1
     unfold B6410CubicCase.quotCap at h2;omega
   have hroom:(∅ :Finset K).card+t.resultantHeight<Fintype.card K:=by
    rw[Finset.card_empty,zero_add,BF64.card_ext3]
    exact hH_le.trans_lt (by unfold B6410CubicCase.quotCap;norm_num)
   have hΦvan: ∀ z ∉ (∅ :Finset K),∀ P∈clean,triEval Φ z P=0:=by
    intro z _ P hP
    have hPT:=(Finset.mem_filter.mp hP).1
    have hFP:evalContact (evalZContact F z) P=0:=by
     rw[evalZContact_cLiftZ];exact (hT P hPT).2.2
    refine hvan z P (fits u P) (hT P hPT).1 (hT P hPT).2.1 ?_ hFP ?_ ?_
    ·intro i hi;simpa using (Finset.mem_filter.mp hi).2
    ·have hz:(evalZContact F z).coeff 3=F₀.coeff 3:=by rw[evalZContact_cLiftZ]
     have hf:((evalZContact F z).coeff 3).eval P≠0:=by rw[hz];exact (Finset.mem_filter.mp hP).2
     simpa only [evalZContact,coeff_map,coe_mapRingHom,triEval] using hf
    ·intro nonzero
     have hz:(evalZContact F z).coeff 3=F₀.coeff 3:=by rw[evalZContact_cLiftZ]
     have hdeg5:(F₀.coeff 3).natDegree=2*5:=hdb.trans (by rw[←hcb,b5 nonzero])
     rw[←hz] at hdeg5
     simpa only [evalZContact,coeff_map,coe_mapRingHom,B6401ListAndMCA.evalZBiPoly] using hdeg5
   exact (B6402ScalarEquation.count Φ hΦ t.resultantHeight hHZ ∅ hroom clean hΦvan).trans (hB.trans hdeg_le)
  ·push Not at hnon
   exact (card_roots_biPoly_le pNonzero clean hnon).trans
     ((CubicPolar67.y_bound (B:=19) F₀ hW (by decide)).trans (by decide))
 have hcov:T ⊆ clean ∪ Tf3:=by
  intro P hP
  by_cases h0:f3.eval P=0
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP,h0⟩)
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP,h0⟩)
 have htot:=(Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hclean hTf3))
 omega
private theorem scalar_of_recovery_equation
  {u:I→K} {F₀:ContactPoly K} (model:B6407WeightedQuadratic.Model u (fun _=> 0))
  (lift:model.F=cLiftZ F₀) {bound H:ℕ}
  (room:H<Fintype.card K) (priced:bound≤99950)
  (equation: ∃ R:BiPoly (Polynomial K),R≠0∧R.natDegree≤ bound ∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤ H) ∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤ wY→A≤ U.card →
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u i+z*0) →
    evalContact (evalZContact model.F z) P=0 →
    triEval (model.F.coeff 1) z P≠0→triEval R z P=0)
  (T:Finset (K[X]))
  (hP: ∀ P∈T,P.natDegree≤ wY)
  (hmany: ∀ P∈T,A≤(fits u P).card)
  (hvan: ∀ P∈T,evalContact F₀ P=0)
  (hnonzero: ∀ P∈T,(F₀.coeff 1).eval P≠0):
  T.card≤99950:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=equation
 have hroom:(∅ :Finset K).card+H<Fintype.card K:=by simpa using room
 have hRvan: ∀ z ∉ (∅ :Finset K),∀ P∈T,triEval R z P=0:=by
  intro z _ P hPT
  have hv:evalContact (evalZContact model.F z) P=0:=by
   rw[lift,evalZContact_cLiftZ];exact hvan P hPT
  have hnz:triEval (model.F.coeff 1) z P≠0:=by
   rw[lift]
   have hc:=congrArg (fun q:ContactPoly K=> q.coeff 1) (evalZContact_cLiftZ F₀ z)
   simp only[evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom] at hc
   change (((cLiftZ F₀).coeff 1).map (Polynomial.mapRingHom (evalRingHom z))).eval P≠0
   rw[hc]
   exact hnonzero P hPT
  exact zero z P (fits u P) (hP P hPT) (hmany P hPT)
   (fun i hi=> by simpa using (Finset.mem_filter.mp hi).2) hv hnz
 exact (B6402ScalarEquation.count R ne H cap ∅ hroom T hRvan).trans (rb.trans priced)
private lemma mapC_kerDLocalPoly (x0 y0:K) (e:ℕ × ℕ × ℕ × ℕ):
  (kerDLocalPoly x0 y0 e).map (Polynomial.mapRingHom (Polynomial.mapRingHom Polynomial.C)) =
   kerDLocalPoly (Polynomial.C x0) (Polynomial.C y0) e:=by
 let ψ:LocalPoly K →+* LocalPoly (Polynomial K):=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.C:K →+* Polynomial K)))
 change ψ (kerDLocalPoly x0 y0 e)=kerDLocalPoly (Polynomial.C x0) (Polynomial.C y0) e
 have hC: ∀ a:K,ψ (locC a)=locC (Polynomial.C a):=fun a=> by unfold ψ locC;simp[Polynomial.map_C]
 have hR:ψ locR=locR:=by unfold ψ locR;simp[Polynomial.map_C,Polynomial.map_X]
 have hW:ψ locW=locW:=by unfold ψ locW;simp[Polynomial.map_C,Polynomial.map_X]
 have hT:ψ locT=locT:=by unfold ψ locT;simp[Polynomial.map_X]
 have hU:ψ localU=localU:=by unfold localU;rw[map_add,map_pow,map_mul,map_pow,hW,hT,hR]
 unfold kerDLocalPoly
 rw[map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
  map_add,map_add,map_mul,map_add,map_add,
  hR,hW,hT,hU,hC,hC,hC,hC,map_pow,map_pow]
theorem htw_lift_const {W_F d:ℕ} (u:I→K) (fc:KerDIdx wY W_F d→K) (i:I) (r:ℕ):
  (twOrdGE (∑ e:KerDIdx wY W_F d,locC (fc e)*kerDLocalPoly (BinaryIRSProfile.domain i) (u i) e.1) r →
   twOrdGE (∑ e:KerDIdx wY W_F d,locC (Polynomial.C (fc e)) *
    kerDLocalPoly (C (BinaryIRSProfile.domain i)) (C (u i)) e.1) r) ∧
  ((∃ p q,p+q=r∧twCoeff (∑ e:KerDIdx wY W_F d,locC (fc e) *
    kerDLocalPoly (BinaryIRSProfile.domain i) (u i) e.1) p q≠0) →
   (∃ p q,p+q=r∧twCoeff (∑ e:KerDIdx wY W_F d,locC (Polynomial.C (fc e)) *
    kerDLocalPoly (C (BinaryIRSProfile.domain i)) (C (u i)) e.1) p q≠0)):=by
 have hlocal_lift:
   (∑ e:KerDIdx wY W_F d,locC (Polynomial.C (fc e)) *
    kerDLocalPoly (Polynomial.C (BinaryIRSProfile.domain i)) (Polynomial.C (u i)) e.1) =
   (∑ e:KerDIdx wY W_F d,locC (fc e)*kerDLocalPoly (BinaryIRSProfile.domain i) (u i) e.1).map
    (Polynomial.mapRingHom (Polynomial.mapRingHom Polynomial.C)):=by
  let ψ:LocalPoly K →+* LocalPoly (Polynomial K):=
   Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.C:K →+* Polynomial K)))
  change _=ψ _
  rw[map_sum]
  apply Finset.sum_congr rfl;intro e _
  rw[map_mul]
  exact congrArg₂ (· * ·) (by unfold ψ locC;simp[Polynomial.map_C])
   (mapC_kerDLocalPoly (BinaryIRSProfile.domain i) (u i) e.1).symm
 rw[hlocal_lift]
 constructor
 ·intro h p q hpq
  simp only[twCoeff,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
  change Polynomial.map Polynomial.C (twCoeff _ p q)=0
  rw[h p q hpq,Polynomial.map_zero]
 ·rintro ⟨p,q,hpq,hne⟩
  refine ⟨p,q,hpq, ?_⟩
  simp only[twCoeff,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
  exact (Polynomial.map_ne_zero_iff Polynomial.C_injective).mpr hne
theorem quadratic_scalar_6410 (u:I→K) (F₀:ContactPoly K)
  (hirr:Irreducible F₀) (hD:contactDeriv F₀=0)
  (hdeg:F₀.natDegree=2) (hW:wdeg wY F₀≤20693413)
  (T:Finset (K[X]))
  (hT: ∀ P∈T,P.natDegree≤ wY∧A≤(fits u P).card∧evalContact F₀ P=0):
  T.card≤1_500_000_000_050:=by
 classical
 let W_F:=wdeg wY F₀
 have hWF_hi:(W_F:ℚ)/(wY:ℚ)≤ B6410CertsT1T2.cMax:=by
  rw[div_le_iff₀ (by decide:(0:ℚ)<wY)]
  have h:(W_F:ℚ)≤20693413:=by exact_mod_cast hW
  norm_num[wY,B6410CertsT1T2.cMax];linarith
 by_cases hf1:F₀.coeff 1=0
 ·exact False.elim (not_irred_kerD2_coeff1_zero hirr hD hdeg hf1)
 ·obtain ⟨f_coord,hF0_eq,_⟩:=
   (mem_kerD_iff_exists_unique_coords (wY:=wY) (W:=W_F) (s:=2) (by norm_num[wY]) F₀).mp ⟨hD,le_of_eq hdeg,le_rfl⟩
  have hf2_ne:F₀.coeff 2≠0:=by
   rw[← hdeg,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
  have hWF_lo:2*(wY-1)≤ W_F:=
   (Nat.le_add_left _ _).trans (B6401PointSurplus.wdegBi_coeff_le_of_wdeg (le_rfl:wdeg wY F₀≤ W_F) 2 hf2_ne)
  have hd1_le25:(F₀.coeff 1).natDegree≤25:=by
   have hw1:=B6401PointSurplus.wdegBi_le_of_wdeg_coeff hW 1
   have h1:=wdegBi_ge_natDegree_mul wY (F₀.coeff 1) hf1
   have hle:=h1.trans hw1
   have hw:wY=1048575:=rfl;rw[hw] at hle;omega
  have hd2_le25:(F₀.coeff 2).natDegree≤25:=by
   have hw2:=B6401PointSurplus.wdegBi_le_of_wdeg_coeff hW 2
   have h1:=wdegBi_ge_natDegree_mul wY (F₀.coeff 2) hf2_ne
   have hle:=h1.trans hw2
   have hw:wY=1048575:=rfl;rw[hw] at hle;omega
  let TF1:=T.filter fun P=> (F₀.coeff 1).eval P=0
  let TF2:=T.filter fun P=> (F₀.coeff 2).eval P=0
  let TF_cl:=T.filter fun P=> (F₀.coeff 1).eval P≠0∧(F₀.coeff 2).eval P≠0
  have hTF1:TF1.card≤25:=(card_roots_biPoly_le hf1 TF1 (fun P hP=> (Finset.mem_filter.mp hP).2)).trans hd1_le25
  have hTF2:TF2.card≤25:=(card_roots_biPoly_le hf2_ne TF2 (fun P hP=> (Finset.mem_filter.mp hP).2)).trans hd2_le25
  have hTF_split:T.card≤ TF_cl.card+50:=by
   have hsub:T ⊆ TF_cl ∪ (TF1 ∪ TF2):=by
    intro P hP;simp only[Finset.mem_union,TF_cl,TF1,TF2,Finset.mem_filter]
    by_cases h1:(F₀.coeff 1).eval P=0
    ·exact Or.inr (Or.inl ⟨hP,h1⟩)
    ·by_cases h2:(F₀.coeff 2).eval P=0
     ·exact Or.inr (Or.inr ⟨hP,h2⟩)
     ·exact Or.inl ⟨hP,h1,h2⟩
   have hle:=(Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
   omega
  have htw_lift:=fun fc i r=> htw_lift_const (W_F:=W_F) (d:=2) u fc i r
  have hdeg_lift:(cLiftZ F₀).natDegree=F₀.natDegree:=cLiftZ_natDegree F₀
  have hirr_rat:=B6401Main.irreducible_liftCRat_of_irred (B6402ScalarLift.irreducible F₀ hirr) (by rw[hdeg_lift];omega)
  have hwdeg_lift:wdeg wY (cLiftZ F₀)=W_F:=cLiftZ_wdeg
  have hcl_card:TF_cl.card≤1_500_000_000_000:=by
   by_cases hemp:TF_cl.Nonempty
   ·obtain ⟨P₀,hP₀⟩:=hemp
    obtain ⟨hP₀T,hP₀1,hP₀2⟩:=Finset.mem_filter.mp hP₀
    let Loc (i:I):LocalPoly K:=
     ∑ e:KerDIdx wY W_F 2,locC (f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (u i) e.1
    have hLoc_ne: ∀ i:I,Loc i≠0:=fun i=>
     B6401PointSurplus.localShift_ne_zero (BinaryIRSProfile.domain i) (u i) f_coord (hF0_eq ▸ hirr.ne_zero)
    let k:I→ℕ:=fun i=> B6401PointSurplus.exactTwOrd (Loc i)
    have hvan: ∀ i,twOrdGE (Loc i) (k i):=fun i=> B6401PointSurplus.twOrdGE_exactTwOrd (hLoc_ne i)
    have hcop_all: ∀ p:Polynomial (RatFunc K),
      p∣(F₀.coeff 0).map (algebraMap (Polynomial K) (RatFunc K)) →
      p∣(F₀.coeff 1).map (algebraMap (Polynomial K) (RatFunc K)) →
      p∣(F₀.coeff 2).map (algebraMap (Polynomial K) (RatFunc K)) →
      IsUnit p:=fun p hp0 hp1 hp2=>
     B6401PointSurplus.no_common_irred_factor_of_irred hirr (by omega) p fun k'=> by
      rcases (show k'=0∨k'=1∨k'=2∨3≤ k' by omega) with rfl | rfl | rfl | hk3
      ·exact hp0
      ·exact hp1
      ·exact hp2
      ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.map_zero];exact dvd_zero _
    rcases B6410QuadraticCase.t23_surplus_of_point f_coord u k hvan P₀ (hT P₀ hP₀T).1 (fits u P₀)
      (hT P₀ hP₀T).2.1 (fun i hi=> (Finset.mem_filter.mp hi).2)
      (by rw[← hF0_eq];exact hf1) (by rw[← hF0_eq];exact hf2_ne)
      (by rw[← hF0_eq];exact hP₀1) (by rw[← hF0_eq];exact hP₀2)
      hWF_hi (by rw[← hF0_eq];exact hcop_all) with ordinary | recovery
    ·obtain ⟨m,s,cHiNum,cHiDen,δN,δD,hm,hs,hcHiD,hδN,hδD,hc_hi,hsurp,hchk⟩:=ordinary
     have hlift_eq: ∑ e:KerDIdx wY W_F 2,cC (Polynomial.C (f_coord e))*kerDBasisPoly e.1=cLiftZ F₀:=by
      rw[← cLiftZ_sum_kerDBasisPoly,← hF0_eq]
     have hpos:(0:ℚ)<(δN:ℚ)/(δD:ℚ):=div_pos (by exact_mod_cast hδN) (by exact_mod_cast hδD)
     exact card_le_of_degZ_zero_surplus_6410 u hchk (by omega) hs hm hcHiD hWF_lo hc_hi f_coord
      (by rw[hlift_eq];exact hirr_rat) (by rw[hlift_eq,hdeg_lift,hdeg])
      (by rw[hlift_eq,hwdeg_lift]) k
      (fun i=> ⟨(htw_lift f_coord i (k i)).1 (hvan i),fun _=>
       (htw_lift f_coord i (k i)).2 (B6401PointSurplus.exists_twCoeff_exactTwOrd (hLoc_ne i))⟩)
      (hpos.trans hsurp) TF_cl (fun P hP=> by
       have hPT:=(Finset.mem_filter.mp hP).1
       exact ⟨(hT P hPT).1,(hT P hPT).2.1,by rw[← hF0_eq];exact (hT P hPT).2.2⟩)
    ·let F:=cLiftZ F₀
     let fc (e:KerDIdx wY W_F 2):=Polynomial.C (f_coord e)
     have eq:F = ∑ e,cC (fc e)*kerDBasisPoly e.1:=by
      rw[← cLiftZ_sum_kerDBasisPoly,← hF0_eq]
     have inv:contactDeriv F=0:=by
      apply ((mem_kerD_iff_exists_unique_coords (wY:=wY) (W:=W_F) (s:=2) (by decide) F).mpr ?_).1
      refine ⟨fc,eq, ?_⟩
      intro c hc;funext i
      rw[← B6402SeedCoordinates.coord_sum (by decide:0<wY) c i,← hc,eq,
       B6402SeedCoordinates.coord_sum (by decide:0<wY)]
     have sd:F.natDegree=2:=hdeg_lift.trans hdeg
     have inputSeed:wYZ 1 F≤194:=scalar_wYZ1_le_194 hW F₀ hD hdeg.le le_rfl
     have seed:mixed 1 F≤196:=by
      apply (B6402MixedDegree.at_most_input 1 F).trans
      rw[sd,one_mul];omega
     have line (i:I):linePow u (fun _=> 0) 1 i=Polynomial.C (u i):=by simp[linePow]
     let model:B6407WeightedQuadratic.Model u (fun _=> 0):={
      WF:=W_F,fc:=fc,F:=F,eq:=eq,weight:=hwdeg_lift,slope:=sd,invariant:=inv,
      irreducible:=B6402ScalarLift.irreducible F₀ hirr,lifted:=hirr_rat,k:=k,
      ord:=fun i=> by simpa only [line,B6402PrimarySystem.localized,fc] using (htw_lift f_coord i (k i)).1 (hvan i),
      exactOrd:=fun i=> by simpa only [line,B6402PrimarySystem.localized,fc] using
       (htw_lift f_coord i (k i)).2 (B6401PointSurplus.exists_twCoeff_exactTwOrd (hLoc_ne i)),
      lower:=hWF_lo }
     have count:=fun {bound H} room priced equation=>
      scalar_of_recovery_equation model rfl (bound:=bound) (H:=H) room priced equation
       TF_cl (fun P hP=> (hT P (Finset.mem_filter.mp hP).1).1)
       (fun P hP=> (hT P (Finset.mem_filter.mp hP).1).2.1)
       (fun P hP=> (hT P (Finset.mem_filter.mp hP).1).2.2)
       (fun P hP=> (Finset.mem_filter.mp hP).2.1)
     have seedRoom:mixed 1 model.F≤197:=seed.trans (by decide)
     have tiny:TF_cl.card≤99950:=by
      rcases recovery with ⟨d2,dg,d1,ds,mode,l,uq,cover,rr,g,lo,hi,gl,gu,prof⟩ |
       ⟨lo,hi,prof⟩
      ·obtain ⟨p,ok,price,rfl,rfl,rfl,rfl,rfl,low,high⟩:=cover _ lo hi
       exact count (by rw[BF64.card_ext3];exact price.2.2) price.2.1
        (B6410TiltedT3.from_plan model seedRoom p ok rr (fits u P₀) g low high gl gu prof)
      ·rcases le_total ((W_F:ℚ)/wY) (239/100) with cut0 | cut0
       ·exact count (by rw[BF64.card_ext3];exact B6410TiltedT3.Sector0.t2Priced.2.2)
         B6410TiltedT3.Sector0.t2Priced.2.1
         (B6410TiltedT3.Sector0.from_t2_recovery model seedRoom (fits u P₀) lo cut0 prof)
       rcases le_total ((W_F:ℚ)/wY) (5/2) with cut1 | cut1
       ·exact count (by rw[BF64.card_ext3];exact B6410TiltedT3.Sector1.t2Priced.2.2)
         B6410TiltedT3.Sector1.t2Priced.2.1
         (B6410TiltedT3.Sector1.from_t2_recovery model seedRoom (fits u P₀) cut0 cut1 prof)
       rcases le_total ((W_F:ℚ)/wY) (13/5) with cut2 | cut2
       ·exact count (by rw[BF64.card_ext3];exact B6410TiltedT3.Sector2.t2Priced.2.2)
         B6410TiltedT3.Sector2.t2Priced.2.1
         (B6410TiltedT3.Sector2.from_t2_recovery model seedRoom (fits u P₀) cut1 cut2 prof)
       rcases le_total ((W_F:ℚ)/wY) (27/10) with cut3 | cut3
       ·exact count (by rw[BF64.card_ext3];exact B6410TiltedT3.Sector3.t2Priced.2.2)
         B6410TiltedT3.Sector3.t2Priced.2.1
         (B6410TiltedT3.Sector3.from_t2_recovery model seedRoom (fits u P₀) cut2 cut3 prof)
       rcases le_total ((W_F:ℚ)/wY) (14/5) with cut4 | cut4
       ·exact count (by rw[BF64.card_ext3];exact B6410TiltedT3.Sector4.t2Priced.2.2)
         B6410TiltedT3.Sector4.t2Priced.2.1
         (B6410TiltedT3.Sector4.from_t2_recovery model seedRoom (fits u P₀) cut3 cut4 prof)
       ·exact count (by rw[BF64.card_ext3];exact B6410TiltedT3.Sector5.t2Priced.2.2)
         B6410TiltedT3.Sector5.t2Priced.2.1
         (B6410TiltedT3.Sector5.from_t2_recovery model seedRoom (fits u P₀) cut4 hi prof)
     exact tiny.trans (by decide)
   ·rw[Finset.not_nonempty_iff_eq_empty.mp hemp,Finset.card_empty];omega
  omega
end ProximityPrize.SubmissionBinaryLower.B6410ScalarListHelpers
end
end Batch68GroupOfScalarListDeg23_6410
