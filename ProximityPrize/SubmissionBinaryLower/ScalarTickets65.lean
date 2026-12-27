import ProximityPrize.SubmissionBinaryLower.FastF73
import ProximityPrize.SubmissionBinaryLower.LineH74
import ProximityPrize.SubmissionBinaryLower.LineH73
import ProximityPrize.SubmissionBinaryLower.LineH72
import ProximityPrize.SubmissionBinaryLower.LineH71
import ProximityPrize.SubmissionBinaryLower.LateTerminalMove71
import ProximityPrize.SubmissionBinaryLower.PayBypass69
import ProximityPrize.SubmissionBinaryLower.LineG68
import ProximityPrize.SubmissionBinaryLower.LineH70
import ProximityPrize.SubmissionBinaryLower.LineE68
import ProximityPrize.SubmissionBinaryLower.FourthABBill49
import ProximityPrize.SubmissionBinaryLower.FourthCollision48
import ProximityPrize.SubmissionBinaryLower.NoOverlap60

import ProximityPrize.SubmissionBinaryLower.GroupOfFourthLinearJet47
set_option Elab.async false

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
  (wh:g.WF≤5607050)
  (side:AbSide47 x p B) (pa:Span47.Param47 S 84 f.a)
  (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (gap65:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<80501):
  let D:=(x.d u.z u.hz.mem).D
  D.n0+D.n1+D.n3≤95486∧D.n0+Tloss47 D v.t≤10950 ∧
  Window63 (N47.H D) D.n0 D.n1 D.n3 (3*((p.r u.z).natDegree+v.t.natDegree+excess v u.z)+2*(2001+D.n0+Tloss47 D v.t)) ∧
  (∀ l c:ℕ,l≤D.n0 → 92700≤D.n0+D.n1+D.n3 →
   Graph47.Ledger.shade49 D (p.r u.z) v.t U (excess v u.z)
    (2001+l+Tloss47 D v.t) c 504) ∧
  AlphaTerminalLog6430.JoinedLedger68 D v.t (p.r u.z).natDegree U.natDegree (excess v u.z) (p.r u.z) U
   (fun l c=>c≤(p.r u.z).natDegree∧cohort53 W u.tag47 (fun y=>(Motion48.gap u y).natDegree) (Motion48.mass g Az) l c) false (Motion48.Pool71 u W (Motion48.mass g Az) (x.d u.z u.hz.mem).D.n0):=by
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
 have dsp (f:Twin s):p.r u.z^12*U^7∣f.E*f.C0^2:=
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
 -- One family of residue classes is enough for every label left by
 -- the first test. The short branch only needs the original cohort.
 have packetProof (l limit ℓ:ℕ) (hc53:qual l limit) (le:ℓ=min d.D.n0 (l+9))
   (c bonus:ℕ) (blocked:researchShort71 s v.t (p.r u.z) U (excess v u.z) limit ℓ→False):
   seekPacket71 s v.t (p.r u.z) U (excess v u.z) c d.D.n0 bonus (Motion48.Pool71 u W (Motion48.mass g Az) (x.d u.z u.hz.mem).D.n0 c bonus):=by
  intro f fc rd cheap lim gate fl
  have cap71:∀i,g.k i≤3:=fun i=>by rw[←d.orders];exact x.kcap u.z u.hz.mem i
  have bound71 (y:K):Motion48.mass g Az y≤d.D.n0:=
   (Motion48.mass_low (g:=g) (y:=y) Az).trans (B6407GateOrdinary.same_counts d cap71).1.ge
  by_cases wz:wedge71 p=0
  ·obtain ⟨cohortSet,sub,many,cut,mass⟩:=hc53
   have lm (y:K) (hy:y∈cohortSet):Motion48.mass g Az y≤ℓ:=by
    rw[le]
    exact le_min (bound71 y) (mass y hy)
   exact False.elim (blocked (u.activateShort71 x hq ch lm (fun i hi=>all i (sub hi)) many
    (le.trans_le (min_le_left _ _)) limit cut wh hu ur hc pa s tp un du cp dsp (fun y h=>gap65 y (sub h)) fl wz))
  intro T₇₁ sub many cut back
  exact u.activatePacket71 (W:=T₇₁) x hq ch (fun y _=>bound71 y) (fun i hi=>all i (sub hi)) many
    le_rfl c cut wh hu ur hc pa s tp un du cp dsp (fun y h=>gap65 y (sub h)) back fl wz f fc rd cheap lim gate
 obtain ⟨sm,led⟩:=AbForce48.aledger49 t tp (p.r u.z) U (excess v u.z) du jG qual H extra (Motion48.Pool71 u W (Motion48.mass g Az) (x.d u.z u.hz.mem).D.n0) packetProof (by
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
 ·change Window63 (N47.H d.D) d.D.n0 d.D.n1 d.D.n3 (3*(r+h+i)+2*(2001+d.D.n0+j))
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
def shiftH74 (hq:q=1∨q=2) (box:Affine60.Box) (bw:box.w=1048575):
 Motion L box:=by
 have v0:v.V.natDegree≤box.w+((p.r u.z).natDegree+v.t.natDegree+excess v u.z):=by
  rw[bw]
  unfold excess wY
  omega
 exact ⟨p.r₀.map μ,p.r₁.map μ,(u.denom u.z).map μ,(C (u.z^q)*v.V).map μ,v.V.map μ,
   1200,(p.r u.z).natDegree,(p.r u.z).natDegree+v.t.natDegree+excess v u.z,
   natDegree_map_le.trans (Motion48.valence u hq).1,natDegree_map_le.trans (Motion48.valence u hq).2,
   natDegree_map_le.trans (natDegree_mul_le.trans (Nat.le_add_right _ _)),
   natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans v0),natDegree_map_le.trans v0⟩
theorem shift_worksH74 (hq:q=1∨q=2) (box:Affine60.Box) (bw:box.w=1048575) (ad:u.Admit B g a):
 let N:=u.shiftH74 hq box bw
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
theorem label_budgetH70 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH70 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.Express60 A R a i)
 (no:¬Motion48.Bill u x U (excess v u.z) a):
 b.RoomH70 M∧5*(b.boxH70 M).W<b.rewardH70 M i+5*(9150*Motion48.mass g Az a+
  20000*Tloss47 (x.d u.z u.hz.mem).D v.t+2790*(Motion48.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.actual_degree60 e
 refine b.rebateH70 ground graph (x.chart u.z u.hz.mem) pay (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (zeros_card60 d) hi _ _ ?_ kg deg ?_ no
 ·rw[←zeros_card60 d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.clean_fit50 x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.fit_tag60 _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem label_budgetH71 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH71 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.Express60 A R a i)
 (no:¬Motion48.Bill u x U (excess v u.z) a):
 b.RoomH71 M∧5*(b.boxH71 M).W<b.rewardH71 M i+5*(8334*Motion48.mass g Az a+
  20000*Tloss47 (x.d u.z u.hz.mem).D v.t+2790*(Motion48.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.actual_degree60 e
 refine b.rebateH71 ground graph (x.chart u.z u.hz.mem) pay (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (zeros_card60 d) hi _ _ ?_ kg deg ?_ no
 ·rw[←zeros_card60 d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.clean_fit50 x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.fit_tag60 _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem label_budgetH74 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH74 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.Express60 A R a i)
 (no:¬Motion48.Bill u x U (excess v u.z) a):
 b.RoomH74 M∧5*(b.boxH74 M).W<b.rewardH74 M i+5*(10100*Motion48.mass g Az a+
  20000*Tloss47 (x.d u.z u.hz.mem).D v.t+1200*(Motion48.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.actual_degree60 e
 refine b.rebateH74 ground graph (x.chart u.z u.hz.mem) pay (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (zeros_card60 d) hi _ _ ?_ kg deg ?_ no
 ·rw[←zeros_card60 d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.clean_fit50 x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.fit_tag60 _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem label_budgetH73 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH73 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.Express60 A R a i)
 (no:¬Motion48.Bill u x U (excess v u.z) a):
 b.RoomH73 M∧5*(b.boxH73 M).W<b.rewardH73 M i+5*(8480*Motion48.mass g Az a+
  20000*Tloss47 (x.d u.z u.hz.mem).D v.t+2790*(Motion48.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.actual_degree60 e
 refine b.rebateH73 ground graph (x.chart u.z u.hz.mem) pay (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (zeros_card60 d) hi _ _ ?_ kg deg ?_ no
 ·rw[←zeros_card60 d]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 have fit:=u.clean_fit50 x hq ch all sz a ha
 exact fit.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (u.fit_tag60 _ (all _ ha) e) (Finset.Subset.refl _))) _) _)
theorem label_budgetH72 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH72 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (ha:a∈W) (hi:i∈H) (e:u.Express60 A R a i)
 (no:¬Motion48.Bill u x U (excess v u.z) a):
 b.RoomH72 M∧5*(b.boxH72 M).W<b.rewardH72 M i+5*(10328*Motion48.mass g Az a+
  20000*Tloss47 (x.d u.z u.hz.mem).D v.t+2790*(Motion48.gap u a).natDegree):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨kg,deg⟩:=u.actual_degree60 e
 refine b.rebateH72 ground graph (x.chart u.z u.hz.mem) pay (by intro k hk;rw[d.orders];exact (Finset.mem_filter.mp hk).2) (zeros_card60 d) hi _ _ ?_ kg deg ?_ no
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
 ∃E⊆W,W.card≤E.card+2723260725∧∃(H:Finset K) (A R:K→ K[X]) (G:K[X]) (ρ:K→ K),
 Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) (2001+2097152) ∧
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
   (loss:=2001+2097152) (by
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
 have cap:((W\E).image u.tag47).card ≤28520:=by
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
  change q*362279250<_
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
theorem close_affineH70 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH70 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.Express60 A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬Motion48.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.active60 M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈zeros60 g,¬u.wrong60 x i a)
 (room:b.RoomH70 M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.place60 x hq ch all sz b real avoid
 let N:=u.shift68 hq (b.boxH70 M) rfl
 let p₀:=b.marksH70 f₁ f₂ u₀ u₁ M
 have enough:Affine60.billT (b.boxH70 M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxH70 M).w)<Fintype.card (Col (b.boxH70 M)):=
   b.priceH70 ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (zeros_card60 d) room
 have size:q*(b.boxH70 M).T<Fintype.card K:=by
  change q*339828630<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH70 M)→ L) (ok:Meets p₀ c) (tests:Affine60.tests c N.matrix) (a:K) (ha:a∈E):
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
  obtain ⟨cut,cu,cv,gap⟩:=u.shift_works68 hq (b.boxH70 M) rfl ad
  refine b.sweepH70 ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((Motion48.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.pole_clear60 a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.label_budgetH70 x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=Affine60.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (zeros60 g) (oneLive60 d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payH70 hq room (zeros60 g) (zeros_card60 d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.insured0_H70 f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.insured1_H70 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.insuredJ_H70 f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 12100≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.insuredH70 ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.insured3_H70 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 12100≤18000 by decide).trans hj
theorem close_affineH71 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH71 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.Express60 A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬Motion48.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.active60 M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈zeros60 g,¬u.wrong60 x i a)
 (room:b.RoomH71 M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.place60 x hq ch all sz b real avoid
 let N:=u.shift68 hq (b.boxH71 M) rfl
 let p₀:=b.marksH71 f₁ f₂ u₀ u₁ M
 have enough:Affine60.billT (b.boxH71 M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxH71 M).w)<Fintype.card (Col (b.boxH71 M)):=
   b.priceH71 ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (zeros_card60 d) room
 have size:q*(b.boxH71 M).T<Fintype.card K:=by
  change q*340000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH71 M)→ L) (ok:Meets p₀ c) (tests:Affine60.tests c N.matrix) (a:K) (ha:a∈E):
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
  obtain ⟨cut,cu,cv,gap⟩:=u.shift_works68 hq (b.boxH71 M) rfl ad
  refine b.sweepH71 ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((Motion48.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.pole_clear60 a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.label_budgetH71 x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=Affine60.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (zeros60 g) (oneLive60 d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payH71 hq room (zeros60 g) (zeros_card60 d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.insured0_H71 f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.insured1_H71 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.insuredJ_H71 f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 11284≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.insuredH71 ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.insured3_H71 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 11284≤17184 by decide).trans hj
theorem close_affineH74 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH74 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.Express60 A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬Motion48.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.active60 M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈zeros60 g,¬u.wrong60 x i a)
 (room:b.RoomH74 M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.place60 x hq ch all sz b real avoid
 let N:=u.shiftH74 hq (b.boxH74 M) rfl
 let p₀:=b.marksH74 f₁ f₂ u₀ u₁ M
 have enough:Affine60.billT (b.boxH74 M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxH74 M).w)<Fintype.card (Col (b.boxH74 M)):=
   b.priceH74 ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (zeros_card60 d) room
 have size:q*(b.boxH74 M).T<Fintype.card K:=by
  change q*380000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH74 M)→ L) (ok:Meets p₀ c) (tests:Affine60.tests c N.matrix) (a:K) (ha:a∈E):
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
  obtain ⟨cut,cu,cv,gap⟩:=u.shift_worksH74 hq (b.boxH74 M) rfl ad
  refine b.sweepH74 ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((Motion48.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.pole_clear60 a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.label_budgetH74 x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=Affine60.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (zeros60 g) (oneLive60 d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payH74 hq room (zeros60 g) (zeros_card60 d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.insured0_H74 f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.insured1_H74 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.insuredJ_H74 f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 11608≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.insuredH74 ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.insured3_H74 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 11608≤17508 by decide).trans hj
theorem close_affineH73 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH73 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.Express60 A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬Motion48.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.active60 M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈zeros60 g,¬u.wrong60 x i a)
 (room:b.RoomH73 M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.place60 x hq ch all sz b real avoid
 let N:=u.shift68 hq (b.boxH73 M) rfl
 let p₀:=b.marksH73 f₁ f₂ u₀ u₁ M
 have enough:Affine60.billT (b.boxH73 M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxH73 M).w)<Fintype.card (Col (b.boxH73 M)):=
   b.priceH73 ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (zeros_card60 d) room
 have size:q*(b.boxH73 M).T<Fintype.card K:=by
  change q*381586166<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH73 M)→ L) (ok:Meets p₀ c) (tests:Affine60.tests c N.matrix) (a:K) (ha:a∈E):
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
  obtain ⟨cut,cu,cv,gap⟩:=u.shift_works68 hq (b.boxH73 M) rfl ad
  refine b.sweepH73 ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((Motion48.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.pole_clear60 a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.label_budgetH73 x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=Affine60.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (zeros60 g) (oneLive60 d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payH73 hq room (zeros60 g) (zeros_card60 d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.insured0_H73 f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.insured1_H73 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.insuredJ_H73 f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 11430≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.insuredH73 ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.insured3_H73 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 11430≤17330 by decide).trans hj
theorem close_affineH72 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
 (all:∀y∈W,u.Admit B g y) (sz:6≤W.card)
 (pay:AccountH72 (x.d u.z u.hz.mem).D (p.r u.z) v.t U (excess v u.z))
 {s:ℕ} (graph:Graph47 (x.d u.z u.hz.mem).D H A R (p.r u.z) v.t U G (excess v u.z) s)
 (b:Ledger H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G (excess v u.z) (zeros60 g))
 (ground:Ground M H (x.d u.z u.hz.mem).D A R (p.r u.z) v.t U G)
 (real:∀a∈E,ρ a∈H∧u.Express60 A R a (ρ a)) (sub:E⊆W)
 (no:∀a∈W,¬Motion48.Bill u x U (excess v u.z) a)
 (avoid:∀a∈E,∀o∈b.active60 M,zmap o (p.r a)≠0)
 (clear:∀a∈E,∀i∈zeros60 g,¬u.wrong60 x i a)
 (room:b.RoomH72 M) (big:1000000000≤E.card):
 FamilyPayment u₀ u₁ q E P Az (4282000000000000000*q):=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨f₁,f₂,pmark,across⟩:=u.place60 x hq ch all sz b real avoid
 let N:=u.shift68 hq (b.boxH72 M) rfl
 let p₀:=b.marksH72 f₁ f₂ u₀ u₁ M
 have enough:Affine60.billT (b.boxH72 M).T p₀+Fintype.card (TriangleW N.m N.cap (b.boxH72 M).w)<Fintype.card (Col (b.boxH72 M)):=
   b.priceH72 ground f₁ f₂ u₀ u₁ graph.clear (x.kcap u.z u.hz.mem) (zeros_card60 d) room
 have size:q*(b.boxH72 M).T<Fintype.card K:=by
  change q*340000000<_
  have:=Finset.card_le_univ E
  omega
 have hit (c:Col (b.boxH72 M)→ L) (ok:Meets p₀ c) (tests:Affine60.tests c N.matrix) (a:K) (ha:a∈E):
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
  obtain ⟨cut,cu,cv,gap⟩:=u.shift_works68 hq (b.boxH72 M) rfl ad
  refine b.sweepH72 ground f₁ f₂ u₀ u₁ N rfl ck ok tests ((Motion48.gap u a).map μ)
   (natDegree_map_le.trans (w.pd _ ad.good.mem)) cut cu cv gap
   (fun o ho=>u.pole_clear60 a o (avoid a ha o ho)) ?_
  rw[natDegree_map]
  exact (u.label_budgetH72 x hq ch all sz pay graph b ground (sub ha) hi ex nd).2
 obtain ⟨Q,n,deg,ht,wt,van,mark⟩:=Affine60.gate p₀ N q (by omega) enough size E P hit
 have disj:Disjoint (zeros60 g) (oneLive60 d.D v.t):=by
  refine Finset.disjoint_left.mpr fun i h0 h1=>?_
  have hk0:d.D.k i=0:=by rw[d.orders];exact (Finset.mem_filter.mp h0).2
  have hk1:d.D.k i=1:=(Finset.mem_filter.mp h1).2.1
  omega
 refine b.payH72 hq room (zeros60 g) (zeros_card60 d) disj n deg ht wt van ?_ ?_ ?_
 ·intro i hi
  exact mark _ _ _ _ (b.insured0_H72 f₁ f₂ u₀ u₁ i hi)
 ·intro i hi
  obtain ⟨k,hk,hj⟩:=b.insured1_H72 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨(Finset.mem_filter.mp hj).2.2,.inl (Finset.mem_filter.mp hj).2.1⟩)) i hi
  exact hk.trans (mark _ _ _ _ hj)
 ·intro i h0 h1
  have hcap:d.D.k i≤3:=x.kcap u.z u.hz.mem i
  have hk0:d.D.k i≠0:=fun h=>h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];exact h⟩)
  by_cases hk1:d.D.k i=1
  ·have htz:v.t.eval (BinaryIRSProfile.domain i)=0:=by
    by_contra htn
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htn⟩)
   have hj:=mark _ _ _ _ (b.insuredJ_H72 f₁ f₂ u₀ u₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk1,htz⟩))
   exact (show 13278≤20000 by decide).trans hj
  by_cases hk2:d.D.k i=2
  ·exact mark _ _ _ _ (b.insuredH72 ground f₁ f₂ u₀ u₁
     (fun j hj=>pmark j (.inl (Finset.mem_filter.mp hj).2)) i
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk2⟩))
  have hk3:d.D.k i=3:=by omega
  have htn:v.t.eval (BinaryIRSProfile.domain i)≠0:=graph.clear i (by change 2≤d.D.k i;omega)
  have hj:=mark _ _ _ _ (b.insured3_H72 ground f₁ f₂ u₀ u₁
    (fun j hj=>pmark j (.inr ⟨graph.clear j (by have:=(Finset.mem_filter.mp hj).2;omega),.inr (Finset.mem_filter.mp hj).2⟩)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk3⟩) htn)
  exact (show 13278≤19178 by decide).trans hj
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
  rcases pay.split68 graph.tn (Projective47.boost_le72 ct (u.pr_t x hq ch)) with ac|ac|ac|ac|ac|ac|ac|ac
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
  ·have room:=(u.label_budgetH70 x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.active_sizeH70 M room,fun E sE avoid clear bigE=>
     u.close_affineH70 x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
  ·have room:=(u.label_budgetH71 x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.active_sizeH71 M room,fun E sE avoid clear bigE=>
     u.close_affineH71 x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
  ·have room:=(u.label_budgetH72 x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.active_sizeH72 M room,fun E sE avoid clear bigE=>
     u.close_affineH72 x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
  ·have room:=(u.label_budgetH73 x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.active_sizeH73 M room,fun E sE avoid clear bigE=>
     u.close_affineH73 x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
     (sE.trans sub) no avoid clear room bigE⟩
  ·have room:=(u.label_budgetH74 x hq ch all sz ac graph b ground (sub h) (real _ h).1
     (real _ h).2 (no _ (sub h))).1
   exact ⟨b.active_sizeH74 M room,fun E sE avoid clear bigE=>
     u.close_affineH74 x hq ch all sz ac graph b ground (fun a h=>real a (sE h))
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
  (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<80501)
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
   Window63 (N47.H D) D.n0 D.n1 D.n3 (3*((p.r u.z).natDegree+v.t.natDegree+excess v u.z)+2*(2001+D.n0+Tloss47 D v.t)):=by
  have small:=t.1.weighted52.2.1
  have few:=t.1.weighted52.2.2.1
  have hits:=Tloss47_t (x.d u.z u.hz.mem).D (u.pr_t x hq ch).tn
  have room:=led.bounds.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,short,_⟩:=t.1
  exact Next65.jointWidth73 short small few hits room
 have first:∀Lw⊆M,Set.InjOn u.tag47 Lw→Lw.card≤187200000000000000:=by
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
    510 (by decide) (by
     have small:=t.1.weighted52.2.1
     have few:=t.1.weighted52.2.2.1
     dsimp only; clear * - small few;omega)
    (fun _ h=>fee _ (sub h))).trans (by decide)
  omega
 obtain ⟨A,sa,sn,im⟩:=collisionAffine48 price x hq u ch M aw bad (fun y h=>gap52 y (sm h)) first
 exact ⟨E,subE.trans Finset.sdiff_subset,pay,A,sa.trans subM,by omega,im⟩
private theorem splitCohort53 {α β:Type} [DecidableEq α] [DecidableEq β]
  (W:Finset α) (tag:α→β) (gap mass:α→ℕ) (bound:∀y∈W,mass y≤10950):
  ∃U⊆W,(∀y∈U,cohort53 W tag gap mass (mass y) (gap y)) ∧
     ((W\U).image tag).card≤100000000000000:=by
 let U:=W.filter fun y=>cohort53 W tag gap mass (mass y) (gap y)
 refine ⟨U,Finset.filter_subset _ _,fun _ h=>(Finset.mem_filter.mp h).2,?_⟩
 let H (i:ℕ):=(W\U).filter fun y=>mass y/10=i
 have small (i:ℕ) (hi:i∈Finset.range 1096):((H i).image tag).card≤90000010000:=by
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
 have sub:(W\U).image tag⊆(Finset.range 1096).biUnion fun i=>(H i).image tag:=by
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
  (first:∀A⊆M,Set.InjOn tag A→A.card≤187100000000000000):
  ∀A⊆M∪R,Set.InjOn tag A→A.card≤187200000000000000:=by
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
  (size:U.card≤M.card+E.card+200000000000)
  (small:((W\U).image tag).card≤100000000000000)
  (first:∀A⊆M,Set.InjOn tag A→A.card≤187100000000000000):
  ∃joined⊆W\E,W.card≤joined.card+E.card+200000000000 ∧
   ∀A⊆joined,Set.InjOn tag A→A.card≤187200000000000000:=by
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
  (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<80501)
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
 have wh:g.WF≤5607050:=by
  obtain ⟨_,input⟩:=side.1 u.z u.hz.mem
  have gg:=(input.narrow).1
  rw[(x.d u.z u.hz.mem).weight] at gg
  omega
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0<W.card)
 have ur:U∣p.r u.z^98000:=dvd_trans (u.u_dvd50 x ch (all y hy) hu ur0) (dvd_pow_self _ (by decide))
 obtain ⟨sm,lo,diag,cheap,led⟩:=u.ab_ledger49 x hq ch all sz wh side pa hu ur hc gap52
 let d:=x.d u.z u.hz.mem
 have cap:∀i,g.k i≤3:=fun i=>by rw[←d.orders];exact x.kcap u.z u.hz.mem i
 have bound (y:K) (_:y∈W):Motion48.mass g Az y≤10950:=by
  apply ((Motion48.mass_low (g:=g) (y:=y) Az).trans (B6407GateOrdinary.same_counts d cap).1.ge).trans
  exact (Nat.le_add_right _ _).trans lo
 obtain ⟨Low,lowSub,lowCut,small⟩:=splitCohort53 W u.tag47 (fun y=>(Motion48.gap u y).natDegree)
  (Motion48.mass g Az) bound
 obtain ⟨E,subE,M,subM,ms,pay,fee⟩:=Motion48.sliceBoth68 u x led hq win wh
  (fun y h=>⟨u.gapBound52 (all y (lowSub h)).mem,lowCut y h⟩)
  (fun y h=>gap52 y (lowSub h)) (fun y h=>all y (lowSub h)) pa rfl lowSub
 have mW:M⊆W:=subM.trans (Finset.sdiff_subset.trans lowSub)
 have first:∀Lw⊆M,Set.InjOn u.tag47 Lw→Lw.card≤187100000000000000:=by
  intro Lw sub inj
  by_cases big:6≤ Lw.card
  ·exact u.g_small48 x hq ch pa (fun _ h=>all _ (mW (sub h))) big inj hu ur hc (by have:=led.room;omega) diag cheap 507 (by decide) (fun _=>le_rfl) (fun _ h=>fee _ (sub h))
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
theorem move_core_cap48 [ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (cut T₀ U:K[X]) (cn:cut≠0) (tn:T₀≠0) (un:U≠0)
  (input:NativeInputs A r)
  (low:D.n0+D.n1≤19000)
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤315865000+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤319150000+1145*(D.n3:ℤ))
  (fitCase:(FitsBare69 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∧ (((Fits60 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∨ T60.FastRoute73 A B r) ∧ ¬T60.Bypass69 A B r) ∨ T60.Bypass69 A B r)))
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
   33295*(B6407H16Total.nativeExceptional D:ℤ)<292812000000)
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
 obtain ⟨fit65,path69⟩:=fitCase
 have cheap:evenObjective47 (terminalCoordinates A B r)
   ((denominator (D.gj 2)).natDegree:ℚ)<290683 :=
  lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
 obtain ⟨data⟩:=A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=native_degree_rows data input
 have hz:=reduced_leading_coordinate (A:=A) (B:=B) (r:=r)
 have hshort:let x:=terminalCoordinates A B r
        1000*x 1+1300*(2*x 4+x 5)≤315865000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have htight:let x:=terminalCoordinates A B r
        1000*x 1+1317*(x 4+x 5)≤319150000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have core:BareCore69 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ):=
  ⟨rows,hz,hshort,htight,cheap,lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
   lt_of_not_ge (fun h=>no (Or.inl h))⟩
 have ta:Move48.tail51 (terminalCoordinates A B r)
   ((denominator (D.gj 2)).natDegree:ℚ) (B6407H16Total.nativeExceptional D):=by
  refine ⟨by positivity,?_⟩
  have c:=Int.cast_lt (R:=ℚ).mpr tail
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have mv:MoveBare69 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)
   (B6407H16Total.nativeExceptional D) cut.natDegree T₀.natDegree U.natDegree ix sl (B6407Prefix.Sphere47.earnedBack71 D cut T₀ U):=
  ⟨core,ta,native_roof_rows48 e data input,by positivity,by positivity,by positivity,
   by positivity,by exact_mod_cast si,
   by simp only[terminalCoordinates];exact_mod_cast ht,
   by simp only[terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr ha;push_cast at xx;linarith only[xx],
   by simp only[terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr hb;push_cast at xx;linarith only[xx],
   by simp only[terminalCoordinates];have xx:=Int.cast_le (R:=ℚ) |>.mpr hm;push_cast at xx ⊢;exact xx,
   by positivity,by unfold B6407Prefix.Sphere47.earnedBack71;exact_mod_cast Nat.le_add_left (U.natDegree+9*T₀.natDegree) (back49 D cut T₀ U)⟩
 have cross3:1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((denominator (D.gj 2)).natDegree:ℤ)<281528000000:=by
  by_contra! h
  apply bad
  unfold CrossObjective6430
  iterate 3 right
  left
  have ee:=Int.natCast_nonneg (B6407H16Total.nativeExceptional D)
  linarith only[h,ee]
 have spend:Price72 ((terminalCoordinates A B r) 1) ((terminalCoordinates A B r) 4)
   ((terminalCoordinates A B r) 5) ((terminalCoordinates A B r) 6)
   cut.natDegree T₀.natDegree U.natDegree ix (B6407Prefix.Sphere47.earnedBack71 D cut T₀ U) (B6407NativePlace.poleBoost72 T₀):=by
  rcases path69 with ⟨fitFull,nb⟩|hp
  ·obtain ⟨cor,extra⟩:=(terminal_move_reduction47 cut (T₀^2*U) T₀ tn cn (mul_ne_zero (pow_ne_zero _ tn) un) moved input zero nb short39 tight42 extra65 (by by_contra h;exact bad (eighth_or_paid64 A B r h))).resolve_left no
   rw[natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow] at extra
   push_cast at extra
   apply Price72.monoBack (back:=(rebate49 D cut (T₀^2*U):ℚ)) (by
     apply Nat.cast_le.mpr
     unfold B6407Prefix.Sphere47.earnedBack71 back49
     omega)
   have special73 (route:T60.FastRoute73 A B r) :
       Price72 ((terminalCoordinates A B r) 1) ((terminalCoordinates A B r) 4)
        ((terminalCoordinates A B r) 5) ((terminalCoordinates A B r) 6)
        cut.natDegree T₀.natDegree U.natDegree ix (rebate49 D cut (T₀^2*U):ℚ) (B6407NativePlace.poleBoost72 T₀):=by
    have sp73:=route.2.2 cut (T₀^2*U) T₀ tn cn (mul_ne_zero (pow_ne_zero _ tn) un) moved
    dsimp only at sp73
    rw[natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow] at sp73
    push_cast at sp73
    exact activeF128y60 (P:=128) (x:=terminalCoordinates A B r) (boost:=B6407NativePlace.poleBoost72 T₀)
     (z:=((denominator (D.gj 2)).natDegree:ℚ))
     (by decide) (by unfold B6430Wall1R.Point39.Levels53;decide) extra65.short63 extra65 fit65
     (by simp only[terminalCoordinates];exact_mod_cast low)
     (by simp only[terminalCoordinates];exact_mod_cast cross3) (mv.withCorrection cor (by positivity)) (by exact_mod_cast degree)
     route.1 route.2.1 (by positivity) (by
       exact_mod_cast (show B6407NativePlace.poleBoost72 T₀≤50*T₀.natDegree by unfold B6407NativePlace.poleBoost72;omega)) sp73.plainB
   rcases fitFull with fitFull|route
   ·rcases extra with extra|route
    ·exact spend60 (x:=terminalCoordinates A B r) (boost:=B6407NativePlace.poleBoost72 T₀)
       (z:=((denominator (D.gj 2)).natDegree:ℚ))
       extra65 fitFull (by simp only[terminalCoordinates];exact_mod_cast low)
       (by simp only[terminalCoordinates];exact_mod_cast cross3) (mv.withCorrection cor (by positivity)) (by exact_mod_cast degree) (by positivity) (by
         exact_mod_cast (show B6407NativePlace.poleBoost72 T₀≤50*T₀.natDegree by unfold B6407NativePlace.poleBoost72;omega)) extra
    exact special73 route
   exact special73 route
  ·have pay:=hp cut (T₀^2*U) T₀ tn cn (mul_ne_zero (pow_ne_zero _ tn) un) moved
   rw[natDegree_mul (pow_ne_zero 2 tn) un,natDegree_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at pay
   apply Price72.boost72 (by positivity)
   apply Price71.to72
   exact T60.MoveProof69.price extra65 fit65 mv (by exact_mod_cast degree) pay (by
     apply Nat.cast_le.mpr
     unfold B6407Prefix.Sphere47.earnedBack71 back49
     omega)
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
theorem Spec47.ledger48 [ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] {s:KerD45Syzygy D} {wR:f.Rich}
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
   33295*(B6407H16Total.nativeExceptional D:ℤ)<292812000000)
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
theorem priceG60 [ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69]:UnitPriceG60:=by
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
  (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<80501)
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
theorem live_finance48 [ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69]:LinearJet.Pencil.Funding48:=by
 intro D S q f j p z y m s w b h g sp flat c T₀ U V tp cp hu cv du degree ix H
 exact sp.ledger48 b h.1 g flat c tp cp hu cv du degree _ H H.1 H.2.1 h.2
theorem close_main47 [ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69]:Close47:=by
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
 ∃ (l m e:ℤ) (h k p:ℝ),m≤765000∧s≤516∧2*l+(bad D:ℤ)≤871000 ∧
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+s≤ m+2*1479061+1048575 ∧
  s*10000≤e+7*(bad D:ℤ) ∧
  Sphere51.level B l ((e:ℝ)/10000) m h k p N
include a b w
theorem mass66 (ct:ChartNative47 D) (s:ℤ) (B:ℕ)
  (qt:quote66 D (3*(r.natDegree+t.natDegree+ix)+2*loss) s B)
  (fm:∀j∈U,1479061≤good D P S t j C+loss)
  (ok:rate D r t u ix loss s C.card) :
  U.card≤B+7651:=by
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
 have hi:W.card≤7651:=by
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
  U.card≤ B+7651:=by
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
 if cheap then s = 340 ∧ m = 765000
 else ((if z≤7707 then 440000 else 430000):ℤ)-z ≤ 1000*s ∧
      555629628000000 + 2987000000*z < 1100000000*(m-s+1)

private def chain65 (cheap : Bool) (lo : ℤ) : Prop :=
 ∀ z : ℤ, lo ≤ z → z ≤ 95486 →
 ∃ (N : ℕ), 2097152 ≤ (N:ℤ)+z ∧ ∃ (s d m e : ℤ) (x y p : ℝ),
   m ≤ 765000 ∧ s ≤ 516 ∧ 2*d+z ≤ 871000 ∧
   10000*s ≤ e+7*z ∧ band65 cheap z s m ∧
   Sphere51.level 7999999999992349 d ((e:ℝ)/10000) m x y p N

open Sphere51 (level cap c1 c2 c3 c4)
private def ScalarCheck66 (N:ℕ) (d m e a b p:ℤ):Prop:=
 0<d∧0≤e∧0 ≤ m∧0≤a∧0 ≤ b∧(N+2:ℤ)*p≤3*d^2∧
 0≤2*a*10000-e∧0≤(a^2+2*b+p)*10000-2*a*e∧
 0≤2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e)∧
 0 ≤ b^2*10000-2*a*b*e+p*((a^2+2*b+p)*10000-2*a*e)∧
 (N:ℤ)*(m*(m^2+a*m+b)^2)*10000<7999999999992349*
   ((2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e))*d^2-N*e*b^2)
private theorem scalarCheck66 (N:ℕ) (d m e a b p:ℤ) (h:ScalarCheck66 N d m e a b p):
 level 7999999999992349 d ((e:ℝ)/10000) m a b p N:=by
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
 2097152≤(N:ℤ)+lo ∧ m≤765000 ∧ s≤516 ∧ 2*d+hi≤871000 ∧
 10000*s≤e+7*lo ∧
 (if cheap then s=340 ∧ m=765000 else
   ((if lo≤7707 then 440000 else 430000):ℤ)-lo≤1000*s ∧ 555629628000000+2987000000*hi<1100000000*(m-s+1)) ∧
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
private theorem end65 {cheap : Bool} : chain65 cheap 95487 := by
 intro z a b
 omega

private theorem lowChain65 : chain65 true 0 := by
 refine step65 2097152 2588 340 434206 765000 3400000 2372 537287 269701 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2094563 6158 340 432421 765000 3381877 2399 544002 267818 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2090993 11106 340 429947 765000 3356887 2438 553653 265215 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2086045 18008 340 426496 765000 3322251 2493 567131 261593 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2079143 27724 340 421638 765000 3273937 2575 587009 256516 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2069427 41588 340 414706 765000 3205925 2700 616802 249316 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2055563 61762 340 404619 765000 3108877 2902 663811 238936 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2035389 91990 340 389505 765000 2967659 3257 743516 223614 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2005161 95486 340 387757 765000 2756063 40196 10861145 224952 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 exact end65

private theorem highChain65 : chain65 false 0 := by
 refine step65 2097152 6545 440 432227 523330 4400000 750 62763 267248 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2090606 11672 434 429664 537246 4294178 789 73944 264915 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2085479 20110 419 425445 560144 4108289 869 96794 260376 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2077041 27278 410 421861 579600 3959223 954 120775 257048 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2069873 33256 403 418872 595826 3839047 1038 144423 254296 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2063895 38511 397 416244 610089 3737201 1125 168758 251842 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2058640 43200 392 413900 622817 3650416 1213 193305 249649 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2053951 47869 387 411565 635490 3567593 1311 220582 247404 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2049282 52230 383 409385 647329 3494910 1414 249101 245348 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2044921 57290 378 406855 661064 3414383 1548 286049 242841 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2039861 63106 373 403947 676852 3328963 1724 334271 239976 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2034045 70641 367 400179 697307 3228251 1990 406595 236193 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2026510 81190 360 394905 725945 3105506 2446 529168 230864 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2015961 95486 349 387757 764754 2921663 4024 952641 223747 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 exact end65

private theorem failedRate65 {D : KerD45Data} {loss : ℕ}
    (hl : loss ≤ 2001)
    (failed : ¬Graph47.Ledger.rate D 1 1 1 0 loss 340 0) :
    1100000000*((H D:ℤ)+4*((D.n0:ℤ)+D.n1)+↑(2*loss)-4006697) <
    555629628000000 + 2987000000*((D.n0:ℤ)+D.n1+D.n3) := by
 have hx : HeightSlack47 D 0=0 := by unfold HeightSlack47; omega
 unfold Graph47.Ledger.rate at failed
 simp only [hx,natDegree_one] at failed
 have hlow := D.hWF_lo
 norm_num [B6401Params.wY] at hlow
 unfold N47.H
 omega

private theorem jointBranch65 {D : KerD45Data} {loss : ℕ}
    (ex : D.n0+D.n1+D.n3 ≤ 95486) (cheap : Bool)
    (rate : ∀ s m : ℤ, band65 cheap ((D.n0:ℤ)+D.n1+D.n3) s m →
     (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+↑(2*loss)+s ≤ m+2*1479061+1048575 ∧
     Graph47.Ledger.rate D 1 1 1 0 loss s 0) :
    ∃ s : ℤ, Graph47.Ledger.quote66 D (2*loss) s 7999999999992349 ∧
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

/-- The rate implication is needed only when the direct test at 340 fails. -/
theorem jointQuote65 {D : KerD45Data} {loss : ℕ}
    (hl : loss ≤ 2001) (ex : D.n0+D.n1+D.n3 ≤ 95486)
    (diag : H D + 4*(D.n0+D.n1) ≤ 4766873)
    (pay : ∀ s : ℤ, ((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 then 440000 else 430000):ℤ)-((D.n0:ℤ)+D.n1+D.n3) ≤ 1000*s →
     Graph47.Ledger.rate D 1 1 1 0 loss s 0) :
    ∃ s : ℤ, Graph47.Ledger.quote66 D (2*loss) s 7999999999992349 ∧
      Graph47.Ledger.rate D 1 1 1 0 loss s 0 := by
 by_cases ok : Graph47.Ledger.rate D 1 1 1 0 loss 340 0
 · apply jointBranch65 ex true
   intro s m bd
   change s=340 ∧ m=765000 at bd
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
  (fits:∀y∈U,1479061≤((fitsProjective47 D (P y) 1 1)\C).card+(l+2001))
  (signal:∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1))
  (sm:C.card≤D.n0) (none:C.card=0) (nl:l=0):
  U.card≤8000000000000000:=by
 exact layered51 gprice ct cap rt U P inj deg graph l C loC fits signal sm _
   (unitBuy0x8 (by omega) (by omega) (by omega))

open B6401FactorBound (G_val)
open B6407NativePlace in
def ScalarLaw65:Prop:=
 ∀ {u:I→ K} (f:Model u (fun _=>0) 1) (U:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
  5242874≤f.WF → (∀z y,evalZContact f.F z=evalZContact f.F y) → 21000000000<U.card →
  (∀z∈U,G_val f.WF f.k (Az z)<80501) →
  (∀z∈U,∃d:NativeAt f z (P z) (Az z),∃s:KerD45Syzygy d.D,
   (∀i,d.D.k i≤3)∧(GTame47 s∨AbInput47 s)) →
  (U.image P).card<8000000000000001
theorem scalar65 (gprice:UnitPriceG60):ScalarLaw65:=by
 intro u g U P Az low same many gap63 live
 have cap:g.WF≤5664000:=by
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
   1479061≤((fitsProjective47 d.D (P y) 1 1)\(∅:Finset I)).card+2001:=by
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
   have ha:1477060≤e.D.Az.card:=e.D.hAz_card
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
theorem scalarLawBound65 [ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] : ScalarLaw65 :=
 scalar65 B6407NativePlace.Fourth47.Family47.LinearJet.Pencil.priceG60
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitScalarTickets65
