import ProximityPrize.SubmissionBinaryLower.MuLine65
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} {s:f.Span47}
namespace Square
open B6407NativeLabelAssembly
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
namespace Batch
namespace Pen
variable {b:Batch g p i} (l:Pen b)
section
theorem externalFour65 {z:K} (h:z∈l.V) (x:F) (ht:v4 i x b.T=0):
 2*v4 i x (l.L z)-v4 i x (b.m z)≤v4 i x (l.L z) ∧
 6*(2*v4 i x (l.L z)-v4 i x (b.m z))≤4*v4 i x (l.L z)+v4 i x (core60 (f:=f) z):=by
 let y:=b.row z (l.sub h)
 obtain ⟨n,t,_,_⟩:=b.external60 (l.sub h) x ht
 have e:=l.mv60 h x
 have v:=y.va i x
 rw[←b.me (l.sub h)] at v
 have j:=y.vj i x
 have d:=vnn i x r.l
 have k:=vnn i x (f.b z)
 obtain ⟨a,c⟩:=l.coreOrd60 h x
 have u:=l.L60 h x
 have mn:=vnn i x (b.m z)
 have cn:=vnn i x (core60 (f:=f) z)
 unfold y at *
 omega

variable (w:Fin 4→K) (hw:∀j,w j∈l.V)
def UFour65 (x:F) (j:Fin 4):=v4 i x (l.L (w j))
def YFour65 (x:F) (j:Fin 4):=2*l.UFour65 w x j-v4 i x (b.m (w j))
def RFour65 (x:F) (j:Fin 4):=(v4 i x (b.row (w j) (l.sub (hw j))).E+min 1 (v4 i x Ndom))/2
def CFour65 (x:F) (j:Fin 4):=v4 i x (core60 (f:=f) (w j))

variable (d:Fin 4→ℤ)
def fee65 (x:F) (j:Fin 4):=d j*(4*l.UFour65 w x j+CFour65 (i:=i) (f:=f) w x j)
def weights65:Prop:=(∀j,0≤d j)∧∑j,d j=12∧
 (∀k,∃j,w j=w k∧3≤d j)∧
 ((∀k,∃j,w j=w k∧4≤d j)∨
 (∀j k x,0<l.YFour65 w x j→l.YFour65 w x j=l.YFour65 w x k))
theorem feeSingle65 (x:F) (dn:∀j,0≤d j) (k:Fin 4) (m:ℤ) (hm:0≤m)
 (h:∃j,w j=w k∧m≤d j):
 m*(4*l.UFour65 w x k+CFour65 (i:=i) (f:=f) w x k)≤∑j,l.fee65 w d x j:=by
 obtain ⟨j,e,mj⟩:=h
 have nn (a:Fin 4):0≤4*l.UFour65 w x a+CFour65 (i:=i) (f:=f) w x a:=
  add_nonneg (mul_nonneg (by decide) (vnn ..)) (vnn ..)
 apply le_trans _ (Finset.single_le_sum (f:=l.fee65 w d x) (fun u _=>mul_nonneg (dn u) (nn u)) (Finset.mem_univ j))
 unfold fee65 UFour65 CFour65;rw[e]
 exact mul_le_mul_of_nonneg_right mj (nn _)
theorem fixedFour65 (wt:l.weights65 w d) (x:F) (ht:0<v4 i x b.T) (j k:Fin 4):
 12*(l.YFour65 w x j+2*l.UFour65 w x k-l.RFour65 w hw x k)+36*v4 i x (l.triple60 (hw 0))≤
 (∑j,l.fee65 w d x j)+6*v4 i x b.B:=by
 let a:=v4 i x (f.a (w 0))
 let r0:=v4 i x (l.triple60 (hw 0))
 let B0:=v4 i x (f.b (w 0))
 have av (d:Fin 4):v4 i x (f.a (w d))=a:=b.sameA _ (l.sub (hw d)) _ (l.sub (hw 0)) x ht
 have bv (d:Fin 4):v4 i x (f.b (w d))=B0:=(b.same _ (l.sub (hw d)) _ (l.sub (hw 0)) x ht).1
 have hc (d:Fin 4) (_:d∈Finset.univ):2*(a/2)≤CFour65 (f:=f) (i:=i) w x d:=by
  obtain ⟨h1,h2⟩:=l.coreOrd60 (hw d) x
  rw[av] at h1
  unfold CFour65;omega
 have cs:=Finset.sum_le_sum (s:=Finset.univ) (fun j hj=>mul_le_mul_of_nonneg_left (hc j hj) (wt.1 j))
 rw[←Finset.sum_mul,wt.2.1] at cs
 have us:3*l.UFour65 w x k≤∑j,d j*l.UFour65 w x j:=by
  obtain ⟨j,e,mj⟩:=wt.2.2.1 k
  apply le_trans _ (Finset.single_le_sum (f:=fun a=>d a*l.UFour65 w x a) (fun u _=>mul_nonneg (wt.1 u) (vnn ..)) (Finset.mem_univ j))
  unfold UFour65;rw[e]
  exact mul_le_mul_of_nonneg_right mj (vnn ..)
 have tr:r0=0∨(r0=1∧2≤B0∧1≤v4 i x Ndom):=by
  by_cases h:0<r0
  ·exact .inr ⟨(Twin.vtriple49 i x h).2,(b.triple_b52 (l.sub (hw 0)) x ht h).1,
    (show (1:ℤ)≤r0 by omega).trans (b.triple_score50 (l.sub (hw 0)) x).1⟩
  exact .inl (le_antisymm (not_lt.mp h) (vnn ..))
 have lh:v4 i x r.l≤v4 i x Ndom:=vdvd i x ndomN (by rw[←r.hl];exact dvd_mul_left _ _)
 have q:=l.L60 (hw k) x
 rw[av] at q
 have par:=l.mv60 (hw k) x
 rw[bv] at par
 have lo:2*l.YFour65 w x j+B0+v4 i x r.l≤a:=by
  have lj:=l.L60 (hw j) x
  have m:=l.mv60 (hw j) x
  rw[av] at lj;rw[bv] at m
  unfold YFour65 UFour65;omega
 have h:=insideFive65 a (2*(a/2)) B0 (v4 i x r.l) (l.YFour65 w x j) (l.UFour65 w x k)
  _ _ r0 _ (by have:=vnn i x (f.a (w 0));unfold a;omega) (vnn ..) (by omega) (by omega) (vnn ..) (vnn ..) (vnn ..) lh lo q (by omega) (vnn ..)
  (b.extra60 _ (l.sub (hw 0)) x ht) tr
 unfold RFour65 fee65
 simp only [mul_add,mul_left_comm (d _) 4,Finset.sum_add_distrib,←Finset.mul_sum]
 have uk:0≤l.UFour65 w x k:=vnn ..
 unfold r0 at h
 clear * - cs us h uk
 omega
include hw in
theorem extFour65 (wt:l.weights65 w d) (x:F) (ht:v4 i x b.T=0) (j:Fin 4):
 24*l.YFour65 w x j≤∑k,l.fee65 w d x k:=by
 rcases wt.2.2.2 with dup|al
 ·apply le_trans _ (l.feeSingle65 w d x wt.1 j 4 (by decide) (dup j))
  have h:=(l.externalFour65 (hw j) x ht).2
  unfold YFour65 UFour65 CFour65;omega
 have h (k:Fin 4) (_:k∈Finset.univ):d k*(2*l.YFour65 w x j)≤l.fee65 w d x k:=by
  apply mul_le_mul_of_nonneg_left _ (wt.1 k)
  have nn:0≤l.UFour65 w x k:=vnn ..
  have cn:0≤CFour65 (f:=f) (i:=i) w x k:=vnn ..
  have e:l.YFour65 w x k≤l.UFour65 w x k:=(l.externalFour65 (hw k) x ht).1
  by_cases a:0<l.YFour65 w x j
  ·rw[al j k x a];omega
  omega
 have g0:=Finset.sum_le_sum h
 rw[←Finset.sum_mul,wt.2.1] at g0
 omega

theorem pointFour65 (wt:l.weights65 w d)
 (c:Fin 4→K[X]) (fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j)
 (ne:l.hit60 w c≠0) (x:F):
 12*v4 i x g.t+36*v4 i x (l.triple60 (hw 0))+48*(∑j,v4 i x (l.L (w j)))≤
 24*v4 i x (l.hit60 w c)+6*v4 i x b.B+∑j,l.fee65 w d x j:=by
 obtain ⟨j,k,lo,hi⟩:=l.order60 w hw c fit ne x
 dsimp only at hi lo
 by_cases ht:0<v4 i x b.T
 ·have p0:=l.fixedFour65 w hw d wt x ht j k
  unfold YFour65 UFour65 RFour65 at p0
  clear * - hi p0
  omega
 have h0:v4 i x b.T=0:=le_antisymm (not_lt.mp ht) (vnn ..)
 obtain ⟨_,t0,tr,_⟩:=b.external60 (l.sub (hw 0)) x h0
 change v4 i x (l.triple60 (hw 0))=0 at tr
 have bn:=vnn i x b.B
 have a:=l.extFour65 w hw d wt x h0 j
 unfold YFour65 UFour65 at a
 clear * - a bn tr t0 lo;omega

theorem countFour65 (wt:l.weights65 w d)
 {u:ℕ} (u0:∀j,(l.L (w j)).natDegree=u)
 (c:Fin 4→K[X]) (fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j)
 (ne:l.hit60 w c≠0) {m:ℕ} (cm:∀j,(core60 (f:=f) (w j)).natDegree≤m):
 12*g.t.natDegree+36*(l.triple60 (hw 0)).natDegree+144*u≤
 24*(l.hit60 w c).natDegree+6*b.B.natDegree+12*m:=by
 let R:K[X]→Finset F:=fun p=>(p.map i).roots.toFinset
 let G:Finset F:=(R g.t∪R (l.triple60 (hw 0)))∪Finset.univ.biUnion fun j=>R (l.L (w j))
 have p0:=Finset.sum_le_sum (s:=G) (fun x _=>l.pointFour65 w hw d wt c fit ne x)
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at p0
 have tt:=vFull i g.t G (Finset.subset_union_left.trans Finset.subset_union_left)
 have uu:=vFull i (l.triple60 (hw 0)) G (Finset.subset_union_right.trans Finset.subset_union_left)
 have a0 (j:Fin 4) (_:j∈Finset.univ):∑x∈G,v4 i x (l.L (w j))=(u:ℤ):=by
  rw[vFull,u0]
  exact (Finset.subset_biUnion_of_mem (fun j=>R (l.L (w j))) (Finset.mem_univ j)).trans Finset.subset_union_right
 have a:=Finset.sum_congr (s₂:=Finset.univ) rfl a0
 rw[Finset.sum_comm] at a
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
 have f0 (j:Fin 4) (hj:j∈Finset.univ):∑x∈G,l.fee65 w d x j≤d j*(4*(u:ℤ)+m):=by
  unfold fee65 UFour65 CFour65
  rw[←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,a0 j hj]
  have:=vSum i (core60 (f:=f) (w j)) G
  apply mul_le_mul_of_nonneg_left _ (wt.1 j)
  have:=cm j;omega
 have cost:=Finset.sum_le_sum f0
 rw[Finset.sum_comm,←Finset.sum_mul,wt.2.1] at cost
 have hit:=vSum i (l.hit60 w c) G
 have bb:=vSum i b.B G
 omega
include hw in
theorem vanish65 (wt:l.weights65 w d)
 (same:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree)
 (c:Fin 4→K[X]) (cd:∀j,(c j).natDegree=0)
 (fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j):l.hit60 w c=0:=by
 by_contra ne
 let u:=(l.L (w 0)).natDegree
 have u0 (j:Fin 4):(l.L (w j)).natDegree=u:=same j 0
 obtain ⟨z,_,hc⟩:=Finset.exists_max_image Finset.univ
  (fun j=>(core60 (f:=f) (w j)).natDegree) Finset.univ_nonempty
 have count:=l.countFour65 w hw d wt u0 c fit ne (fun j=>hc j (Finset.mem_univ _))
 obtain ⟨k,_,mx⟩:=Finset.exists_max_image Finset.univ
  (fun j=>(Rz (b:=b) (w j)).natDegree) Finset.univ_nonempty
 let n:=(Rz (b:=b) (w k)).natDegree
 have deg:(l.hit60 w c).natDegree≤n+6*u:=by
  rw[hitEq60]
  apply (det_degree _ ![n,2*u,2*u,2*u] ?_).trans
  ·simp[Fin.sum_univ_four];omega
  intro j t
  have v:(l.X0 w j).natDegree=2*u:=by rw[X0,natDegree_pow,u0]
  have d:(C ((w j)^q)^2).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
  fin_cases t<;>simp only[Matrix.of_apply]<;>simp[X1,X0,col60,natDegree_pow,u0,-map_pow]
  ·exact mx _ (Finset.mem_univ _)
  ·apply natDegree_mul_le.trans;rw[d,natDegree_pow,u0,zero_add]
  ·apply natDegree_mul_le.trans;rw[cd,natDegree_pow,u0,zero_add]
 have eq:(l.triple60 (hw 0)).natDegree=(b.row (w k) (l.sub (hw k))).D.n3:=by
  rw[l.trip60 (hw 0) (hw k),triple60,Twin.triple_degree49]
 have bz:=p.bz48 g b.B b.κ b.bn b.vd (b.row _ (l.sub (hw k)))
 have bd:n≤(b.m (w k)).natDegree+(p.BB (w k)).natDegree:=natDegree_mul_le
 have md:=l.degreeM65 (hw k)
 have led:=l.ledgerFive65 (hw k) (hw z)
 omega
