import ProximityPrize.SubmissionBinaryLower.MuBase65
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
set_option maxHeartbeats 750000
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

/-- The two columns involving m must use different rows. -/
theorem insideFive65 (a c b l y u e n r B:ℤ)
 (cn:0≤c) (en:0≤e) (ae:a≤c+1) (ev:c%2=0) (bn:0≤b) (ln:0≤l) (nn:0≤n) (le:l≤n)
 (low:2*y+b+l≤a) (high:4*u≤a+e) (par:(b+l+e)%2=0)
 (un:0≤u) (bb:b+2*r≤B) (tr:r=0∨(r=1∧2≤b∧1≤n)):
 10*(y+2*u-(e+min 1 n)/2)+30*r≤10*c+8*u+5*B:=by
 rcases tr with h|h
 ·by_cases hn:1≤n
  ·omega
  by_cases hb:1≤b
  ·by_cases hu:1≤u<;>omega
  omega
 omega
theorem externalFive65 {z:K} (h:z∈l.V) (x:F) (ht:v4 i x b.T=0):
 10*(2*v4 i x (l.L z)-v4 i x (b.m z))≤
 8*v4 i x (l.L z)+2*v4 i x (core60 (f:=f) z):=by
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

variable (w:Fin 5→K) (hw:∀j,w j∈l.V)
def U65 (x:F) (j:Fin 5):=v4 i x (l.L (w j))
def Y65 (x:F) (j:Fin 5):=2*l.U65 w x j-v4 i x (b.m (w j))
def R65 (x:F) (j:Fin 5):=(v4 i x (b.row (w j) (l.sub (hw j))).E+min 1 (v4 i x Ndom))/2
def C65 (x:F) (j:Fin 5):=v4 i x (core60 (f:=f) (w j))
def F65 (x:F):=8*(∑j,l.U65 w x j)+2*(∑j,C65 (f:=f) (i:=i) w x j)+5*v4 i x b.B-
 30*v4 i x (l.triple60 (hw 0))
theorem fixedFive65 (x:F) (ht:0<v4 i x b.T) (j k:Fin 5):
 10*(l.Y65 w x j+2*l.U65 w x k-l.R65 w hw x k)≤l.F65 w hw x:=by
 let a:=v4 i x (f.a (w 0))
 let r0:=v4 i x (l.triple60 (hw 0))
 let B0:=v4 i x (f.b (w 0))
 have av (d:Fin 5):v4 i x (f.a (w d))=a:=b.sameA _ (l.sub (hw d)) _ (l.sub (hw 0)) x ht
 have bv (d:Fin 5):v4 i x (f.b (w d))=B0:=(b.same _ (l.sub (hw d)) _ (l.sub (hw 0)) x ht).1
 have hc (d:Fin 5) (_:d∈Finset.univ):2*(a/2)≤C65 (f:=f) (i:=i) w x d:=by
  obtain ⟨h1,h2⟩:=l.coreOrd60 (hw d) x
  rw[av] at h1
  unfold C65;omega
 have cs:=Finset.sum_le_sum hc
 simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at cs
 have us:=Finset.single_le_sum (f:=l.U65 w x) (fun d _=>vnn ..) (Finset.mem_univ k)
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
 have lo:2*l.Y65 w x j+B0+v4 i x r.l≤a:=by
  have lj:=l.L60 (hw j) x
  have m:=l.mv60 (hw j) x
  rw[av] at lj;rw[bv] at m
  unfold Y65 U65;omega
 have h:=insideFive65 a (2*(a/2)) B0 (v4 i x r.l) (l.Y65 w x j) (l.U65 w x k)
  _ _ r0 _ (by have:=vnn i x (f.a (w 0));unfold a;omega) (vnn ..) (by omega) (by omega) (vnn ..) (vnn ..) (vnn ..) lh lo q (by omega) (vnn ..)
  (b.extra60 _ (l.sub (hw 0)) x ht) tr
 unfold R65 F65
 unfold r0 at h
 clear * - cs us h
 omega
theorem yq65 (x:F) (j:Fin 5):l.Y65 w x j≤2*l.U65 w x j-l.R65 w hw x j:=by
 have h:=l.mv60 (hw j) x
 have d:=vnn i x r.l
 have k:=vnn i x (f.b (w j))
 unfold Y65 R65;omega

theorem rawFive65 (x:F) (j k:Fin 5) (ne:j≠k):
 10*(l.Y65 w x j+l.Y65 w x k)≤l.F65 w hw x:=by
 by_cases ht:0<v4 i x b.T
 ·have:=l.fixedFive65 w hw x ht j k
  have:=l.yq65 w hw x k
  omega
 have h0:v4 i x b.T=0:=le_antisymm (not_lt.mp ht) (vnn ..)
 have tr:=(b.external60 (l.sub (hw 0)) x h0).2.2.1
 let a (j:Fin 5):=8*l.U65 w x j+2*C65 (f:=f) (i:=i) w x j
 have an (d:Fin 5) (_:d∈Finset.univ):0≤a d:=by
  unfold a;have h:0≤l.U65 w x d:=vnn ..;have t:0≤C65 (f:=f) (i:=i) w x d:=vnn ..;omega
 have s:=Finset.sum_le_sum_of_subset_of_nonneg (s:=({j,k}:Finset (Fin 5))) (Finset.subset_univ _) (fun a h _=>an a h)
 rw[Finset.sum_pair ne] at s
 unfold a at s
 rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at s
 have l0:10*l.Y65 w x j≤8*l.U65 w x j+2*C65 (f:=f) (i:=i) w x j:=l.externalFive65 (hw j) x h0
 have l1:10*l.Y65 w x k≤8*l.U65 w x k+2*C65 (f:=f) (i:=i) w x k:=l.externalFive65 (hw k) x h0
 have:=vnn i x b.B
 change v4 i x (l.triple60 (hw 0))=0 at tr
 unfold F65;omega

def five65:Matrix (Fin 5) (Fin 5) K[X]:=Matrix.of fun j=>
 ![b.m (w j),C ((w j)^q)*b.m (w j),l.L (w j)^2,C ((w j)^q)^2*l.L (w j)^2,C ((w j)^q)^4*l.L (w j)^2]

theorem detFive65 (x:F) (A:Matrix (Fin 5) (Fin 5) K[X]) (V W:Fin 5→ℤ)
 (ha:∀j,At4 i x (A j 0) (2*l.U65 w x j-V j))
 (hb:∀j,At4 i x (A j 1) (2*l.U65 w x j-W j))
 (hc:∀j d,2≤d→A j d=l.five65 w j d)
 (cost:∀j k,j≠k→10*(V j+W k)≤l.F65 w hw x):
 At4 i x A.det (2*(∑j,l.U65 w x j)-l.F65 w hw x/10):=by
 let δ (j d:Fin 5):ℤ:=if d=0 then V j else if d=1 then W j else 0
 have u (j d:Fin 5):At4 i x (A j d) (2*l.U65 w x j-δ j d):=by
  have m:At4 i x (l.L (w j)^2) (2*l.U65 w x j):=(a4 i x _).pow 2
  have mu (a:K[X]):At4 i x (a*l.L (w j)^2) (2*l.U65 w x j):=((a40 i x a).mul m).weaken (by omega)
  by_cases h:2≤d
  ·rw[hc _ _ h]
   rcases show d=2∨d=3∨d=4 by omega with rfl|rfl|rfl
   ·simpa [δ,five65,-map_pow] using m
   ·simpa [δ,five65,-map_pow] using mu (C ((w j)^q)^2)
   simpa [δ,five65,-map_pow] using mu (C ((w j)^q)^4)
  rcases show d=0∨d=1 by omega with rfl|rfl
  ·simpa [δ] using ha j
  simpa [δ] using hb j
 rw[Matrix.det_apply']
 apply Batch.sumA
 intro σ _
 have b:=Order60.prodA (i:=i) x (fun j=>A (σ j) j) Finset.univ (fun j=>2*l.U65 w x (σ j)-δ (σ j) j)
  (fun j _=>u (σ j) j)
 rw[Finset.sum_sub_distrib,←Finset.mul_sum,Equiv.sum_comp σ,
   show (∑j,δ (σ j) j)=V (σ 0)+W (σ 1) by simp[Fin.sum_univ_succ,δ]] at b
 have:=cost (σ 0) (σ 1) (σ.injective.ne (by decide))
 exact ((a40 i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul b).weaken (by omega)

theorem valFive65 (x:F):
 At4 i x (l.five65 w).det (2*(∑j,l.U65 w x j)-l.F65 w hw x/10):=by
 refine l.detFive65 w hw x _ (l.Y65 w x) (l.Y65 w x) ?_ ?_ (fun _ _ _=>rfl) (l.rawFive65 w hw x)
 ·intro j
  exact (a4 i x (b.m (w j))).weaken (by unfold Y65;omega)
 intro j
 exact ((a40 i x (C ((w j)^q))).mul (a4 i x (b.m (w j)))).weaken (by unfold Y65;omega)

theorem pushFive65 (x:F) (ht:0<v4 i x b.T) (d:Fin 2):
 At4 i x (g.h d*(l.five65 w).det) (v4 i x g.t+2*(∑j,l.U65 w x j)-l.F65 w hw x/10):=by
 let A:=l.five65 w
 choose D e using fun j=>l.second _ (hw j)
 let Q:=fun j=>2*l.U65 w x j-l.R65 w hw x j
 have dd (j:Fin 5):At4 i x (D j) (2*l.U65 w x j-Q j):=by
  apply (l.second62 (hw j) (D j) (e j) x).weaken
  unfold Q R65;omega
 have eq:l.u0 • (fun j=>A j 2)+l.u1 • (fun j=>A j 3)+l.u2 • (fun j=>A j 4)+
    (g.t*g.h 0) • (fun j=>A j 0)+(g.t*g.h 1) • (fun j=>A j 1)=g.t^2 • D:=funext e
 have c (j k:Fin 5):10*(l.Y65 w x j+Q k)≤l.F65 w hw x:=by
  unfold Q;rw[←add_sub_assoc];exact l.fixedFive65 w hw x ht j k
 have e0:g.h 0*A.det=g.t*(A.updateCol 0 D).det:=by
  have t:=congrArg (fun y=>(A.updateCol 0 y).det) eq
  simp only [Matrix.det_updateCol_add,Matrix.det_updateCol_smul,
   Matrix.det_updateCol_eq_zero (M:=A) (by decide:(2:Fin 5)≠0),
   Matrix.det_updateCol_eq_zero (M:=A) (by decide:(3:Fin 5)≠0),
   Matrix.det_updateCol_eq_zero (M:=A) (by decide:(4:Fin 5)≠0),
   Matrix.det_updateCol_eq_zero (M:=A) (by decide:(1:Fin 5)≠0),
   show A.updateCol 0 (fun j=>A j 0)=A by ext j k;by_cases hk:k=0<;>simp[hk],
   mul_zero,zero_add,add_zero] at t
  apply mul_left_cancel₀ g.tn
  linear_combination t
 have e1:g.h 1*A.det=g.t*(A.updateCol 1 D).det:=by
  have t:=congrArg (fun y=>(A.updateCol 1 y).det) eq
  simp only [Matrix.det_updateCol_add,Matrix.det_updateCol_smul,
   Matrix.det_updateCol_eq_zero (M:=A) (by decide:(2:Fin 5)≠1),
   Matrix.det_updateCol_eq_zero (M:=A) (by decide:(3:Fin 5)≠1),
   Matrix.det_updateCol_eq_zero (M:=A) (by decide:(4:Fin 5)≠1),
   Matrix.det_updateCol_eq_zero (M:=A) (by decide:(0:Fin 5)≠1),
   show A.updateCol 1 (fun j=>A j 1)=A by ext j k;by_cases hk:k=1<;>simp[hk],
   mul_zero,zero_add,add_zero] at t
  apply mul_left_cancel₀ g.tn
  linear_combination t
 change At4 i x (g.h d*A.det) _
 rw[add_sub_assoc]
 fin_cases d
 ·change At4 i x (g.h 0*A.det) _
  rw[e0]
  refine (a4 i x g.t).mul (l.detFive65 w hw x _ Q (l.Y65 w x) ?_ ?_ ?_ ?_)
  ·intro j;rw[Matrix.updateCol_self];exact dd j
  ·intro j;rw[Matrix.updateCol_ne (by decide:(1:Fin 5)≠0)]
   exact ((a40 i x (C ((w j)^q))).mul (a4 i x (b.m (w j)))).weaken (by unfold Y65;omega)
  ·intro j k hk;rw[Matrix.updateCol_ne (by omega:k≠0)]
  intro j k _;rw[add_comm];exact c k j
 change At4 i x (g.h 1*A.det) _
 rw[e1]
 refine (a4 i x g.t).mul (l.detFive65 w hw x _ (l.Y65 w x) Q ?_ ?_ ?_ (fun j k _=>c j k))
 ·intro j;rw[Matrix.updateCol_ne (by decide:(0:Fin 5)≠1)]
  exact (a4 i x (b.m (w j))).weaken (by unfold Y65;omega)
 ·intro j;rw[Matrix.updateCol_self];exact dd j
 intro j k hk;rw[Matrix.updateCol_ne (by omega:k≠1)]
theorem pointFive65 (ne:(l.five65 w).det≠0) (x:F):
 10*v4 i x g.t+12*(∑j,l.U65 w x j)+30*v4 i x (l.triple60 (hw 0))≤
 10*v4 i x (l.five65 w).det+20*v4 i x (p.BB (w 0))+2*(∑j,C65 (f:=f) (i:=i) w x j)+5*v4 i x b.B:=by
 let J:=(l.five65 w).det
 let d:=2*(∑j,l.U65 w x j)-l.F65 w hw x/10
 have mv:At4 i x J d:=l.valFive65 w hw x
 have fr:At4 i x (g.hz (w 0)*J) (v4 i x g.t+d):=by
  by_cases ht:0<v4 i x b.T
  ·rw[Square.hz,part,add_mul,mul_assoc]
   exact ((l.pushFive65 w hw x ht 0).add
     (((a40 i x _).mul (l.pushFive65 w hw x ht 1)).weaken (by omega))).weaken (by unfold d;omega)
  have t:=(b.external60 (l.sub (hw 0)) x (le_antisymm (not_lt.mp ht) (vnn ..))).2.1
  exact ((a40 i x _).mul mv).weaken (by omega)
 have hv:At4 i x (p.BB (w 0)^2*J) (v4 i x g.t+d):=by
  rw[show p.BB (w 0)^2=p.dd g (w 0)^2+g.hz (w 0)^2 by
    rw[Parts.dd,add_pow_char _ _ 2,add_right_comm,CharTwo.add_self_eq_zero,zero_add],
   add_mul,sq (g.hz (w 0)),mul_assoc]
  exact ((((dd60 g p i x (w 0)).pow 2).mul mv).weaken (by omega)).add
   (((a40 i x _).mul fr).weaken (by omega))
 have bn:=(b.row _ (l.sub (hw 0))).bb
 have vv:=hv (mul_ne_zero (pow_ne_zero _ bn) ne)
 rw[vmul i x (pow_ne_zero _ bn) ne,vpow i x bn] at vv
 unfold d F65 at vv
 clear * - vv
 omega

theorem countFive65 (ne:(l.five65 w).det≠0):
 10*g.t.natDegree+12*(∑j,(l.L (w j)).natDegree)+30*(l.triple60 (hw 0)).natDegree≤
 10*(l.five65 w).det.natDegree+20*(p.BB (w 0)).natDegree+
  2*(∑j,(core60 (f:=f) (w j)).natDegree)+5*b.B.natDegree:=by
 let R:K[X]→Finset F:=fun p=>(p.map i).roots.toFinset
 let G:Finset F:=(R g.t∪R (l.triple60 (hw 0)))∪Finset.univ.biUnion fun j=>R (l.L (w j))
 have p0:=Finset.sum_le_sum (s:=G) (fun x _=>l.pointFive65 w hw ne x)
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,U65,C65] at p0
 have tt:=vFull i g.t G (Finset.subset_union_left.trans Finset.subset_union_left)
 have uu:=vFull i (l.triple60 (hw 0)) G (Finset.subset_union_right.trans Finset.subset_union_left)
 have a0 (j:Fin 5) (_:j∈Finset.univ):∑x∈G,v4 i x (l.L (w j))=((l.L (w j)).natDegree:ℤ):=by
  rw[vFull]
  exact (Finset.subset_biUnion_of_mem (fun j=>R (l.L (w j))) (Finset.mem_univ j)).trans Finset.subset_union_right
 have a:=Finset.sum_congr (s₂:=Finset.univ) rfl a0
 rw[Finset.sum_comm,←Nat.cast_sum] at a
 have cc:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>vSum i (core60 (f:=f) (w j)) G)
 rw[Finset.sum_comm,←Nat.cast_sum] at cc
 have hit:=vSum i (l.five65 w).det G
 have bb:=vSum i b.B G
 have pw:=vSum i (p.BB (w 0)) G
 omega
end
theorem degreeM65 {y:K} (hy:y∈l.V):
 2*(b.m y).natDegree≤b.κ+r.l.natDegree+(b.row y (l.sub hy)).E.natDegree:=by
 let a:=b.row y (l.sub hy)
 rw[b.me (l.sub hy)]
 change 2*a.m.natDegree≤b.κ+r.l.natDegree+a.E.natDegree
 have sm:=a.w.deg_m
 rw[←a.lh] at sm
 have me:=congrArg natDegree a.c.m2
 rw[natDegree_pow,natDegree_mul a.w.m0 a.w.en] at me
 rw[AbRow.m,natDegree_mul a.w.γn a.c.nn,natDegree_C,zero_add]
 have st:cost a.D+r.l.natDegree=b.κ:=b.sameκ y (l.sub hy)
 unfold AbRow.E;omega

theorem det_degree65 (A:Matrix (Fin 5) (Fin 5) K[X]) (k:Fin 5→ℕ)
  (bounds: ∀ i j,(A i j).natDegree≤ k j):
  A.det.natDegree≤∑ j,k j:=by
 rw[Matrix.det_apply']
 apply natDegree_sum_le_of_forall_le
 intro σ _
 refine natDegree_mul_le.trans ?_
 have h:((↑(↑(Equiv.Perm.sign σ):ℤ)):K[X]).natDegree=0:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h<;>simp[h]
 rw[h,zero_add]
 exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _=> bounds (σ i) i)

theorem globalFive65 (k l v e c:ℤ)
 (p:921067*(k-l)+1189100*l+78933*c≤286338000000+1098466*v)
 (ev:c+2097166+8*v≤7*k+l)
 (mu:903520*(k-l)+1146645*l+96480*c≤281108000000+1113552*v)
 (q:1000*k+289*l≤310550346+1210*v) (h:e+2097166+8*v≤7*k+l)
 (r:3*v≤e) (cn:0≤c) (ln:0≤l) (vn:0≤v) (el:e≤87491) (kl:k≤345424):
 12*k+8*l+4*e+4*c+24000≤4194310+12*v:=by linarith

theorem ledgerFive65 {z y:K} (hy:y∈l.V) (hz:z∈l.V):
 let v:=(b.row y (l.sub hy)).D.n3
 12*b.κ+8*r.l.natDegree+4*(b.row y (l.sub hy)).E.natDegree+
  4*(core60 (f:=f) z).natDegree+24000≤4194310+12*v:=by
 intro v
 have eq:(b.row z (l.sub hz)).D.n3=v:=by
  unfold v KerD45Data.n3
  rw[b.orders z (l.sub hz) y (l.sub hy)]
 obtain ⟨low,fee⟩:=b.cheap60 (l.sub hz)
 obtain ⟨even63,mu63⟩:=b.cheap64 (l.sub hz)
 rw[eq] at fee even63 mu63
 have h:=b.meas y (l.sub hy)
 have h0:=globalFive65 b.κ r.l.natDegree v (b.row y (l.sub hy)).E.natDegree (core60 (f:=f) z).natDegree
  (by unfold core60;omega) (by unfold core60;omega) (by unfold core60;omega) h.wid h.joint h.caps.2.2.2
  (by positivity) (by positivity) (by positivity) h.caps.2.2.1 h.caps.1
 omega

theorem vanishFive65 (w:Fin 5→K) (hw:∀j,w j∈l.V)
 (u:ℕ) (u0:∀j,u≤(l.L (w j)).natDegree∧(l.L (w j)).natDegree≤u+1000):
 (l.five65 w).det=0:=by
 by_contra n
 have bound:=l.countFive65 w hw n
 obtain ⟨k,_,mx⟩:=Finset.exists_max_image Finset.univ
  (fun j=>(b.m (w j)).natDegree) Finset.univ_nonempty
 let m:=(b.m (w k)).natDegree
 have deg:(l.five65 w).det.natDegree≤2*m+6*(u+1000):=by
  apply (det_degree65 _ ![m,m,2*(u+1000),2*(u+1000),2*(u+1000)] ?_).trans
  ·simp[Fin.sum_univ_succ];omega
  intro j t
  have v:=(u0 j).2
  have d2:(C ((w j)^q)^2).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
  have d4:(C ((w j)^q)^4).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
  fin_cases t<;>simp [five65,-map_pow]
  ·exact mx _ (Finset.mem_univ _)
  ·apply natDegree_mul_le.trans;rw[natDegree_C,zero_add];exact mx _ (Finset.mem_univ _)
  ·omega
  ·apply natDegree_mul_le.trans;rw[d2,natDegree_pow];omega
  ·apply natDegree_mul_le.trans;rw[d4,natDegree_pow];omega
 obtain ⟨z,_,hc⟩:=Finset.exists_max_image Finset.univ
  (fun j=>(core60 (f:=f) (w j)).natDegree) Finset.univ_nonempty
 have cs:=Finset.sum_le_sum hc
 have us:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>(u0 j).1)
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at us cs
 have eq:(l.triple60 (hw 0)).natDegree=(b.row (w k) (l.sub (hw k))).D.n3:=by
  rw[l.trip60 (hw 0) (hw k),triple60,Twin.triple_degree49]
 have bz:=p.bz48 g b.B b.κ b.bn b.vd (b.row _ (l.sub (hw 0)))
 have md:=l.degreeM65 (hw k)
 have led:=l.ledgerFive65 (hw k) (hw z)
 unfold m at deg
 omega
