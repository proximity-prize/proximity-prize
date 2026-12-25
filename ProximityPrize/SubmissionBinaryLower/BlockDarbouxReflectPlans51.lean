import ProximityPrize.SubmissionBinaryLower.QuarticExtract60
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectSky51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionPrice44
set_option linter.all false



set_option Elab.async false
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51
open Polynomial B6401ContactKerD FifthJet Jet51 Module Block
open scoped Classical
variable {K:Type} [Field K] [CharP K 2]
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
local notation "V("p")" => eval₂RingHom φ p
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
variable {h f A B g Γ R:BiPoly K}
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
theorem Recovered.cross60 (z:Recovered d h f B g 1300 s) (big:12000<s.card)
  (Q:Block K) (q:Q.holds h d s) (bc:Q.cap 124):
  Q.top*B^8+Q.mid*B^4*(g^2)^4=Q.e*(g^2)^8:=by
 obtain ⟨t,tn,td,eq⟩:=z.track
 have y:=z.bn
 have x:(g^2).natDegree≤1300:=by rw[natDegree_pow];exact z.gn
 have x4:((g^2)^4).natDegree≤5200:=by rw[natDegree_pow];omega
 have x8:((g^2)^8).natDegree≤10400:=by rw[natDegree_pow];omega
 have y4:(B^4).natDegree≤5200:=by rw[natDegree_pow];omega
 have y8:(B^8).natDegree≤10400:=by rw[natDegree_pow];omega
 have j0:=dm bc.2.2 y8
 have j1:=dm (dm bc.1 y4) x4
 have cp:=ds (da j0 j1) (dm bc.2.1 x8)
 apply sub_eq_zero.mp
 apply (mul_eq_zero.mp (sep (c:=s) ((dm td cp).trans_lt (by omega)) ?_)).resolve_left tn
 intro u hu
 rw[map_mul]
 by_cases n:V(u) t=0
 ·rw[n,zero_mul]
 have xb:V(u) B=V(u) (g^2)*«Z» h d u:=by
  rw[map_pow]
  exact mul_left_cancel₀ n (by rw[←mul_assoc];exact eq u hu)
 simp only[map_sub,map_add,map_mul,xb,map_pow,q u hu]
 ring
omit [CharP K 2] in
theorem ends60 {A B C P Q:BiPoly K} (cp:IsRelPrime P Q) (qn:Q≠0)
 (e:A*P^2+B*P*Q=C*Q^2):
  Q∣A∧(A=0→ Q∣B):=by
 refine ⟨?_,?_⟩
 ·apply (cp.symm.pow_right (n:=2)).dvd_of_dvd_mul_right
  exact ⟨C*Q-B*P,by linear_combination e⟩
 ·intro a
  apply cp.symm.dvd_of_dvd_mul_right
  refine ⟨C,?_⟩
  apply mul_right_cancel₀ qn
  rw[a,zero_mul,zero_add] at e
  linear_combination e
theorem Recovered.bounds60 (z:Recovered d h f B g 1300 s) (big:12000<s.card)
  (Q:Block K) (q:Q.holds h d s) (bc:Q.cap 124)
  (m:Q.mid.natDegree≤69) (t:Q.top.natDegree≤14)
  (nz:Q.mid=0→ Q.e=0→ Q.top=0→False):
  g.natDegree≤8∧B.natDegree≤31:=by
 have e:=z.cross60 big Q q bc
 have gn:=pow_ne_zero 2 z.jet.gn
 have g4n:=pow_ne_zero 4 gn
 have rel4:IsRelPrime (B^4) ((g^2)^4):=z.rel.pow_left.pow_right
 have e':Q.top*(B^4)^2+Q.mid*(B^4)*((g^2)^4)=Q.e*((g^2)^4)^2:=by
  linear_combination e
 constructor
 ·obtain ⟨w,x⟩:=ends60 rel4 g4n e'
  have bound (U:BiPoly K) (small:U.natDegree≤69) (dv:(g^2)^4∣U) (un:U≠0):g.natDegree≤8:=by
   have h:=natDegree_le_of_dvd dv un
   rw[natDegree_pow,natDegree_pow] at h;omega
  by_cases ht:Q.top=0
  case neg=>exact bound _ (t.trans (by decide)) w ht
  apply bound _ m (x ht)
  intro hm
  rw[ht,hm,zero_mul,zero_mul,zero_mul,zero_add] at e'
  exact nz hm ((mul_eq_zero.mp e'.symm).resolve_right (pow_ne_zero _ g4n)) ht
 by_cases bn:B=0
 ·simp[bn]
 have b4n:=pow_ne_zero 4 bn
 have rev:Q.e*((g^2)^4)^2+Q.mid*((g^2)^4)*(B^4)=Q.top*(B^4)^2:=by
  rw[←e']
  linear_combination (Q.mid*(B^4)*((g^2)^4))*CharTwo.two_eq_zero (R:=BiPoly K)
 obtain ⟨w,x⟩:=ends60 rel4.symm b4n rev
 by_cases ee:Q.e=0
 case neg=>
  have h:=natDegree_le_of_dvd w ee
  rw[natDegree_pow] at h
  have:=bc.2.1;omega
 have hm:Q.mid≠0:=by
  intro em
  simp only[em,ee,zero_mul,add_zero] at rev
  exact nz em ee ((mul_eq_zero.mp rev.symm).resolve_right (pow_ne_zero _ b4n))
 have h:=natDegree_le_of_dvd (x ee) hm
 rw[natDegree_pow] at h
 omega
end ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51
end
end
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Move51.Layout
open Polynomial Module B6401ContactKerD FifthJet Jet51
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
private theorem sample52 {dmax:ℕ} {F A:Type} [Field F] (s:Finset F) (f:F→A→F)
  (S:Finset (A→F)) (cnt:S.card≤dmax) (inc:∀y∈s,f y∈Submodule.span F (↑S:Set (A→F))):
  ∃t⊆s,t.card≤dmax∧∀u:A,(∀y∈t,f y u=0)→∀y∈s,f y u=0:=by
 let v:s→A→F:=fun y=>f y
 obtain ⟨κ,a,ha,hsp,hli⟩:=exists_linearIndependent' F v
 let _ :Fintype κ:=Fintype.ofInjective a ha
 have hcard:=finrank_span_eq_card hli
 rw[hsp] at hcard
 have sub:Submodule.span F (Set.range v)≤Submodule.span F (↑S:Set (A→F)):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  exact inc y y.prop
 have le:Fintype.card κ≤dmax:=by
  rw[←hcard]
  apply le_trans (Submodule.finrank_mono sub)
  exact (finrank_span_le_card _).trans (by simpa using cnt)
 refine ⟨Finset.univ.image (fun i=>(a i).val),?_,Finset.card_image_le.trans (by simpa using le),?_⟩
 ·intro y hy
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hy
  exact (a i).prop
 intro u test y hy
 let L:(A→F)→ₗ[F] F:=LinearMap.proj u
 have kill:Submodule.span F (Set.range v)≤LinearMap.ker L:=by
  rw[←hsp]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact LinearMap.mem_ker.mpr (test _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
 have m:v ⟨y,hy⟩∈Submodule.span F (Set.range v):=Submodule.subset_span ⟨_,rfl⟩
 exact LinearMap.mem_ker.mp (kill m)
variable {K:Type} [Field K] [CharP K 2]
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
local notation "V("y")" => eval₂RingHom φ y
variable (b:Layout) (h f:BiPoly K) (r μ:K[X])
omit [CharP K 2] in
theorem chooseTop60 (pc:b.col 2≤14) (s:Finset E):
  ∃t⊆s,t.card≤13∧∀u:b.space K,(∀y∈t,V(y) ((b.family h f r μ).top u)=0)→
   ∀y∈s,V(y) ((b.family h f r μ).top u)=0:=by
 let a (j:Fin 3) (k:Fin 2) (l:ℕ) (u:b.space K):=φ ((b.base j k u).coeff (2*l))
 let marks (j:Fin 3) (k:Fin 2):=(Finset.range (b.n j k+1)).image (a j k)
 let S:=marks 2 0∪marks 2 1
 have bound (j:Fin 3) (k:Fin 2):(marks j k).card≤b.n j k+1:=
  Finset.card_image_le.trans (Finset.card_range _).le
 have count:S.card≤13:=by
  have v:=Finset.card_union_le (marks 2 0) (marks 2 1)
  have t:=bound 2 0
  have w:=bound 2 1
  unfold col at pc
  unfold S
  omega
 refine sample52 s (fun y u=>V(y) ((b.family h f r μ).top u)) S count ?_
 intro y _
 let U:=Submodule.span E (↑S:Set (b.space K→E))
 have pay (j:Fin 3) (k:Fin 2) (inc:marks j k⊆S):
   (fun u=>V(y) (b.pol r μ j k u))∈U:=by
  let term (l:ℕ):=φ (r^(2*(b.M-24*j.val-2*k.val-l)))*(y+φ μ)^(2*l)
  have eq:(fun u=>V(y) (b.pol r μ j k u))=
    ∑l∈Finset.range (b.n j k+1),term l • a j k l:=by
   funext u
   simp only[pol,LinearMap.comp_apply,turn,LinearMap.coe_mk,AddHom.coe_mk,
    map_sum,map_mul,map_pow,map_add,evX,evC,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,term,a]
   apply Finset.sum_congr rfl
   intro l _
   ring
  rw[eq]
  exact U.sum_mem fun l hl=>U.smul_mem _ (Submodule.subset_span (inc (Finset.mem_image_of_mem _ hl)))
 have colM (j:Fin 3) (c₀:marks j 0⊆S) (c₁:marks j 1⊆S):
   (fun u=>V(y) (b.combined h f r μ j u))∈U:=by
  have e:=U.add_mem (pay j 0 c₀) (U.smul_mem (V(y) (R51 h f)) (pay j 1 c₁))
  change (fun u=>V(y) (b.pol r μ j 0 u+R51 h f*b.pol r μ j 1 u))∈U
  simp only[map_add,map_mul]
  exact e
 exact colM 2 Finset.subset_union_left Finset.subset_union_right
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Move51.Layout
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
section
open Module Anchor47
theorem tagH51 (x:Pin f w g P Az) {y:K} (hy:y∈u.V):
  E(u.tag47 y) (x.d u.z u.hz.mem).D.f1 ≠0:=by
 let D:=(x.d u.z u.hz.mem).D
 have n:=w.fn y (u.good y hy).mem
 change graph w y≠0 at n
 rw[formGraph p w (u.good y hy).mem] at n
 have h:liftH D (u.numer y) (u.denom y)≠0:=by
  rw[u.hu_four x hy]
  exact mul_ne_zero (j.hn u.z u.hz.mem) (mul_ne_zero
   (mul_ne_zero (pow_ne_zero 4 u.hz.rn) (pow_ne_zero 4 v.tn)) (right_ne_zero_of_mul n))
 have k:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr h
 rw[(hom51 D _ _ _ (u.tagEq51 hy)).1] at k
 exact right_ne_zero_of_mul k
end
section
open Module
include N in
theorem tagSharp51 (x:Pin f w g P Az)
  {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  {k:ℕ} (U:Finset K) (sub:U⊆u.V)
  (many:12000<(U.image u.tag47).card)
  (F:Five60 K M) (inj:F.faithful)
  (flat:F.flat (x.d u.z u.hz.mem).D.f1 (x.d u.z u.hz.mem).D.f0)
  (tc:let D:=(x.d u.z u.hz.mem).D
    ∀a,(F.shift (S51 D.f1 D.f0) a).cap 124)
  (mc:∀a,(F.mid a).natDegree≤69)
  (pc:∀a,(F.top a).natDegree≤14)
  (kp:0< k)
  (ok:let D:=(x.d u.z u.hz.mem).D
    ∀y∈U,let r:=u.tag47 y
       let z:=value51 D.f1 D.f0 d r
       (∀a,F.out r z a=0)∧paid k (F.four r))
  (topRows:∀w:Finset RatK,∃t⊆w,t.card≤13∧∀a,(∀y∈t,E(y) (F.top a)=0)→
   ∀y∈w,E(y) (F.top a)=0)
  (room:13*k< finrank K M):
  let D:=(x.d u.z u.hz.mem).D
  ∃ T:Finset RatK,T⊆U.image u.tag47∧(U.image u.tag47).card≤T.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 T∧g.natDegree≤8∧A.natDegree≤31:=by
 let D:=(x.d u.z u.hz.mem).D
 have hn:D.f1≠0:=by
  intro e
  have hy:=D.f1_natDegree_eq
  rw[e,natDegree_zero] at hy
  contradiction
 have qq:∀a,∀y∈U.image u.tag47,F.out y (value51 D.f1 D.f0 d y) a=0:=by
  intro a y hy
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
  exact (ok z hz).1 a
 have recov:∃ A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 (U.image u.tag47):=by
  refine extractFive60 N (nativePlane51 D) hn (fun a=>(derivative_eq_zero_iff_sq a).mp)
   (D.f1_natDegree_eq.trans_le (by decide:4≤5)) D.f0_natDegree_le many ?_ ?_
   F inj flat qq tc pc kp ?_ topRows room
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact u.tagD51 N x (sub hz)
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact u.tagH51 x (sub hz)
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (ok z hz).2
 obtain ⟨A,a,recov⟩:=recov
 haveI:Nontrivial M:=finrank_pos_iff.mp (by omega:0< finrank K M)
 obtain ⟨v,vn⟩:=exists_ne (0:M)
 let Q:=F.shift (S51 D.f1 D.f0) v
 have q:Q.holds D.f1 d (U.image u.tag47):=F.ok v (qq v)
 exact ⟨_,Finset.Subset.refl _,le_rfl,A,a,recov,recov.bounds60 many Q q (tc v) (mc v) (pc v)
    (fun zm ze zt=>vn (F.shiftInj _ inj v zm ze zt))⟩
end
section
open Move51
theorem turnMu51 (rt:IsCoprime (p.r u.z) v.t):
  ∃μ:K[X],μ.natDegree≤(p.r u.z).natDegree ∧
    ∀ y:K,p.r u.z∣u.numer y+μ*u.denom y:=by
  have h:IsCoprime (p.r u.z) p.r₁:=p.cop.add_mul_right_left _
  obtain ⟨μ,md,hd⟩:=remShift (p.r u.z) (p.r₁*v.t) v.V u.hz.rn (h.mul_right rt)
  refine ⟨μ,md,fun y=>?_⟩
  have z:u.numer y+μ*u.denom y=
    p.r u.z*(v.t*(w.P y+μ))+(C (u.z^q)+C (y^q))*(v.V+μ*(p.r₁*v.t)):=by
   change p.r u.z*v.t*w.P y+(C (u.z^q)+C (y^q))*v.V+μ*(p.r y*v.t)=_
   unfold LinearJet.Pencil.r LinearJet.x
   linear_combination -(C (u.z^q)*μ*p.r₁*v.t)*CharTwo.two_eq_zero (R:=K[X])
  rw[z]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd _)
theorem numBound51 {y:K} (hy:y∈u.V):
  (u.numer y).natDegree≤1048575+(p.r u.z).natDegree+v.t.natDegree+Roof47.excess v u.z:=by
 have ud:(v.u u.z y).natDegree≤ v.V.natDegree:=by
  change ((C (u.z^q)+C (y^q))*v.V).natDegree≤_
  rw[←map_add]
  exact natDegree_C_mul_le _ _
 have pd:=w.pd y (u.good y hy).mem
 have t:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.r u.z) (q:=v.t))
  (le_refl (w.P y).natDegree))
 unfold numer Roof47.excess
 rw[show wY=1048575 from rfl]
 exact (natDegree_add_le _ _).trans (by omega)
theorem liftBound51 (x:Pin f w g P Az) (safe:Roof47.safe v g u.z)
  {y:K} (hy:y∈u.V):
  let D:=(x.d u.z u.hz.mem).D
  (liftH D (u.numer y) (u.denom y)).natDegree ≤
     4*1048575+cost D+4*((p.r u.z).natDegree+v.t.natDegree):=by
 intro D
 obtain ⟨a,b⟩:=safe
 rw[x.a _ u.hz.mem] at a
 rw[x.b _ u.hz.mem] at b
 have t:g.WF-5242874=cost D:=by
  rw[←(x.d u.z u.hz.mem).weight]
  change D.W_F-5242874=D.W_F+1-5242875
  omega
 rw[t] at a b
 have c:=(degABC D).2.2
 have nd:=u.numBound51 hy
 have bd:=u.height47 hy
 have ea:(D.gj 2).natDegree+4*Roof47.excess v u.z≤ cost D:=a
 have eb:(D.gj 1).natDegree+2*Roof47.excess v u.z≤ cost D+2*1048575:=b
 have ec:(D.gj 0).natDegree≤ cost D+4*1048575:=c
 have m1:=natDegree_mul_le (p:=D.gj 2) (q:=u.numer y^4)
 have m2:=natDegree_mul_le (p:=D.gj 1) (q:=u.numer y^2)
 have m3:=natDegree_mul_le (p:=D.gj 1*u.numer y^2) (q:=u.denom y^2)
 have m4:=natDegree_mul_le (p:=D.gj 0) (q:=u.denom y^4)
 rw[natDegree_pow] at m1 m2 m3 m4
 unfold liftH
 exact (natDegree_add_le _ _).trans (max_le
  ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))
end
section
open Move51 Module
include N in
theorem tagLayoutSharp51 (x:Pin f w g P Az)
  (b:Layout) (μ:K[X]) (V:Submodule K (b.space K))
  {k:ℕ} (U:Finset K) (sub:U⊆u.V)
  (many:12000<(U.image u.tag47).card)
  (kp:0< k)
  (ok:let D:=(x.d u.z u.hz.mem).D
    let F:=b.family D.f1 D.f0 (p.r u.z) μ
    ∀y∈U,let r:=u.tag47 y
       let z:=value51 D.f1 D.f0 d r
       (∀a:V,F.out r z a.val=0)∧paid k (fun a:V=>F.four r a.val))
  (room:13*k< finrank K V) (nc:b.ceiling≤124) (mc:b.col 1≤69) (pc:b.col 2≤14):
  let D:=(x.d u.z u.hz.mem).D
  ∃ T:Finset RatK,T⊆U.image u.tag47∧(U.image u.tag47).card≤T.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 T∧g.natDegree≤8∧A.natDegree≤31:=by
 let D:=(x.d u.z u.hz.mem).D
 have hn:D.f1≠0:=by
  intro e
  have hy:=D.f1_natDegree_eq
  rw[e,natDegree_zero] at hy
  contradiction
 let F:=b.family D.f1 D.f0 (p.r u.z) μ
 let Fv:Five60 K V:=
  ⟨F.mid.comp V.subtype,F.e.comp V.subtype,F.top.comp V.subtype⟩
 have n:=nativePlane51 D
 have hd:=D.f1_natDegree_eq.le
 have fd:=D.f0_natDegree_le
 refine u.tagSharp51 N x U sub many Fv ?_ ?_ ?_ ?_ ?_ kp ok ?_ room
 ·intro a hm he ht
  exact Subtype.ext (b.faithful (p.r u.z) μ n hn u.hz.rn a.val hm he ht)
 ·exact fun a=> b.flat (p.r u.z) μ n a.val
 ·intro _ a
  have m:=b.tc (p.r u.z) μ a.val hd fd
  exact ⟨m.1.trans nc,m.2.1.trans nc,m.2.2.trans nc⟩
 ·exact fun a=>(b.colDeg (p.r u.z) μ a.val hd fd 1).trans mc
 ·exact fun a=>(b.colDeg (p.r u.z) μ a.val hd fd 2).trans pc
 ·intro s
  obtain ⟨T,sub,size,rows⟩:=b.chooseTop60 D.f1 D.f0 (p.r u.z) μ pc s
  exact ⟨T,sub,size,fun a=>rows a.val⟩
end
section
open Move51
def cancel44 (y:K) (A B:K[X]):=
  ∃ c:K[X],c≠0∧IsCoprime (p.r u.z) c∧u.numer y=c*A∧u.denom y=c*B
theorem cancel_eq44 {y:K} {A B:K[X]} (hy:y∈u.V) (a:u.cancel44 y A B):
  φ A=φ B*u.tag47 y∧B≠0∧A.natDegree≤1048575+Roof47.excess v u.z+B.natDegree:=by
 obtain ⟨c,cn,_,e₁,e₂⟩:=a
 have n:φ c≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] RatK)).mpr cn
 have e:=u.tagEq51 hy
 rw[e₁,e₂,map_mul,map_mul,mul_assoc] at e
 have bn:=u.dn hy
 rw[e₂] at bn
 refine ⟨mul_left_cancel₀ n e,right_ne_zero_of_mul bn,?_⟩
 have h:=u.height47 hy
 rw[e₂,natDegree_mul cn (right_ne_zero_of_mul bn)] at h
 by_cases an:A=0
 ·simp[an]
 have z:=u.numBound51 hy
 rw[e₁,natDegree_mul cn an] at z
 omega
theorem scale44 (x:Pin f w g P Az) (safe:Roof47.safe v g u.z)
  {y:K} {A B:K[X]} (hy:y∈u.V) (a:u.cancel44 y A B):
  let D:=(x.d u.z u.hz.mem).D
  ∃ H:K[X],H.natDegree≤4*1048575+cost D+4*v.t.natDegree ∧
    φ (p.r u.z)^4*φ H=φ B^4*E(u.tag47 y) D.f1:=by
  intro D
  have b:=u.cancel_eq44 hy a
  obtain ⟨c,cn,cp,e₁,e₂⟩:=a
  have e:liftH D (u.numer y) (u.denom y)=c^4*liftH D A B:=by
   rw[e₁,e₂];unfold liftH;ring
  have dv:(p.r u.z)^4∣liftH D A B:=by
   apply (show IsCoprime ((p.r u.z)^4) (c^4) from cp.pow).dvd_of_dvd_mul_left
   rw[←e,u.hu_four x hy]
   exact ⟨j.h u.z*v.t^4*p.form y (w.P y) 1,by ring⟩
  obtain ⟨H,he⟩:=dv
  refine ⟨H,?_,?_⟩
  ·by_cases hn:H=0
   ·simp[hn]
   have t:(liftH D (u.numer y) (u.denom y)).natDegree ≤
     4*1048575+cost D+4*((p.r u.z).natDegree+v.t.natDegree):=u.liftBound51 x safe hy
   rw[e,he,natDegree_mul (pow_ne_zero _ cn) (mul_ne_zero (pow_ne_zero _ u.hz.rn) hn),
    natDegree_mul (pow_ne_zero _ u.hz.rn) hn] at t
   simp only[natDegree_pow] at t
   omega
  ·rw[←map_pow,←map_mul,←he]
   exact (hom51 D _ _ _ b.1).1
include N in
theorem travel44 (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B) (U:Finset K) (sub:U⊆u.V)
  (A E₀:K→ K[X]) (divs:∀y∈U,u.cancel44 y (A y) (E₀ y)):
  let D:=(x.d u.z u.hz.mem).D
  let b:=(p.r u.z).natDegree
  let t:=v.t.natDegree
  let ws:=1048575+b+2*t+Roof47.excess v u.z
  let H:=4*1048575+cost D+4*t
  ∃ μ:K[X],μ.natDegree≤ b∧∀ y∈U,Nonempty (Move51.Travel51 d D.f1 D.f0 (p.r u.z) μ
    (E₀ y) (u.tag47 y) (b+t) ws (ws+H) (ws+3*H-2)):=by
 intro D b t ws H
 obtain ⟨μ,md,hd⟩:=u.turnMu51 ch.rt
 refine ⟨μ,md,fun y yo=>?_⟩
 have hy:=sub yo
 obtain ⟨G,gd,ge⟩:=u.scale44 x ch.safe hy (divs y yo)
 have e:=u.cancel_eq44 hy (divs y yo)
 obtain ⟨c,cn,cp,ea,eb⟩:=divs y yo
 have n:=e.2.2
 have d₀:=u.height47 hy
 rw[eb,natDegree_mul cn e.2.1] at d₀
 have dv:p.r u.z∣A y+μ*E₀ y:=by
  apply cp.dvd_of_dvd_mul_left
  rw[mul_add,mul_left_comm c μ,←ea,←eb]
  exact hd y
 have l:=u.hz.rg
 exact travel N (nativePlane51 D) _ _ _ _ _ _ (u.tagD51 N x hy) e.1 ge
  u.hz.rn dv (b+t) ws H (by unfold b t;omega) (by unfold ws b t;omega)
  (by unfold ws b t;omega) (by unfold ws b t;omega) gd
end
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
variable {L:Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] [IsGalois K L]
variable {dL:Hasse (FractionRing L[X])}
variable (N':Native (F:=L) dL)
variable {I₀ I₁ J₀ J₁:Type}
section
include N N' in
theorem tagOffer44 {cut:ℕ} (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B)
  (U:Finset K) (sub:U⊆u.V) (many:12000<(U.image u.tag47).card)
  (A E':K→ K[X]) (divs:∀y∈U,u.cancel44 y (A y) (E' y))
  (red:∀y∈U,(E' y).natDegree+cut≤(p.r u.z).natDegree+v.t.natDegree)
  (δ:ℕ) (h' f':BiPoly L)
  (view:let D:=(x.d u.z u.hz.mem).D
     let a:=mapRingHom (algebraMap K L)
     View (1048575+Roof47.excess v u.z) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(p.r u.z).natDegree≤1048575+Roof47.excess v u.z)
  (F:Planting L I₀ J₀) (R:_root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L) (S₀ T:ℕ) (st:4*T≤ S₀)
  (offer:Offer44 (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree
   v.t.natDegree (Roof47.excess v u.z) δ S₀ T (F.cost+R.cost) cut)
  (ok:let D:=(x.d u.z u.hz.mem).D
     ∀y∈U,earns44 F R D.f1 D.f0 h' f' (p.r u.z) (E' y) v.t dL (u.tag47 y)
       (1048575+Roof47.excess v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree S₀ T):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.tag47∧(U.image u.tag47).card≤V.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  intro D
  obtain ⟨Q,k,ws,dd,rr,ww,mm,ce,mc,pc,kp,p₀,p₁,rk⟩:=offer
  obtain ⟨m,md,tt⟩:=u.travel44 N x ch U sub A E' divs
  let ι:=algebraMap K L
  let a:=mapRingHom ι
  have span:Span Q (1048575+Roof47.excess v u.z) (4*1048575+cost D)
     (p.r u.z).natDegree v.t.natDegree δ:=
   ⟨by omega,mm,dd,by omega,rr,ww,bw,view.even⟩
  have tn:a v.t≠0:=Polynomial.map_ne_zero v.tn
  obtain ⟨W,wd,valid⟩:=(reserve44' N' span view F R (p.r u.z) m).add (Layout.pad54 Q tn pc)
  have td:(a v.t).natDegree=v.t.natDegree:=natDegree_map ι
  rw[td] at wd
  let V:Submodule K (Q.space K):=Q.projSub W
  have le:finrank L W≤ finrank K V:=Q.projSub_bound W
  rw[Layout.dim] at wd
  have rank:13*k< finrank K V:=by omega
  refine u.tagLayoutSharp51 N x Q m V U sub many kp ?_ rank ce mc pc
  intro _ _ y hy
  obtain ⟨tr⟩:=tt y hy
  have trav:Travel51 d D.f1 D.f0 (p.r u.z) m (E' y) (u.tag47 y) Q.D Q.ws Q.R Q.W:=
   ⟨tr.a,tr.e,tr.g,by rw[dd];exact tr.bd,by rw[dd,ws];exact tr.ad,
    by rw[dd,rr,ws];exact tr.ed.trans (by omega),
    by rw[dd,ww,ws];exact tr.gd.trans (by omega),tr.ae,tr.er,tr.gw⟩
  have dy:equiv44 D.f1 D.f0 (u.tag47 y) dL:=by
   unfold equiv44
   rw[←liftRat_eval,←liftRat_eval,←(liftRat_d12 N N' _).1,←map_mul]
   exact congrArg (liftRat K L) (u.tagD51 N x (sub hy))
  have hd:=u.cancel_eq44 (sub hy) (divs y hy)
  have plan:=ok y hy
  rw[←dd] at plan
  exact pay44 N N' span view F R kp v.tn rfl trav (md.trans bw) u.hz.rn hd.2.1 rfl dy st
   ((red y hy).trans_eq dd.symm) p₀ p₁ plan W (fun a ha=>(valid a ha).2) (fun a ha=>(valid a ha).1)
end
section
include N N' in
theorem tagPlans44 {cut:ℕ} (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B)
  (U:Finset K) (sub:U⊆u.V) (many:12000<(U.image u.tag47).card)
  (A E':K→ K[X]) (divs:∀y∈U,u.cancel44 y (A y) (E' y))
  (red:∀y∈U,(E' y).natDegree+cut≤(p.r u.z).natDegree+v.t.natDegree)
  (δ:ℕ) (de:δ≤4*Roof47.excess v u.z+2) (h' f':BiPoly L)
  (view:let D:=(x.d u.z u.hz.mem).D
     let a:=mapRingHom (algebraMap K L)
     View (1048575+Roof47.excess v u.z) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(p.r u.z).natDegree≤1048575+Roof47.excess v u.z)
  (P₀:Planting L I₀ J₀) (P₁:Planting L I₁ J₁) (R₀ R₁:_root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L) (E₀ S₀ T Debt:ℕ)
  (funds:Funds44 (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree v.t.natDegree (Roof47.excess v u.z))
  (e:E₀+3*1477620=4*1048575+cost (x.d u.z u.hz.mem).D+14560)
  (s:64898800+8*E₀≤ S₀+Debt) (sd:Debt≤95000)
  (tr:7358980+2*E₀+Debt≤ T+190000) (tmax:T≤12000000)
  (tax:Funds44.scheme52 (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree v.t.natDegree
   (Roof47.excess v u.z) δ S₀ T E₀ cut (P₀.cost+R₀.cost) (P₁.cost+R₁.cost))
  (pay₀:let D:=(x.d u.z u.hz.mem).D
     ∀y∈U,earns44 P₀ R₀ D.f1 D.f0 h' f' (p.r u.z) (E' y) v.t dL (u.tag47 y)
       (1048575+Roof47.excess v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree S₀ T)
  (pay₁:let D:=(x.d u.z u.hz.mem).D
     ∀y∈U,earns44 P₁ R₁ D.f1 D.f0 h' f' (p.r u.z) (E' y) v.t dL (u.tag47 y)
       (1048575+Roof47.excess v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree (S₀+T+8*cut-(7358980+2*E₀)) T):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.tag47∧(U.image u.tag47).card≤V.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  rcases funds.offers de e s sd tr tax with a|b
  ·exact u.tagOffer44 N N' x ch U sub many A E' divs red δ h' f' view bw P₀ R₀ _ _ (by omega) a pay₀
  ·exact u.tagOffer44 N N' x ch U sub many A E' divs red δ h' f' view bw P₁ R₁ _ _ (by omega) b pay₁
