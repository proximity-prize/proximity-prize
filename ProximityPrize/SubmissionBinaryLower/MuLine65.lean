import ProximityPrize.SubmissionBinaryLower.MuFive65
import ProximityPrize.SubmissionBinaryLower.PackOfFourthAbSix47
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
set_option maxHeartbeats 380000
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
def band65 (U:Finset K) (u:ℕ):Prop:=
 U⊆l.V∧27000000≤U.card∧∀z∈U,u≤(l.L z).natDegree∧(l.L z).natDegree≤u+1000
theorem hasBand65:∃U u,l.band65 U u:=by
 let m:=fun z=>(l.L z).natDegree/1000
 obtain ⟨u,_,big⟩:∃u∈Finset.range 36,26999999<(l.V.filter fun z=>m z=u).card:=by
  by_contra! h
  have c:=Finset.sum_le_sum h
  rw[←Finset.card_eq_sum_card_fiberwise (s:=l.V) (t:=Finset.range 36) (f:=m)
    (fun {j} hj=>Finset.mem_range.mpr (by have:=l.ld _ hj;unfold m;omega)),
    Finset.sum_const,Finset.card_range,smul_eq_mul] at c
  have:=l.size;omega
 refine ⟨_,u*1000,Finset.filter_subset _ _,big,?_⟩
 intro z hz
 have:= (Finset.mem_filter.mp hz).2
 unfold m at this;omega
def cap65:Fin 5→ℕ:=![251000,251000,71000,71000,71000]
def row65 (z:K):Fin 5→K[X]:=
 ![b.m z,C (z^q)*b.m z,l.L z^2,C (z^q)^2*l.L z^2,C (z^q)^4*l.L z^2]
theorem rowCap65 {z:K} (hz:z∈l.V) (k:Fin 5):
 (l.row65 z k).natDegree≤cap65 k:=by
 have d:=l.degreeM65 hz
 have m:=(b.meas z (l.sub hz)).caps
 have u:=l.ld _ hz
 have d2:(C (z^q)^2).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
 have d4:(C (z^q)^4).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
 fin_cases k<;>simp [row65,cap65,-map_pow]
 ·omega
 ·apply natDegree_mul_le.trans;rw[natDegree_C];omega
 ·omega
 ·apply natDegree_mul_le.trans;rw[d2,natDegree_pow];omega
 ·apply natDegree_mul_le.trans;rw[d4,natDegree_pow];omega
theorem rowUpdate65 (A:Matrix (Fin 5) (Fin 5) K[X]) (j:Fin 5) (r:Fin 5→K[X]):
 (A.updateRow j r).det=A.transpose.adjugate j ⬝ᵥ r:=by
 rw[←cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
theorem rowPrice65 (A:Matrix (Fin 5) (Fin 5) K[X]) (i j:Fin 5)
 (ad:∀a k,(A a k).natDegree≤cap65 k):
 (A.transpose.adjugate i j).natDegree≤715000:=by
 let row:Fin 5→K[X]:=fun k=>if j=k then 1 else 0
 have u:=rowUpdate65 A i row
 have w:A.transpose.adjugate i ⬝ᵥ row=A.transpose.adjugate i j:=by simp[dotProduct,row]
 rw[w] at u
 rw[←u]
 apply (det_degree65 _ cap65 ?_).trans (by decide)
 intro k t
 by_cases h:k=i
 ·subst k;rw[Matrix.updateRow_self];unfold row;split<;>simp
 rw[Matrix.updateRow_ne h]
 exact ad _ _
variable {U:Finset K} {u:ℕ}
theorem linear65 (bd:l.band65 U u):
 ∃v:Fin 5→K[X],v≠0∧(∀j,(v j).natDegree≤715000)∧∀z∈U,v ⬝ᵥ l.row65 z=0:=by
 by_contra no
 have get (m:ℕ) (hm:m≤5):
   ∃A:Matrix (Fin 5) (Fin 5) K[X],A.det≠0∧(∀a k,(A a k).natDegree≤cap65 k)∧
    ∀j:Fin 5,j.val<m→∃z∈U,A j=l.row65 z:=by
  induction m with
  | zero=>
   refine ⟨1,by simp,?_,fun j h=>by omega⟩
   intro a k;rw[Matrix.one_apply];split<;>simp
  | succ m ih=>
   obtain ⟨A,an,ad,old⟩:=ih (by omega)
   let j:Fin 5:=⟨m,hm⟩
   obtain ⟨z,hz,n⟩:∃z∈U,(A.updateRow j (l.row65 z)).det≠0:=by
    by_contra! h
    apply no
    refine ⟨_,?_,(fun a=>rowPrice65 A j a ad),fun z hz=>(rowUpdate65 _ _ _).symm.trans (h z hz)⟩
    intro e
    apply an
    have d:=rowUpdate65 A j (A j)
    rw[Matrix.updateRow_eq_self,e,zero_dotProduct] at d
    exact d
   refine ⟨_,n,?_,?_⟩
   ·intro a k
    by_cases h:a=j
    ·subst a;rw[Matrix.updateRow_self];exact l.rowCap65 (bd.1 hz) k
    rw[Matrix.updateRow_ne h];exact ad _ _
   intro a ha
   by_cases h:a=j
   ·subst a;exact ⟨z,hz,Matrix.updateRow_self⟩
   have lt:a.val<m:=by have:a.val≠m:=(fun e=>h (Fin.ext e));omega
   obtain ⟨y,hy,eq⟩:=old a lt
   exact ⟨y,hy,(Matrix.updateRow_ne h).trans eq⟩
 obtain ⟨A,an,_,e⟩:=get 5 le_rfl
 choose w hw we using fun j:Fin 5=>e j j.isLt
 apply an
 rw[show A=l.five65 w by apply Matrix.ext;intro j k;exact congrFun (we j) k]
 exact l.vanishFive65 w (fun j=>bd.1 (hw j)) u (fun j=>bd.2.2 _ (hw j))
theorem labels65 {n:ℕ} (sz:n≤U.card):
  ∃w:Fin n→K,Function.Injective w∧∀j,w j∈U:=by
 obtain ⟨w⟩:=Function.Embedding.nonempty_of_card_le
  (show Fintype.card (Fin n)≤Fintype.card ↥U by simpa using sz)
 exact ⟨_,Subtype.val_injective.comp w.injective,fun j=>(w j).prop⟩
def arc65 (a b c t:K[X]):=a+t^2*b+t^4*c
def base65 (M N t:K[X]):=M+t*N
theorem extractLine65 (hq:q=1∨q=2) (bd:l.band65 U u):
 ∃M N a d c:K[X],(M≠0∨N≠0)∧M.natDegree≤715000∧N.natDegree≤715000∧a.natDegree≤715000∧
 d.natDegree≤715000∧c.natDegree≤715000∧∀z∈U,
   base65 M N (C (z^q))*b.m z=l.L z^2*arc65 a d c (C (z^q)):=by
 obtain ⟨v,vn,vc,h⟩:=l.linear65 bd
 have eq (z:K) (hz:z∈U):
   base65 (v 0) (v 1) (C (z^q))*b.m z=l.L z^2*arc65 (v 2) (v 3) (v 4) (C (z^q)):=by
  have t:=h z hz
  simp[dotProduct,Fin.sum_univ_succ,row65,-map_pow] at t
  unfold base65 arc65
  rw[←sub_eq_zero,sub_eq_add_neg,CharTwo.neg_eq]
  linear_combination t
 refine ⟨_,_,_,_,_,?_,vc 0,vc 1,vc 2,vc 3,vc 4,eq⟩
 by_contra! h0
 obtain ⟨w,inj,hw⟩:=labels65 (show 3≤U.card by have:=bd.2.1;omega)
 let x:=fun i=>zc47 q (w i)
 let y:Fin 3→K[X]:=![v 2,v 3,v 4]
 have dist (i j:Fin 3) (ne:i≠j):IsUnit (x i-x j):=zc47_unit hq (inj.ne ne)
 have t (j:Fin 3):(0:K[X])∣1*((vandermonde x) j ⬝ᵥ y):=by
  have p:=eq _ (hw j)
  simp only [base65,h0.1,h0.2,mul_zero,add_zero,zero_mul] at p
  have k:=(mul_eq_zero.mp p.symm).resolve_left (pow_ne_zero _ (l.ln (bd.1 (hw j))))
  rw[one_mul,zero_dvd_iff]
  simp [dotProduct,Fin.sum_univ_three,vandermonde_apply,y,x,zc47,-map_pow]
  unfold arc65 at k
  linear_combination k
 have z (j:Fin 3):y j=0:=by simpa using Six47.vander_dvd dist y 0 1 t j
 apply vn
 funext j
 fin_cases j
 ·exact h0.1
 ·exact h0.2
 ·exact z 0
 ·exact z 1
 exact z 2

def aligned65 (V:Finset K):Prop:=
 ∀z∈V,∀y∈V,∀x:F,0<2*v4 i x (l.L z)-v4 i x (b.m z)→
  2*v4 i x (l.L z)-v4 i x (b.m z)=2*v4 i x (l.L y)-v4 i x (b.m y)
theorem align65 (bd:U⊆l.V) (sz:25000000≤U.card) {W:K[X]} (wn:W≠0) (a:K→K[X]) {d:ℕ}
 (ad:Param47 U d a) (bill:W.natDegree*d≤21000000)
 (eq:∀z∈U,W*b.m z=l.L z^2*a z):
 ∃V⊆U,4000000≤V.card∧l.aligned65 V:=by
 have an (z:K) (h:z∈U):a z≠0:=right_ne_zero_of_mul (show l.L z^2*a z≠0 by
  rw[←eq z h];exact mul_ne_zero wn (b.mn (l.sub (bd h))))
 obtain ⟨V,sub,card,ok⟩:=ad.select_v4roots i (Finset.Subset.refl U) (Finset.card_pos.mp (by omega)) an W
 refine ⟨V,sub,by omega,?_⟩
 intro z hz y hy x pos
 have ord (j:K) (h:j∈V):v4 i x W=2*v4 i x (l.L j)-v4 i x (b.m j)+v4 i x (a j):=by
  have e:=congrArg (v4 i x) (eq _ (sub h))
  have ln:=l.ln (bd (sub h))
  rw[vmul i x wn (b.mn (l.sub (bd (sub h)))),vmul i x (pow_ne_zero _ ln) (an _ (sub h)),vpow i x ln] at e
  omega
 have h1:=ord z hz
 have h2:=ord y hy
 have k:=vnn i x (a z)
 have r0:x∈(W.map i).roots.toFinset:=by
  rw[Multiset.mem_toFinset,mem_roots (map_ne_zero wn),IsRoot.def]
  by_contra n
  have h4:v4 i x W=0:=by unfold v4 mult;rw[rootMultiplicity_eq_zero n];simp
  omega
 have h3:v4 i x (a z)=v4 i x (a y):=by unfold v4 mult;rw[ok z hz y hy x r0]
 omega
theorem reduce65 {J:Type} [Field J] (a d:J[X]) (dn:d≠0):
 ∃G M N:J[X],G≠0∧N≠0∧IsCoprime M N∧a=G*M∧d=G*N:=by
 let G:=gcd a d
 have ng:G≠0:=ne_zero_of_dvd_ne_zero dn (gcd_dvd_right _ _)
 have ea:a=G*(a/G):=(EuclideanDomain.mul_div_cancel' ng (gcd_dvd_left a d)).symm
 have ed:d=G*(d/G):=(EuclideanDomain.mul_div_cancel' ng (gcd_dvd_right a d)).symm
 exact ⟨G,_,_,ng,right_ne_zero_of_mul (show G*(d/G)≠0 by rw[←ed];exact dn),isCoprime_div_gcd_div_gcd dn,ea,ed⟩

theorem twoDvd65 (hq:q=1∨q=2) {M N h:K[X]} (cp:IsCoprime M N) {z y:K} (ne:z≠y)
 (d0:h∣base65 M N (C (z^q))) (d1:h∣base65 M N (C (y^q))):h∣1:=by
 have dv:h∣N:=by
  apply (Mob47.unit_diff hq ne).dvd_mul_right.mp
  rw[mul_comm N,sub_mul]
  simpa only [base65,add_sub_add_left_eq_sub] using dvd_sub d0 d1
 have dm:h∣M:=by
  unfold base65 at d0
  exact (dvd_add_left (dvd_mul_of_dvd_right dv _)).mp d0
 obtain ⟨a,d,e⟩:=cp
 rw[←e]
 exact dvd_add (dvd_mul_of_dvd_right dm _) (dvd_mul_of_dvd_right dv _)

def res65 (M N a d c:K[X]):=N^4*a+N^2*M^2*d+M^4*c
def tail65 (M N d c t:K[X]):=base65 M N t*(N^2*d+base65 M N t^2*c)
theorem unfold65 (M N a d c t:K[X]):
 N^4*arc65 a d c t=res65 M N a d c+base65 M N t*tail65 M N d c t:=by
 unfold arc65 res65 tail65
 rw[←mul_assoc,←sq]
 have v:base65 M N t^2=M^2+t^2*N^2:=by rw[base65,add_pow_char _ _ 2,mul_pow]
 rw[v,mul_add (M^2+t^2*N^2),←mul_assoc _ (M^2+t^2*N^2),←sq (M^2+t^2*N^2),add_pow_char _ _ 2]
 linear_combination -(M^2*N^2*d+M^4*c)*CharTwo.two_eq_zero (R:=K[X])

def fits65 (V:Finset K) (G M N a d c:K[X]):Prop:=
 G≠0∧IsCoprime M N∧M.natDegree≤70962∧N.natDegree≤70962∧
 ∀z∈V,G*base65 M N (C (z^q))*b.m z=l.L z^2*arc65 a d c (C (z^q))

set_option maxHeartbeats 1300000 in
theorem resolve65 (hq:q=1∨q=2) (bd:l.band65 U u):
 ∃V⊆U,4000000≤V.card∧(l.aligned65 V∨∃G M N a d c,l.fits65 V G M N a d c):=by
 obtain ⟨m,n,a,d,c,mn,md,nd,ad,dd,cd,e⟩:=l.extractLine65 hq bd
 have hq2:q≤2:=by omega
 have pc:Param47 U q (fun z=>C (z^q)):=Param47.scalar q
 by_cases hn:n=0
 ·have mm:=mn.resolve_right (not_not.mpr hn)
  have pa:Param47 U (max (max 0 (2*q+0)) (4*q+0)) (fun z=>arc65 a d c (C (z^q))):=
    ((Param47.const _).add ((pc.pow 2).mul (Param47.const _))).add ((pc.pow 4).mul (Param47.const _))
  obtain ⟨V,s,sz,v⟩:=l.align65 bd.1 (by have:=bd.2.1;omega) mm _ pa (by rcases hq with rfl|rfl<;>simp<;>omega)
   (fun z hz=>by simpa only [base65,hn,mul_zero,add_zero] using e _ hz)
  exact ⟨V,s,sz,.inl v⟩
 obtain ⟨G,M,N,gn,nn,cp,hM,hN⟩:=reduce65 m n hn
 have nm:M.natDegree≤715000:=by
  by_cases z:M=0
  ·rw[z,natDegree_zero];omega
  rw[hM,natDegree_mul gn z] at md;omega
 have ng:=congrArg natDegree hN
 rw[natDegree_mul gn nn] at ng
 let Z0:=fun z=>base65 M N (C (z^q))
 have px:Param47 U (max 0 (q+0)) Z0:=(Param47.const _).add (pc.mul (Param47.const _))
 have size:=bd.2.1
 have ex:∃z∈U,Z0 z≠0:=by
  by_contra! h
  obtain ⟨w,inj,hw⟩:=labels65 (show 2≤U.card by omega)
  have dv:=twoDvd65 (h:=(0:K[X])) hq cp (inj.ne (show (0:Fin 2)≠1 by decide))
    (zero_dvd_iff.mpr (h _ (hw 0))) (zero_dvd_iff.mpr (h _ (hw 1)))
  exact one_ne_zero (zero_dvd_iff.mp dv)
 obtain ⟨T,ts,tc,tn⟩:=px.select_nonzero (Finset.Subset.refl U) ex
 have eq (z:K) (hz:z∈U):G*Z0 z*b.m z=l.L z^2*arc65 a d c (C (z^q)):=by
  rw[←e _ hz,hM,hN];unfold Z0 base65;ring
 let R:=res65 M N a d c
 have key (z:K) (hz:z∈U):
  N^4*(G*Z0 z*b.m z)=l.L z^2*(R+Z0 z*tail65 M N d c (C (z^q))):=by
  rw[eq _ hz,mul_left_comm];unfold R Z0;rw[unfold65]
 by_cases rn:R=0
 ·let P:=fun z=>tail65 M N d c (C (z^q))
  have p0:Param47 T 2 Z0:=by
   have p:Param47 T q (fun z=>C (z^q)):=Param47.scalar q
   exact ((Param47.const M).add (p.mul (Param47.const N))).mono (by omega)
  have pt:Param47 T 6 P:=p0.mul ((Param47.const _).add ((p0.pow 2).mul (Param47.const _)))
  obtain ⟨V,s,sz,v⟩:=l.align65 (ts.trans bd.1) (by omega) (mul_ne_zero (pow_ne_zero 4 nn) gn) P pt
   (by rw[natDegree_mul (pow_ne_zero 4 nn) gn,natDegree_pow];omega) (by
    intro z hz
    have h:=key _ (ts hz)
    rw[rn,zero_add] at h
    apply mul_left_cancel₀ (tn z hz)
    unfold P
    linear_combination h)
  exact ⟨V,s.trans ts,sz,.inl v⟩
 have rd:R.natDegree≤3575000:=by
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  ·apply natDegree_mul_le.trans;have:=natDegree_mul_le (p:=N^2) (q:=M^2);rw[natDegree_pow,natDegree_pow] at this;omega
  apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 obtain ⟨V,s,sz,A,an,ar,av⟩:=px.select_gcd ts tn R rn (by rcases hq with rfl|rfl<;>simp<;>omega)
 have vc:4000000≤V.card:=by rcases hq with rfl|rfl<;>simp at sz tc<;>omega
 obtain ⟨w,inj,hw⟩:=labels65 (show 2≤V.card by omega)
 have nz:w 0≠w 1:=inj.ne (by decide)
 have unit:=twoDvd65 hq cp nz (av _ (hw 0)).1 (av _ (hw 1)).1
 have dv (z:K) (hz:z∈V):(Z0 z).natDegree≤70962:=by
  have cop:IsCoprime (Z0 z) R:=by
   let D:=EuclideanDomain.gcd (Z0 z) R
   have d:D∣1:=((av _ hz).2 _ (EuclideanDomain.gcd_dvd_right _ _)
    (EuclideanDomain.gcd_dvd_left _ _)).trans unit
   obtain ⟨t,ht⟩:=d
   unfold D at ht; rw[EuclideanDomain.gcd_eq_gcd_ab] at ht
   exact ⟨EuclideanDomain.gcdA (Z0 z) R*t,EuclideanDomain.gcdB (Z0 z) R*t,by rw[ht];ring⟩
  have h:Z0 z∣l.L z^2*R:=by
   have h:=key _ (ts (s hz))
   rw[mul_add] at h
   apply (dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_right (Z0 z) _) _)).mp
   rw[←h]
   exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have g:=natDegree_le_of_dvd (cop.dvd_of_dvd_mul_right h) (pow_ne_zero 2 (l.ln (bd.1 (ts (s hz)))))
  rw[natDegree_pow] at g
  have:=l.ld _ (bd.1 (ts (s hz)));omega
 have nb:N.natDegree≤70962:=by
  have d0:=natDegree_sub_le (Z0 (w 0)) (Z0 (w 1))
  rw[show Z0 (w 0)-Z0 (w 1)=(C ((w 0)^q)-C ((w 1)^q))*N by unfold Z0 base65;ring,
    natDegree_mul (Mob47.unit_diff hq nz).ne_zero nn] at d0
  have:=dv _ (hw 0);have:=dv _ (hw 1);omega
 have mb:M.natDegree≤70962:=by
  have z:=natDegree_sub_le (Z0 (w 0)) (C ((w 0)^q)*N)
  rw[show Z0 (w 0)-C ((w 0)^q)*N=M by unfold Z0 base65;ring] at z
  exact z.trans (max_le (dv _ (hw 0)) (natDegree_mul_le.trans (by rw[natDegree_C,zero_add];exact nb)))
 exact ⟨V,s.trans ts,vc,.inr ⟨G,M,N,a,d,c,gn,cp,mb,nb,fun z hz=>eq z (ts (s hz))⟩⟩
