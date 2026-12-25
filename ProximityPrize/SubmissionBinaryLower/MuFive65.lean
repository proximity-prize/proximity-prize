import ProximityPrize.SubmissionBinaryLower.AbRank60
set_option linter.all false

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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
noncomputable section
namespace Span47
variable {s:f.Span47}
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)
open B6407NativeLabelAssembly
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)
namespace Five65
set_option maxHeartbeats 2500000
/-- A pencil has at most one exceptional label on which its degree
drops. On the others remove the common divisor against a fixed test. -/
theorem factor_degree {a b R:K[X]} (cp:IsCoprime a b)
  (hq:q=1∨q=2) (size:25000≤S.card) (rn:R≠0) (rd:R.natDegree≤10000000)
  {u:ℕ} (div:∀z∈S,a+C (z^q)*b=0∨∃L:K[X],L≠0∧L.natDegree≤u∧a+C (z^q)*b∣R*L):
  a.natDegree≤u+1000∧b.natDegree≤u+1000:=by
 let A (z:K):=a+C (z^q)*b
 let G (z:K):=EuclideanDomain.gcd (A z) R
 have ga (z:K):G z∣A z:=EuclideanDomain.gcd_dvd_left _ _
 have gr (z:K):G z∣R:=EuclideanDomain.gcd_dvd_right _ _
 have gn (z:K):G z≠0:=ne_zero_of_dvd_ne_zero rn (gr z)
 have cop (z w:K) (ne:z≠w):IsCoprime (G z) (G w):=by
  let r:=EuclideanDomain.gcd (G z) (G w)
  have dz:r∣G z:=EuclideanDomain.gcd_dvd_left _ _
  have dw:r∣G w:=EuclideanDomain.gcd_dvd_right _ _
  obtain ⟨da,db⟩:=Mob47.two_points a b r _ _ (Mob47.unit_diff hq ne) (dz.trans (ga _)) (dw.trans (ga _))
  exact EuclideanDomain.gcd_isUnit_iff.mp (cp.isUnit_of_dvd' da db)
 have dv:(∏z∈S,G z)∣R:=Finset.prod_dvd_of_coprime (fun z _ w _ ne=>cop z w ne) (fun z _=>gr z)
 have h:=natDegree_le_of_dvd dv rn
 rw[natDegree_prod _ _ (fun z _=>gn z)] at h
 have pick (U:Finset K) (hu:U⊆S) (sz:24999≤U.card):∃z∈U,(A z).natDegree≤u+1000:=by
  have small:∃z∈U,(G z).natDegree≤1000:=by
   by_contra! bad
   have lb:=Finset.sum_le_sum (fun z (hz:z∈U)=>show 1000≤(G z).natDegree from (bad z hz).le)
   have hi:=Finset.sum_le_sum_of_subset (f:=fun z=>(G z).natDegree) hu
   rw[Finset.sum_const,nsmul_eq_mul] at lb
   change U.card*1000≤∑i∈U,(G i).natDegree at lb
   omega
  obtain ⟨z,hz,cap⟩:=small
  rcases div z (hu hz) with zero|⟨L,ln,ld,d⟩
  ·exact ⟨z,hz,by unfold A;rw[zero,natDegree_zero];omega⟩
  have dd:A z∣G z*L:=by
   rw[show G z=_ from EuclideanDomain.gcd_eq_gcd_ab (A z) R,add_mul]
   apply dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
   rw[mul_right_comm];exact dvd_mul_of_dvd_left d _
  have m:=(natDegree_le_of_dvd dd (mul_ne_zero (gn z) ln)).trans natDegree_mul_le
  exact ⟨z,hz,by omega⟩
 obtain ⟨z,hz,zd⟩:=pick S Finset.Subset.rfl (by omega)
 obtain ⟨w,hw,wd⟩:=pick (S.erase z) (Finset.erase_subset ..) (by rw[Finset.card_erase_of_mem hz];omega)
 have un:=Mob47.unit_diff hq (Finset.mem_erase.mp hw).1
 have bd:b.natDegree≤u+1000:=by
  by_cases bn:b=0
  ·simp[bn]
  have e:A w-A z=(C (w^q)-C (z^q))*b:=by unfold A;ring
  have dd:=natDegree_sub_le (A w) (A z)
  rw[e,natDegree_mul un.ne_zero bn] at dd
  omega
 refine ⟨?_,bd⟩
 have d:=natDegree_sub_le (A z) (C (z^q)*b)
 rw[show A z-C (z^q)*b=a by unfold A;ring] at d
 have x:=natDegree_mul_le (p:=C (z^q)) (q:=b)
 rw[natDegree_C] at x
 omega

theorem pencil_degree {a b A B C₀ D E:K[X]} (cp:IsCoprime a b)
  (hq:q=1∨q=2) (size:25000≤S.card)
  (small:∀Q∈([A,B,C₀,D,E]:List K[X]),Q.natDegree≤1800000)
  (fac:∀z:K,a+C (z^q)*b∣A+C (z^q)*B)
  (drop:∀z:K,A+C (z^q)*B=0→a+C (z^q)*b=0)
  {u:ℕ} (rel:∀z∈S,∃L M:K[X],L≠0∧M≠0∧L.natDegree≤u∧M.natDegree≤u∧
   (A+C (z^q)*B)*M=L*(C₀+C (z^q)^2*D+C (z^q)^4*E))
  (bn:B≠0) : a.natDegree≤u+1000∧b.natDegree≤u+1000:=by
 let R:=B^4*C₀+A^2*B^2*D+A^4*E
 have da:=small A (by simp)
 have db:=small B (by simp)
 have dc:=small C₀ (by simp)
 have dd:=small D (by simp)
 have de:=small E (by simp)
 have test (z:K) : R=B^4*(C₀+C (z^q)^2*D+C (z^q)^4*E)+
   (A+C (z^q)*B)^2*(B^2*D+(A+C (z^q)*B)^2*E):=by
  unfold R
  rw[add_pow_char _ _ 2]
  linear_combination -((C (z^q)*B)^2*B^2*D+(C (z^q)*B)^4*E+
    A^2*(C (z^q)*B)^2*E)*CharTwo.two_eq_zero (R:=K[X])
 by_cases rn:R=0
 ·apply factor_degree cp hq size (pow_ne_zero 4 bn) (by rw[natDegree_pow];omega)
  intro z hz
  obtain ⟨L,M,ln,mn,ld,md,e⟩:=rel z hz
  by_cases n:A+C (z^q)*B=0
  ·exact Or.inl (drop z n)
  right
  refine ⟨M,mn,md,?_⟩
  apply (fac z).trans
  apply (mul_dvd_mul_iff_left n).mp
  rw[←mul_assoc,←sq]
  have h:=test z
  rw[rn] at h
  refine ⟨L*(B^2*D+(A+C (z^q)*B)^2*E),?_⟩
  linear_combination B^4*e-L*h-(A+C (z^q)*B)^2*L*(B^2*D+(A+C (z^q)*B)^2*E)*CharTwo.two_eq_zero (R:=K[X])
 have rd:R.natDegree≤10000000:=by
  unfold R
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  ·apply natDegree_mul_le.trans
   have h:=natDegree_mul_le (p:=A^2) (q:=B^2)
   rw[natDegree_pow,natDegree_pow] at h
   omega
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 apply factor_degree cp hq size rn rd
 intro z hz
 obtain ⟨L,M,ln,mn,ld,md,e⟩:=rel z hz
 right
 refine ⟨L,ln,ld,(fac z).trans ?_⟩
 rw[test z,add_mul,mul_comm (B^4*_),←mul_assoc,mul_comm L (B^4),mul_assoc,←e]
 exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide:2≠0)) _) _)

abbrev Rows65:=Fin 4 → Fin 5 → K[X]
def box (a:Rows65) (y:Fin 5→K[X]):Matrix (Fin 5) (Fin 5) K[X]:=
 Matrix.of (Fin.cons y a)
def cof (a:Rows65) (k:Fin 5):K[X]:=((box a 0).submatrix Fin.succ k.succAbove).det
theorem box_eq (a:Rows65) (y:Fin 5→K[X]):
 (box a y).det=∑j,y j*cof a j:=by
 rw[Matrix.det_succ_row_zero]
 apply Finset.sum_congr rfl
 intro j _
 have eq:(box a y).submatrix Fin.succ j.succAbove=(box a 0).submatrix Fin.succ j.succAbove:=by
  ext i k:1;simp[box]
 rw[eq,CharTwo.neg_eq,one_pow,one_mul]
 rfl
theorem kernel (a:Rows65) (i:Fin 4):∑j,a i j*cof a j=0:=by
 rw[←box_eq]
 apply Matrix.det_zero_of_row_eq (i:=0) (j:=i.succ)
 ·exact Ne.symm (Fin.succ_ne_zero i)
 ·ext k:1
  simp[box]
theorem order {n:ℕ} (a:Matrix (Fin n) (Fin n) K[X]) (width:Fin n→ℕ)
  (bounds:∀i j,(a i j).natDegree≤width j):a.det.natDegree≤∑j,width j:=by
 rw[Matrix.det_apply']
 apply natDegree_sum_le_of_forall_le
 intro σ _
 refine natDegree_mul_le.trans ?_
 have h:((↑(↑(Equiv.Perm.sign σ):ℤ)):K[X]).natDegree=0:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h<;>simp[h]
 rw[h,zero_add]
 exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _=>bounds (σ i) i)
theorem cof_bound (a:Rows65) (width:Fin 5→ℕ)
  (bounds:∀i j,(a i j).natDegree≤width j) (j:Fin 5):
 (cof a j).natDegree≤∑k:Fin 4,width (j.succAbove k):=by
 apply order
 intro i k
 simpa [box] using bounds i (j.succAbove k)

theorem expense {t h₀ h₁ B₀ B₁:K[X]} (tn:t≠0)
 (d0:t∣(h₀+B₀)^2) (d1:t∣(h₁+B₁)^2)
 {A B C₀ D E:K[X]} (rel:t∣B*h₀+A*h₁)
 (nz:B*B₀+A*B₁≠0)
 (hq:q=1∨q=2) (size:25000≤S.card)
 (small:∀Q∈([A,B,C₀,D,E]:List K[X]),Q.natDegree≤1800000)
 {u m w:ℕ} (degA:A.natDegree≤m) (degB:B.natDegree≤m)
 (w0:B₀.natDegree≤w) (w1:B₁.natDegree≤w)
 (id:∀z∈S,∃L M:K[X],L≠0∧M≠0∧L.natDegree≤u∧M.natDegree≤u∧
   (A+C (z^q)*B)*M=L*(C₀+C (z^q)^2*D+C (z^q)^4*E)):
 t.natDegree≤m+u+1000+2*w:=by
 have shift:t∣B*(h₀+B₀)^2:=dvd_mul_of_dvd_right d0 _
 by_cases bn:B=0
 ·rw[bn,zero_mul,zero_add] at nz rel
  have dv:t∣A*B₁^2:=by
   have f:=dvd_add (dvd_mul_of_dvd_right d1 A) (dvd_mul_of_dvd_left rel h₁)
   rw[add_pow_char _ _ 2,mul_add,add_right_comm,mul_assoc A h₁,←sq] at f
   simpa[CharTwo.add_self_eq_zero] using f
  have x:=(natDegree_le_of_dvd dv (mul_ne_zero (left_ne_zero_of_mul nz)
    (pow_ne_zero 2 (right_ne_zero_of_mul nz)))).trans natDegree_mul_le
  rw[natDegree_pow] at x;omega
 let g:=GCDMonoid.gcd A B
 let a:=A/g
 let b:=B/g
 have gn:g≠0:=ne_zero_of_dvd_ne_zero bn (GCDMonoid.gcd_dvd_right _ _)
 have ea:A=g*a:=(EuclideanDomain.mul_div_cancel' gn (GCDMonoid.gcd_dvd_left A B)).symm
 have eb:B=g*b:=(EuclideanDomain.mul_div_cancel' gn (GCDMonoid.gcd_dvd_right A B)).symm
 have cp:IsCoprime a b:=isCoprime_div_gcd_div_gcd bn
 have eq (z:K):A+C (z^q)*B=g*(a+C (z^q)*b):=by rw[mul_add,←ea,mul_left_comm g,←eb]
 obtain ⟨da,db⟩:=pencil_degree cp hq size small (fun z=>⟨g,(eq z).trans (mul_comm ..)⟩)
  (fun z h=> (mul_eq_zero.mp ((eq z).symm.trans h)).resolve_left gn) id bn
 have d:t∣(B*B₀+A*B₁)*(b*B₀+a*B₁):=by
  have d:=dvd_add (dvd_mul_of_dvd_left rel (b*h₀+a*h₁))
   (dvd_add (dvd_mul_of_dvd_right d0 (g*b^2)) (dvd_mul_of_dvd_right d1 (g*a^2)))
  convert d using 1
  rw[ea,eb]
  linear_combination -(g*b^2*h₀^2+g*a^2*h₁^2+g*a*b*h₀*h₁+
   g*a^2*h₁*B₁+g*b^2*h₀*B₀-g*a*b*B₀*B₁)*CharTwo.two_eq_zero (R:=K[X])
 have n:b*B₀+a*B₁≠0:=by
  intro e;apply nz
  rw[ea,eb,mul_assoc,mul_assoc,←mul_add,e,mul_zero]
 have h:=(natDegree_le_of_dvd d (mul_ne_zero nz n)).trans natDegree_mul_le
 have ha:=(natDegree_add_le (B*B₀) (A*B₁)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
 have hb:=(natDegree_add_le (b*B₀) (a*B₁)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
 omega
theorem det_vanish (a:Matrix (Fin 5) (Fin 5) K[X]) {t h₀ h₁ B₀ B₁ E G J:K[X]}
 (tn:t≠0) (d0:t∣(h₀+B₀)^2) (d1:t∣(h₁+B₁)^2)
 (rel:∀i,t^2∣(t*h₀)*a i 0+(t*h₁)*a i 1+E*a i 2+G*a i 3+J*a i 4)
 (nz:B₀≠0∨B₁≠0) {w m u:ℕ} (w0:B₀.natDegree≤w) (w1:B₁.natDegree≤w)
 (width:∀i j,(a i j).natDegree≤(![m,m,u,u,u]:Fin 5→ℕ) j)
 (gap:2*m+3*u+2*w<t.natDegree):a.det=0:=by
 let v:Fin 5→K[X]:=![t*h₀,t*h₁,E,G,J]
 choose y eq using rel
 have hv:a *ᵥ v=t^2 • y:=by
  ext i:1
  change _=t^2*y i
  rw[←eq i]
  simp [mulVec,dotProduct,Fin.sum_univ_succ,v];ring
 have r:=congrArg (fun z=>a.adjugate *ᵥ z) hv
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_smul] at r
 have dx:=order a _ width
 simp only[Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty] at dx
 by_contra dn
 have fee (h B:K[X]) (d:t∣(h+B)^2) (nb:B≠0) (bd:B.natDegree≤w)
    (k:Fin 5) (ve:v k=t*h):False:=by
  have e:a.det*(t*h)=t^2*(a.adjugate *ᵥ y) k:=by rw[←ve];exact congrFun r k
  have hh:t∣a.det*h:=by
   apply (mul_dvd_mul_iff_left tn).mp
   rw[mul_left_comm,sq] at e
   exact ⟨_,e⟩
  rw[add_pow_char _ _ 2] at d
  have dv:t∣a.det*B^2:=by
   have f:=dvd_mul_of_dvd_right d a.det
   rw[mul_add] at f
   apply (dvd_add_right _).mp f
   rw[sq,←mul_assoc];exact dvd_mul_of_dvd_left hh _
  have p:=(natDegree_le_of_dvd dv (mul_ne_zero dn (pow_ne_zero 2 nb))).trans natDegree_mul_le
  rw[natDegree_pow] at p
  omega
 rcases nz with n|n
 ·exact fee _ _ d0 n w0 0 rfl
 exact fee _ _ d1 n w1 1 rfl
def row (M x L c:K[X]):Fin 5→K[X]:=![M,x*M,L,x^2*L,c*L]
def cap (m u:ℕ):Fin 5→ℕ:=![m,m,u,u,u]
theorem row_bound {M x L c:K[X]} {m u:ℕ} (md:M.natDegree≤m) (xd:x.natDegree=0)
 (ld:L.natDegree≤u) (cd:c.natDegree=0) (j:Fin 5):(row M x L c j).natDegree≤cap m u j:=by
 fin_cases j
 ·exact md
 ·exact natDegree_mul_le.trans (by rw[xd,zero_add];exact md)
 ·exact ld
 ·exact natDegree_mul_le.trans (by rw[natDegree_pow,xd,mul_zero,zero_add];exact ld)
 ·exact natDegree_mul_le.trans (by rw[cd,zero_add];exact ld)
def rowrel (t h₀ h₁ E G J:K[X]) (r:Fin 5→K[X]):Prop:=
 t^2∣(t*h₀)*r 0+(t*h₁)*r 1+E*r 2+G*r 3+J*r 4
theorem close (a:Rows65) {t h₀ h₁ B₀ B₁ E G J:K[X]}
 (tn:t≠0) (d0:t∣(h₀+B₀)^2) (d1:t∣(h₁+B₁)^2)
 (hq:q=1∨q=2) (size:25000≤S.card)
 (rel:∀i,rowrel t h₀ h₁ E G J (a i))
 (hh:t∣cof a 1*h₀+cof a 0*h₁)
 {m u w:ℕ} (w0:B₀.natDegree≤w) (w1:B₁.natDegree≤w)
 (bounds:∀i j,(a i j).natDegree≤cap m u j)
 (test:∀z∈S,∃L M:K[X],L≠0∧M≠0∧L.natDegree≤u∧M.natDegree≤m∧
   rowrel t h₀ h₁ E G J (row M (C (z^q)) L (C (z^q)^4)))
 (mb:m≤400000) (ub:u≤40000)
 (gap:m+3*u+max m u+2*w+1000<t.natDegree):
 cof a 1*B₀+cof a 0*B₁=0:=by
 by_contra nz
 have nb:B₀≠0∨B₁≠0:=by by_contra! h;rw[h.1,h.2,mul_zero,mul_zero,zero_add] at nz;contradiction
 have bd (j:Fin 5):(cof a j).natDegree≤∑k:Fin 4,cap m u (j.succAbove k):=cof_bound _ _ bounds _
 have sm (j:Fin 5):(cof a j).natDegree≤1800000:=by
  apply (bd j).trans
  have cost (k:Fin 4) (_:k∈Finset.univ):cap m u (j.succAbove k)≤400000:=by
   generalize j.succAbove k=x
   fin_cases x<;>simp [cap]<;>omega
  exact (Finset.sum_le_sum cost).trans (by decide)
 have b0:(cof a 0).natDegree≤m+3*u:=by
  apply (bd 0).trans
  rw[Fin.sum_univ_four];change m+u+u+u≤_;omega
 have b1:(cof a 1).natDegree≤m+3*u:=by
  apply (bd 1).trans
  rw[Fin.sum_univ_four];change m+u+u+u≤_;omega
 have id (z:K) (hz:z∈S):∃L M:K[X],L≠0∧M≠0∧L.natDegree≤max m u∧M.natDegree≤max m u∧
    (cof a 0+C (z^q)*cof a 1)*M=L*(cof a 2+C (z^q)^2*cof a 3+C (z^q)^4*cof a 4):=by
  obtain ⟨L,M,ln,mn,ld,md,fit⟩:=test z hz
  let y:=row M (C (z^q)) L (C (z^q)^4)
  have hr (i:Fin 5):rowrel t h₀ h₁ E G J (box a y i):=by
   cases i using Fin.cases
   ·exact fit
   ·rename_i k;exact rel k
  have wid (i j:Fin 5):((box a y) i j).natDegree≤cap m u j:=by
   cases i using Fin.cases
   ·exact row_bound md (natDegree_C _) ld (by rw[natDegree_pow,natDegree_C,mul_zero]) j
   ·rename_i k;exact bounds k j
  have zero:=det_vanish (box a y) tn d0 d1 hr nb w0 w1 (m:=m) (u:=u) wid (by omega)
  rw[box_eq] at zero
  simp only[Fin.sum_univ_succ,y,row,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero] at zero
  refine ⟨L,M,ln,mn,by omega,by omega,?_⟩
  rw[←CharTwo.add_eq_zero]
  change M*cof a 0+(C (z^q)*M*cof a 1+(L*cof a 2+(C (z^q)^2*L*cof a 3+C (z^q)^4*L*cof a 4)))=0 at zero
  linear_combination zero
 have sm0:∀Q∈([cof a 0,cof a 1,cof a 2,cof a 3,cof a 4]:List K[X]),Q.natDegree≤1800000:=by
  intro Q h
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl<;>apply sm
 have end0:=expense tn d0 d1 hh nz hq size sm0 b0 b1 w0 w1 id
 omega
