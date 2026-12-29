import ProximityPrize.SubmissionBinaryLower.AbRank60
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} {f:ubr S q}
noncomputable section
namespace udK
variable {s:f.udK}
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)
open ucb
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K→+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)
namespace uzv
set_option maxHeartbeats 2500000
theorem uAus {a b R:K[X]} (cp:IsCoprime a b)
 (hq:q=1\/q=2) (size:23900<=S.card) (rn:R≠0) (rd:R.natDegree<=3500000)
 {u:ℕ} (div:∀z∈S,a+C (z^q)*b=0\/∃L:K[X],L≠0/\L.natDegree<=u/\a+C (z^q)*b∣R*L):
 a.natDegree<=u+150/\b.natDegree<=u+150:=by
 let A (z:K):=a+C (z^q)*b
 let G (z:K):=EuclideanDomain.gcd (A z) R
 have ga (z:K):G z∣A z:=EuclideanDomain.gcd_dvd_left _ _
 have gr (z:K):G z∣R:=EuclideanDomain.gcd_dvd_right _ _
 have gn (z:K):G z≠0:=ne_zero_of_dvd_ne_zero rn (gr z)
 have cop (z w:K) (ne:z≠w):IsCoprime (G z) (G w):=by
  let r:=EuclideanDomain.gcd (G z) (G w)
  have dz:r∣G z:=EuclideanDomain.gcd_dvd_left _ _
  have dw:r∣G w:=EuclideanDomain.gcd_dvd_right _ _
  obtain ⟨da,db⟩:=Mob47.zaX a b r _ _ (Mob47.wom hq ne) (dz.trans (ga _)) (dw.trans (ga _))
  exact EuclideanDomain.gcd_isUnit_iff.mp (cp.isUnit_of_dvd' da db)
 have dv:(∏z∈S,G z)∣R:=Finset.prod_dvd_of_coprime (fun z _ w _ ne=>cop z w ne) (fun z _=>gr z)
 have h:=natDegree_le_of_dvd dv rn
 rw[natDegree_prod _ _ (fun z _=>gn z)] at h
 have pick (U:Finset K) (hu:U⊆S) (sz:23899<=U.card):∃z∈U,(A z).natDegree<=u+150:=by
  have small:∃z∈U,(G z).natDegree<=150:=by
   by_contra! bad
   have lb:=Finset.sum_le_sum (fun z (hz:z∈U)=>show 150<=(G z).natDegree from (bad z hz).le)
   have hi:=Finset.sum_le_sum_of_subset (f:=fun z=>(G z).natDegree) hu
   rw[Finset.sum_const,nsmul_eq_mul] at lb
   change U.card*150<=∑i∈U,(G i).natDegree at lb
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
 have un:=Mob47.wom hq (Finset.mem_erase.mp hw).1
 have bd:b.natDegree<=u+150:=by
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
theorem uCn0 {a b A B C₀ D E:K[X]} (cp:IsCoprime a b)
 (hq:q=1\/q=2) (size:23900<=S.card)
 (small:∀Q∈([A,B,C₀,D,E]:List K[X]),Q.natDegree<=700000)
 (fac:∀z:K,a+C (z^q)*b∣A+C (z^q)*B)
 (drop:∀z:K,A+C (z^q)*B=0->a+C (z^q)*b=0)
 {u:ℕ} (rel:∀z∈S,∃L M:K[X],L≠0/\M≠0/\L.natDegree<=u/\M.natDegree<=u/\
  (A+C (z^q)*B)*M=L*(C₀+C (z^q)^2*D+C (z^q)^4*E))
 (bn:B≠0):a.natDegree<=u+150/\b.natDegree<=u+150:=by
 let R:=B^4*C₀+A^2*B^2*D+A^4*E
 have da:=small A (by simp)
 have db:=small B (by simp)
 have dc:=small C₀ (by simp)
 have dd:=small D (by simp)
 have de:=small E (by simp)
 have test (z:K):R=B^4*(C₀+C (z^q)^2*D+C (z^q)^4*E)+
  (A+C (z^q)*B)^2*(B^2*D+(A+C (z^q)*B)^2*E):=by
  unfold R
  rw[add_pow_char _ _ 2]
  linear_combination -((C (z^q)*B)^2*B^2*D+(C (z^q)*B)^4*E+
   A^2*(C (z^q)*B)^2*E)*CharTwo.two_eq_zero (R:=K[X])
 by_cases rn:R=0
 ·apply uAus cp hq size (pow_ne_zero 4 bn) (by rw[natDegree_pow];omega)
  intro z hz
  obtain ⟨L,M,ln,mn,ld,md,e⟩:=rel z hz
  by_cases n:A+C (z^q)*B=0
  ·exact Or.inl (drop z n)
  right
  refine ⟨M,mn,md,?_⟩
  apply (fac z).trans
  apply (mul_dvd_mul_iff_left n).mp
  rw[<-mul_assoc,<-sq]
  have h:=test z
  rw[rn] at h
  refine ⟨L*(B^2*D+(A+C (z^q)*B)^2*E),?_⟩
  linear_combination B^4*e-L*h-(A+C (z^q)*B)^2*L*(B^2*D+(A+C (z^q)*B)^2*E)*CharTwo.two_eq_zero (R:=K[X])
 have rd:R.natDegree<=3500000:=by
  unfold R
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  ·apply natDegree_mul_le.trans
   have h:=natDegree_mul_le (p:=A^2) (q:=B^2)
   rw[natDegree_pow,natDegree_pow] at h
   omega
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 apply uAus cp hq size rn rd
 intro z hz
 obtain ⟨L,M,ln,mn,ld,md,e⟩:=rel z hz
 right
 refine ⟨L,ln,ld,(fac z).trans ?_⟩
 rw[test z,add_mul,mul_comm (B^4*_),<-mul_assoc,mul_comm L (B^4),mul_assoc,<-e]
 exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide:2≠0)) _) _)
abbrev zKR:=Fin 4->Fin 5->K[X]
def box (a:zKR) (y:Fin 5->K[X]):Matrix (Fin 5) (Fin 5) K[X]:=
 Matrix.of (Fin.cons y a)
def cof (a:zKR) (k:Fin 5):K[X]:=((box a 0).submatrix Fin.succ k.succAbove).det
theorem xVh (a:zKR) (y:Fin 5->K[X]):
 (box a y).det=∑j,y j*cof a j:=by
 rw[Matrix.det_succ_row_zero]
 apply Finset.sum_congr rfl
 intro j _
 have eq:(box a y).submatrix Fin.succ j.succAbove=(box a 0).submatrix Fin.succ j.succAbove:=by
  ext i k:1;simp[box]
 rw[eq,CharTwo.neg_eq,one_pow,one_mul]
 rfl
theorem kernel (a:zKR) (i:Fin 4):∑j,a i j*cof a j=0:=by
 rw[<-xVh]
 apply Matrix.det_zero_of_row_eq (i:=0) (j:=i.succ)
 ·exact Ne.symm (Fin.succ_ne_zero i)
 ·ext k:1
  simp[box]
theorem order {n:ℕ} (a:Matrix (Fin n) (Fin n) K[X]) (width:Fin n->ℕ)
 (bounds:∀i j,(a i j).natDegree<=width j):a.det.natDegree<=∑j,width j:=by
 rw[Matrix.det_apply']
 apply natDegree_sum_le_of_forall_le
 intro σ _
 refine natDegree_mul_le.trans ?_
 have h:((↑(↑(Equiv.Perm.sign σ):ℤ)):K[X]).natDegree=0:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h<;>simp[h]
 rw[h,zero_add]
 exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _=>bounds (σ i) i)
theorem xny (a:zKR) (width:Fin 5->ℕ)
 (bounds:∀i j,(a i j).natDegree<=width j) (j:Fin 5):
 (cof a j).natDegree<=∑k:Fin 4,width (j.succAbove k):=by
 apply order
 intro i k
 simpa [box] using bounds i (j.succAbove k)
theorem expense {t h₀ h₁ B₀ B₁:K[X]} (tn:t≠0)
 (d0:t∣(h₀+B₀)^2) (d1:t∣(h₁+B₁)^2)
 {A B C₀ D E:K[X]} (rel:t∣B*h₀+A*h₁)
 (nz:B*B₀+A*B₁≠0)
 (hq:q=1\/q=2) (size:23900<=S.card)
 (small:∀Q∈([A,B,C₀,D,E]:List K[X]),Q.natDegree<=700000)
 {u m w:ℕ} (degA:A.natDegree<=m) (degB:B.natDegree<=m)
 (w0:B₀.natDegree<=w) (w1:B₁.natDegree<=w)
 (id:∀z∈S,∃L M:K[X],L≠0/\M≠0/\L.natDegree<=u/\M.natDegree<=u/\
  (A+C (z^q)*B)*M=L*(C₀+C (z^q)^2*D+C (z^q)^4*E)):
 t.natDegree<=m+u+150+2*w:=by
 have shift:t∣B*(h₀+B₀)^2:=dvd_mul_of_dvd_right d0 _
 by_cases bn:B=0
 ·rw[bn,zero_mul,zero_add] at nz rel
  have dv:t∣A*B₁^2:=by
   have f:=dvd_add (dvd_mul_of_dvd_right d1 A) (dvd_mul_of_dvd_left rel h₁)
   rw[add_pow_char _ _ 2,mul_add,add_right_comm,mul_assoc A h₁,<-sq] at f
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
 have eq (z:K):A+C (z^q)*B=g*(a+C (z^q)*b):=by rw[mul_add,<-ea,mul_left_comm g,<-eb]
 obtain ⟨da,db⟩:=uCn0 cp hq size small (fun z=>⟨g,(eq z).trans (mul_comm ..)⟩)
  (fun z h=>(mul_eq_zero.mp ((eq z).symm.trans h)).resolve_left gn) id bn
 have d:t∣(B*B₀+A*B₁)*(b*B₀+a*B₁):=by
  have d:=dvd_add (dvd_mul_of_dvd_left rel (b*h₀+a*h₁))
   (dvd_add (dvd_mul_of_dvd_right d0 (g*b^2)) (dvd_mul_of_dvd_right d1 (g*a^2)))
  convert d using 1
  rw[ea,eb]
  linear_combination -(g*b^2*h₀^2+g*a^2*h₁^2+g*a*b*h₀*h₁+
   g*a^2*h₁*B₁+g*b^2*h₀*B₀-g*a*b*B₀*B₁)*CharTwo.two_eq_zero (R:=K[X])
 have n:b*B₀+a*B₁≠0:=by
  intro e;apply nz
  rw[ea,eb,mul_assoc,mul_assoc,<-mul_add,e,mul_zero]
 have h:=(natDegree_le_of_dvd d (mul_ne_zero nz n)).trans natDegree_mul_le
 have ha:=(natDegree_add_le (B*B₀) (A*B₁)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
 have hb:=(natDegree_add_le (b*B₀) (a*B₁)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
 omega
theorem qMP (a:Matrix (Fin 5) (Fin 5) K[X]) {t τ h₀ h₁ B₀ B₁ E G J:K[X]}
 (tn:t≠0) (d0:τ∣(h₀+B₀)^2) (d1:τ∣(h₁+B₁)^2)
 (rel:∀i,t*τ∣(t*h₀)*a i 0+(t*h₁)*a i 1+E*a i 2+G*a i 3+J*a i 4)
 (nz:B₀≠0\/B₁≠0) {w m u:ℕ} (w0:B₀.natDegree<=w) (w1:B₁.natDegree<=w)
 (width:∀i j,(a i j).natDegree<=(![m,m,u,u,u]:Fin 5->ℕ) j)
 (gap:2*m+3*u+2*w<τ.natDegree):a.det=0:=by
 let v:Fin 5->K[X]:=![t*h₀,t*h₁,E,G,J]
 choose y eq using rel
 have hv:a *ᵥ v=(t*τ) • y:=by
  ext i:1
  change _=t*τ*y i
  rw[<-eq i]
  simp [mulVec,dotProduct,Fin.sum_univ_succ,v];ring
 have r:=congrArg (fun z=>a.adjugate *ᵥ z) hv
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_smul] at r
 have dx:=order a _ width
 simp only[Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty] at dx
 by_contra dn
 have fee (h B:K[X]) (d:τ∣(h+B)^2) (nb:B≠0) (bd:B.natDegree<=w)
  (k:Fin 5) (ve:v k=t*h):False:=by
  have e:a.det*(t*h)=t*τ*(a.adjugate *ᵥ y) k:=by rw[<-ve];exact congrFun r k
  have hh:τ∣a.det*h:=by
   apply (mul_dvd_mul_iff_left tn).mp
   rw[mul_left_comm] at e
   exact ⟨_,e⟩
  rw[add_pow_char _ _ 2] at d
  have dv:τ∣a.det*B^2:=by
   have f:=dvd_mul_of_dvd_right d a.det
   rw[mul_add] at f
   apply (dvd_add_right _).mp f
   rw[sq,<-mul_assoc];exact dvd_mul_of_dvd_left hh _
  have p:=(natDegree_le_of_dvd dv (mul_ne_zero dn (pow_ne_zero 2 nb))).trans natDegree_mul_le
  rw[natDegree_pow] at p
  omega
 rcases nz with n|n
 ·exact fee _ _ d0 n w0 0 rfl
 exact fee _ _ d1 n w1 1 rfl
def row (M x L c:K[X]):Fin 5->K[X]:=![M,x*M,L,x^2*L,c*L]
def cap (m u:ℕ):Fin 5->ℕ:=![m,m,u,u,u]
theorem zgk {M x L c:K[X]} {m u:ℕ} (md:M.natDegree<=m) (xd:x.natDegree=0)
 (ld:L.natDegree<=u) (cd:c.natDegree=0) (j:Fin 5):(row M x L c j).natDegree<=cap m u j:=by
 fin_cases j
 ·exact md
 ·exact natDegree_mul_le.trans (by rw[xd,zero_add];exact md)
 ·exact ld
 ·exact natDegree_mul_le.trans (by rw[natDegree_pow,xd,mul_zero,zero_add];exact ld)
 ·exact natDegree_mul_le.trans (by rw[cd,zero_add];exact ld)
def rowrel (t τ h₀ h₁ E G J:K[X]) (r:Fin 5->K[X]):Prop:=
 t*τ∣(t*h₀)*r 0+(t*h₁)*r 1+E*r 2+G*r 3+J*r 4
theorem close (a:zKR) {t τ h₀ h₁ B₀ B₁ E G J:K[X]}
 (tn:t≠0) (τn:τ≠0) (d0:τ∣(h₀+B₀)^2) (d1:τ∣(h₁+B₁)^2)
 (hq:q=1\/q=2) (size:23900<=S.card)
 (rel:∀i,rowrel t τ h₀ h₁ E G J (a i))
 (hh:τ∣cof a 1*h₀+cof a 0*h₁)
 {m u w:ℕ} (w0:B₀.natDegree<=w) (w1:B₁.natDegree<=w)
 (bounds:∀i j,(a i j).natDegree<=cap m u j)
 (test:∀z∈S,∃L M:K[X],L≠0/\M≠0/\L.natDegree<=u/\M.natDegree<=m/\
  rowrel t τ h₀ h₁ E G J (row M (C (z^q)) L (C (z^q)^4)))
 (mb:m<=280000) (ub:u<=58775)
 (gap:m+3*u+max m u+2*w+150<τ.natDegree):
 cof a 1*B₀+cof a 0*B₁=0:=by
 by_contra nz
 have nb:B₀≠0\/B₁≠0:=by by_contra! h;rw[h.1,h.2,mul_zero,mul_zero,zero_add] at nz;contradiction
 have bd (j:Fin 5):(cof a j).natDegree<=∑k:Fin 4,cap m u (j.succAbove k):=xny _ _ bounds _
 have sm (j:Fin 5):(cof a j).natDegree<=700000:=by
  apply (bd j).trans
  rw[Fin.sum_univ_four]
  fin_cases j
  ·change m+u+u+u<=_;omega
  ·change m+u+u+u<=_;omega
  ·change m+m+u+u<=_;omega
  ·change m+m+u+u<=_;omega
  ·change m+m+u+u<=_;omega
 have b0:(cof a 0).natDegree<=m+3*u:=by
  apply (bd 0).trans
  rw[Fin.sum_univ_four];change m+u+u+u<=_;omega
 have b1:(cof a 1).natDegree<=m+3*u:=by
  apply (bd 1).trans
  rw[Fin.sum_univ_four];change m+u+u+u<=_;omega
 have id (z:K) (hz:z∈S):∃L M:K[X],L≠0/\M≠0/\L.natDegree<=max m u/\M.natDegree<=max m u/\
  (cof a 0+C (z^q)*cof a 1)*M=L*(cof a 2+C (z^q)^2*cof a 3+C (z^q)^4*cof a 4):=by
  obtain ⟨L,M,ln,mn,ld,md,fit⟩:=test z hz
  let y:=row M (C (z^q)) L (C (z^q)^4)
  have hr (i:Fin 5):rowrel t τ h₀ h₁ E G J (box a y i):=by
   cases i using Fin.cases
   ·exact fit
   ·rename_i k;exact rel k
  have wid (i j:Fin 5):((box a y) i j).natDegree<=cap m u j:=by
   cases i using Fin.cases
   ·exact zgk md (natDegree_C _) ld (by rw[natDegree_pow,natDegree_C,mul_zero]) j
   ·rename_i k;exact bounds k j
  have zero:=qMP (box a y) tn d0 d1 hr nb w0 w1 (m:=m) (u:=u) wid (by omega)
  rw[xVh] at zero
  simp only[Fin.sum_univ_succ,y,row,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,
   Finset.sum_empty,add_zero] at zero
  refine ⟨L,M,ln,mn,by omega,by omega,?_⟩
  rw[<-CharTwo.add_eq_zero]
  change M*cof a 0+(C (z^q)*M*cof a 1+(L*cof a 2+(C (z^q)^2*L*cof a 3+C (z^q)^4*L*cof a 4)))=0 at zero
  linear_combination zero
 have sm0:∀Q∈([cof a 0,cof a 1,cof a 2,cof a 3,cof a 4]:List K[X]),Q.natDegree<=700000:=by
  intro Q h
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl<;>apply sm
 have end0:=expense τn d0 d1 hh nz hq size sm0 b0 b1 w0 w1 id
 omega
end uzv
end Batch
end Square
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end
section
section UnitAbRel60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} {s:f.udK}
namespace Square
open ucb
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K→+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
section
set_option maxHeartbeats 5500000
set_option maxRecDepth 9000
namespace Measure
variable {t B j d o β m w k l v c z:ℤ} (h:Measure t B j d o β m w k l v)
include h
theorem six60 {B' f:ℤ}
 (tc:2*t+B'<=4*k) (wc:4*w+2097156+B'<=2*t+4*k)
 (lo:(1048577+m<=j+2*d+o/\4*β+o<=515932)\/2097156+2*t+B'+2*m<=2*j+4*d+4*k)
 (hc:c+z<=k-l)
 (mu74:1000000*(k-l)+1148640*l-1098530*v-95867*z<287028000000)
 (sh:1000*k+278*l<=317345000+1210*v)
 (off:2*d+o+4*v+5+2*f<=2*k) (bd:4*β+l<=k+m)
 (gc:2*t+B'+8*β+2*l+2*o<=6*k+2*m)
 (U:ℤ) (pu:4*U+l<=k+m+3):
 6*U+6*β+3*B'+5*l+6*w+c+f<2*j+3*d+18*v:=by
 have vn:=h.nn.2.2.2.2.1
 have ln:=h.nn.2.2.2.2.2
 rcases lo with ⟨alt,_⟩|alt
 ·linarith only [vn,ln,tc,wc,h.joint,hc,pu,off,mu74,sh,gc,alt]
 ·have on:=h.nn.1
  have off':2*d+4*v+5+2*f<=2*k:=by clear * - off on;omega
  linarith only [vn,ln,tc,wc,h.joint,hc,pu,off',bd,mu74,sh,alt]
theorem five60
 (hc:c+z<=k-l)
 (mu74:1000000*(k-l)+1148640*l-1098530*v-95867*z<287028000000)
 (mu75:1000000*(k-l)+1127000*l-1068800*v-95867*z<287506000000)
 (wr:1000*k+275*l<=317547000+1200*v) (bd:4*β+l<=k+m)
 {U:ℤ} (pu:4*U+l<=k+m+3) {W:ℤ} (wu:4*W+2097156+B<=2*t+4*k):
 12*U+8*β+8*W+8*B+4*l+8*w+3*m+2*c<2*j+4*d+47*v+2097152:=by
 have ln:=h.nn.2.2.2.2.2
 rcases h.lower with ⟨alt,_⟩|alt
 ·linarith only [ln,h.tcap,h.wcap,h.joint,h.u7Z,hc,pu,wu,wr,mu74,mu75,alt]
 ·linarith only [ln,h.tcap,h.wcap,h.joint,hc,pu,wu,bd,wr,mu74,mu75,alt]
theorem zvT
 (hc:c+z<=k-l)
 (mu74:1000000*(k-l)+1148640*l-1098530*v-95867*z<287028000000)
 (mu75:1000000*(k-l)+1127000*l-1068800*v-95867*z<287506000000)
 (ev75:k-l-z+2097166+11*v<=7*k+l)
 (wr:1000*k+275*l<=317547000+1200*v) (bd:4*β+l<=k+m) (bound:4*v+2*t+2097156+B<=10*k+4*l):
 12*B+24*l+7*m+8*c+24*w+32*k+16*β<8*j+8*d+100*v+8387852:=by
 rcases h.lower with ⟨alt,_⟩|alt
 ·linarith only [h.tcap,h.dcap,h.wcap,h.caps.2.2.2,h.u7Z,hc,mu74,ev75,wr,bound,alt]
 ·linarith only [h.nn.1,h.nn.2.2.2.2.2,h.dcap,h.wcap,h.wid,h.joint,hc,mu75,wr,bd,bound,alt]
end Measure
namespace Cut60
theorem uCMC {t B j d o β m w k l v:ℤ}
 (h:Measure t B j d o β m w k l v)
 (bd:4*β+l<=k+m) (U:ℤ) (pu:4*U+l<=k+m+3):
 8*U+8*β+2*B+9*l+4*w<2*j+4*d+14*v:=by
 have ln:=h.nn.2.2.2.2.2
 rcases h.lower with ⟨alt,_⟩|alt
 ·linarith only [ln,h.tcap,h.wcap,h.caps.2.2.2,h.wid,h.joint,h.u7Z,pu,alt]
 ·linarith only [ln,h.wcap,h.caps.2.2.2,h.wid,h.joint,pu,bd,alt]
section
structure Info (j d B l e y:ℤ):Prop where
 nn:0<=d/\0<=B/\0<=l/\0<=y
 high:3*y<=e
 bonus:0<y->y=1/\4<=B/\(e%2=1->5<=B+l)
 even:j%2=0
 odd:e%2=1->1<=B+l
theorem Info.mono {j d B B' l e y:ℤ} (h:Info j d B l e y) (le:B<=B'):Info j d B' l e y:=by
 obtain ⟨⟨d0,b0,l0,y0⟩,high,bonus,even,odd⟩:=h
 refine ⟨⟨d0,b0.trans le,l0,y0⟩,high,?_,even,?_⟩
 ·intro pos
  obtain ⟨one,four,more⟩:=bonus pos
  exact ⟨one,four.trans le,fun he=>(more he).trans (add_le_add le le_rfl)⟩
 ·exact fun he=>(odd he).trans (add_le_add le le_rfl)
variable {j d B l e y D:ℤ} (h:Info j d B l e y)
include h
theorem four (zl:0<y->l=0) (low:j<=1+e->4*d+18*y<=4*D+2*B)
 (hi:1+e<j->4*d+2*j+13*y<=4*D+B+3*l+2*e):
  2*j+4*d+47*y<=4*D+8*B+4*l+3*e:=by
 clear * - h zl low hi
 obtain ⟨⟨_,_,_,_⟩,_,p,_,odd⟩:=h
 by_cases hx:j<=1+e
 ·have:=low hx
  by_cases hY:0<y
  ·obtain ⟨_,_,bo⟩:=p hY
   by_cases he:e%2=1 <;> omega
  by_cases he:e%2=1 <;> omega
 have:=hi (by omega)
 by_cases hY:0<y
 ·obtain ⟨_,_,bo⟩:=p hY
  have:=zl hY
  by_cases he:e%2=1 <;> by_cases he2:e=4 <;> by_cases hb:B=4 <;> omega
 omega
variable {w c off:ℤ} (wn:0≤w) (cn:0≤c) (on:0≤off) (new:0<y→6≤B ∨ 1≤w ∨ 2≤c)
include wn cn on new
theorem sixLow (sm:j<=1+e) (edge3:0<y->e=3->j=4->d<=0) (no5:0<y->e≠5) (zl:0<y->l=0)
 (n u t:ℤ) (an:y<=n) (nd:2*d+7*y<=4*n+B)
 (as0:n<=u) (ae:2*d+4*y+l+e<=4*u+B)
 (bt:y<=t) (bt0:e+y-1<=4*t) (edge:e=1->l=0->B<=2->j=2->1<=off)
 (boost:(y=0/\(e%4=2\/e%4=3))\/(y=1/\(e%4=1\/e%4=2))->3*n+3*(y+1)+(e-3*y)/4<=D)
 (bill:3*n+3*y+min (u-n) (t-y)<=D):
 2*j+3*d+18*y<=2*D+3*B+5*l+6*w+c+off+10*((e-3*y)/4):=by
 clear * - h wn cn on new sm edge3 no5 zl an nd as0 ae bt bt0 edge boost bill
 obtain ⟨⟨_,_,_,_⟩,_,p,_,odd⟩:=h
 by_cases hy:0<y
 ·obtain ⟨_,_,bo⟩:=p hy
  have:=new hy
  have:=zl hy
  have:=no5 hy
  have:=edge3 hy
  by_cases ea:e%4=1
  ·have:=boost (by omega);omega
  by_cases eb:e%4=2
  ·have:=boost (by omega);omega
  by_cases ec:e%4=3 <;> omega
 by_cases ea:e%4=2
 ·have:=boost (by omega);omega
 by_cases eb:e%4=3
 ·have:=boost (by omega);omega
 by_cases ec:e%2=1 <;> omega
theorem sixHigh (big:1+e<j\/0<y/\e=3/\j=4/\0<d)
 (no5:0<y->e≠5) (zl:0<y->l=0)
 (m:ℤ) (hm:0<=m) (reserve:2*m+6*y+(e+2)/4-y<=D)
 (boost:(y=0/\(e%4=2\/e%4=3))\/(y=1/\e%4=2)->2*m+6*y+(e+2)/4-y+5<=D)
 (able:4*d+2*j+(if m=0 then 2 else 3)*y<=4*m+B+3*l+2*e):
 2*j+3*d+18*y<=2*D+3*B+5*l+6*w+c+off+10*((e-3*y)/4):=by
 clear * - h wn cn on new big no5 zl hm reserve boost able
 obtain ⟨⟨_,_,_,_⟩,_,p,_,odd⟩:=h
 by_cases hy:0<y
 ·obtain ⟨_,_,bo⟩:=p hy
  have:=new hy
  have:=zl hy
  have:=no5 hy
  by_cases eb:e%4=2
  ·have:=boost (by omega);split at able <;> omega
  by_cases ec:e%2=1 <;> by_cases hb:B=4 <;> split at able <;> omega
 by_cases ea:e%4=2\/e%4=3
 ·have:=boost (by omega);split at able <;> omega
 split at able <;> omega
omit wn cn on new in
theorem cmc {b Q A n:ℤ} (bb:2*y<=b) (bp:b+2*y<=B) (par:(b+l+e)%2=0)
 (dq:d+y<=Q) (ae:4*A+b=2*Q+l+e)
 (edge:e=1->j=2->l=0->(1<=A/\d+1<=Q)\/2*j+4*d<=4*D+b+2*e+3*l)
 (hn:n=(e-3*y)/4) (lo:2*(A-n)+2*((e-4*n+2)/4)+4*n<=D)
 (hi:1+e<j->∃q:ℤ,0≤q/\2*j+4*d≤4*q+b+3*l+2*e/\q+(e+2)/4+3*((e-4*n+2)/4)+3*n≤D)
 (no5:0<y->e≠5) (zl:0<y->l=0) (au:(e+2)/4<=A):
 2*j+4*d+14*y<=4*D+2*B+9*l:=by
 clear * - h bb bp par dq ae edge hn lo hi no5 zl au
 obtain ⟨⟨_,_,_,_⟩,_,p,_,odd⟩:=h
 by_cases high:1+e<j
 ·obtain ⟨q,_,_,_⟩:=hi high
  by_cases hy:0<y
  ·obtain ⟨_,_,_⟩:=p hy;omega
  omega
 clear hi
 by_cases hy:0<y
 ·obtain ⟨_,_,_⟩:=p hy
  by_cases he:e%2=1 <;> omega
 by_cases he:e=1 <;> omega
end
section
variable {j d y b B l e C total w M D boost:ℤ}
 (nn:0<=d/\0<=y/\0<=l/\0<=C/\0<=w/\0<=e)
 (tr:y<=1/\2*y<=b/\b+2*y<=B/\3*y<=e/\3*y<=w)
 (par:j%2=0/\(b+l+e)%2=0/\w%4=e%4)
include nn tr par
theorem zlo (small:j<=1+e) (edge:0<y->e=3->j=4->d<=0)
 (floor:4*((e+2)/4+(w+2)/4)<=4*D)
 (bound:2*d+9*y<=4*D+B)
 (more:2*d+4*y+l+e+w-1<=4*D+B):
 8*j+8*d+68*y<=12*B+24*l+7*e+8*C+16*D:=by
 clear * - nn tr par small edge floor bound more
 obtain ⟨_,_,_,_,_,_⟩:=nn
 obtain ⟨_,_,_,_,_⟩:=tr
 obtain ⟨_,_,_⟩:=par
 by_cases special:0<y/\e=3/\j=4
 ·have:=edge special.1 special.2.1 special.2.2
  have:2<=D:=by omega
  clear floor
  omega
 clear floor
 by_cases hy:y=0
 ·by_cases ex:e=0
  ·omega
  by_cases ey:e%2=1
  ·have:1<=w:=by omega
   omega
  by_cases eh:e=2 <;> omega
 by_cases he:e%2=1
 ·by_cases h:e=3 <;> omega
 omega
theorem zhi (big:1+e<j\/0<y/\e=3/\j=4/\0<d)
 (good:boost=0\/boost=2/\y=1) (cp:0<y->boost=2\/1<=C)
 (able:2*j+4*d+(if boost=2 then 0 else y)<=4*M+b+2*e+3*l)
 (pay:40000*(4*M+8*y+4*((e+2)/4)+4*((w+1+boost)/2)-2*w)<=40000*(2*B+2*l)+total)
 (floor:0<=total):
 40000*(8*j+8*d+68*y)<=40000*(12*B+24*l+7*e+8*C)+4*total:=by
 clear * - nn tr par big good cp able pay floor
 obtain ⟨_,_,_,_,_,_⟩:=nn
 obtain ⟨_,_,_,_,_⟩:=tr
 obtain ⟨_,_,_⟩:=par
 have eq:4*((w+1+boost)/2)-2*w=2*(e%2)+2*boost:=by
  clear pay big cp able
  rcases good with h|⟨h,_⟩ <;> subst boost <;> omega
 have loss:2*j+4*d+(if boost=2 then 0 else 2*y-e%2)<=4*M+b+2*e+3*l:=by
  clear pay big eq
  split at able <;> split <;> omega
 have tiny:4*b+e+68*y<=4*B+4*l+8*C+32*y+16*((e+2)/4)+8*(e%2)+8*boost+4*(if boost=2 then 0 else 2*y-e%2):=by
  clear pay big able loss eq
  by_cases hy:y=0
  ·split <;> omega
  have:=cp (by omega)
  split <;> omega
 have dp:0<=d:=by assumption
 linarith only [dp,eq,loss,tiny,pay]
omit nn tr par in
theorem crossFloor (e w y:ℤ) (a:3*y<=w) (m:w%4=e%4):
 (e-4*((e-3*y)/4)+2)/4<=(w+2)/4:=by clear * - a m;omega
omit nn tr par in
theorem zout (e j d w C D:ℤ) (ep:0<=e) (wp:0<=w) (cp:0<=C) (even:j%2=0)
 (vj:j<=e) (mov:4*d+2*j<=8*w+3*e+2*C) (floor:(e+2)/4<=D):
 8*j+8*d<=7*e+24*w+8*C+16*D:=by clear * - ep wp cp even vj mov floor;omega
end
end Cut60
end
namespace wg0
variable {z:K}
theorem uwi (y:wg0 g p z) (i:K→+*F) (x:F):
 let k:=(v4 i x y.E+2)/4
 At4 i x y.A k/\At4 i x y.β k:=by
 intro k
 have bp:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,E,β,<-y.w.js,y.c.jj,<-pow_mul]
 have vb0:=((a40 i x (f.a z)).mul (a4 i x y.E)).deriv
 rw[<-bp] at vb0
 have vb:=vb0 (pow_ne_zero _ y.bn)
 rw[vpow i x y.bn] at vb
 have u:y.A^4=Ndom.derivative*f.a z*y.E+Ndom*y.β^4:=by
  rw[y.aeq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have va0:At4 i x (y.A^4) (v4 i x y.E-1):=by
  rw[u]
  exact At4.add (((a40 i x (Ndom.derivative*f.a z)).mul (a4 i x y.E)).weaken (by omega))
   (((a40 i x Ndom).mul vb0).weaken (by omega))
 have va:=va0 (pow_ne_zero _ y.an)
 rw[vpow i x y.an] at va
 constructor<;>intro _<;>unfold k<;>omega
theorem uAkk (y:wg0 g p z) (i:K→+*F) (x:F):
 At4 i x (y.A*p.dd g z+y.β*p.FF z) (v4 i x g.t+(v4 i x y.E+2)/4):=by
 let L:=y.A*p.dd g z+y.β*p.FF z
 let γ:=C y.w.γ
 have ae:γ^2*f.a z*y.E=y.A^4+Ndom*y.β^4:=by
  unfold γ
  rw[<-map_pow,y.w.mg,<-y.w.md,y.aeq]
 have row:=s.vz_dvd z y.hz
 rw[g.dn,g.zEE] at row
 obtain ⟨P,ep⟩:=row
 let M:=y.A^2*p.FF z^2+Ndom*y.β^2*(p.dd g z)^2+γ*y.c.n*g.hz z*g.t
 have eq:M^2+Ndom*L^4=g.t^4*(γ^2*y.E*r.l*P):=by
  unfold M L
  rw[uAdt,<-ae,<-p.jet g z,y.mm]
  linear_combination γ^2*y.E*r.l*g.t^2*ep
 have df:=congrArg derivative eq
 rw[derivative_add,uc9,zero_add,derivative_mul,ufG,
  mul_zero,add_zero,derivative_mul (f:=g.t^4),ufG,zero_mul,zero_add,y.w.md] at df
 have h:=(((((a40 i x (γ^2)).mul (a4 i x y.E)).mul (a40 i x r.l)).mul (a40 i x P))).deriv
 have left:=((a4 i x g.t).pow 4).mul h
 rw[<-df] at left
 intro ln
 have n:=left (mul_ne_zero (C_ne_zero.mpr y.w.mn) (pow_ne_zero 4 ln))
 rw[vmul i x (C_ne_zero.mpr y.w.mn) (pow_ne_zero 4 ln),vconst,vpow i x ln] at n
 omega
variable (y:wg0 g p z) (i:K→+*F) (x:F)
theorem qBa (pos:0<v4 i x (loc (Twin.ueZ y.D))):v4 i x y.E≠5:=by
 have nn:=vnn i x (loc (ueL y.σ))
 have off:=vnn i x (loc (off y.σ))
 have low:=Twin.xvU i x pos
 have de:=vnn i x (delta y.σ)
 have na:=vnn i x (y.D.gj 2)
 have nb:=vnn i x (y.D.gj 1)
 have vs:=vsplit i x y.σ
 have vn:=(Twin.ukH i x pos).1
 obtain ⟨a,b,ov⟩:=y.w.u9E i x pos
 have p:=y.c
 have ta:=vtri i x (pow_ne_zero 4 p.an)
  (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.ucc) y.w.en)
  (mul_ne_zero ndomN (pow_ne_zero _ p.bn)) p.a4
 rw[vpow i x p.an,vmul i x (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.ucc) y.w.en,
  vmul i x (C_ne_zero.mpr y.w.mn) y.D.ucc,vconst,vmul i x ndomN (pow_ne_zero _ p.bn),vpow i x p.bn] at ta
 norm_num at ta
 change v4 i x y.w.E≠5
 omega
def zUF:Prop:=1+v4 i x y.E<v4 i x y.J\/
 0<v4 i x (loc (Twin.ueZ y.D))/\v4 i x y.E=3/\v4 i x y.J=4/\0<v4 i x y.Δ
theorem qAb (hi:y.zUF i x):
 g.hz z≠0/\v4 i x g.t+v4 i x y.E+v4 i x r.l=
  2*v4 i x y.Δ+v4 i x y.J+v4 i x (g.hz z):=by
 rcases hi with hi | ⟨pos,ee,jj,dd⟩
 ·have:=vnode i x
  exact y.hcharge i x (by omega)
 have vn:=(Twin.ukH i x pos).1
 have o:=(y.w.XfF i x y.c pos).1
 change 3+_<=v4 i x y.E at o
 have l:=Twin.xvU i x pos
 have vs:=vsplit i x y.σ
 obtain ⟨j,hj,hx⟩:=vloc i x pos
 have rr:=(y.w.uD0e i x j hx (Finset.mem_filter.mp hj).2).1
 have dr:At4 i x (delta y.σ) 1:=by
  intro _
  rw[<-y.dd2,vpow i x y.dn]
  omega
 have rr':At4 i x (y.σ.R+delta y.σ*f.msg z) 1:=by
  have v:=(rr.weaken (show 1<=v4 i x (loc (ueL y.σ)) by omega)).add
   ((dr.mul (a40 i x (C (y.D.y j)))).weaken (show (1:ℤ)<=1+0 by omega))
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at v
  exact v.add ((dr.mul (a40 i x _)).weaken (by omega))
 have a:At4 i x (y.J*(y.σ.R+delta y.σ*f.msg z)) (v4 i x (y.E*Ndom)+1):=by
  rw[vmul i x y.en ndomN]
  exact ((a4 i x y.J).mul rr').weaken (by omega)
 obtain ⟨n,b⟩:=uCNp i x _ _ _ _ _ (mul_ne_zero (mul_ne_zero y.dn' y.jn) f.hn)
  g.tn y.uCTh (mul_ne_zero y.en ndomN) a
 rw[vmul i x (mul_ne_zero y.dn' y.jn) f.hn,vmul i x y.dn' y.jn,
  <-y.dd2,vpow i x y.dn,vmul i x y.en ndomN,<-r.hl,vmul i x f.hn (low (r:=r))] at b
 exact ⟨n,by omega⟩
theorem xmQcharge (charge:g.hz z≠0/\v4 i x g.t+v4 i x y.E+v4 i x r.l=
 2*v4 i x y.Δ+v4 i x y.J+v4 i x (g.hz z)) {m:ℤ}
 (fm:At4 i x (p.FF z) m) (dm:At4 i x (p.dd g z) m):
  4*v4 i x y.Δ+2*v4 i x y.J<=
  4*(max 0 (v4 i x g.t-m))+v4 i x (f.b z)+3*v4 i x r.l+2*v4 i x y.E:=by
 have hv:=vnode i x
 obtain ⟨hn,hc⟩:=charge
 have e:=s.vz_dvd z y.hz
 rw[g.dn,g.zEE] at e
 have u:At4 i x (g.t^2*(r.l*s.vz z)) (4*m):=by
  rw[p.jet g z]
  exact (fm.pow 4).add (((a40 i x _).mul (dm.pow 4)).weaken (by norm_num))
 have v:At4 i x (r.l*s.vz z) (4*m-2*v4 i x g.t):=by
  intro n
  have h:=u (mul_ne_zero (pow_ne_zero 2 g.tn) n)
  rw[vmul i x (pow_ne_zero 2 g.tn) n,vpow i x g.tn] at h
  omega
 let L:=2*v4 i x g.t-4*max 0 (v4 i x g.t-m)
 have ab:At4 i x (f.a z*s.vz z+f.b z*g.hz z^2) L:=by
  intro n
  have t:=vdvd i x n e
  rw[vpow i x g.tn] at t
  unfold L;omega
 have cost:At4 i x (r.l*f.b z*g.hz z^2) L:=by
  rw[show r.l*f.b z*g.hz z^2=r.l*(f.a z*s.vz z+f.b z*g.hz z^2)+f.a z*(r.l*s.vz z) by
   linear_combination -(r.l*f.a z*s.vz z)*CharTwo.two_eq_zero (R:=K[X])]
  exact (((a40 i x r.l).mul ab).weaken (by omega)).add
   (((a40 i x _).mul v).weaken (by unfold L;omega))
 have n:=low (r:=r)
 have b:=cost (mul_ne_zero (mul_ne_zero n y.zpj) (pow_ne_zero 2 hn))
 rw[vmul i x (mul_ne_zero n y.zpj) (pow_ne_zero 2 hn),vmul i x n y.zpj,vpow i x hn] at b
 unfold L at b
 omega
theorem xmQ (hi:y.zUF i x) {m:ℤ}
 (fm:At4 i x (p.FF z) m) (dm:At4 i x (p.dd g z) m):
  4*v4 i x y.Δ+2*v4 i x y.J<=
  4*(max 0 (v4 i x g.t-m))+v4 i x (f.b z)+3*v4 i x r.l+2*v4 i x y.E:=by
 exact y.xmQcharge i x (y.qAb i x hi) fm dm
theorem Fif (hi:1+v4 i x y.E<v4 i x y.J) {M:K[X]} (mn:M≠0)
 (fd:g.t∣M*p.FF z) (dd:g.t∣M*p.dd g z)
 (reserve:v4 i x (loc (Twin.ueZ y.D))<=v4 i x M)
:
 2*v4 i x y.J+4*v4 i x y.Δ+v4 i x (loc (Twin.ueZ y.D))<=
  4*v4 i x M+v4 i x (f.b z)+2*v4 i x y.E+3*v4 i x r.l:=by
 let m:=v4 i x g.t-v4 i x M
 have fm:At4 i x (p.FF z) m:=by
  intro n
  have h:=vdvd i x (mul_ne_zero mn n) fd
  rw[vmul i x mn n] at h
  unfold m;omega
 have dm:At4 i x (p.dd g z) m:=by
  intro n
  have h:=vdvd i x (mul_ne_zero mn n) dd
  rw[vmul i x mn n] at h
  unfold m;omega
 let u:=v4 i x (loc (Twin.ueZ y.D))
 have un:0<=u:=vnn ..
 have aa:At4 i x (f.a z) u:=by
  intro _
  by_cases pos:0<u
  ·have h:=(y.w.u9E i x pos).1
   have e:=(Twin.ukH i x pos).2
   rw[y.a];unfold u;omega
  have:=vnn i x (f.a z);omega
 change u<=_ at reserve
 have hv:=vnode i x
 obtain ⟨hn,hc⟩:=y.hcharge i x (by omega)
 have e:=s.vz_dvd z y.hz
 rw[g.dn,g.zEE] at e
 have pow64:At4 i x (g.t^2*(r.l*s.vz z)) (4*m):=by
  rw[p.jet g z]
  exact (fm.pow 4).add (((a40 i x _).mul (dm.pow 4)).weaken (by norm_num))
 have v:At4 i x (r.l*s.vz z) (4*m-2*v4 i x g.t):=by
  intro n
  have h:=pow64 (mul_ne_zero (pow_ne_zero 2 g.tn) n)
  rw[vmul i x (pow_ne_zero 2 g.tn) n,vpow i x g.tn] at h
  omega
 let L:=2*v4 i x g.t-4*v4 i x M+u
 have ab:At4 i x (f.a z*s.vz z+f.b z*g.hz z^2) L:=by
  intro n
  have t:=vdvd i x n e
  rw[vpow i x g.tn] at t
  unfold L;omega
 have cost:At4 i x (r.l*f.b z*g.hz z^2) L:=by
  rw[show r.l*f.b z*g.hz z^2=r.l*(f.a z*s.vz z+f.b z*g.hz z^2)+f.a z*(r.l*s.vz z) by
   linear_combination -(r.l*f.a z*s.vz z)*CharTwo.two_eq_zero (R:=K[X])]
  exact (((a40 i x r.l).mul ab).weaken (by omega)).add
   ((aa.mul v).weaken (by unfold L m;omega))
 have n:=low (r:=r)
 have b:=cost (mul_ne_zero (mul_ne_zero n y.zpj) (pow_ne_zero 2 hn))
 rw[vmul i x (mul_ne_zero n y.zpj) (pow_ne_zero 2 hn),vmul i x n y.zpj,vpow i x hn] at b
 unfold L at b
 unfold u at *
 omega
theorem high67 (hi:y.zUF i x) {m:ℤ}
 (fm:At4 i x (p.FF z) m) (dm:At4 i x (p.dd g z) m)
 (reserve:v4 i x (loc (Twin.ueZ y.D))<=max 0 (v4 i x g.t-m)):
  2*v4 i x y.J+4*v4 i x y.Δ+v4 i x (loc (Twin.ueZ y.D))<=
   4*(max 0 (v4 i x g.t-m))+v4 i x (f.b z)+2*v4 i x y.E+3*v4 i x r.l:=by
 let u:=v4 i x (loc (Twin.ueZ y.D))
 have un:0<=u:=vnn ..
 have aa:At4 i x (f.a z) u:=by
  intro _
  by_cases pos:0<u
  ·have h:=(y.w.u9E i x pos).1
   have e:=(Twin.ukH i x pos).2
   rw[y.a];unfold u;omega
  have:=vnn i x (f.a z);omega
 change u<=_ at reserve
 have hv:=vnode i x
 obtain ⟨hn,hc⟩:=y.qAb i x hi
 have e:=s.vz_dvd z y.hz
 rw[g.dn,g.zEE] at e
 have pow64:At4 i x (g.t^2*(r.l*s.vz z)) (4*m):=by
  rw[p.jet g z]
  exact (fm.pow 4).add (((a40 i x _).mul (dm.pow 4)).weaken (by norm_num))
 have v:At4 i x (r.l*s.vz z) (4*m-2*v4 i x g.t):=by
  intro n
  have h:=pow64 (mul_ne_zero (pow_ne_zero 2 g.tn) n)
  rw[vmul i x (pow_ne_zero 2 g.tn) n,vpow i x g.tn] at h
  omega
 let L:=2*v4 i x g.t-4*(max 0 (v4 i x g.t-m))+u
 have ab:At4 i x (f.a z*s.vz z+f.b z*g.hz z^2) L:=by
  intro n
  have t:=vdvd i x n e
  rw[vpow i x g.tn] at t
  unfold L;omega
 have cost:At4 i x (r.l*f.b z*g.hz z^2) L:=by
  rw[show r.l*f.b z*g.hz z^2=r.l*(f.a z*s.vz z+f.b z*g.hz z^2)+f.a z*(r.l*s.vz z) by
   linear_combination -(r.l*f.a z*s.vz z)*CharTwo.two_eq_zero (R:=K[X])]
  exact (((a40 i x r.l).mul ab).weaken (by omega)).add
   ((aa.mul v).weaken (by unfold L;omega))
 have n:=low (r:=r)
 have b:=cost (mul_ne_zero (mul_ne_zero n y.zpj) (pow_ne_zero 2 hn))
 rw[vmul i x (mul_ne_zero n y.zpj) (pow_ne_zero 2 hn),vmul i x n y.zpj,vpow i x hn] at b
 unfold L at b
 unfold u at *
 omega
theorem uCYi (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (fn:p.FF z≠0)
 {D:ℤ} (row:min (v4 i x y.A) (v4 i x y.β)<=D):
 12*v4 i x y.Δ+8*v4 i x y.J<=24*v4 i x (p.FF z)+48*D:=by
 have dn:0<=D:=by have:=vnn i x y.A;have:=vnn i x y.β;omega
 have vn:=vnn i x (f.a z)
 have ee:=vnn i x y.E
 have ev:=y.zHQ i x
 have an:=f.an z y.hz
 have common:v4 i x (f.a z)+v4 i x y.E-1<=4*D:=by
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,E,β,<-y.w.js,y.c.jj,<-pow_mul]
  have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
  rw[<-bp] at vb0
  have vb:=vb0 (pow_ne_zero _ y.bn)
  rw[vpow i x y.bn] at vb
  have u:y.A^4=Ndom.derivative*f.a z*y.E+Ndom*y.β^4:=by
   rw[y.aeq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have va0:At4 i x (y.A^4) (v4 i x (f.a z)+v4 i x y.E-1):=by
   rw[u]
   exact At4.add ((((a40 i x Ndom.derivative).mul (a4 i x (f.a z))).mul (a4 i x y.E)).weaken (by omega))
    (((a40 i x _).mul vb0).weaken (by omega))
  have va:=va0 (pow_ne_zero _ y.an)
  rw[vpow i x y.an] at va
  omega
 by_cases d:0<v4 i x y.Δ
 case neg=>
  have v:=y.vj i x
  have f0:=vnn i x (p.FF z)
  omega
 have d2:0< v4 i x (delta y.σ):=by rw[<-y.dd2,vpow i x y.dn];omega
 obtain ⟨rn,rp⟩:=dR_mul i x y.σ d2
 have bound:v4 i x y.J+v4 i x y.σ.R<=v4 i x y.E:=by
  have h:At4 i x (y.σ.R*g.t+delta y.σ*g.nz z) (v4 i x y.σ.R):=by
   apply At4.add
   ·apply At4.weaken ((a4 i x y.σ.R).mul (a40 i x g.t))
    omega
   apply At4.weaken ((a4 i x (delta y.σ)).mul (a40 i x (g.nz z)))
   omega
  have v:=(a4 i x y.J).mul h
  rw[y.phase] at v
  have b:=v (mul_ne_zero (mul_ne_zero g.tn y.en) ndomN)
  rw[vmul i x (mul_ne_zero g.tn y.en) ndomN,vmul i x g.tn y.en] at b
  omega
 have nn:=vnn i x y.σ.R
 have ar:=vparity i x y.σ d2
 rw[<-y.a] at ar
 have mn2:=pow_ne_zero 2 ndomN
 have ff:=pow_ne_zero 4 fn
 have dv:=vdvd i x (mul_ne_zero (mul_ne_zero an rn) (mul_ne_zero mn2 ff)) y.zGU
 rw[<-y.dd2,vpow i x y.dn,vmul i x (mul_ne_zero an rn) (mul_ne_zero mn2 ff),
  vmul i x an rn,vmul i x mn2 ff,vpow i x fn,vpow i x ndomN] at dv
 have ff0:=vnn i x (p.FF z)
 by_cases low:D=0<;>omega
private theorem uCGP {a b L e j d r D w A H M:ℤ}
 (n:0<=a) (nz:0<=w) (ll:0<=L) (mn:0<=M)
 (mm:2*M=b+L+e) (aa:a+M<=j+1) (jj:j<=e)
 (bound:j+r<=e) (move:2*d<=a+r+4*w)
 (sel:a+e-1<=4*D) (hd:d<=H) (eq:4*A+b=2*H+L+e)
 (ready:0<w->4*A<=a+e):
 4*d+2*j<=2*e+4*D+4*w:=by
 by_cases h:0<w
 ·have ha:A<=D:=by have:=ready h;omega
  by_cases ht:2*a+4*w<=4*D<;>omega
 have p:2*a<=4*D+2:=by omega
 by_cases he:j=e<;>omega
theorem uCYj (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (fn:p.FF z≠0)
 {D:ℤ} (row:min (v4 i x y.A) (v4 i x y.β)<=D)
 (ready:0<v4 i x (p.FF z)->v4 i x y.A<=v4 i x y.β):
  4*v4 i x y.Δ+2*v4 i x y.J<=2*v4 i x y.E+4*D+4*v4 i x (p.FF z):=by
 have dn:0<=D:=by have:=vnn i x y.A;have:=vnn i x y.β;omega
 have nz:=vnn i x (p.FF z)
 have j:=y.vj i x
 by_cases d:0<v4 i x y.Δ
 case neg=>omega
 have an:=f.an z y.hz
 have common:v4 i x (f.a z)+v4 i x y.E-1<=4*D:=by
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,E,β,<-y.w.js,y.c.jj,<-pow_mul]
  have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
  rw[<-bp] at vb0
  have vb:=vb0 (pow_ne_zero _ y.bn)
  rw[vpow i x y.bn] at vb
  have u:y.A^4=Ndom.derivative*f.a z*y.E+Ndom*y.β^4:=by
   rw[y.aeq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have va0:At4 i x (y.A^4) (v4 i x (f.a z)+v4 i x y.E-1):=by
   rw[u]
   exact At4.add ((((a40 i x Ndom.derivative).mul (a4 i x (f.a z))).mul (a4 i x y.E)).weaken (by omega))
    (((a40 i x _).mul vb0).weaken (by omega))
  have va:=va0 (pow_ne_zero _ y.an)
  rw[vpow i x y.an] at va
  omega
 have d2:0< v4 i x (delta y.σ):=by rw[<-y.dd2,vpow i x y.dn];omega
 obtain ⟨rn,rp⟩:=dR_mul i x y.σ d2
 have bound:v4 i x y.J+v4 i x y.σ.R<=v4 i x y.E:=by
  have h:At4 i x (y.σ.R*g.t+delta y.σ*g.nz z) (v4 i x y.σ.R):=by
   apply At4.add
   ·apply At4.weaken ((a4 i x y.σ.R).mul (a40 i x g.t))
    omega
   apply At4.weaken ((a4 i x (delta y.σ)).mul (a40 i x (g.nz z)))
   omega
  have v:=(a4 i x y.J).mul h
  rw[y.phase] at v
  have b:=v (mul_ne_zero (mul_ne_zero g.tn y.en) ndomN)
  rw[vmul i x (mul_ne_zero g.tn y.en) ndomN,vmul i x g.tn y.en] at b
  omega
 have mn2:=pow_ne_zero 2 ndomN
 have ff:=pow_ne_zero 4 fn
 have dv:=vdvd i x (mul_ne_zero (mul_ne_zero an rn) (mul_ne_zero mn2 ff)) y.zGU
 rw[<-y.dd2,vpow i x y.dn,vmul i x (mul_ne_zero an rn) (mul_ne_zero mn2 ff),
  vmul i x an rn,vmul i x mn2 ff,vpow i x fn,vpow i x ndomN] at dv
 have nn:=C_ne_zero.mpr y.w.mn
 have ag:=f.an z y.hz
 have aeq:=y.aeq
 rw[y.w.md] at aeq
 have h:=vtri i x (mul_ne_zero (mul_ne_zero nn ag) y.en)
  (pow_ne_zero 4 y.an) (mul_ne_zero ndomN (pow_ne_zero 4 y.bn)) aeq
 rw[vpow i x y.an,vmul i x ndomN (pow_ne_zero 4 y.bn),vpow i x y.bn,
  vmul i x (mul_ne_zero nn ag) y.en,vmul i x nn ag,vconst] at h
 have v:=y.vqa i x
 rw[<-y.qeq,vpow i x y.qn] at v
 have dh:=vdvd i x y.qn y.qd
 have n:=y.vmb i x
 have ok:0<v4 i x (p.FF z)->4*v4 i x y.A<=v4 i x (f.a z)+v4 i x y.E:=by
  intro ff
  have:=ready ff
  omega
 exact uCGP (vnn i x (f.a z)) nz (vnn i x r.l) (vnn i x y.m) n
  (y.va i x) (by omega) bound (by omega) common dh v ok
end wg0
namespace Batch
variable (b:Batch g p i) {z:K} (hz0:z∈b.W)
include hz0
theorem qDq (x:F) (ht:0<v4 i x b.T):
 Cut60.Info (v4 i x (b.row z hz0).J) (v4 i x (b.row z hz0).Δ) (v4 i x b.B)
 (v4 i x r.l) (v4 i x (b.row z hz0).E) (v4 i x (loc (Twin.ueZ (b.row z hz0).D))):=by
 have h:=b.bv z hz0 x ht
 refine ⟨⟨vnn ..,vnn ..,vnn ..,vnn ..⟩,(b.uuz hz0 x).2,?_,(b.row _ _).zHQ i x,?_⟩
 ·intro a
  obtain ⟨m,k⟩:=b.u9A hz0 x ht a
  have bo:=b.uig z hz0 x ht
  have yo:=(Twin.ukH i x a).2
  have ev:=(b.row z hz0).vmb i x
  have ll:=vnn i x r.l
  exact ⟨yo,by omega,fun _=>by omega⟩
 ·intro m
  have e:=(b.row z hz0).vmb i x
  have n:=vnn i x (f.b z)
  have l:=vnn i x r.l
  omega
end Batch
namespace Batch
variable (b:Batch g p i) {z:K}
def VL5 (z:K):Prop:=∀x:F,v4 i x b.T=0->0<v4 i x (p.FF z)->v4 i x (b.A z)<=v4 i x (b.β z)
theorem u7I (hz:z∈b.W) (x:F) (ht:v4 i x b.T=0):
 v4 i x Ndom=0/\v4 i x g.t=0/\v4 i x (loc (Twin.ueZ (b.row z hz).D))=0/\
 v4 i x (p.FF z)<=v4 i x (p.BB z):=by
 have n:=p.fn g _ b.hy
 have f0:=vnn i x (p.FF b.y)
 have t:=vnn i x g.t
 have u:=vnn i x Ndom
 rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) n,vmul i x ndomN g.tn] at ht
 have dv:p.FF z∣p.FF b.y*p.BB z:=⟨_,(p.pair g _ _).symm⟩
 have e:=vdvd i x (mul_ne_zero n (b.row z hz).bb) dv
 rw[vmul i x n (b.row z hz).bb] at e
 have h:=(b.uuz hz x).1
 have m:=vnn i x (loc (Twin.ueZ (b.row z hz).D))
 omega
theorem zsY {n:ℕ} (R:Matrix (Fin n) (Fin n) K[X]) (a:Fin n) {q₀:ℤ}
 (x:F) (e:∀j,At4 i x (R a j) q₀):At4 i x R.det q₀:=by
 rw[Matrix.det_apply']
 apply Batch.jeU
 intro σ _
 let c:Fin n->ℤ:=fun j=>if j=a then q₀ else 0
 have h:=uzy.xCu (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>c (σ j))
  (by
   intro j _
   unfold c
   split
   ·rename_i h;rw[h];exact e j
   exact a40 i x (R (σ j) j))
 rw[Equiv.sum_comp σ] at h
 simp only[c,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
 simpa only[zero_add] using (a40 i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul h
theorem u6S (hz:z∈b.W):
 let y:=b.row z hz
 let d:ℤ:=(denominator (y.D.gj 2)).natDegree
 let c:ℤ:=(Twin.core47 (f.a z)).natDegree
 c+d<=(b.κ:ℤ)-r.l.natDegree/\
 1000000*((b.κ:ℤ)-r.l.natDegree)+1189100*(r.l.natDegree:ℤ)-1098466*(y.D.n3:ℤ)-78933*d<293160000000:=by
 intro y d c
 have un:=y.unpaid
 unfold uwT at un
 have core:=Twin.unP _ y.D.ucc
 have ca:=(degABC y.D).1
 have same:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,loc_deg,low_card]
 have lo:=y.D.hWF_lo
 unfold cost at ca same
 norm_num[wY] at lo ca same
 unfold c d
 rw[y.a]
 omega
theorem muRows (hz:z∈b.W):
 let y:=b.row z hz
 1000000*((b.κ:ℤ)-r.l.natDegree)+1148640*(r.l.natDegree:ℤ)-1098530*(y.D.n3:ℤ)-95867*((denominator (y.D.gj 2)).natDegree:ℤ)<287028000000/\
 1000000*((b.κ:ℤ)-r.l.natDegree)+1127000*(r.l.natDegree:ℤ)-1068800*(y.D.n3:ℤ)-95867*((denominator (y.D.gj 2)).natDegree:ℤ)<287506000000:=by
 intro y
 have a:=y.tail63.2.2.2.2.1
 have d:=y.tail63.2.2.2.2.2.1
 have st:ub2.cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,loc_deg,low_card]
 have lo:=y.D.hWF_lo
 unfold ub2.cost at st
 norm_num[wY] at st lo
 clear * - a d st ll lo
 constructor <;> omega
theorem sh41 (hz:z∈b.W):
 1000*(b.κ:ℤ)+278*(r.l.natDegree:ℤ)<=317345000+1210*(b.row z hz).D.n3:=by
 have sh:=(b.row z hz).tail63.1
 have st:=b.sameκ z hz
 have ll:r.l.natDegree=(b.row z hz).D.n0+(b.row z hz).D.n1:=by
  rw[(b.row z hz).lh,loc_deg,low_card]
 clear * - sh st ll
 omega
theorem xbU (hz:z∈b.W):
 let y:=b.row z hz
 let d:ℤ:=(denominator (y.D.gj 2)).natDegree
 (b.κ:ℤ)-r.l.natDegree-d+2097166+11*y.D.n3<=7*(b.κ:ℤ)+r.l.natDegree:=by
 intro y d
 have same:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,loc_deg,low_card]
 have lo:=y.D.hWF_lo
 unfold cost at same
 norm_num[wY] at lo same
 unfold d
 have ev:=y.w.even67
 have eq63:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 clear * - eq63 ev ll
 omega
end Batch
section
open uzy
namespace Batch
variable (b:Batch g p i) {z:K}
section
def zDQ (a:Fin 6) (d:Bool):Prop:=a≠5\/d=false
def Shape (R:Six) (d:Bool):Prop:=∀j,zDQ j d->∃z∈b.W,R j=pt (b.A z) (b.β z) (C (z^q))
theorem uAZe (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T):
 let y:=b.row z hz
 let u:=v4 i x (loc (Twin.ueZ y.D))
 ∃n:ℤ,u<=n/\2*v4 i x y.Δ+5*u<=4*n+v4 i x b.B/\
  ∀z∈b.W,At4 i x (b.A z) n/\At4 i x (b.β z) u:=by
 intro y u
 let n:=max u ((2*v4 i x y.Δ+5*u-v4 i x b.B+3)/4)
 refine ⟨n,le_max_left ..,by unfold n;omega,?_⟩
 intro w hw
 have e:=b.FGP hz hw x ht
 change 2*v4 i x y.Δ+5*u<=_ at e
 by_cases t:0<u
 ·have h:=b.xBV hz hw x t
  have:=(Twin.ukH i x t).2
  change u=1 at this
  constructor<;>intro nz<;>unfold n at *<;>omega
 have a:=vnn i x (b.A w)
 have b1:=vnn i x (b.β w)
 constructor<;>intro nz<;>unfold n at *<;>omega
theorem low60 (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {d:Bool} {R:Six} (fit:b.Shape R d) (dn:R.det≠0):
 let y:=b.row z hz
 let u:=v4 i x (loc (Twin.ueZ y.D))
 5*u<=v4 i x R.det/\
 (d=false->6*v4 i x y.Δ+27*u<=4*v4 i x R.det+3*v4 i x b.B)/\
 4*v4 i x y.Δ+18*u<=4*v4 i x R.det+2*v4 i x b.B:=by
 intro y u
 obtain ⟨n,un,c,e⟩:=b.uAZe hz x ht
 change u<=n at un
 change 2*v4 i x y.Δ+5*u<=_ at c
 have u0:0<=u:=vnn ..
 let a:Fin 6->ℤ:=fun j=>if j=5 then -(if d then n else 0) else 0
 have ge:∀j k,At4 i x (R j k) ((if k.val<3 then n else u)+a j):=by
  intro j k
  by_cases h:zDQ j d
  ·obtain ⟨w,hw,rw0⟩:=fit j h
   have e0:a j=0:=by unfold a;unfold zDQ at h;rcases h with h|h<;>simp[h]
   rw[rw0,e0,add_zero]
   exact pte x _ (e _ hw).1 (e _ hw).2 k
  apply (a40 i x _).weaken
  simp[a,zDQ] at h ⊢
  simp[h.1,h.2]
  split<;>omega
 have t:=FcP R x n u a ge dn
 rw[show (∑j,a j)=-(if d then n else 0) by simp[a]] at t
 cases d<;>simp at t ⊢<;>omega
def wsM (g:s.Square) (p:Parts (s:=s) r):Fin 4->K[X]:=
 ![g.h 0+p.B 0,g.h 1+p.B 1,p.A 0,p.A 1]
theorem due60 {z:K} (hz:z∈b.W):
 let R:=pt (b.A z) (b.β z) (C (z^q))
 g.t∣(R ⬝ᵥ zqn (wsM g p))/\g.t∣(R ⬝ᵥ wzw (wsM g p)):=by
 intro R
 have t:=(b.row z hz).first.1
 rw[<-b.ae hz,<-b.βe hz] at t
 constructor
 ·convert t using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,zqn,wsM,Parts.dd,Parts.FF,Parts.BB,part,Square.hz,-map_pow]
  ring
 ·convert dvd_mul_of_dvd_left t (C (z^q)) using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,wzw,wsM,Parts.dd,Parts.FF,Parts.BB,part,Square.hz,-map_pow]
  ring
theorem Vva {z w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F) (ht:0<v4 i x b.T):
 let y:=b.row z hz
 let r₀:=v4 i x (loc (Twin.ueZ y.D))
 2*v4 i x y.Δ+4*r₀+v4 i x r.l+v4 i x (b.row w hw).E<=
  4*v4 i x (b.A w)+v4 i x b.B/\3*r₀<=v4 i x (b.row w hw).E:=by
 intro y r₀
 have same:Twin.ueZ y.D=Twin.ueZ (b.row w hw).D:=by
  unfold Twin.ueZ
  rw[show y.D.k=(b.row w hw).D.k from b.orders z hz w hw]
 have te:3*r₀<=v4 i x (b.row w hw).E:=by
  unfold r₀;rw[same];exact (b.uuz hw x).2
 refine ⟨?_,te⟩
 have cap:=b.uig w hw x ht
 rw[<-same] at cap
 have eq:=(b.row w hw).vqa i x
 rw[<-b.ae hw,<-(b.same z hz w hw x ht).2,<-y.qeq,vpow i x y.qn] at eq
 have hi:v4 i x y.Δ+r₀<=v4 i x y.Q:=by
  by_cases pos:0<r₀
  ·have one:r₀=1:=(Twin.ukH i x pos).2
   rw[one];exact y.w.uAm6 i x pos
  have d:=vdvd i x y.qn y.qd
  omega
 unfold r₀ at *
 omega
theorem VeJ {w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F) (ht:0<v4 i x b.T):
 v4 i x (b.row z hz).E % 4=v4 i x (b.row w hw).E % 4:=by
 obtain ⟨a,d⟩:=b.same z hz w hw x ht
 have p:=(b.row z hz).vqa i x
 have q:=(b.row w hw).vqa i x
 omega
theorem FC6 (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T):
 let y:=b.row z hz
 v4 i x y.E=1->v4 i x r.l=0->v4 i x b.B<=2->v4 i x y.J=2->
 1<=v4 i x (loc (off y.σ)):=by
 intro y he hl hB hj
 have bv:=b.bv z hz x ht
 have nb:=vnn i x (f.b z)
 have mm:=y.vmb i x
 have vm:v4 i x y.m=1:=by omega
 have va:v4 i x (f.a z)=0:=by
  have d:=y.va i x
  have na:=vnn i x (f.a z)
  by_contra h
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,wg0.E,wg0.β,<-y.w.js,y.c.jj,<-pow_mul]
  have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
  rw[<-bp] at vb0
  have vb:=vb0 (pow_ne_zero _ y.bn)
  rw[vpow i x y.bn] at vb
  have pa:=f.an z y.hz
  have un:=C_ne_zero.mpr y.w.mn
  have eq:=y.aeq
  rw[y.w.md] at eq
  have eqv:=vtri i x (mul_ne_zero (mul_ne_zero un pa) y.en) (pow_ne_zero _ y.an)
   (mul_ne_zero ndomN (pow_ne_zero _ y.bn)) eq
  rw[vmul i x (mul_ne_zero un pa) y.en,vmul i x un pa,vconst,
   vpow i x y.an,vmul i x ndomN (pow_ne_zero _ y.bn),vpow i x y.bn] at eqv
  have nn:=vnn i x Ndom
  omega
 let P:=f.a z*r.l*y.c.n
 have an:=f.an z y.hz
 have ln:=wg0.low (r:=r)
 have pn:P≠0:=mul_ne_zero (mul_ne_zero an ln) y.c.nn
 have simple:v4 i x P=1:=by
  unfold P
  rw[vmul i x (mul_ne_zero an ln) y.c.nn,vmul i x an ln,<-y.vmn i x,vm,va,hl]
  decide
 have unit:(P.derivative.map i).eval x≠0:=by
  intro bad
  have a:=(vtwo i x pn).mpr ⟨(vroot i x pn).mp (by omega),bad⟩
  omega
 have dn:P.derivative≠0:=by intro h;simp[h] at unit
 change v4 i x (loc (off y.σ)^2*P.derivative)=2 at hj
 have n:loc (off y.σ)≠0:=udS _
 rw[vmul i x (pow_ne_zero _ n) dn,vpow i x n,vunit i x unit] at hj
 omega
theorem uCWO (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {B':K[X]} (leB:v4 i x b.B<=v4 i x B')
 (new:0<v4 i x (loc (Twin.ueZ (b.row z hz).D))->6<=v4 i x B'\/
  1<=v4 i x (p.BB z)\/2<=v4 i x (Twin.core47 (f.a z)))
 {R:Six} (fit:b.Shape R false) (idx:Fin 6) (atidx:R idx=pt (b.A z) (b.β z) (C (z^q)))
 (e:Fin 6->ℤ)
 (rows:∀a,∃w,∃hw:w∈b.W,R a=pt (b.A w) (b.β w) (C (w^q))/\
  e a=(v4 i x (b.row w hw).E-3*v4 i x (loc (Twin.ueZ (b.row z hz).D)))/4)
 (sel:e idx=(v4 i x (b.row z hz).E-3*v4 i x (loc (Twin.ueZ (b.row z hz).D)))/4)
 (dn:R.det≠0) (small:¬(b.row z hz).zUF i x):
 let y:=b.row z hz
 2*v4 i x y.J+3*v4 i x y.Δ+18*v4 i x (loc (Twin.ueZ y.D))+2*(∑a,e a)<=
 2*v4 i x R.det+3*v4 i x B'+5*v4 i x r.l+6*v4 i x (p.BB z)+v4 i x (Twin.core47 (f.a z))+
 12*e idx+v4 i x (loc (off y.σ)):=by
 intro y
 let u:=v4 i x (loc (Twin.ueZ y.D))
 let n:=max u ((2*v4 i x y.Δ+7*u-v4 i x b.B+3)/4)
 have cn:u<=n:=le_max_left ..
 have cu:0<=u:=vnn ..
 have rem (w:K) (hw:w∈b.W):
  let r₀:=(v4 i x (b.row w hw).E-3*u)/4
  n+r₀<=v4 i x (b.A w)/\u+r₀<=v4 i x (b.β w):=by
  have top (d u L E B A t:ℤ) (hu:u<=1) (ll:0<=L)
   (pa:2*d+4*u+L+E<=4*A+B) (va:(E+2)/4<=A) (vt:(E+2)/4<=t):
   max u ((2*d+7*u-B+3)/4)+(E-3*u)/4<=A/\u+(E-3*u)/4<=t:=by
   omega
  have ha:=((b.row w hw).uwi i x).1 (b.row w hw).an
  have hb:=((b.row w hw).uwi i x).2 (b.row w hw).bn
  rw[<-b.ae hw] at ha
  rw[<-b.βe hw] at hb
  have hu:u<=1:=by
   by_cases pos:0<u
   ·exact (Twin.ukH i x pos).2.le
   exact (not_lt.mp pos).trans (by decide)
  exact top _ _ _ _ _ _ _ hu (vnn i x r.l) (b.Vva hz hw x ht).1 ha hb
 let U:=v4 i x (b.A z)
 let V:=v4 i x (b.β z)
 let δ:=min (U-n) (V-u)
 let extra:=fun a=>if a=idx then δ else e a
 have billpt (a:K) (r₀:ℤ) (ru:n+r₀<=v4 i x (b.A a)) (rt:u+r₀<=v4 i x (b.β a)) (k:Fin 6):
  At4 i x (pt (b.A a) (b.β a) (C (a^q)) k) ((if k.val<3 then n else u)+r₀):=by
  exact (pte x (C (a^q)) (a4 i x (b.A a)) (a4 i x (b.β a)) k).weaken
   (by
    by_cases z:k.val<3
    ·rw[if_pos z,if_pos z];exact ru
    rw[if_neg z,if_neg z];exact rt)
 have col:∀j k,At4 i x (R j k) ((if k.val<3 then n else u)+extra j):=by
  intro j k
  unfold extra
  by_cases hj:j=idx
  ·rw[if_pos hj,hj,atidx]
   exact billpt z δ (by change n+min (U-n) (V-u)<=U;clear*-n U V u;omega)
    (by change u+min (U-n) (V-u)<=V;clear*-n U V u;omega) k
  obtain ⟨w,hw,hj',ee⟩:=rows j
  have hm:=rem w hw
  rw[if_neg hj,hj',ee]
  exact billpt w _ hm.1 hm.2 k
 have bill:=FcP R x n u extra col dn
 have eq (d:ℤ) (E:Fin 6->ℤ) (k:Fin 6):
  (∑j,if j=k then d else E j)=(∑j,E j)+(d-E k):=by
  have tmp:(fun j=>if j=k then d else E j)=fun j=>E j+(if j=k then d-E k else 0):=by
   funext j
   by_cases ne:j=k
   ·rw[ne,if_pos rfl,if_pos rfl];omega
   rw[if_neg ne,if_neg ne,add_zero]
  rw[show (∑j,if j=k then d else E j)=(∑j,(E j+(if j=k then d-E k else 0))) from congrArg (Finset.sum Finset.univ) tmp,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
 unfold extra at bill
 rw[eq] at bill
 have av:u<=v4 i x (f.a z):=by
  by_cases hit:0<u
  ·rw[y.a]
   exact (Twin.ukH i x hit).2.le.trans (y.w.u9E i x hit).1
  exact (not_lt.mp hit).trans (vnn ..)
 have beta71:v4 i x y.E+u-1<=4*V:=by
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,wg0.E,wg0.β,<-y.w.js,y.c.jj,<-pow_mul]
  have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
  rw[<-bp] at vb0
  have vb:=vb0 (pow_ne_zero _ y.bn)
  rw[vpow i x y.bn] at vb
  unfold V
  rw[b.βe hz]
  change _<=4*v4 i x y.β
  omega
 have boost (gen:(u=0/\(v4 i x y.E%4=2\/v4 i x y.E%4=3))\/(u=1/\(v4 i x y.E%4=1\/v4 i x y.E%4=2))):
  3*n+3*(u+1)+∑j,e j<=v4 i x R.det:=by
  have col' (j k:Fin 6):At4 i x (R j k) ((if k.val<3 then n else u+1)+e j):=by
   obtain ⟨w,hw,row,eq⟩:=rows j
   have ax:=rem w hw
   have bt:=((b.row w hw).uwi i x).2 (b.row w hw).bn
   rw[<-b.βe hw] at bt
   have cc:=b.VeJ hz hw x ht
   change v4 i x y.E%4=_ at cc
   have bw:v4 i x (b.row w hw).E+u-1<=4*v4 i x (b.β w):=by
    let yw:=b.row w hw
    have bp:yw.β^4=(f.a w*yw.E).derivative:=by
     rw[yw.a,wg0.E,wg0.β,<-yw.w.js,yw.c.jj,<-pow_mul]
    have vb0:=((a4 i x (f.a w)).mul (a4 i x yw.E)).deriv
    rw[<-bp] at vb0
    have vb:=vb0 (pow_ne_zero _ yw.bn)
    rw[vpow i x yw.bn] at vb
    have sa:=b.sameA z hz w hw x ht
    have avw:u<=v4 i x (f.a w):=sa ▸ av
    rw[b.βe hw];change v4 i x yw.E+u-1<=4*v4 i x yw.β;omega
   rw[row]
   apply (pte x _ (a4 i x (b.A w)) (a4 i x (b.β w)) k).weaken
   change e j=(v4 i x (b.row w hw).E-3*u)/4 at eq
   clear*-ax eq gen bt bw cc
   split_ifs<;>omega
  exact FcP R x n (u+1) e col' dn
 have zl:0<u->v4 i x r.l=0:=by
  intro pos
  have t:=Twin.xvU i x pos
  rwa[<-y.lh] at t
 have off0:=vnn i x (loc (off y.σ))
 have edge:=b.FC6 hz x ht
 have finish (j d B L m r A t D S f₀ off B' w c:ℤ) (info:Cut60.Info j d B L m r)
  (leB:B<=B') (wn:0<=w) (cn:0<=c) (new:0<r->6<=B'\/1<=w\/2<=c)
  (sm:j<=1+m) (edge3:0<r->m=3->j=4->d<=0) (no5:0<r->m≠5) (zl:0<r->L=0) (ps:2*d+4*r+L+m<=4*A+B) (ft:m+r-1<=4*t)
  (req:f₀=(m-3*r)/4) (on:0<=off) (edge:m=1->L=0->B<=2->j=2->1<=off):
  let n:=max r ((2*d+7*r-B+3)/4)
  ((r=0/\(m%4=2\/m%4=3))\/(r=1/\(m%4=1\/m%4=2))->3*n+3*(r+1)+S<=D)->
  n+(m-3*r)/4<=A/\r+(m-3*r)/4<=t->
  3*n+3*r+(S+(min (A-n) (t-r)-f₀))<=D->
  2*j+3*d+18*r+2*S<=2*D+3*B'+5*L+6*w+c+12*f₀+off:=by
  intro n boost rp pd
  have m3:=info.high
  have p:=Cut60.sixLow (D:=D-S+f₀) (info.mono leB) wn cn on new sm edge3 no5 zl n A t
   (le_max_left ..) (by unfold n;clear * - leB;omega)
   (by clear * - m3 rp;omega) (ps.trans (add_le_add le_rfl leB))
   (by clear * - m3 rp;omega) ft (fun a b c=>edge a b (leB.trans c))
   (by intro gg;have bg:=boost gg;clear * - bg req;omega) (by clear * - pd;omega)
  clear * - p req
  omega
 exact finish _ _ _ _ _ _ U V _ _ _ _ _ _ _ (b.qDq hz x ht) leB
  (vnn i x (p.BB z)) (vnn i x (Twin.core47 (f.a z))) new (le_of_not_gt fun h=>small (.inl h))
  (fun a b c=>le_of_not_gt fun d=>small (.inr ⟨a,b,c,d⟩)) (y.qBa i x) zl
  (b.Vva hz hz x ht).1 beta71 sel off0 edge boost (rem z hz) bill
theorem uAkQ (hz:z∈b.W) (x:F):
 ∃j:Fin 4,wsM g p j≠0/\∀k,At4 i x (wsM g p k) (v4 i x (wsM g p j)):=by
 let V:=(Finset.univ.filter fun j=>wsM g p j≠0)
 have ne:V.Nonempty:=by
  by_contra n
  have e (j:Fin 4):wsM g p j=0:=by
   by_contra h
   exact n ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have a:p.A 0=0:=e 2
  have c:p.A 1=0:=e 3
  exact p.fn g z (b.sub hz) (by simp[Parts.FF,part,a,c])
 obtain ⟨j,hj,mi⟩:=Finset.exists_min_image V (fun j=>v4 i x (wsM g p j)) ne
 exact ⟨j,(Finset.mem_filter.mp hj).2,fun k h=>mi _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
theorem due68 {z:K} (hz:z∈b.W) (x:F):
 let y:=b.row z hz
 let R:=pt (b.A z) (b.β z) (C (z^q))
 let n:=v4 i x g.t+(v4 i x y.E+2)/4
 At4 i x (R ⬝ᵥ zqn (wsM g p)) n/\At4 i x (R ⬝ᵥ wzw (wsM g p)) n:=by
 intro y R n
 have t:=(b.row z hz).uAkk i x
 rw[<-b.ae hz,<-b.βe hz] at t
 constructor
 ·convert t using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,zqn,wsM,Parts.dd,Parts.FF,Parts.BB,part,Square.hz,-map_pow]
  ring
 ·have h:=((a40 i x (C (z^q))).mul t)
  rw[zero_add] at h
  convert h using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,wzw,wsM,Parts.dd,Parts.FF,Parts.BB,part,Square.hz,-map_pow]
  ring
theorem uCNv (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {B':K[X]} (leB:v4 i x b.B<=v4 i x B')
 (new:0<v4 i x (loc (Twin.ueZ (b.row z hz).D))->6<=v4 i x B'\/
  1<=v4 i x (p.BB z)\/2<=v4 i x (Twin.core47 (f.a z)))
 {R:Six} (fit:b.Shape R false) (idx:Fin 6) (atidx:R idx=pt (b.A z) (b.β z) (C (z^q)))
 (e:Fin 6->ℤ)
 (rows:∀a,∃w,∃hw:w∈b.W,R a=pt (b.A w) (b.β w) (C (w^q))/\
  e a=(v4 i x (b.row w hw).E-3*v4 i x (loc (Twin.ueZ (b.row z hz).D)))/4)
 (sel:e idx=(v4 i x (b.row z hz).E-3*v4 i x (loc (Twin.ueZ (b.row z hz).D)))/4)
 (dn:R.det≠0) (hi:(b.row z hz).zUF i x):
 let y:=b.row z hz
 2*v4 i x y.J+3*v4 i x y.Δ+18*v4 i x (loc (Twin.ueZ y.D))+2*(∑a,e a)<=
 2*v4 i x R.det+3*v4 i x B'+5*v4 i x r.l+6*v4 i x (p.BB z)+v4 i x (Twin.core47 (f.a z))+
 12*e idx+v4 i x (loc (off y.σ)):=by
 intro y
 let u:=v4 i x (loc (Twin.ueZ y.D))
 let b₀:=(v4 i x y.E+2)/4
 let δ:=u-b₀
 have u0:0<=u:=vnn ..
 have u1:u<=1:=by
  by_cases pos:0<u
  ·exact (Twin.ukH i x pos).2.le
  omega
 obtain ⟨j,nj,lo⟩:=b.uAkQ hz x
 let c:=wsM g p
 let m:=v4 i x (c j)
 let h:=max 0 (v4 i x g.t-m)
 have f0:At4 i x (p.FF z) m:=by
  exact (lo 2).add (((a40 i x (C (z^q))).mul (lo 3)).weaken (by change m<=0+m;omega))
 have d0:At4 i x (p.dd g z) m:=by
  rw[show p.dd g z=c 0+C (z^q)*c 1 by
   simp[c,wsM,Parts.dd,Square.hz,Parts.BB,part];ring]
  exact (lo 0).add (((a40 i x (C (z^q))).mul (lo 1)).weaken (by change m<=0+m;omega))
 have zl:0<u->v4 i x r.l=0:=by
  intro pos
  have t:=Twin.xvU i x pos
  rwa[<-y.lh] at t
 obtain ⟨extra,ex⟩:∃a:ℤ,a=if (u=0/\(v4 i x y.E%4=2\/v4 i x y.E%4=3))\/(u=1/\v4 i x y.E%4=2) then 1 else 0:=⟨_,rfl⟩
 let adj:Fin 6->ℤ:=fun a=>(if a=idx then δ+e idx+extra else 0)-(e a+extra)
 have eq:(∑a,adj a)=δ+e idx-(∑a,e a)-5*extra:=by
  simp only [adj,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
   Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring
 have costs (a:Fin 6):
  (∀k,At4 i x (R a k) (u-adj a))/\
  At4 i x (R a ⬝ᵥ zqn c) (v4 i x g.t+u-adj a)/\
  At4 i x (R a ⬝ᵥ wzw c) (v4 i x g.t+u-adj a):=by
  have row (w:K) (hw:w∈b.W) (rw₀:R a=pt (b.A w) (b.β w) (C (w^q)))
   (pay:u-adj a<=(v4 i x (b.row w hw).E+2)/4):
   (∀k,At4 i x (R a k) (u-adj a))/\
   At4 i x (R a ⬝ᵥ zqn c) (v4 i x g.t+u-adj a)/\
   At4 i x (R a ⬝ᵥ wzw c) (v4 i x g.t+u-adj a):=by
   rw[rw₀]
   have due:=b.due68 hw x
   have tt:v4 i x g.t+u-adj a<=v4 i x g.t+(v4 i x (b.row w hw).E+2)/4:=by
    rw[add_sub_assoc]
    exact add_le_add le_rfl pay
   refine ⟨?_,due.1.weaken tt,due.2.weaken tt⟩
   intro k
   rw[b.ae hw,b.βe hw]
   have t:=(b.row w hw).uwi i x
   exact (pte x (C (w^q)) t.1 t.2 k).weaken (by split<;>exact pay)
  by_cases aa:a=idx
  ·apply row z hz (aa.symm ▸ atidx)
   rw[aa]
   change u-((if idx=idx then u-b₀+e idx+extra else 0)-(e idx+extra))<=b₀
   rw[if_pos rfl]
   exact (show ∀ p q c d:ℤ,p-(p-q+c+d-(c+d))<=q from by intros;omega) _ _ _ _
  obtain ⟨w,hw,k,ee⟩:=rows a
  apply row w hw k
  change e a=(v4 i x (b.row w hw).E-3*u)/4 at ee
  unfold adj
  rw[if_neg aa,ee]
  have cc:=b.VeJ hz hw x ht
  change v4 i x y.E%4=_ at cc
  clear*-u1 cc ex
  rw[ex]
  split_ifs<;>omega
 have entry:∀a k,At4 i x (R a k) (u-adj a):=fun a=>(costs a).1
 have hn:0<=h:=le_max_left ..
 have reserve:2*h+6*u+b₀-u+5*extra<=v4 i x R.det-(∑a,e a)+e idx:=by
  by_cases h0:h=0
  ·have col:∀a k,At4 i x (R a k) ((if k.val<3 then u else u)+(-adj a)):=by
    intro a k;exact (entry a k).weaken (by split_ifs<;>omega)
   have p0:=FcP R x u u (fun a=> -adj a) col dn
   rw[Finset.sum_neg_distrib,eq] at p0
   clear*-p0 h0
   unfold δ at p0
   omega
  have hm:h+u+m=v4 i x g.t+u:=by unfold h at *;omega
  have ok:∀a,At4 i x (R a ⬝ᵥ zqn c) (h+u+m-adj a)/\
   At4 i x (R a ⬝ᵥ wzw c) (h+u+m-adj a):=by
   rw[hm];exact fun a=>(costs a).2
  have p0:=uBA7 (i:=i) (m:=m) (h:=h+u) (y:=u) adj x R dn c j nj rfl ok entry
  rw[eq] at p0
  clear*-p0
  unfold δ at p0
  omega
 suffices main:4*v4 i x y.Δ+2*v4 i x y.J+(if h=0 then 2 else 3)*u<=
  4*h+v4 i x b.B+3*v4 i x r.l+2*v4 i x y.E by
  have on:=vnn i x (loc (off y.σ))
  have ep:0<=extra:=by rw[ex];split<;>decide
  have pay:=Cut60.sixHigh (D:=v4 i x R.det-(∑a,e a)+e idx)
   ((b.qDq hz x ht).mono leB) (vnn i x (p.BB z)) (vnn i x (Twin.core47 (f.a z))) on new
   hi (y.qBa i x) zl h hn (le_trans (le_add_of_nonneg_right (show 0<=5*extra by clear * - ep;omega)) reserve)
   (by intro gg;have he1:extra=1:=(by rw[ex,if_pos gg]);simpa[he1,b₀,u,y] using reserve)
   (by unfold u y at main;clear * - main leB;omega)
  unfold y at pay ⊢
  clear * - pay sel
  omega
 have bv:=b.uig z hz x ht
 by_cases h0:h=0
 ·rw[if_pos h0]
  have a:=y.xmQ i x hi f0 d0
  unfold h m c u y at *
  clear*-bv a
  omega
 rw[if_neg h0]
 have a:=y.high67 i x hi f0 d0 (show u<=h by omega)
 unfold h m c u y at *
 clear*-bv a
 omega
theorem hi60 (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {d:Bool} {R:Six} (fit:b.Shape R d) (dn:R.det≠0)
 (hi:1+v4 i x (b.row z hz).E<v4 i x (b.row z hz).J):
 let y:=b.row z hz
 let u:=v4 i x (loc (Twin.ueZ y.D))
 let v:=4*v4 i x y.Δ+2*v4 i x y.J
 let e:=v4 i x b.B+3*v4 i x r.l+2*v4 i x y.E
 (d=false->v+11*u<=2*v4 i x R.det+e)/\v+13*u<=4*v4 i x R.det+e:=by
 intro y u v e
 obtain ⟨j,nj,lo⟩:=b.uAkQ hz x
 let c:=wsM g p
 let m:=v4 i x (c j)
 let h:=max 0 (v4 i x g.t-m)
 have f0:At4 i x (p.FF z) m:=by
  exact (lo 2).add (((a40 i x (C (z^q))).mul (lo 3)).weaken (by change m<=0+m;omega))
 have d0:At4 i x (p.dd g z) m:=by
  rw[show p.dd g z=c 0+C (z^q)*c 1 by
   simp[c,wsM,Parts.dd,Square.hz,Parts.BB,part];ring]
  exact (lo 0).add (((a40 i x (C (z^q))).mul (lo 1)).weaken (by change m<=0+m;omega))
 have cost:v+2*u<=4*h+e:=by
  have bv:=b.uig z hz x ht
  have t:=y.xmQ i x (.inl hi) f0 d0
  unfold v h e u
  unfold y at *
  clear*-bv t
  omega
 have low:=(b.low60 hz x ht fit dn).1
 change 5*u<=_ at low
 have u0:0<=u:=vnn ..
 have u1:u<=1:=by
  by_cases pos:0<u
  ·exact (Twin.ukH i x pos).2.le
  omega
 by_cases small:h<u
 ·have ds:d=false->6*u<=v4 i x R.det:=by
   intro d0
   obtain ⟨n,un,_,rows⟩:=b.uAZe hz x ht
   change u<=n at un
   have p0:=FcP R x n u (fun _=>0) (i:=i) (by
    intro j k
    obtain ⟨w,hw,eq⟩:=fit j (.inr d0)
    rw[eq,add_zero]
    exact pte x _ (rows _ hw).1 (rows _ hw).2 k) dn
   simp at p0;omega
  constructor
  ·intro hd;have:=ds hd;omega
  omega
 have cost67:v+3*u<=4*h+e:=by
  have bv:=b.uig z hz x ht
  have t:=y.high67 i x (.inl hi) f0 d0 (le_of_not_gt small)
  unfold v h e u
  unfold y at *
  clear*-bv t
  omega
 let δ:=if d then h else 0
 have hn:0<=h:=le_max_left ..
 have ok:∀a,At4 i x (R a ⬝ᵥ zqn c) (h+m-(if a=5 then δ else 0))/\
  At4 i x (R a ⬝ᵥ wzw c) (h+m-(if a=5 then δ else 0)):=by
  intro a
  have e0:=atLR (i:=i) x c lo (R a)
  by_cases ar:zDQ a d
  ·obtain ⟨w,hw,k⟩:=fit a ar
   rw[k] at e0 ⊢
   obtain ⟨p1,p2⟩:=b.due60 hw
   have t0:0<=if a=5 then δ else 0:=by unfold δ;split_ifs<;>omega
   constructor
   ·intro ne
    have l:m<=_:=e0.1 ne
    have a:=vdvd i x ne p1
    unfold h;omega
   intro ne
   have l:m<=_:=e0.2 ne
   have a:=vdvd i x ne p2
   unfold h;omega
  simp[zDQ] at ar
  rw[if_pos ar.1,show δ=h by simp[δ,ar.2],add_sub_cancel_left]
  exact e0
 obtain ⟨n,un,_,rows⟩:=b.uAZe hz x ht
 change u<=n at un
 have entry:∀a k,At4 i x (R a k) (u-(if a=5 then δ else 0)):=by
  intro a k
  by_cases ar:zDQ a d
  ·obtain ⟨w,hw,k0⟩:=fit a ar
   rw[k0]
   apply (pte x _ (rows w hw).1 (rows w hw).2 k).weaken
   change u-_<=if k.val<3 then n else u
   unfold δ;split_ifs<;>omega
  simp[zDQ] at ar
  rw[if_pos ar.1,show δ=h by simp[δ,ar.2]]
  exact (a40 i x _).weaken (by omega)
 have q:=pivot (i:=i) (m:=m) (h:=h) (y:=u) (δ:=δ) 5 x R dn c j nj rfl ok entry
 clear*-q cost67 u0 small δ hn
 unfold δ at *
 cases d<;>simp at *<;>omega
end
section
def xr1 (R:Six) (d:Bool):Prop:=∀j,j≠5\/d=false->∃z∈b.W,R j=pt (b.u z) (b.β z) (C (z^q))
theorem uDhQ (R:Six) (d:Bool) (h:b.xr1 R d):
 ∃L:Six,L.det=R.det/\∀j,j≠5\/d=false->∃z∈b.W,L j=pt (b.A z) (b.β z) (C (z^q)):=by
 let L:=R.updateCol 0 fun j=>R j 0+b.k.m • R j 3
 let M:=L.updateCol 1 fun j=>L j 1+b.k.m • L j 4
 have d0:L.det=R.det:=Matrix.det_updateCol_add_smul_self R (by decide:(0:Fin 6)≠3) _
 have d1:M.det=L.det:=Matrix.det_updateCol_add_smul_self L (by decide:(1:Fin 6)≠4) b.k.m
 have d2:=Matrix.det_updateCol_add_smul_self M (by decide:(2:Fin 6)≠5) b.k.m
 refine ⟨_,d2.trans (d1.trans d0),?_⟩
 intro j hj
 obtain ⟨w,hw,e⟩:=h j hj
 refine ⟨w,hw,?_⟩
 funext k
 fin_cases k<;>simp[M,L,e,b.au hw,pt,-map_pow]<;>ring
private theorem uC9U {Q L E N A B U T:ℕ}
 (q:Q+L+E=N+2*A) (m:2*N=B+L+E) (d:4*A=2097152+4*U) (h:2*Q=T):
 2097152+4*U+B=T+L+E:=by omega
private theorem uC91 (y:wg0 g p z) (k:zyK):
 2097152+4*y.β.natDegree+(f.b z).natDegree=
 (f.a z*(f.H*f.b z)).derivative.natDegree+r.l.natDegree+y.E.natDegree:=by
 have q:=congrArg natDegree y.qmu
 rw[natDegree_mul (mul_ne_zero y.qn (wg0.low (r:=r))) y.en,
  natDegree_mul y.qn (wg0.low (r:=r)),natDegree_mul y.c.nn (pow_ne_zero _ y.an),natDegree_pow] at q
 have m:=congrArg natDegree y.mm
 rw[natDegree_pow,natDegree_mul (mul_ne_zero y.zpj (wg0.low (r:=r))) y.en,
  natDegree_mul y.zpj (wg0.low (r:=r))] at m
 have h:=congrArg natDegree y.qeq
 rw[natDegree_pow] at h
 exact uC9U q m (y.bcaps k).2.2 h
theorem ji0 {z w:K} (hz:z∈b.W) (hw:w∈b.W)
 :
 (b.row w hw).E.natDegree+4*(b.β z).natDegree=
 (b.row z hz).E.natDegree+4*(b.β w).natDegree:=by
 have price (x:K) (hx:x∈b.W):
  2097152+4*(b.β x).natDegree+(f.b x).natDegree=
  (f.a x*(f.H*f.b x)).derivative.natDegree+r.l.natDegree+(b.row x hx).E.natDegree:=by
  rw[b.βe hx]
  exact uC91 (b.row x hx) b.k
 obtain ⟨bb,qq⟩:=b.stable68 z hz w hw
 have fz:=price z hz
 have fw:=price w hw
 clear*-fz fw bb qq
 omega
private theorem uDzK (y:wg0 g p z) (k:zyK):
 4*(y.u k).natDegree<=cost y.D+y.E.natDegree+3:=by
 have bp:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,wg0.E,wg0.β,<-y.w.js,y.c.jj,<-pow_mul]
 have bd:=natDegree_derivative_le (f.a z*y.E)
 rw[<-bp,natDegree_pow] at bd
 have deg:=(degABC y.D).1
 rw[<-y.a] at deg
 have d:=natDegree_mul_le (p:=f.a z) (q:=y.E)
 have dn:Ndom.derivative.natDegree=0:=by rw[y.w.md,natDegree_C]
 have lo:y.u k^4=Ndom.derivative*f.a z*y.E+k.l*y.β^4:=by
  rw[y.lo k,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have u:=natDegree_add_le (Ndom.derivative*f.a z*y.E) (k.l*y.β^4)
 rw[<-lo,natDegree_pow] at u
 have ma:(Ndom.derivative*f.a z*y.E).natDegree<=(f.a z*y.E).natDegree:=by
  rw[mul_assoc]
  exact natDegree_mul_le.trans (by rw[dn,zero_add])
 have h:=natDegree_mul_le (p:=k.l) (q:=y.β^4)
 rw[natDegree_pow] at h
 have l:=k.ln
 exact u.trans (max_le (by omega) (by omega))
theorem qlR {z w:K} (hz:z∈b.W) (hw:w∈b.W):
 4*(b.u w).natDegree+r.l.natDegree+4*(b.β z).natDegree<=
 b.κ+(b.row z hz).E.natDegree+3+4*(b.β w).natDegree:=by
 let y:=b.row w hw
 have hm:y.E.natDegree+4*(b.β z).natDegree=
  (b.row z hz).E.natDegree+4*(b.β w).natDegree:=b.ji0 hz hw
 have st:cost y.D+r.l.natDegree=b.κ:=b.sameκ w hw
 have uu:=uDzK y b.k
 rw[b.ue hw]
 change 4*(y.u b.k).natDegree+_+_<=_
 clear*-uu hm st
 omega
theorem jvD (hz:z∈b.W):4*(b.β z).natDegree+r.l.natDegree<=b.κ+(b.row z hz).E.natDegree:=by
 let y:=b.row z hz
 rw[b.βe hz]
 change 4*y.β.natDegree+_<=b.κ+y.E.natDegree
 have bp:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,wg0.E,wg0.β,<-y.w.js,y.c.jj,<-pow_mul]
 have bd:=natDegree_derivative_le (f.a z*y.E)
 rw[<-bp,natDegree_pow] at bd
 have deg:=(degABC y.D).1
 rw[<-y.a] at deg
 have st:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have d:=natDegree_mul_le (p:=f.a z) (q:=y.E)
 omega
def znr (hz:z∈b.W):ℕ:=min 128982 ((b.κ+(b.row z hz).E.natDegree+3-r.l.natDegree)/4)
theorem xSr (R:Six) (fit:b.xr1 R true) (hz:z∈b.W)
 (maxb:∀w∈b.W,(b.β w).natDegree<=(b.β z).natDegree)
 (W:ℕ) (u:∀k,(R 5 k).natDegree<=2*W):
 R.det.natDegree<=3*b.znr hz+2*(b.β z).natDegree+2*W:=by
 let B:=(b.β z).natDegree
 let a:Fin 6->ℕ:=fun j=>if j=5 then 2*W else B
 let c:Fin 6->ℕ:=fun k=>if k.val<3 then b.znr hz-B else 0
 have ub:B<=b.znr hz:=by
  have:=b.βdg hz
  have:=b.jvD hz
  unfold B znr
  omega
 have d:=det_deg R a c (by
  intro j k
  by_cases t:j=5
  ·subst j;exact (u k).trans (by simp[a])
  obtain ⟨v,hv,e⟩:=fit j (.inl t)
  rw[e]
  have uv:(b.u v).natDegree<=b.znr hz:=by
   have:=b.qlR hz hv
   have:=maxb _ hv
   have:=b.udg hv
   unfold znr
   omega
  refine (ptd _ _ _ _ _ uv (maxb _ hv) (natDegree_C _) k).trans ?_
  change (if k.val<3 then b.znr hz else B)<=a j+c k
  simp[a,c,t];split<;>omega)
 simp only[Fin.sum_univ_succ] at d
 simp[a,c] at d
 unfold B at *
 omega
end
section
theorem Fhf (hz:z∈b.W) {R:Six} (fit:b.Shape R true) (dn:R.det≠0) (x:F):
 let y:=b.row z hz
 2*v4 i x y.J+4*v4 i x y.Δ+47*v4 i x (loc (Twin.ueZ y.D))<=
 4*v4 i x R.det+8*v4 i x b.B+4*v4 i x r.l+3*v4 i x y.E+8*v4 i x (p.BB z)+2*v4 i x (Twin.core47 (f.a z)):=by
 intro y
 have cg:=vnn i x (Twin.core47 (f.a z))
 have e:=vnn i x y.E
 have wb:=vnn i x (p.BB z)
 have a:=vnn i x R.det
 have t:=vnn i x b.T
 have l:=vnn i x r.l
 have B:=vnn i x b.B
 have tr:=vnn i x (loc (Twin.ueZ y.D))
 by_cases h:0<v4 i x b.T
 ·have pay:=Cut60.four (D:=v4 i x R.det) (b.qDq hz x h)
   (fun pos=>by have t:=Twin.xvU i x pos;rwa[<-y.lh] at t)
   (fun _=>(b.low60 hz x h fit dn).2.2)
   (fun g0=>by have h0:=(b.hi60 hz x h fit dn g0).2;omega)
  unfold y at *
  omega
 have t0:v4 i x b.T=0:=by omega
 have off0:=vnn i x (loc (off y.σ))
 obtain ⟨nm,nt,tr0,_⟩:=b.u7I hz x t0
 have j:=y.vj i x
 have h1:=b.outside hz x t0
 unfold y at *
 omega
theorem Vv2 (hz:z∈b.W) {R:Six} (fit:b.Shape R false)
 (idx:Fin 6) (k:R idx=pt (b.A z) (b.β z) (C (z^q))) (dn:R.det≠0) (x:F)
 {B':K[X]} (leB:v4 i x b.B<=v4 i x B')
 (new:0<v4 i x b.T->0<v4 i x (loc (Twin.ueZ (b.row z hz).D))->6<=v4 i x B'\/
  1<=v4 i x (p.BB z)\/2<=v4 i x (Twin.core47 (f.a z)))
 (u:Fin 6->ℤ)
 (inside:0<v4 i x b.T->
  (∀a,∃w,∃hw:w∈b.W,R a=pt (b.A w) (b.β w) (C (w^q))/\
   u a=(v4 i x (b.row w hw).E-3*v4 i x (loc (Twin.ueZ (b.row z hz).D)))/4)/\
  u idx=(v4 i x (b.row z hz).E-3*v4 i x (loc (Twin.ueZ (b.row z hz).D)))/4)
 (outside:v4 i x b.T=0->(∑j,u j)<=v4 i x R.det/\
  min (v4 i x (b.A z)) (v4 i x (b.β z))<=u idx):
 let y:=b.row z hz
 2*v4 i x y.J+3*v4 i x y.Δ+18*v4 i x (loc (Twin.ueZ y.D))+2*(∑j,u j)<=
 2*v4 i x R.det+3*v4 i x B'+5*v4 i x r.l+6*v4 i x (p.BB z)+v4 i x (Twin.core47 (f.a z))+
 12*u idx+v4 i x (loc (off y.σ)):=by
 intro y
 have t:=vnn i x b.T
 have l:=vnn i x r.l
 by_cases h:0<v4 i x b.T
 ·obtain ⟨rows,sel⟩:=inside h
  by_cases small:¬y.zUF i x
  ·exact b.uCWO hz x h leB (new h) fit idx k u rows sel dn small
  exact b.uCNv hz x h leB (new h) fit idx k u rows sel dn (not_not.mp small)
 have t0:v4 i x b.T=0:=by clear * - t h;omega
 have off0:=vnn i x (loc (off y.σ))
 obtain ⟨nm,nt,tr0,hf⟩:=b.u7I hz x t0
 obtain ⟨debt,row⟩:=outside t0
 rw[b.ae hz,b.βe hz] at row
 have h1:=y.uCYi i x nt nm (p.fn g _ (b.sub hz)) row
 have bn:=vnn i x B'
 have cn:=vnn i x (Twin.core47 (f.a z))
 unfold y at *
 clear * - h1 hf debt tr0 bn l cn off0
 omega
theorem uAm5 (hz:z∈b.W):
 4*((b.row z hz).D.n3:ℤ)<=b.B.natDegree:=by
 let T:=loc (Twin.ueZ (b.row z hz).D)
 let G:Finset F:=(T.map i).roots.toFinset
 have point (x:F) (_:x∈G):4*v4 i x T<=v4 i x b.B:=by
  by_cases h:0<v4 i x T
  ·have sc:=(b.uuz hz x).1
   have atT:0<v4 i x b.T:=by
    have n:=p.fn g _ b.hy
    have a:=vnn i x g.t
    have c:=vnn i x (p.FF b.y)
    rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) n,vmul i x ndomN g.tn]
    unfold T at h
    omega
   have lo:=(b.u9A hz x atT h).1
   have hi:=b.uig z hz x atT
   have eq:=(Twin.ukH i x h).2
   unfold T at *
   omega
  have:=vnn i x b.B
  omega
 have sum:=Finset.sum_le_sum (s:=G) point
 rw[<-Finset.mul_sum,vFull i T G (Finset.Subset.refl _)] at sum
 have vb:=vSum i b.B G
 unfold T at sum
 rw[Twin.urk] at sum
 exact sum.trans vb
theorem xIY (R:Six) (fit:b.xr1 R true) (dn:R.det≠0) (hz:z∈b.W) {W:ℕ}
 (wu:4*W+2097156+b.B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+4*b.κ):
 3*b.znr hz+2*(b.β z).natDegree+2*W<524288+R.det.natDegree:=by
 obtain ⟨L,eq,ha⟩:=b.uDhQ R _ fit
 have d0:L.det≠0:=eq.symm ▸ dn
 let y:=b.row z hz
 let T:=loc (Twin.ueZ y.D)
 let G:Finset F:=((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪ (T.map i).roots.toFinset
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.Fhf hz (R:=L) ha d0 x)
 rw[eq] at fr
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at fr
 have jj:=vFull i y.J G (Finset.subset_union_left.trans Finset.subset_union_left)
 have dd:=vFull i y.Δ G (Finset.subset_union_right.trans Finset.subset_union_left)
 have tr:=vFull i T G Finset.subset_union_right
 unfold T at tr
 rw[Twin.urk] at tr
 have vg:=vSum i R.det G
 have vb:=vSum i b.B G
 have vl:=vSum i r.l G
 have ve:=vSum i y.E G
 have vw:=vSum i (p.BB z) G
 have vc:=vSum i (Twin.core47 (f.a z)) G
 obtain ⟨mu74,mu75⟩:=b.muRows hz
 have bd:=b.jvD hz
 have pay:=(b.meas z hz).five60 (b.u6S hz).1 mu74 mu75 (b.uty z hz)
  (by exact_mod_cast bd) (U:=b.znr hz) (by unfold znr;clear * - bd;omega)
  (W:=W) (by exact_mod_cast wu)
 unfold y at *
 omega
theorem uDMN (hz:z∈b.W) (x:F) (ng:0<v4 i x Ndom):
 let y:=b.row z hz
 v4 i x y.E=1->v4 i x y.J=2->v4 i x r.l=0->
 1<=v4 i x y.A/\v4 i x y.Δ+1<=v4 i x y.Q:=by
 intro y he hj hl
 have bv:=vnn i x (f.b z)
 have vm:=y.vmb i x
 have d:=y.va i x
 have na:=vnn i x (f.a z)
 have bp:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,wg0.E,wg0.β,<-y.w.js,y.c.jj,<-pow_mul]
 have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
 rw[<-bp] at vb0
 have vb:=vb0 (pow_ne_zero _ y.bn)
 rw[vpow i x y.bn] at vb
 have pa:=f.an z y.hz
 have un:=C_ne_zero.mpr y.w.mn
 have eq:=y.aeq
 rw[y.w.md] at eq
 have eqv:=vtri i x (mul_ne_zero (mul_ne_zero un pa) y.en) (pow_ne_zero _ y.an)
  (mul_ne_zero ndomN (pow_ne_zero _ y.bn)) eq
 rw[vmul i x (mul_ne_zero un pa) y.en,vmul i x un pa,vconst,
  vpow i x y.an,vmul i x ndomN (pow_ne_zero _ y.bn),vpow i x y.bn] at eqv
 have va:v4 i x (f.a z)=0:=by omega
 have high:1<=v4 i x y.A:=by have:=vnn i x y.β;omega
 refine ⟨high,?_⟩
 by_cases pd:0<v4 i x y.Δ
 case neg=>
  have e:=y.vqa i x
  rw[<-y.qeq,vpow i x y.qn] at e
  omega
 have pd':0<v4 i x (delta y.σ):=by rw[<-y.dd2,vpow i x y.dn];omega
 obtain ⟨rn,rv⟩:=dR_mul i x y.σ pd'
 have unit:v4 i x y.σ.R=0:=by
  have a:=vparity i x y.σ pd'
  rw[<-y.a] at a
  have:=vnn i x y.σ.R
  omega
 have fh:0<v4 i x f.H:=by
  rw[<-r.hl,vmul i x f.hn wg0.low] at ng
  omega
 have by0:y.Q*y.σ.R=y.Δ*f.H*y.w.B+y.w.p*delta y.σ:=by
  have eq:=y.w.by0
  rw[show y.w.Δ=y.Δ from rfl,show y.w.q=y.Q from rfl] at eq
  rw[y.hh,mul_comm (loc (off y.σ)),<-mul_assoc,<-eq]
  rw[add_comm,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have pay:At4 i x (y.Q*y.σ.R) (v4 i x y.Δ+1):=by
  rw[by0,<-y.dd2]
  exact (((a4 i x y.Δ).mul (a4 i x f.H)).mul (a40 i x y.w.B)).weaken (by omega) |>.add
   (((a40 i x y.w.p).mul ((a4 i x y.Δ).pow 2)).weaken (by omega))
 have fin:=pay (mul_ne_zero y.qn rn)
 rw[vmul i x y.qn rn,unit,add_zero] at fin
 exact fin
theorem uBkh (R:Matrix (Fin 4) (Fin 4) K[X]) (a c:Fin 4->ℕ) (e:∀j k,(R j k).natDegree<=a j+c k):
 R.det.natDegree<=(∑j,a j)+(∑j,c j):=by
 rw[Matrix.det_apply']
 apply natDegree_sum_le_of_forall_le
 intro σ _
 refine natDegree_mul_le.trans ?_
 have h:((↑(↑(Equiv.Perm.sign σ):ℤ)):K[X]).natDegree=0:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h<;>simp[h]
 rw[h,zero_add]
 refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _=>e (σ j) j).trans ?_)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ]
theorem VF0 (x:F) (R:Matrix (Fin 4) (Fin 4) K[X]) (a c:Fin 4->ℤ) (e:∀j k,At4 i x (R j k) (a j+c k)):
 At4 i x R.det ((∑j,a j)+(∑j,c j)):=by
 rw[Matrix.det_apply']
 apply Batch.jeU
 intro σ _
 have b:=xCu (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>a (σ j)+c j)
  (fun j _=>e (σ j) j)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ] at b
 simpa only [zero_add] using (a40 i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul b
theorem uBgI (R:Matrix (Fin 4) (Fin 4) K[X]) (j:Fin 4) (v:Fin 4->K[X]):
 (R.updateCol j (R *ᵥ v)).det=v j*R.det:=by
 change (R.updateCol j (fun k=>∑a,R k a*v a)).det=_
 simpa only [smul_eq_mul,mul_comm] using Matrix.det_updateCol_sum R j v
theorem uAdx (w:Fin 4->K) (j k:Fin 4) (x:F) {a b':ℤ}
 (ha:At4 i x (b.A (w j)) a) (hb:At4 i x (b.β (w j)) b'):
 At4 i x (b.mat w b.A j k) (if k.val<2 then a else b'):=by
 have h:=((a40 i x (C ((w j)^q))).mul ha)
 have g:=((a40 i x (C ((w j)^q))).mul hb)
 rw[zero_add] at h g
 fin_cases k
 ·exact ha
 ·exact h
 ·exact hb
 ·exact g
theorem uCoC (x:F) (R:Matrix (Fin 4) (Fin 4) K[X]) (dn:R.det≠0)
 (c:Fin 4->K[X]) (j:Fin 4) (nj:c j≠0) (r:Fin 4->ℤ) (t:ℤ)
 (ent:∀a k,At4 i x (R a k) (r a))
 (due:∀a,At4 i x (R a ⬝ᵥ c) (t+r a)):
 max 0 (t-v4 i x (c j))+∑a,r a<=v4 i x R.det:=by
 have plain:=VF0 (i:=i) x R r (fun _=>0) (by simpa using ent) dn
 simp only[Finset.sum_const_zero,add_zero] at plain
 let T:=R.updateCol j (R *ᵥ c)
 let a:=fun k:Fin 4=>if k=j then t else 0
 have det:T.det=c j*R.det:=uBgI R j c
 have dn':T.det≠0:=by rw[det];exact mul_ne_zero nj dn
 have bill:=VF0 (i:=i) x T r a (by
  intro u k
  by_cases e:k=j
  ·subst k
   rw[show r u+a j=t+r u by simp[a,add_comm]]
   simpa only[T,Matrix.updateCol_self,Matrix.mulVec] using due u
  unfold T a
  rw[Matrix.updateCol_ne e,if_neg e,add_zero]
  exact ent u k) dn'
 rw[det,vmul i x nj dn,show (∑k,a k)=t by simp[a]] at bill
 omega
def u5l (x:F) (z:K):ℤ:=
 if v4 i x b.T=0 then min (v4 i x (b.A z)) (v4 i x (b.β z))
 else if hz:z∈b.W then
  (v4 i x (b.row z hz).E-3*v4 i x (loc (Twin.ueZ (b.row z hz).D)))/4
 else 0
theorem uCOY (w:Fin 4->K) (hw:∀j,w j∈b.W) (idx:Fin 4) (dn:(b.mat w b.A).det≠0)
 (x:F) (ht:0<v4 i x b.T):
 let y:=b.row _ (hw idx)
 2*v4 i x y.J+4*v4 i x y.Δ+14*v4 i x (loc (Twin.ueZ y.D))+4*∑k,b.u5l x (w k)<=
 4*v4 i x (b.mat w b.A).det+2*v4 i x b.B+9*v4 i x r.l+16*b.u5l x (w idx):=by
 intro y
 let u:=v4 i x (loc (Twin.ueZ y.D))
 let e:=v4 i x y.E
 let n:ℤ:=(e-3*u)/4
 let t:ℤ:=(e-4*n+2)/4
 let A:=v4 i x y.A
 let a:Fin 4->ℤ:=fun j=>(v4 i x (b.row _ (hw j)).E-3*u)/4
 have nn (j:Fin 4):a j<=(v4 i x (b.row _ (hw j)).E-3*u)/4:=le_rfl
 have ea (j:Fin 4):b.u5l x (w j)=a j:=by
  have same:Twin.ueZ (b.row _ (hw j)).D=Twin.ueZ y.D:=by
   unfold Twin.ueZ y
   rw[b.orders _ (hw j) _ (hw idx)]
  rw[u5l,if_neg (ne_of_gt ht),dif_pos (hw j),same]
 have amt (j:Fin 4):
  A-n+a j<=v4 i x (b.A (w j))/\
  t+a j<=v4 i x (b.β (w j))/\
  t+a j<=(v4 i x (b.row _ (hw j)).E+2)/4:=by
  have e1:=y.vqa i x
  have e2:=(b.row _ (hw j)).vqa i x
  obtain ⟨bs,qs⟩:=b.same _ (hw idx) _ (hw j) x ht
  rw[<-bs,<-qs] at e2
  have lb:=nn j
  have β0:=((b.row _ (hw j)).uwi i x).2 (b.row _ (hw j)).bn
  rw[b.ae (hw j),b.βe (hw j)]
  have lemma73 (v₁ v₂ w t a d f l s u:ℤ) (h:v₁*4+f=l+s+w)
   (g:v₂*4+f=l+s+t) (px:a<=(t-3*u)/4) (q:(t+2)/4<=d):
   let m:=(w-3*u)/4
   let h:=(w-4*m+2)/4
   v₁-m+a<=v₂/\h+a<=d/\h+a<=(t+2)/4:=by
   intro m h
   have eq:(t-3*u)/4=(w-3*u)/4+(v₂-v₁):=by omega
   unfold h m
   omega
  rw[mul_comm 4] at e1 e2
  exact lemma73 _ _ _ _ _ _ _ _ _ _ e1 e2 lb β0
 have sa:a idx=n:=rfl
 have detlo:2*(A-n)+2*t+(∑j,a j)<=v4 i x (b.mat w b.A).det:=by
  let c:Fin 4->ℤ:=fun k=>if k.val<2 then A-n else t
  have pay:=VF0 (i:=i) x (b.mat w b.A) a c (by
   intro j k
   have v:=b.uAdx w j k x (a4 i x _) (a4 i x _)
   apply v.weaken
   have vj:=amt j
   unfold c;by_cases i:k.val<2
   ·rw[if_pos i,if_pos i,add_comm];exact vj.1
   rw[if_neg i,if_neg i,add_comm];exact vj.2.1) dn
  rw[show (∑k,c k)=2*(A-n)+2*t by simp[Fin.sum_univ_four,c];ring] at pay
  rw[add_comm] at pay;exact pay
 have bound:=b.uig _ (hw idx) x ht
 have pm:=y.vmb i x
 have de:v4 i x y.Δ+u<=v4 i x y.Q:=by
  by_cases k:0<u
  ·rw[show u=1 from (Twin.ukH i x k).2]
   exact y.w.uAm6 i x k
  have:=vdvd i x y.qn y.qd
  clear*-this k;omega
 have va:=y.vqa i x
 rw[<-y.qeq,vpow i x y.qn] at va
 let D:=v4 i x (b.mat w b.A).det-(∑j,a j)+4*n
 have high (charge:g.hz (w idx)≠0/\v4 i x g.t+v4 i x y.E+v4 i x r.l=
  2*v4 i x y.Δ+v4 i x y.J+v4 i x (g.hz (w idx))):
  ∃q:ℤ,0<=q/\2*v4 i x y.J+4*v4 i x y.Δ<=4*q+v4 i x (f.b (w idx))+3*v4 i x r.l+2*e/\
   q+(e+2)/4+3*t+3*n<=D:=by
  obtain ⟨j,nj,lo⟩:=b.uAkQ (hw idx) x
  let c:=wsM g p
  let m:=v4 i x (c j)
  let h:=max 0 (v4 i x g.t-m)
  have f0:At4 i x (p.FF (w idx)) m:=by
   exact (lo 2).add (((a40 i x (C ((w idx)^q))).mul (lo 3)).weaken (by change m<=0+m;simp))
  have d0:At4 i x (p.dd g (w idx)) m:=by
   rw[show p.dd g (w idx)=c 0+C ((w idx)^q)*c 1 by
    simp[c,wsM,Parts.dd,Square.hz,Parts.BB,part];ring]
   exact (lo 0).add (((a40 i x _).mul (lo 1)).weaken (by change m<=0+m;simp))
  refine ⟨h,le_max_left ..,by simpa only [add_assoc,add_comm,add_left_comm] using y.xmQcharge i x charge f0 d0,?_⟩
  let r':Fin 4->ℤ:=fun l=>t+a l
  have en (l k:Fin 4):At4 i x (b.mat w b.A l k) (r' l):=by
   have u:=(b.row _ (hw l)).uwi i x
   rw[<-b.ae (hw l),<-b.βe (hw l)] at u
   exact (b.uAdx w l k x u.1 u.2).weaken (by split<;>exact (amt l).2.2)
  have du (l:Fin 4):At4 i x (b.mat w b.A l ⬝ᵥ c) (v4 i x g.t+r' l):=by
   have v:=(b.row _ (hw l)).uAkk i x
   rw[<-b.ae (hw l),<-b.βe (hw l)] at v
   apply At4.weaken _ (add_le_add_right (amt l).2.2 (v4 i x g.t))
   convert v using 1
   simp[c,wsM,dotProduct,Fin.sum_univ_four,mat,Parts.FF,Parts.dd,Parts.BB,hz,part,-map_pow]
   ring
  have high:=uCoC x _ dn c j nj r' _ en du
  rw[show (∑l,r' l)=4*t+(∑j,a j) by simp[r',Finset.sum_add_distrib]] at high
  change h+(4*t+(∑j,a j))<=_ at high
  unfold D
  clear * - high
  unfold t at *
  omega
 have info:=b.qDq (hw idx) x ht
 have bb:2*u<=v4 i x (f.b (w idx)):=by
  by_cases pos:0<u
  ·have one:u=1:=(Twin.ukH i x pos).2
   have two:=(b.u9A (hw idx) x ht pos).1
   clear * - one two
   omega
  have nonneg:=vnn i x (f.b (w idx))
  clear * - nonneg pos
  omega
 have pay:=Cut60.cmc (D:=D) (n:=n) info bb bound
  (by clear * - pm;unfold y at pm;omega) de va
  (by
   intro he hj hl
   by_cases ng:0<v4 i x Ndom
   ·exact .inl (b.uDMN (hw idx) x ng he hj hl)
   right
   have ch:=y.hcharge i x (by unfold y;clear * - ng he hj;omega)
   obtain ⟨q,_,paid,res⟩:=high ch
   have ep:0<=e:=vnn ..
   unfold t at res
   clear * - paid res ep
   unfold e y at *
   omega)
  rfl (by change 2*(A-n)+2*t+4*n<=D;unfold D;clear * - detlo;omega)
  (fun hi=>high (y.qAb i x (.inl hi))) (y.qBa i x)
  (fun pos=>by have v:=Twin.xvU i x pos;rwa[<-y.lh] at v)
  ((y.uwi i x).1 y.an)
 simp only [ea,sa]
 unfold D at pay
 unfold y
 clear * - pay
 omega
theorem uC7U (w:Fin 4->K) (hw:∀j,w j∈b.W) (idx:Fin 4) (dn:(b.mat w b.A).det≠0)
 (x:F) (ready:b.VL5 (w idx)):
 let y:=b.row _ (hw idx)
 2*v4 i x y.J+4*v4 i x y.Δ+14*v4 i x (loc (Twin.ueZ y.D))+4*∑k,b.u5l x (w k)<=
 4*v4 i x (b.mat w b.A).det+2*v4 i x b.B+9*v4 i x r.l+
 4*v4 i x (p.BB (w idx))+16*b.u5l x (w idx):=by
 intro y
 have pos:=vnn i x b.T
 have pw:=vnn i x (p.BB (w idx))
 by_cases hit:0<v4 i x b.T
 ·have h:=b.uCOY w hw idx dn x hit
  unfold y
  clear * - h pw
  omega
 have outside:v4 i x b.T=0:=by omega
 let u:Fin 4->ℤ:=fun j=>b.u5l x (w j)
 have vr (j:Fin 4):u j=min (v4 i x (b.A (w j))) (v4 i x (b.β (w j))):=by simp[u,u5l,outside]
 have entry (j k:Fin 4):At4 i x (b.mat w b.A j k) (u j+0):=by
  rw[vr,add_zero]
  apply (b.uAdx w j k x (a4 i x _) (a4 i x _)).weaken
  split
  ·exact min_le_left ..
  exact min_le_right ..
 have pay:=VF0 x _ u (fun _=>0) entry dn
 rw[Finset.sum_const_zero,add_zero] at pay
 obtain ⟨nm,nt,tr,hf⟩:=b.u7I (hw idx) x outside
 have gg:=vr idx
 rw[b.ae (hw idx),b.βe (hw idx)] at gg
 have cond:0<v4 i x (p.FF (w idx))->v4 i x y.A<=v4 i x y.β:=by
  intro ff
  have ord:=ready x outside ff
  rw[b.ae (hw idx),b.βe (hw idx)] at ord
  exact ord
 have hh:=y.uCYj i x nt nm (p.fn g _ y.hz) (le_of_eq gg.symm) cond
 have cost (j d w e a u:ℤ) (m:4*d+2*j<=2*e+4*u+4*a) (ha:a<=w)
  (hn:0<=u) (he:0<=e) (lo:e-1<=4*u) (even:j%2=0):
  2*j+4*d<=4*w+16*u:=by
  by_cases hu:u=0<;>omega
 have ep:=vnn i x y.E
 have ub:0<=u idx:=by rw[gg];exact le_min (vnn ..) (vnn ..)
 have lo:v4 i x y.E-1<=4*u idx:=by
  have aa:=(y.uwi i x).1 y.an
  have bb:=(y.uwi i x).2 y.bn
  change u idx=min (v4 i x y.A) (v4 i x y.β) at gg
  omega
 have cc:=cost _ _ _ _ _ _ hh hf ub ep lo (y.zHQ i x)
 have l:=vnn i x r.l
 have bn:=vnn i x b.B
 clear*-tr cc l bn pay
 unfold y u at *
 omega
theorem four_zero {U:Finset K} (hU:U⊆b.W) (ready:∀z∈U,b.VL5 z)
 (w:Fin 4->K) (hw:∀j,w j∈U):(b.mat w b.u).det=0:=by
 have ww:=fun j=>hU (hw j)
 rw[b.shear w ww]
 by_contra dn
 let roots:=fun j:Fin 4=>
  let y:=b.row _ (ww j)
  let T:=loc (Twin.ueZ y.D)
  ((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪ (T.map i).roots.toFinset
 let G:=Finset.univ.biUnion roots
 let gap:Fin 4->ℤ:=fun j=>((b.β (w j)).natDegree:ℤ)-∑x∈G,b.u5l x (w j)
 obtain ⟨idx,_,big⟩:=Finset.exists_max_image Finset.univ gap Finset.univ_nonempty
 let z:=w idx
 have hz:z∈b.W:=ww idx
 let y:=b.row z hz
 let T:=loc (Twin.ueZ y.D)
 have subset:((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪
  (T.map i).roots.toFinset⊆G:=by
  change roots idx⊆G
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨idx,Finset.mem_univ _,ha⟩
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.uC7U w ww idx dn x (ready _ (hw idx)))
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at fr
 have jj:=vFull i y.J G (Finset.subset_union_left.trans (Finset.subset_union_left.trans subset))
 have dd:=vFull i y.Δ G (Finset.subset_union_right.trans (Finset.subset_union_left.trans subset))
 have tr:=vFull i T G (Finset.subset_union_right.trans subset)
 unfold T at tr
 rw[Twin.urk] at tr
 have vg:=vSum i (b.mat w b.A).det G
 have vb:=vSum i b.B G
 have vl:=vSum i r.l G
 have vw:=vSum i (p.BB z) G
 have localbd:=b.jvD hz
 let L:ℕ:=(b.κ+y.E.natDegree+3-r.l.natDegree)/4
 have bu:4*L+r.l.natDegree<=b.κ+y.E.natDegree+3:=by unfold L y;omega
 have pay:=Cut60.uCMC (b.meas z hz) (by exact_mod_cast localbd) L (by unfold y at bu;exact_mod_cast bu)
 let a:Fin 4->ℕ:=fun j=>(b.β (w j)).natDegree
 let c:Fin 4->ℕ:=fun k=>if k.val<2 then L-(b.β z).natDegree else 0
 have dg:=uBkh (b.mat w b.u) a c (by
  intro j k
  have ub:(b.u (w j)).natDegree<=a j+(L-(b.β z).natDegree):=by
   have e:=b.qlR hz (ww j)
   clear*-e
   unfold a L y;omega
  have e0:(C ((w j)^q)).natDegree=0:=natDegree_C _
  fin_cases k<;>simp[mat,c,-map_pow]
  ·exact ub
  ·exact natDegree_mul_le.trans (by rw[e0,zero_add];exact ub)
  ·exact le_rfl
  ·exact natDegree_mul_le.trans (by rw[e0,zero_add]))
 have cost:(∑k,c k)=2*(L-(b.β z).natDegree):=by rw[Fin.sum_univ_four];norm_num[c];omega
 rw[b.shear w ww,cost] at dg
 have gc:(∑j,gap j)<=4*gap idx:=by
  have tmp:=Finset.sum_le_sum (s:=Finset.univ) big
  simpa using tmp
 have net:(∑j,gap j)=(↑(∑j,a j):ℤ)-∑x∈G,∑j,b.u5l x (w j):=by
  unfold gap a
  rw[Finset.sum_sub_distrib,Finset.sum_comm (s:=Finset.univ) (t:=G)]
  push_cast
  rfl
 rw[net] at gc
 change _<=4*(((b.β z).natDegree:ℤ)-∑x∈G,b.u5l x z) at gc
 have le:(b.β z).natDegree<=L:=by unfold L y;omega
 clear * - fr jj dd tr vg vb vl vw pay dg gc le
 unfold y z at *
 omega
theorem detAtTriple (x:F) (A:Matrix (Fin 4) (Fin 4) K[X])
 (t Qcap:K[X]) (tn:t≠0) (an:A.det≠0) (eq:A.det=t^2*Qcap)
 (ord:∀r k,At4 i x (A r k) (if k.val<2 then 1 else 2))
 (c:Fin 4->K[X])
 (due:∀r,At4 i x (A r ⬝ᵥ c) (2*v4 i x t+2))
 (unit:0<v4 i x t->∃j:Fin 4,2≤j.val/\c j≠0/\v4 i x (c j)=0):
 6<=v4 i x Qcap:=by
 have zn:Qcap≠0:=by intro h;rw[eq,h,mul_zero] at an;contradiction
 have ad:=congrArg (v4 i x) eq
 rw[vmul i x (pow_ne_zero _ tn) zn,vpow i x tn] at ad
 norm_num only[Nat.cast_ofNat] at ad
 let d:Fin 4->ℤ:=fun j=>if j.val<2 then 1 else 2
 have sd:(∑j,d j)=6:=by decide +kernel
 by_cases pt:0<v4 i x t
 case neg=>
  have h:=VF0 (i:=i) x A (fun _=>0) d (by simpa only[zero_add] using ord) an
  simp only [Finset.sum_const_zero,zero_add,sd] at h
  clear * - pt h ad;omega
 obtain ⟨j,hj,nj,vj⟩:=unit pt
 let B:=A.updateCol j (A *ᵥ c)
 have de:B.det=c j*A.det:=uBgI A j c
 have bn:B.det≠0:=de.symm ▸ mul_ne_zero nj an
 let d':Fin 4->ℤ:=fun k=>d k+(if k=j then 2*v4 i x t else 0)
 have sd':(∑k,d' k)=6+2*v4 i x t:=by simp[d',Finset.sum_add_distrib,sd]
 have q:=VF0 (i:=i) x B (fun _=>0) d' (by
  intro r k
  rw[zero_add]
  by_cases hk:k=j
  ·subst k
   rw[show d' j=2*v4 i x t+2 by simp[d',d,not_lt.mpr hj,add_comm] <;> clear * - hj <;> omega]
   simpa only[B,updateCol_self,Matrix.mulVec] using due r
  unfold B d'
  rw[updateCol_ne hk,if_neg hk,add_zero]
  exact ord r k) bn
 rw[de,vmul i x nj an,vj,sd',Finset.sum_const_zero] at q
 clear * - q ad;omega
theorem unitColumn (x:F) (h₀ h₁ u b t:K[X]) (bn:b≠0) (bu:v4 i x b=0)
 (positive:0<v4 i x t) (tn:t≠0) (jet:t^2∣(h₀+u*h₁+b)^4):
 (h₀^2≠0/\v4 i x (h₀^2)=0)\/(h₁^2≠0/\v4 i x (h₁^2)=0):=by
 have root:((t.map i).eval x)=0:=(vroot i x tn).mp positive
 have unit:((b.map i).eval x)≠0:=by intro h;have:=(vroot i x bn).mpr h;clear * - bu this;omega
 obtain ⟨g,eg⟩:=jet
 let φ:K[X]→+*F:=(evalRingHom x).comp (mapRingHom i)
 have ht:φ t=0:=root
 have hv:=congrArg φ eg
 simp only [map_mul,map_pow,map_add,ht,zero_pow (by decide:2≠0),zero_mul] at hv
 have hb:φ b≠0:=unit
 have aux (p:K[X]) (ne:φ p≠0):p^2≠0/\v4 i x (p^2)=0:=by
  have pn:p≠0:=by intro h;rw[h,map_zero] at ne;contradiction
  exact ⟨pow_ne_zero _ pn,by rw[vpow i x pn,vunit i x (p:=p) ne,mul_zero]⟩
 by_cases h:φ h₀=0
 ·refine Or.inr (aux _ ?_)
  intro h'
  simp [h,h',hb] at hv
 exact Or.inl (aux _ h)
theorem qrL {z:K} (y:wg0 g p z) (x:F)
 (pos:0<v4 i x (loc (Twin.ueZ y.D))) (thin:v4 i x (f.a z)=1)
 (T:K[X]) (ht:f.a z*s.vz z+f.b z*(g.hz z)^2=g.t^2*T):At4 i x T 2:=by
 have fit:f.c z+f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2=f.H^3*T:=by
  have eq:=(s.eq_row z y.hz).1
  rw[s.u_part,s.v_part] at eq
  rw[<-g.zEE,<-g.dn] at ht
  unfold vz uz zc47 at ht
  rw[<-pow_mul] at ht
  apply mul_left_cancel₀ s.dn
  unfold msg
  linear_combination -eq+f.H^3*ht+
   s.D*(f.a z*(f.Y0+C (z^q)*f.Y1)^4+f.H*f.b z*(f.Y0+C (z^q)*f.Y1)^2)*CharTwo.two_eq_zero (R:=K[X])
 have hh:v4 i x f.H=1:=by
  have l:=Twin.xvU i x pos
  rw[<-y.lh] at l
  have h:=congrArg (v4 i x) r.hl
  rw[vmul i x f.hn (wg0.low (r:=r))] at h
  have:=Twin.ukH i x pos
  clear * - l h this;omega
 obtain ⟨j,hj,hx⟩:=vloc i x pos
 obtain ⟨_,cost,bv,_⟩:=y.w.uD0e i x j hx (Finset.mem_filter.mp hj).2
 rw[<-y.a,<-y.b,<-y.q0] at cost
 rw[<-y.b] at bv
 let siteDiff:=f.msg z+C (y.D.y j)
 have eq:f.H^3*T=f.a z*siteDiff^4+f.H*f.b z*siteDiff^2+
  (f.a z*C (y.D.y j)^4+f.H*f.b z*C (y.D.y j)^2+f.c z):=by
  rw[<-fit]
  unfold siteDiff
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  linear_combination -(f.a z*C (y.D.y j)^4+f.H*f.b z*C (y.D.y j)^2)*CharTwo.two_eq_zero (R:=K[X])
 have high:At4 i x (f.H^3*T) 3:=((a4 i x f.H).pow 3).mul (a40 i x T) |>.weaken (by norm_num;clear * - hh;omega)
 have mid:At4 i x (f.H*f.b z) 3:=fun _=>bv
 have wz:At4 i x siteDiff 1:=by
  intro zn
  have lead:At4 i x (f.a z*siteDiff^4) 3:=by
   rw[show f.a z*siteDiff^4=f.H^3*T+f.H*f.b z*siteDiff^2+
    (f.a z*C (y.D.y j)^4+f.H*f.b z*C (y.D.y j)^2+f.c z) by
     rw[eq];linear_combination -(f.H*f.b z*siteDiff^2+(f.a z*C (y.D.y j)^4+f.H*f.b z*C (y.D.y j)^2+f.c z))*CharTwo.two_eq_zero (R:=K[X])]
   exact (high.add ((mid.mul (a40 i x _)).weaken (by decide))).add (cost.weaken (by decide))
  have v:=lead (mul_ne_zero (f.an _ y.hz) (pow_ne_zero _ zn))
  rw[vmul i x (f.an _ y.hz) (pow_ne_zero _ zn),vpow i x zn] at v
  norm_num at v
  clear * - thin v;omega
 have due:At4 i x (f.H^3*T) 5:=by
  rw[eq]
  exact ((((a4 i x (f.a z)).mul (wz.pow 4)).weaken (by norm_num;clear * - thin;omega)).add
   ((mid.mul (wz.pow 2)).weaken (by norm_num))).add cost
 intro n
 have v:=due (mul_ne_zero (pow_ne_zero _ f.hn) n)
 rw[vmul i x (pow_ne_zero _ f.hn) n,vpow i x f.hn] at v
 norm_num at v
 clear * - hh v;omega
theorem coreTwo (x:F) (a:K[X]) (an:a≠0) (two:2<=v4 i x a):
 2<=v4 i x (Twin.core47 a):=by
 have der:At4 i x a.derivative 2:=by
  intro dn
  have v:=(a4 i x a).deriv dn
  obtain ⟨p,hp⟩:=(uiP _).mp (ukK a)
  have pn:p≠0:=by intro he;rw[hp,he,zero_pow (by decide:2≠0)] at dn;contradiction
  rw[hp,vpow i x pn] at v ⊢
  norm_num only [Nat.cast_ofNat] at v ⊢
  clear * - two v
  omega
 have h:At4 i x (Twin.core47 a) 2:=by
  obtain ⟨u,v,e⟩:=wg0.uArN a
  rw[e]
  exact (((a4 i x a).mul (a40 i x u)).weaken (by clear * - two;omega)).add
   ((der.mul (a40 i x v)).weaken (by decide))
 exact h (wg0.cgne an)
theorem tripleQuotient {z:K} (hz:z∈b.W) (A:Matrix (Fin 4) (Fin 4) K[X])
 (an:A.det≠0) (full:∀j,∃w∈b.W,A j=f.row w) {Q:K[X]} (eq:A.det=g.t^2*Q)
 (x:F) (ht:0<v4 i x b.T) (pos:0<v4 i x (loc (Twin.ueZ (b.row z hz).D))):
 6<=v4 i x Q\/1<=v4 i x (p.BB z)\/2<=v4 i x (Twin.core47 (f.a z)):=by
 by_cases pay:1<=v4 i x (p.BB z)
 ·exact .inr (.inl pay)
 by_cases two:2<=v4 i x (f.a z)
 ·exact .inr (.inr (coreTwo x _ (f.an z (b.sub hz)) two))
 left
 let y:=b.row z hz
 have az:=(y.w.u9E i x pos).1
 rw[<-y.a] at az
 have thin:v4 i x (f.a z)=1:=by clear * - az two;omega
 have common (w:K) (hw:w∈b.W):0<v4 i x (loc (Twin.ueZ (b.row w hw).D)):=by
  unfold Twin.ueZ
  rw[b.orders _ hw _ hz]
  exact pos
 let c:Fin 4->K[X]:=![s.v 0,s.v 1,(g.h 0)^2,(g.h 1)^2]
 refine detAtTriple x A g.t Q g.tn an eq ?_ c ?_ ?_
 ·intro j k
  obtain ⟨w,hw,hrow⟩:=full j
  have aw:v4 i x (f.a w)=1:=(b.sameA _ hw _ hz x ht).trans thin
  have bw:=(b.u9A hw x ht (common w hw)).1
  have a:At4 i x (f.a w) 1:=fun _=>aw.ge
  have b':At4 i x (f.b w) 2:=fun _=>bw
  rw[hrow]
  fin_cases k
  ·exact a
  ·exact ((a40 i x (C (w^q)^4)).mul a).weaken (by decide)
  ·exact b'
  ·exact ((a40 i x (C (w^q)^2)).mul b').weaken (by decide)
 ·intro j
  obtain ⟨w,hw,hrow⟩:=full j
  have aw:v4 i x (f.a w)=1:=(b.sameA _ hw _ hz x ht).trans thin
  have rel:=s.vz_dvd w (b.sub hw)
  rw[g.dn,g.zEE] at rel
  obtain ⟨T,eqT⟩:=rel
  have paid:=qrL (b.row w hw) x (common w hw) aw T eqT
  have roweq:A j ⬝ᵥ c=g.t^2*T:=by
   rw[hrow,<-eqT]
   simp [c,ubr.row,dotProduct,Fin.sum_univ_four,vz,zc47,Square.hz,part,-map_pow]
   rw[add_pow_char _ _ 2]
   ring
  rw[roweq]
  exact (((a4 i x g.t).pow 2).mul paid).weaken (by norm_num)
 ·intro pt
  have md:IsUnit Ndom.derivative:=by
   rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
  have ae:(C y.w.γ)^2*f.a z*y.E=y.A^4+Ndom*y.β^4:=by
   rw[<-map_pow,y.w.mg,<-y.w.md,y.aeq]
  have rel:=s.vz_dvd z y.hz
  rw[g.dn,g.zEE] at rel
  have jet:=(uCTa _ _ _ _ _ _ _ _ _ _ _ _ _ _ md ae y.mm (p.jet g z) rel).1
  have bz:v4 i x (p.BB z)=0:=by have nn:=vnn i x (p.BB z);clear * - nn pay;omega
  rcases unitColumn x (g.h 0) (g.h 1) (C (z^q)) _ _ y.bb bz pt g.tn jet with a|a
  ·exact ⟨2,by decide,a⟩
  ·exact ⟨3,by decide,a⟩
theorem jjm {z:K} (hz:z∈b.W) (A:Matrix (Fin 4) (Fin 4) K[X])
 (full:∀i,∃w∈b.W,A i=f.row w) {Q:K[X]} (bn:Q≠0) (eq:A.det=g.t^2*Q):
 let y:=b.row z hz
 let δ:ℤ:=(b.κ:ℤ)-(f.b z).natDegree
 2*((g.t.natDegree:ℤ)+r.l.natDegree)+Q.natDegree+2*δ<=4*b.κ/\
 4*((b.β z).natDegree:ℤ)+r.l.natDegree+over47 y.σ<=b.κ+y.E.natDegree+δ/\0<=δ:=by
 intro y δ
 let W:Fin 4->ℕ:=fun j=>if j.val<2 then b.κ-r.l.natDegree else (f.b z).natDegree
 have bounds (i j:Fin 4):(A i j).natDegree<=W j:=by
  obtain ⟨w,hw,hw'⟩:=full i
  rw[hw']
  have aa:=(degABC (b.row w hw).D).1
  rw[<-(b.row w hw).a] at aa
  have st:=b.sameκ w hw
  have ad:(f.a w).natDegree<=b.κ-r.l.natDegree:=by omega
  have bd:=(b.stable68 w hw z hz).1.le
  have aux (n:ℕ) {p:K[X]}:(C ((w)^q)^n*p).natDegree<=p.natDegree:=by
   apply natDegree_mul_le.trans
   rw[<-map_pow,natDegree_C,zero_add]
  fin_cases j
  ·exact ad
  ·exact (aux 4).trans ad
  ·exact bd
  ·exact (aux 2).trans bd
 have cap:=det_degree A W bounds
 rw[eq,natDegree_mul (pow_ne_zero _ g.tn) bn,natDegree_pow,Fin.sum_univ_four] at cap
 norm_num[W] at cap
 have st:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have qb:=y.qbound b.k
 have deg:=congrArg natDegree y.mm
 rw[natDegree_pow,natDegree_mul (mul_ne_zero y.zpj (wg0.low (r:=r))) y.en,
  natDegree_mul y.zpj (wg0.low (r:=r))] at deg
 have mc:y.m.natDegree=y.c.n.natDegree:=by
  rw[wg0.m,natDegree_mul y.w.γn y.c.nn,natDegree_C,zero_add]
 have nb:=congrArg natDegree y.b
 rw[natDegree_mul f.hn y.zpj] at nb
 have hd:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn (wg0.low (r:=r)),udu] at hd
 have bd:=(degABC y.D).2.1
 norm_num[wY] at bd
 rw[b.βe hz]
 unfold δ y at *
 omega
theorem xwp (nf:¬(f.restrict b.sub).Dependent) (R:Six) (fit:b.xr1 R false):R.det=0:=by
 by_contra dn
 obtain ⟨A,an,row⟩:=(f.restrict b.sub).uABw nf
 have full:∀i,∃w∈b.W,A i=f.row w:=by
  intro i;obtain ⟨w,h,e⟩:=row i;exact ⟨w,h,e⟩
 obtain ⟨d,hd⟩:=b.det60 A full
 let Q:=b.B*d
 have eqQ:A.det=g.t^2*Q:=by rw[hd,mul_assoc]
 have bn:Q≠0:=right_ne_zero_of_mul (eqQ ▸ an)
 have div:b.B∣Q:=dvd_mul_right ..
 have divQ:s.D*Q∣A.det:=by rw[g.dn,eqQ]
 obtain ⟨tc,du,db⟩:=uBSy g p (T:=b.W) A an full divQ b.row b.κ b.sameκ
 rw[g.dn,natDegree_mul (pow_ne_zero _ g.tn) bn,natDegree_pow] at tc
 choose w hw hr using (show ∀j,∃z∈b.W,R j=pt (b.u z) (b.β z) (C (z^q)) from
  fun j=>fit j (.inr rfl))
 let L₀:=R.updateCol 0 fun j=>R j 0+b.k.m • R j 3
 let M:=L₀.updateCol 1 fun j=>L₀ j 1+b.k.m • L₀ j 4
 let L:=M.updateCol 2 fun j=>M j 2+b.k.m • M j 5
 have eq:L.det=R.det:=by
  have d0:L₀.det=R.det:=Matrix.det_updateCol_add_smul_self R (by decide:(0:Fin 6)≠3) _
  have d1:M.det=L₀.det:=Matrix.det_updateCol_add_smul_self L₀ (by decide:(1:Fin 6)≠4) b.k.m
  exact (Matrix.det_updateCol_add_smul_self M (by decide:(2:Fin 6)≠5) b.k.m).trans (d1.trans d0)
 have hl (j:Fin 6):L j=pt (b.A (w j)) (b.β (w j)) (C ((w j)^q)):=by
  funext k
  fin_cases k<;>simp[L,M,L₀,hr j,b.au (hw j),pt,-map_pow]<;>ring
 have ha:b.Shape L false:=fun j _=>⟨w j,hw j,hl j⟩
 have d0:L.det≠0:=eq.symm ▸ dn
 let u:F->Fin 6->ℤ:=fun x j=>if v4 i x b.T=0 then
  min (v4 i x (b.A (w j))) (v4 i x (b.β (w j))) else
  (v4 i x (b.row (w j) (hw j)).E-3*v4 i x (loc (Twin.ueZ (b.row (w j) (hw j)).D)))/4
 have paid (x:F) (nt:v4 i x b.T=0):(∑j,u x j)<=v4 i x L.det:=by
  have col:∀j k,At4 i x (L j k) ((if k.val<3 then (0:ℤ) else 0)+u x j):=by
   intro j k
   rw[hl]
   apply (pte x _ (a4 i x (b.A (w j))) (a4 i x (b.β (w j))) k).weaken
   simp only[u,nt,if_true,ite_self,zero_add]
   split<;>omega
  have h0:=FcP L x 0 0 (u x) col d0
  simpa using h0
 let roots:Fin 6->Finset F:=fun j=>
  let y:=b.row (w j) (hw j)
  let T:=loc (Twin.ueZ y.D)
  ((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪ (T.map i).roots.toFinset
 let G:=Finset.univ.biUnion roots
 let gap:Fin 6->ℤ:=fun j=>((b.β (w j)).natDegree:ℤ)-∑x∈G,u x j
 obtain ⟨idx,_,big⟩:=Finset.exists_max_image Finset.univ gap Finset.univ_nonempty
 let z:=w idx
 have hz:z∈b.W:=hw idx
 let y:=b.row z hz
 let T:=loc (Twin.ueZ y.D)
 have subset:((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪
  (T.map i).roots.toFinset⊆G:=by
  change roots idx⊆G
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨idx,Finset.mem_univ _,ha⟩
 have inside (x:F) (ht:0<v4 i x b.T):
  (∀a,∃w,∃hw:w∈b.W,L a=pt (b.A w) (b.β w) (C (w^q))/\
   u x a=(v4 i x (b.row w hw).E-3*v4 i x (loc (Twin.ueZ y.D)))/4)/\
  u x idx=(v4 i x y.E-3*v4 i x (loc (Twin.ueZ y.D)))/4:=by
  refine ⟨?_,if_neg (ne_of_gt ht)⟩
  intro a
  refine ⟨w a,hw a,hl a,?_⟩
  have same:Twin.ueZ (b.row (w a) (hw a)).D=Twin.ueZ y.D:=by
   unfold Twin.ueZ
   rw[show (b.row (w a) (hw a)).D.k=y.D.k from b.orders (w a) (hw a) z hz]
  unfold u
  rw[if_neg (ne_of_gt ht),same]
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.Vv2 hz ha idx (hl idx) d0 x
  (vdvd i x bn div) (b.tripleQuotient hz A an full eqQ x) (u x)
  (inside x)
  (fun nt=>⟨paid x nt,le_of_eq (if_pos nt).symm⟩))
 rw[eq] at fr
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at fr
 have jj:=vFull i y.J G (Finset.subset_union_left.trans (Finset.subset_union_left.trans subset))
 have dd:=vFull i y.Δ G (Finset.subset_union_right.trans (Finset.subset_union_left.trans subset))
 have tr:=vFull i T G (Finset.subset_union_right.trans subset)
 unfold T at tr
 rw[Twin.urk] at tr
 have vg:=vSum i R.det G
 have vb:=vSum i Q G
 have vl:=vSum i r.l G
 have vc:=vSum i (Twin.core47 (f.a z)) G
 have vw:=vSum i (p.BB z) G
 have localbd:=b.jvD hz
 let U:ℕ:=(b.κ+y.E.natDegree+3-r.l.natDegree)/4
 have bu:4*U+r.l.natDegree<=b.κ+y.E.natDegree+3:=by
  unfold U y
  omega
 have offsum:=vSum i (loc (off y.σ)) G
 have offset:2*(y.Δ.natDegree:ℤ)+over47 y.σ+4*y.D.n3+5+2*(loc (off y.σ)).natDegree<=2*(b.κ:ℤ):=by
  have sy:=y.w.cap.syz
  rw[<-y.dd2,natDegree_pow,<-y.lh] at sy
  have st:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
  clear*-sy st
  omega
 have ud:2*(g.nz z).natDegree+Q.natDegree+2*r.l.natDegree<=2097148+4*b.κ:=by
  have d:Q*(g.nz z)^2=part (fun i=>Q*s.U i) (C (z^q)^2):=by rw[<-g.xjD,part,part];ring
  have u:=part_deg du (z^q) 2
  by_cases h:g.nz z=0
  ·rw[h,natDegree_zero];clear * - tc;omega
  rw[<-d,natDegree_mul bn (pow_ne_zero _ h),natDegree_pow] at u
  clear * - u tc
  omega
 have lo:=y.big b.k ud
 rw[<-show b.β z=y.β from b.βe hz] at lo
 have wc:=p.FdE g Q b.κ bn db y
 obtain ⟨g1,g2,_⟩:=b.jjm hz A full bn eqQ
 have paid:=(b.meas z hz).six60 (B':=Q.natDegree)
  (by clear * - tc;omega) (by exact_mod_cast wc) (by unfold y at lo;exact_mod_cast lo)
  (b.u6S hz).1 (b.muRows hz).1 (b.sh41 hz) offset (by exact_mod_cast localbd)
  (by clear * - g1 g2;omega) U (by unfold y at bu;exact_mod_cast bu)
 let a:Fin 6->ℕ:=fun j=>(b.β (w j)).natDegree
 let c:Fin 6->ℕ:=fun k=>if k.val<3 then U-(b.β z).natDegree else 0
 have dg:=det_deg R a c (by
  intro j k
  rw[hr j]
  have ub:(b.u (w j)).natDegree<=a j+(U-(b.β z).natDegree):=by
   have e:=b.qlR hz (hw j)
   unfold a U y
   omega
  apply (ptd _ _ _ _ _ ub (le_refl _) (natDegree_C _) k).trans
  unfold c a
  split<;>omega)
 have cost:(∑k,c k)=3*(U-(b.β z).natDegree):=by
  simp only[Fin.sum_univ_succ]
  norm_num[c]
  omega
 rw[cost] at dg
 have gc:(∑j,gap j)<=6*gap idx:=by
  have tmp:=Finset.sum_le_sum (s:=Finset.univ) big
  simpa using tmp
 have net:(∑j,gap j)=(↑(∑j,a j):ℤ)-∑x∈G,∑j,u x j:=by
  unfold gap a
  rw[Finset.sum_sub_distrib,Finset.sum_comm (s:=Finset.univ) (t:=G)]
  push_cast
  rfl
 rw[net] at gc
 change _<=6*(((b.β z).natDegree:ℤ)-∑x∈G,u x idx) at gc
 have le:(b.β z).natDegree<=U:=by unfold U y;clear * - localbd;omega
 clear * - fr jj dd tr vg vb vl vc vw offsum paid dg gc le
 unfold y at *
 omega
end
end Batch
end
namespace Batch
variable (b:Batch g p i) {z:K}
theorem xPm (hq:q=1\/q=2) (H:K[X]) (hn:H≠0) (hd:H.natDegree<=5000000):
 ∃U⊆b.W,2400000000<=U.card/\∀z∈U,∀x:F,v4 i x b.T=0->0<v4 i x (p.FF z)->(H.map i).eval x≠0:=by
 have ff:ueG S 2 p.FF:=by
  apply ((ueG.const (S:=S) (p.A 0)).add ((ueG.scalar q).mul (ueG.const (p.A 1)))).mono
  omega
 have ne:b.W.Nonempty:=Finset.card_pos.mp (by have:=b.card;omega)
 obtain ⟨U,sub,sz,same⟩:=ueG.jPZ i ff b.sub ne (fun z hz=>p.fn g z (b.sub hz)) H
 have card:=b.card
 refine ⟨U,sub,by omega,?_⟩
 intro z hz x nt pos e
 have hx:x∈(H.map i).roots.toFinset:=Multiset.mem_toFinset.mpr ((mem_roots (mapN i hn)).mpr e)
 have ey:((p.FF b.y).map i).eval x=0:=by
  rw[ff.interpolate (sub.trans b.sub) (by omega) b.y b.hy,Polynomial.map_sum,eval_finsetSum]
  apply Finset.sum_eq_zero
  intro w hw
  have v:0<v4 i x (p.FF w):=by
   unfold v4 mult at pos ⊢;rw[<-same z hz w hw x hx];exact pos
  rw[Polynomial.map_mul,eval_mul,(vroot i x (p.fn g w (b.sub (sub hw)))).mp v,mul_zero]
 have ef:=p.fn g b.y b.hy
 have pv:=(vroot i x ef).mpr ey
 have g0:=vnn i x (Ndom*g.t)
 rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) ef] at nt
 omega
theorem W60 (hz:z∈b.W):
 let W:=max (p.B 0).natDegree (p.B 1).natDegree
 W<=1000000/\4*W+2097156+b.B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
 intro W
 have bd (j:Fin 2):4*(p.B j).natDegree+2097156+b.B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
  by_cases w:p.B j=0
  ·have e:=p.FdE g b.B b.κ b.bn b.vd (b.row z hz)
   rw[w,natDegree_zero];omega
  exact p.ViC g b.B b.κ b.bn b.vd j w
 have d0:=bd 0
 have d1:=bd 1
 have h:=b.cap
 have c:=(b.row z hz).acaps
 have q:=b.sameκ z hz
 unfold W;omega
theorem FCm (k:zyK):k.m.natDegree=524288:=by
 have d:=congrArg natDegree k.eq
 rw[udu] at d
 have b:=natDegree_add_le k.l (k.m^4)
 have u:=k.ln
 rw[natDegree_pow] at b
 have lt:k.l.natDegree<(k.m^4).natDegree:=by rw[natDegree_pow];omega
 rw[natDegree_add_eq_right_of_natDegree_lt lt,natDegree_pow] at d
 omega
end Batch
namespace uAoD
theorem out (a u e n c:ℤ) (au:4*u<=a+e) (cn:a<=c+1) (ev:c%2=0) (a0:0<=a)
 (nn:0<=n) (ne:e<=2*n) (e0:0<=e) (cu:0<=u) (lo:a+n<=e+1):32*(2*u-n)<=16*u+8*c:=by
 by_cases t:4<=n
 ·by_cases g:4<=a<;>omega
 interval_cases n<;>interval_cases e<;>omega
theorem ins (a b l y u e d r h:ℤ) (an:0<=a) (bn:0<=b) (ln:0<=l) (nn:0<=u)
 (hi:2*y+b+l<=a) (ee:(b+l+e)%2=0) (ue:4*u<=a+e) (de:d<=e) (dn:0<=d)
 (de0:(b+l+d)%2=0) (hn:0<=h) (hu:h<=1) (lh:l<=h) (rh:r<=h) (lr:0<r->l=0)
 (ter:r=0\/(r=1/\2<=b/\3<=d/\(d=3->3<=b))):
  16*y+16*(2*u-(e+h)/2)+48*r+8*l<=8*b+16*u+24*(2*(a/2)):=by
 rcases ter with s|⟨_,_,_,z⟩
 ·by_cases k:4<=a
  ·omega
  have ha:a=0\/a=1\/a=2\/a=3:=by omega
  rcases ha with rfl|rfl|rfl|rfl<;>by_cases m:b+l=0<;>by_cases p:l=0<;>omega
 have le:=lr (by omega)
 by_cases k:d=3
 ·have:=z k;omega
 by_cases p:b=2<;>omega
end uAoD
section
open uzy
namespace Batch
variable (b:Batch g p i)
theorem uBUy (hq:q=1\/q=2) (w:Fin 4->K) (hw:∀j,w j∈b.W) (nw:(b.mat w b.u).det≠0):
 ∃R:Six,b.xr1 R true/\∃v:Col,(R.updateRow 5 v).det≠0:=by
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0<(b.W\Finset.univ.image w).card by
  have c:=Finset.le_card_sdiff (t:=b.W) (s:=Finset.univ.image w)
  have d:(Finset.univ.image w).card<=4:=Finset.card_image_le.trans (by simp)
  have e:=b.card;omega)
 obtain ⟨hz,not⟩:=Finset.mem_sdiff.mp hz
 let a:Fin 6->K:=![w 0,w 1,w 2,w 3,z,z]
 have h4 (j:Fin 4):a (j4 j)=w j:=by fin_cases j<;>rfl
 have aw (j:Fin 6):a j∈b.W:=by fin_cases j<;>simp[a,hw,hz]
 let R:Six:=Matrix.of fun j=>if j=5 then Pi.single 5 1 else pt (b.u (a j)) (b.β (a j)) (C ((a j)^q))
 have row (j:Fin 6) (n:j≠5):R j=pt (b.u (a j)) (b.β (a j)) (C ((a j)^q)):=by
  change (if j=5 then _ else _)=_
  rw[if_neg n]
 refine ⟨R,fun j hj=>⟨a j,aw j,row j (hj.resolve_right (by decide))⟩,?_⟩
 apply uzy.rank R (by rfl) _ (fun j=>C ((a j)^q))
 ·intro j
  rw[h4]
  exact (Mob47.wom hq (show w j≠z by intro e;exact not (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩))).ne_zero
 ·intro j ne k
  rw[row j ne]
  fin_cases k<;>norm_num[k4,pt,-map_pow]<;>ring
 ·rw[row 4 (by decide)]
  exact b.βn hz
 rw[show R.submatrix j4 k4=b.mat w b.u by
  ext j k:1
  rw[Matrix.submatrix_apply,row _ (by fin_cases j<;>decide),h4]
  fin_cases k<;>rfl]
 exact nw
theorem js60 (R:Six) (good:b.xr1 R true) (v:Col):b.xr1 (R.updateRow 5 v) true:=by
 intro j hj
 rw[Matrix.updateRow_ne (hj.resolve_right (by decide))]
 exact good _ hj
theorem xOe (nf:¬(f.restrict b.sub).Dependent) (R:Six) (good:b.xr1 R true) (z:K) (hz:z∈b.W):
 (R.updateRow 5 (pt (b.u z) (b.β z) (C (z^q)))).det=0:=by
 apply b.xwp nf
 intro j _
 by_cases n:j=5
 ·subst j;exact ⟨z,hz,Matrix.updateRow_self ..⟩
 rw[Matrix.updateRow_ne n]
 exact good j (.inl n)
end Batch
end
namespace uzy
def P (L:Col) (a b:K[X]):K[X]:=b^2*L 0+a*b*L 1+a^2*L 2
def Q (L:Col) (a b:K[X]):K[X]:=b^2*L 3+a*b*L 4+a^2*L 5
def pv (a b:K[X]):Col:=![b^2,a*b,a^2,0,0,0]
def qv (a b:K[X]):Col:=![0,0,0,b^2,a*b,a^2]
def cof (R:Six):Col:=R.transpose.adjugate 5
theorem update (R:Six) (v:Col):(R.updateRow 5 v).det=cof R ⬝ᵥ v:=by
 rw[<-cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
theorem peq (R:Six) (a b:K[X]):(R.updateRow 5 (pv a b)).det=P (cof R) a b:=by
 rw[update];simp[dotProduct,Fin.sum_univ_succ,pv,P];ring
theorem qeq (R:Six) (a b:K[X]):(R.updateRow 5 (qv a b)).det=Q (cof R) a b:=by
 rw[update];simp[dotProduct,Fin.sum_univ_succ,qv,Q];ring
theorem FrR (L:Col) (u β t:K[X]):
 L ⬝ᵥ pt u β t=0↔u*P L t 1=β*Q L t 1:=by
 rw[show L ⬝ᵥ pt u β t=u*P L t 1+β*Q L t 1 by
  simp[dotProduct,Fin.sum_univ_succ,pt,P,Q];ring]
 exact CharTwo.add_eq_zero
def jLS (L:Col) (a b:K[X]):Fin 4->K[X]:=
 ![b*L 1+a*L 2,b*L 2,b*L 4+a*L 5,b*L 5]
theorem Vpv (L:Col) (a b u β t:K[X])
 (n:a+t*b≠0) (e:u*P L t 1=β*Q L t 1)
 (p:P L a b=0) (q:Q L a b=0):
 (![u,t*u,β,t*β]:Fin 4->K[X]) ⬝ᵥ jLS L a b=0:=by
 apply mul_left_cancel₀ n
 rw[mul_zero]
 simp[jLS,dotProduct,Fin.sum_univ_succ,-mul_eq_zero]
 unfold P Q at *
 linear_combination b^2*e-u*p+β*q+
  (u*(a*b*L 1+a^2*L 2+t*a*b*L 2)+β*(b^2*t*L 4+b^2*t^2*L 5+a*b*t*L 5))*CharTwo.two_eq_zero (R:=K[X])
theorem qEQ (L:Col) (a b:K[X]) (n:b≠0) (p:P L a b=0) (q:Q L a b=0)
 (e:jLS L a b=0):L=0:=by
 have d2:L 2=0:=(mul_eq_zero.mp (congrFun e 1:b*L 2=0)).resolve_left n
 have d5:L 5=0:=(mul_eq_zero.mp (congrFun e 3:b*L 5=0)).resolve_left n
 have d1:L 1=0:=(mul_eq_zero.mp (show b*L 1=0 by simpa [jLS,d2] using congrFun e 0)).resolve_left n
 have d4:L 4=0:=(mul_eq_zero.mp (show b*L 4=0 by simpa [jLS,d5] using congrFun e 2)).resolve_left n
 simp[P,Q,d1,d2,d4,d5,n] at p q
 funext j;fin_cases j<;>simp[d1,d2,d4,d5,p,q]
end uzy
end Square
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitAbRel60
section UnitAbPencil60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 585000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} {s:f.udK}
namespace Square
open ucb
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K→+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
open uzy
namespace Batch
variable (b:Batch g p i)
theorem uBFI (a d:K[X]) (j:Fin 6):
 (pv a d j).natDegree<=2*max a.natDegree d.natDegree/\
 (qv a d j).natDegree<=2*max a.natDegree d.natDegree:=by
 have a0:(a*d).natDegree<=a.natDegree+d.natDegree:=natDegree_mul_le
 fin_cases j<;>simp[pv,qv,natDegree_pow]<;>omega
theorem uBOA (R:Six) (good:b.xr1 R true):
 let L:=cof R
 let P0:=P L (p.B 0) (p.B 1)
 let Q0:=Q L (p.B 0) (p.B 1)
 let H:=Q0+b.k.m*P0
 H.natDegree<=5000000/\(H=0->P0=0/\Q0=0):=by
 intro L P0 Q0 H
 obtain ⟨z,hz,β⟩:=Finset.exists_max_image b.W (fun z=>(b.β z).natDegree)
  (Finset.card_pos.mp (by have:=b.card;omega))
 let W:=max (p.B 0).natDegree (p.B 1).natDegree
 obtain ⟨wd,wu⟩:=b.W60 hz
 have da:=b.xSr _ (b.js60 R good (pv (p.B 0) (p.B 1))) hz β W
  (fun k=>by rw[Matrix.updateRow_self];exact (uBFI (p.B 0) (p.B 1) k).1)
 have db:=b.xSr _ (b.js60 R good (qv (p.B 0) (p.B 1))) hz β W
  (fun k=>by rw[Matrix.updateRow_self];exact (uBFI (p.B 0) (p.B 1) k).2)
 rw[peq] at da;rw[qeq] at db
 change P0.natDegree<=_ at da
 change Q0.natDegree<=_ at db
 change W<=_ at wd
 have kd:=FCm b.k
 constructor
 ·have βd:=b.βdg hz
  have ud:b.znr hz<=128982:=min_le_left _ _
  apply (natDegree_add_le Q0 (b.k.m*P0)).trans
  have ma:(b.k.m*P0).natDegree<=b.k.m.natDegree+P0.natDegree:=natDegree_mul_le
  omega
 intro v
 have eq:Q0=b.k.m*P0:=CharTwo.add_eq_zero.mp v
 by_cases az:P0=0
 ·simp[eq,az]
 have kn:b.k.m≠0:=by intro e;rw[e,natDegree_zero] at kd;omega
 have nz:(R.updateRow 5 (pv (p.B 0) (p.B 1))).det≠0:=by rw[peq];exact az
 have h:=b.xIY _ (b.js60 R good (pv (p.B 0) (p.B 1))) nz hz (W:=W) wu
 rw[peq] at h
 change _<524288+P0.natDegree at h
 rw[eq,natDegree_mul kn az,kd] at db
 omega
theorem any60 (nf:¬(f.restrict b.sub).Dependent) (R:Six) (good:b.xr1 R true) (w:Fin 4->K) (hw:∀j,w j∈b.W) (nw:(b.mat w b.u).det≠0)
 (n:p.B 1≠0) {v:Col} (nz:(R.updateRow 5 v).det≠0):
 Q (cof R) (p.B 0) (p.B 1)+b.k.m*uzy.P (cof R) (p.B 0) (p.B 1)≠0:=by
 intro e
 obtain ⟨a,c⟩:=(b.uBOA R good).2 e
 have d:=qEQ (cof R) (p.B 0) (p.B 1) n a c (inj4 (b.mat w b.u) nw (jLS (cof R) (p.B 0) (p.B 1)) (by
  funext j
  have h:=b.xOe nf R good (w j) (hw j)
  rw[update,FrR] at h
  exact Vpv (cof R) (p.B 0) (p.B 1) (b.u (w j)) (b.β (w j)) (C ((w j)^q)) (b.row _ (hw j)).bb h a c))
 apply nz;rw[update,d,zero_dotProduct]
end Batch
end Square
end udK
end
end ubr
end
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} {s:f.udK}
namespace Square
open ucb
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K→+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
open uzy
namespace Batch
variable (b:Batch g p i)
section
theorem xNe {z:K} (hz:z∈b.W) (x:F) (ht:v4 i x b.T=0) (ff:0<v4 i x (p.FF z)):
 ((p.BB z).map i).eval x=0:=(vroot i x (b.row z hz).bb).mp
  (lt_of_lt_of_le ff (b.u7I hz x ht).2.2.2)
theorem FQH {z:K} (hz:z∈b.W) (L:Col)
 (eq:b.u z*P L (C (z^q)) 1=b.β z*Q L (C (z^q)) 1)
 (ok:∀x:F,v4 i x b.T=0->0<v4 i x (p.FF z)->
  ((Q L (p.B 0) (p.B 1)+b.k.m*P L (p.B 0) (p.B 1)).map i).eval x≠0):
 b.VL5 z:=by
 intro x ht ff
 let φ:K[X]→+*F:=(evalRingHom x).comp (mapRingHom i)
 let t:=C (z^q)
 let D:=Q L t 1+b.k.m*P L t 1
 have b0:φ (p.B 0+t*p.B 1)=0:=b.xNe hz x ht ff
 rw[map_add,map_mul,CharTwo.add_eq_zero] at b0
 have e:φ (Q L (p.B 0) (p.B 1)+b.k.m*P L (p.B 0) (p.B 1))=φ (p.B 1)^2*φ D:=by
  simp only[D,Q,uzy.P,map_add,map_mul,map_pow,map_one,b0]
  ring
 have u:φ D≠0:=by
  intro h;apply ok x ht ff
  exact e.trans (by rw[h,mul_zero])
 have dn:D≠0:=by intro h;rw[h,map_zero] at u;contradiction
 have uv:=vunit i x (p:=D) u
 have dv:b.A z∣b.β z*D:=by
  refine ⟨P L t 1,?_⟩
  rw[b.au hz,add_mul,show b.u z*P L t 1=b.β z*Q L t 1 from eq]
  unfold D;ring
 have h:=vdvd i x (mul_ne_zero (b.βn hz) dn) dv
 rw[vmul i x (b.βn hz) dn,uv,add_zero] at h
 exact h
end
section
theorem uBdc (nf:¬(f.restrict b.sub).Dependent) (hq:q=1\/q=2):
 ∃U⊆b.W,2400000000<=U.card/\∀w:Fin 4->K,(∀j,w j∈U)->(b.mat w b.u).det=0:=by
 by_cases aa:∀w:Fin 4->K,(∀j,w j∈b.W)->(b.mat w b.u).det=0
 ·exact ⟨_,Finset.Subset.refl _,by have:=b.card;omega,aa⟩
 push Not at aa
 obtain ⟨w,hw,nw⟩:=aa
 suffices ∃U⊆b.W,2400000000<=U.card/\∀z∈U,b.VL5 z by
  obtain ⟨U,sub,card,red⟩:=this
  exact ⟨U,sub,card,b.four_zero sub red⟩
 by_cases n:p.B 1=0
 ·have hd:=(b.W60 (hw 0)).1
  have e (z:K):p.BB z=p.B 0:=by simp[Parts.BB,part,n]
  have hn:=(b.row _ (hw 0)).bb
  rw[e] at hn
  obtain ⟨U,sub,sz,a⟩:=b.xPm hq _ hn (by omega)
  refine ⟨U,sub,sz,fun z hz x ht ff=>?_⟩
  have h:=b.xNe (sub hz) x ht ff
  rw[e] at h;exact (a z hz x ht ff h).elim
 obtain ⟨R,su,v,dv⟩:=b.uBUy hq w hw nw
 have hn:=b.any60 nf R su w hw nw n dv
 obtain ⟨U,sub,sz,a⟩:=b.xPm hq _ hn (b.uBOA R su).1
 refine ⟨U,sub,sz,fun z hz=>b.FQH (sub hz) (cof R) ?_ (a z hz)⟩
 have t:=b.xOe nf R su z (sub hz)
 rw[update,FrR] at t
 exact t
theorem pencil (nf:¬(f.restrict b.sub).Dependent) (hq:q=1\/q=2):Nonempty (Pen b):=by
 have gd (z:K) (hz:z∈b.W) (e:K[X]) (da:e∣b.u z) (db:e∣b.β z):e.natDegree<=58775:=by
  rw[b.ue hz] at da
  rw[b.βe hz] at db
  exact ((b.row z hz).ldiv _ _ da db).1
 obtain ⟨U,su,card,d0⟩:=b.uBdc nf hq
 obtain ⟨V,sub,sz,a,d,c,e,L,eq,k,md⟩:=uCXj hq card b.u b.β (fun _ h=>b.βn (su h))
  (fun _ h=>b.udg (su h)) (fun _ h=>b.βdg (su h)) (fun z h=>gd z (su h)) d0
 let R:K->K[X]:=fun z=>(a+b.k.m*c)+C (z^q)*(d+b.k.m*e)
 have pr:ueG V (max 0 (q+0)) R:=
  (ueG.const _).add ((ueG.scalar q).mul (ueG.const _))
 have fact (z:K) (hz:z∈V):b.A z=L z*R z:=by
  rw[b.au (su (sub hz)),(eq z hz).2.1,(eq z hz).2.2]
  unfold R;ring
 have rn (z:K) (hz:z∈V):R z≠0:=by
  intro n
  have h:=fact z hz
  rw[n,mul_zero,b.ae (su (sub hz))] at h
  exact (b.row z (su (sub hz))).an h
 obtain ⟨P,ps,pc,pe⟩:=pr.jPZ i (Finset.Subset.refl V)
  (Finset.card_pos.mp (by omega)) rn Ndom
 rw[udu] at pc
 have bigP:2385000000<=P.card:=by rcases hq with h|h<;>rw[h] at pc<;>norm_num at pc<;>omega
 let M:=fun j=>(L j).natDegree
 obtain ⟨t,_,big⟩:∃t∈Finset.range 58776,40099<(P.filter fun j=>M j=t).card:=by
  by_contra! h
  have g:=Finset.sum_le_sum h
  rw[<-Finset.card_eq_sum_card_fiberwise (s:=P) (t:=Finset.range 58776) (f:=M)
   (fun {j} hj=>Finset.mem_range.mpr (by have:=(eq j (ps hj)).1;unfold M;omega)),
   Finset.sum_const,Finset.card_range,smul_eq_mul] at g
  omega
 let H:=P.filter fun j=>M j=t
 have hp:H⊆P:=Finset.filter_subset ..
 have hs:=hp.trans ps
 refine ⟨⟨H,hs.trans (sub.trans su),big,hq,a+b.k.m*c,d+b.k.m*e,c,e,L,fun z hz=>(eq z (hs hz)).1,
  fun z hz=>md z (hs hz),
  fun z hz w hw=>(Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm,?_,
  fun z hz=>(eq z (hs hz)).2.2,?_,?_⟩⟩
 ·exact fun z hz=>fact z (hs hz)
 ·rcases k with ⟨kd,ke⟩|ne
  ·left;simp[kd,ke]
  ·right
   intro h;apply ne
   linear_combination h-b.k.m*c*e*CharTwo.two_eq_zero (R:=K[X])
 ·intro z hz w hw x pos
  have xm:x∈(Ndom.map i).roots.toFinset:=Multiset.mem_toFinset.mpr
   ((mem_roots (mapN i ndomN)).mpr ((vroot i x ndomN).mp pos))
  exact congrArg (fun n:ℕ=>(n:ℤ)) (pe z (hp hz) w (hp hw) x xm)
end
end Batch
end Square
end udK
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitAbPencil60
end
section
section UnitMuEnd60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} {f:ubr S q}
noncomputable section
namespace udK
variable {s:f.udK}
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)
open ucb
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K→+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)
namespace Pen
variable {b:Batch g p i} (l:Pen b)
section
theorem ln {z:K} (h:z∈l.V):l.L z≠0:=by
 intro e
 apply b.βn (l.sub h)
 rw[l.ce z h,e,zero_mul]
def d (g:s.Square) (p:Parts (s:=s) r) (j:Fin 2):=g.h j+p.B j
def u0:=l.a0^2*p.A 0^2+Ndom*l.c0^2*(d g p 0)^2
def u1:=l.a0^2*p.A 1^2+l.a1^2*p.A 0^2+
 Ndom*(l.c0^2*(d g p 1)^2+l.c1^2*(d g p 0)^2)
def u2:=l.a1^2*p.A 1^2+Ndom*l.c1^2*(d g p 1)^2
theorem de (z:K):p.dd g z=d g p 0+C (z^q)*d g p 1:=by
 unfold Parts.dd d hz Parts.BB part;ring
theorem second (z:K) (h:z∈l.V):
 g.t^2∣l.u0*(l.L z)^2+l.u1*(C (z^q)^2*l.L z^2)+l.u2*(C (z^q)^4*l.L z^2)+
  (g.t*g.h 0)*b.m z+(g.t*g.h 1)*(C (z^q)*b.m z):=by
 have hz:=l.sub h
 have e:=(b.row _ hz).first.2
 rw[<-b.ae hz,<-b.βe hz,<-b.me hz,l.ae z h,l.ce z h,de] at e
 convert e using 1
 unfold u0 u1 u2 Parts.FF Square.hz part
 simp only[mul_pow,add_pow_char _ _ 2]
 ring
def μ (u v w a:Fin 4->K[X]):=
 (Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]).det
theorem Xk7 (M D H E R:K[X]) (x:F)
 (unit:IsUnit M.derivative) (eq:D^2+M*H^4=E*R):
 At4 i x D (v4 i x E/2)/\At4 i x (H^4) (v4 i x E-1)/\
  (v4 i x E%4=3\/1<=v4 i x M->At4 i x D ((v4 i x E+1)/2)):=by
 let n:=v4 i x E
 have z:At4 i x (E*R) n:=((a4 i x E).mul (a40 i x R)).weaken (by unfold n;omega)
 have e:=congrArg derivative eq
 rw[derivative_add,uc9,zero_add,derivative_mul,ufG,
  mul_zero,add_zero] at e
 have h:At4 i x (H^4) (n-1):=by
  obtain ⟨Q,hQ⟩:=(unit.dvd:M.derivative∣(1:K[X]))
  have eq:H^4=(E*R).derivative*Q:=by rw[<-e,mul_right_comm,<-hQ,one_mul]
  rw[eq]
  exact (z.deriv.mul (a40 i x _)).weaken (by omega)
 have d:At4 i x (D^2) (n-1):=by
  rw[show D^2=E*R+M*H^4 by rw[<-eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]]
  exact (z.weaken (by omega)).add (((a40 i x M).mul h).weaken (by omega))
 refine ⟨?_,h,?_⟩
 ·intro dn
  have v:=d (pow_ne_zero 2 dn)
  rw[vpow i x dn] at v
  unfold n at v
  omega
 intro extra dn
 have hg:At4 i x (M*H^4) n:=by
  rcases extra with e3|mn
  ·have four:At4 i x (H^4) n:=by
    intro nz
    have hn:H≠0:=by intro e;rw[e,zero_pow (by decide)] at nz;contradiction
    have v:=h nz
    rw[vpow i x hn] at v ⊢
    unfold n at *
    omega
   exact ((a40 i x M).mul four).weaken (by omega)
  exact ((a4 i x M).mul h).weaken (by omega)
 have dt:At4 i x (D^2) n:=by
  rw[show D^2=E*R+M*H^4 by rw[<-eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]]
  exact z.add hg
 have v:=dt (pow_ne_zero 2 dn)
 rw[vpow i x dn] at v
 unfold n at v
 omega
theorem uBEm {z:K} (hz:z∈b.W) (D H:K[X]) (x:F)
 (ed:(b.row z hz).A^2*p.FF z^2+Ndom*(b.row z hz).β^2*(p.dd g z)^2+
  (b.row z hz).m*g.hz z*g.t=g.t^2*D)
 (eh:(b.row z hz).A*p.dd g z+(b.row z hz).β*p.FF z=g.t*H):
 At4 i x D (v4 i x (b.row z hz).E/2)/\At4 i x (H^4) (v4 i x (b.row z hz).E-1)/\
  (v4 i x (b.row z hz).E%4=3\/1<=v4 i x Ndom->At4 i x D ((v4 i x (b.row z hz).E+1)/2)):=by
 let y:=b.row z hz
 have md:IsUnit Ndom.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have ae:(C y.w.γ)^2*f.a z*y.E=y.A^4+Ndom*y.β^4:=by
  rw[<-map_pow,y.w.mg,<-y.w.md,y.aeq]
 have row:=s.vz_dvd z y.hz
 rw[g.dn,g.zEE] at row
 obtain ⟨P,ep⟩:=row
 change y.A^2*p.FF z^2+Ndom*y.β^2*(p.dd g z)^2+C y.w.γ*y.c.n*g.hz z*g.t=g.t^2*D at ed
 change y.A*p.dd g z+y.β*p.FF z=g.t*H at eh
 apply Xk7 Ndom D H y.E ((C y.w.γ)^2*r.l*P) x md
 apply mul_left_cancel₀ (pow_ne_zero 4 g.tn)
 have w:=uAdt y.A y.β (p.FF z) (p.dd g z) Ndom (C y.w.γ) y.c.n (g.hz z) g.t
 rw[ed,eh,<-ae,<-p.jet g z,y.mm] at w
 linear_combination w+(C y.w.γ)^2*y.E*r.l*g.t^2*ep
theorem jBv {z:K} (h:z∈l.V) (D:K[X])
 (eq:l.u0*(l.L z)^2+l.u1*(C (z^q)^2*l.L z^2)+l.u2*(C (z^q)^4*l.L z^2)+
  (g.t*g.h 0)*b.m z+(g.t*g.h 1)*(C (z^q)*b.m z)=g.t^2*D) (x:F):
 At4 i x D (v4 i x (b.row z (l.sub h)).E/2)/\
 (v4 i x (b.row z (l.sub h)).E%4=3\/1<=v4 i x Ndom->At4 i x D ((v4 i x (b.row z (l.sub h)).E+1)/2)):=by
 have hz:=l.sub h
 let y:=b.row z hz
 obtain ⟨H,eh⟩:=y.first.1
 have ed:y.A^2*p.FF z^2+Ndom*y.β^2*(p.dd g z)^2+C y.w.γ*y.c.n*g.hz z*g.t=g.t^2*D:=by
  change _+y.m*g.hz z*g.t=_
  unfold y
  rw[<-b.ae hz,<-b.βe hz,<-b.me hz,l.ae z h,l.ce z h,de]
  convert eq using 1
  unfold u0 u1 u2 Parts.FF Square.hz part
  simp only[mul_pow,add_pow_char _ _ 2]
  ring
 have j:=uBEm hz D H x ed eh
 exact ⟨j.1,j.2.2⟩
theorem xHT (u v w a a':Fin 4->K[X]) (A B Cx E G t:K[X])
 (tn:t≠0)
 (e:∀j,t^2∣A*u j+B*v j+Cx*w j+(t*E)*a j+(t*G)*a' j):
 ∃h:Fin 4->K[X],(∀j,A*u j+B*v j+Cx*w j+(t*E)*a j+(t*G)*a' j=t^2*h j)/\
  μ u v w a*E+μ u v w a'*G=t*μ u v w h:=by
 choose h eq using e
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have mm (y:Fin 4->K[X]):(R.updateCol 0 y).det=μ u v w y:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 have q:A • (fun j=>R j 1)+B • (fun j=>R j 2)+Cx • (fun j=>R j 3)
  +(t*E) • a+(t*G) • a'=t^2 • h:=funext eq
 have q1:=congrArg (fun y=>(R.updateCol 0 y).det) q
 simp only[Matrix.det_updateCol_add,Matrix.det_updateCol_smul,
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(1:Fin 4)≠0),
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(2:Fin 4)≠0),
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(3:Fin 4)≠0),mul_zero,zero_add] at q1
 rw[mm a,mm a'] at q1
 refine ⟨h,eq,?_⟩
 rw[<-mm h]
 apply mul_left_cancel₀ tn
 linear_combination q1
theorem μlin (u v w a a':Fin 4->K[X]) (A B Cx E G t D:K[X])
 (tn:t≠0)
 (e:∀j,t*D∣A*u j+B*v j+Cx*w j+(t*E)*a j+(t*G)*a' j):
 D∣μ u v w a*E+μ u v w a'*G:=by
 choose h eq using e
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have mm (y:Fin 4->K[X]):(R.updateCol 0 y).det=μ u v w y:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 have q:A • (fun j=>R j 1)+B • (fun j=>R j 2)+Cx • (fun j=>R j 3)
  +(t*E) • a+(t*G) • a'=(t*D) • h:=funext eq
 have q1:=congrArg (fun y=>(R.updateCol 0 y).det) q
 simp only[Matrix.det_updateCol_add,Matrix.det_updateCol_smul,
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(1:Fin 4)≠0),
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(2:Fin 4)≠0),
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(3:Fin 4)≠0),mul_zero,zero_add] at q1
 rw[mm a,mm a'] at q1
 refine ⟨(R.updateCol 0 h).det,?_⟩
 apply mul_left_cancel₀ tn
 linear_combination q1
end
section
structure Orth (g:s.Square) (p:Parts (s:=s) r) (m n D:K[X]):Prop where
 hh:D∣m*g.h 0+n*g.h 1
 bb:m*p.B 0+n*p.B 1=0
 ff:m*p.A 0+n*p.A 1=0
def X0 (w:Fin 4->K) (j:Fin 4):=l.L (w j)^2
def X1 (w:Fin 4->K) (j:Fin 4):=C ((w j)^q)^2*l.L (w j)^2
def X2 (w:Fin 4->K) (j:Fin 4):=C ((w j)^q)^4*l.L (w j)^2
def P0 (w:Fin 4->K) (j:Fin 4):=b.m (w j)
def P1 (w:Fin 4->K) (j:Fin 4):=C ((w j)^q)*b.m (w j)
def m0 (w:Fin 4->K) (c:Fin 4->K[X]):=μ (l.X0 w) (l.X1 w) c (P0 (b:=b) w)
def m1 (w:Fin 4->K) (c:Fin 4->K[X]):=μ (l.X0 w) (l.X1 w) c (P1 (b:=b) w)
def mask:Fin 4->K[X]:=![0,0,0,1]
theorem minor (u v a:Fin 4->K[X]):
 μ u v mask a=
 a 0*(u 1*v 2-u 2*v 1)+a 1*(u 2*v 0-u 0*v 2)+a 2*(u 0*v 1-u 1*v 0):=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,mask j]
 change R.det=_
 rw[Matrix.det_succ_column R 3,Fin.sum_univ_four]
 have e0:R 0 3=0:=rfl
 have e1:R 1 3=0:=rfl
 have e2:R 2 3=0:=rfl
 have e3:R 3 3=1:=rfl
 rw[e0,e1,e2,e3]
 simp only[mul_zero,zero_mul,zero_add,mul_one]
 rw[Matrix.det_fin_three]
 change (-1:K[X])^(3+3:ℕ)*(a 0*u 1*v 2-a 0*v 1*u 2-u 0*a 1*v 2+u 0*v 1*a 2
  +v 0*a 1*u 2-v 0*u 1*a 2)=_
 ring
def weight (y z:K):=l.L y^2*l.L z^2*(C (z^q)^2-C (y^q)^2)
def Rz (z:K):=b.m z*p.BB z
end
end Pen
section
def cross (z y:K):=b.A z*b.β y-b.A y*b.β z
theorem u0B {z w:K} (hz:z∈b.W) (hw:w∈b.W):
 loc (Twin.ueZ (b.row z hz).D)∣b.A w/\loc (Twin.ueZ (b.row z hz).D)∣b.β w:=by
 constructor
 ·apply utX i (udS _)
  intro x _
  by_cases ht:0<v4 i x (loc (Twin.ueZ (b.row z hz).D))
  ·exact (Twin.ukH i x ht).2.le.trans (b.xBV hz hw x ht).2.1
  exact (le_of_not_gt ht).trans (vnn i x _)
 apply utX i (udS _)
 intro x _
 by_cases ht:0<v4 i x (loc (Twin.ueZ (b.row z hz).D))
 ·exact (Twin.ukH i x ht).2.le.trans (b.xBV hz hw x ht).2.2
 exact (le_of_not_gt ht).trans (vnn i x _)
theorem fd0 {z:K} (hz:z∈b.W):
 g.t*loc (Twin.ueZ (b.row z hz).D)∣b.A z*p.dd g z+b.β z*p.FF z:=by
 rw[b.ae hz,b.βe hz]
 obtain ⟨H,eH⟩:=(b.row z hz).first.1
 obtain ⟨D,eD⟩:=(b.row z hz).first.2
 rw[eH]
 apply mul_dvd_mul (dvd_refl _)
 apply utX i (udS _)
 intro x hn
 have r0:=(Pen.uBEm hz D H x eD eH).2.1 (pow_ne_zero 4 hn)
 rw[vpow i x hn] at r0
 have h1:=(b.uuz hz x).2
 have h2:=vnn i x H
 have h3:=vnode i x
 have h4:=(b.uuz hz x).1
 omega
namespace Pen
variable {b:Batch g p i} (l:Pen b)
theorem umD {z y:K} (hz:z∈l.V) (hy:y∈l.V):
 b.cross z y=(C (y^q)-C (z^q))*(l.L z*l.L y)*(l.a0*l.c1+l.a1*l.c0):=by
 rw[cross,l.ae z hz,l.ae y hy,l.ce y hy,l.ce z hz]
 rw[<-show l.a0*l.c1-l.a1*l.c0=l.a0*l.c1+l.a1*l.c0 by rw[sub_eq_add_neg,CharTwo.neg_eq]]
 ring
theorem cross_ne (hq:q=1\/q=2) (ok:l.a0*l.c1+l.a1*l.c0≠0)
 {z y:K} (hz:z∈l.V) (hy:y∈l.V) (n:y≠z):b.cross z y≠0:=by
 rw[l.umD hz hy]
 exact mul_ne_zero (mul_ne_zero (Mob47.wom hq n).ne_zero
  (mul_ne_zero (l.ln hz) (l.ln hy))) ok
namespace Orth
variable {m n T:K[X]} (o:Orth g p m n T)
include o
theorem shift (z y:K):
 T∣(n-C (y^q)*m)*p.dd g z-(n-C (z^q)*m)*p.dd g y/\
 (n-C (y^q)*m)*p.FF z=(n-C (z^q)*m)*p.FF y:=by
 have hh:T∣m*d g p 0+n*d g p 1:=by
  rw[show m*d g p 0+n*d g p 1=m*g.h 0+n*g.h 1+(m*p.B 0+n*p.B 1) by unfold d;ring,
   o.bb,add_zero]
  exact o.hh
 constructor
 ·convert dvd_mul_of_dvd_right hh (C (z^q)-C (y^q)) using 1
  rw[de,de];ring
 ·unfold Parts.FF part
  linear_combination (C (z^q)-C (y^q))*o.ff
theorem xgJ {z y:K} (hy:y∈b.W) (eq:T=g.t*loc (Twin.ueZ (b.row y hy).D)):
 T∣(n-C (y^q)*m)*(b.A y*p.dd g z+b.β y*p.FF z):=by
 obtain ⟨ds,fs⟩:=o.shift z y
 rw[eq] at ds ⊢
 convert dvd_add (dvd_mul_of_dvd_right ds (b.A y))
  (dvd_mul_of_dvd_right (b.fd0 hy) (n-C (z^q)*m)) using 1
 linear_combination b.β y*fs
theorem carry {z y:K} (hz:z∈b.W) (hy:y∈b.W) (eq:T=g.t*loc (Twin.ueZ (b.row z hz).D)):
 g.t*loc (Twin.ueZ (b.row z hz).D)^2∣(n+C (y^q)*m)*b.cross z y*p.FF z/\
 g.t*loc (Twin.ueZ (b.row z hz).D)^2∣(n+C (y^q)*m)*b.cross z y*p.dd g z:=by
 have h:=o.xgJ (z:=z) hy (by rw[eq];unfold Twin.ueZ;rw[b.orders z hz y hy])
 rw[eq,sub_eq_add_neg,CharTwo.neg_eq] at h
 rw[sq,<-mul_assoc]
 have r0:=dvd_mul_of_dvd_right (b.fd0 hz) (n+C (y^q)*m)
 constructor
 ·convert dvd_sub (mul_dvd_mul h (b.u0B hz hz).1) (mul_dvd_mul r0 (b.u0B hz hy).1) using 1
  unfold cross;ring
 ·convert dvd_sub (mul_dvd_mul r0 (b.u0B hz hy).2) (mul_dvd_mul h (b.u0B hz hz).2) using 1
  unfold cross;ring
end Orth
end Pen
end
end Batch
end Square
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} {s:f.udK}
namespace Square
open ucb
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K→+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
namespace Batch
namespace Pen
variable {b:Batch g p i} (l:Pen b)
section
def whH (z:K):=Twin.core47 (f.a z)
def uhC {z:K} (h:z∈l.V):=loc (Twin.ueZ (b.row z (l.sub h)).D)
theorem zmT {z y:K} (h:z∈l.V) (g0:y∈l.V):l.uhC h=l.uhC g0:=by
 unfold uhC Twin.ueZ
 rw[b.orders z (l.sub h) y (l.sub g0)]
theorem ViT {z:K} (h:z∈l.V) (x:F):
 let a:=v4 i x (f.a z)
 let c:=v4 i x (whH (f:=f) z)
 a<=c+1/\c%2=0:=by
 intro a c
 have n:=wg0.cgne (f.an z (b.sub (l.sub h)))
 have ac:At4 i x (Twin.core47 (f.a z)) (a-1):=by
  obtain ⟨u,v,j⟩:=wg0.uArN (f.a z)
  rw[j]
  exact (((a4 i x _).mul (a40 i x _)).weaken (by unfold a;omega)).add
   (((a4 i x _).deriv.mul (a40 i x _)).weaken (by omega))
 have le:=ac n
 obtain ⟨H,e⟩:=(uiP _).mp (Twin.uAEU (f.a z))
 have hn:H≠0:=by intro t;rw[e,t,sq,zero_mul] at n;contradiction
 unfold c whH
 rw[e] at le ⊢
 rw[vpow i x hn] at le ⊢
 omega
theorem L60 {z:K} (h:z∈l.V) (x:F):
 4*v4 i x (l.L z)<=v4 i x (f.a z)+v4 i x (b.row z (l.sub h)).E:=by
 let y:=b.row z (l.sub h)
 have u:IsUnit Ndom.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have da:l.L z∣y.A:=by unfold y;rw[<-b.ae (l.sub h),l.ae _ h];exact dvd_mul_right _ _
 have db:l.L z∣y.β:=by unfold y;rw[<-b.βe (l.sub h),l.ce _ h];exact dvd_mul_right _ _
 have dv:l.L z^4∣f.a z*y.E:=by
  apply u.dvd_mul_left.mp
  rw[<-mul_assoc,y.aeq]
  exact dvd_add (pow_dvd_pow_of_dvd da _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd db _) _)
 have e:=vdvd i x (mul_ne_zero (f.an _ y.hz) y.en) dv
 rw[vpow i x (l.ln h),vmul i x (f.an _ y.hz) y.en] at e
 exact e
theorem qHd {z:K} (h:z∈l.V) (x:F):
 2*v4 i x (b.m z)=v4 i x (f.b z)+v4 i x r.l+v4 i x (b.row z (l.sub h)).E:=by
 rw[b.me (l.sub h)]
 exact (b.row z (l.sub h)).vmb i x
private theorem uCIB (x:F) (P Q:K[X]) {n:ℤ}
 (a:At4 i x P n) (b:At4 i x Q n):
 At4 i x (EuclideanDomain.gcd P Q) n:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab]
 exact ((a.mul (a40 i x _)).weaken (by omega)).add
  ((b.mul (a40 i x _)).weaken (by omega))
theorem jMH {z:K} (hz:z∈l.V) (x:F):
 let y:=b.row z (l.sub hz)
 v4 i x (f.a z)+v4 i x y.E<=4*v4 i x (l.L z)+1:=by
 intro y
 let a:=f.a z
 let n:=v4 i x a+v4 i x y.E
 have bp:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,wg0.E,wg0.β,<-y.w.js,y.c.jj,<-pow_mul]
 have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
 rw[<-bp] at vb0
 have vb:=vb0 (pow_ne_zero _ y.bn)
 rw[vpow i x y.bn] at vb
 have ua:y.A^4=Ndom.derivative*f.a z*y.E+Ndom*y.β^4:=by
  rw[y.aeq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have aa:At4 i x (y.A^4) (n-1):=by
  rw[ua]
  exact (((a40 i x Ndom.derivative).mul (a4 i x (f.a z))).mul (a4 i x y.E)).weaken
   (by unfold n a;omega) |>.add (((a40 i x Ndom).mul vb0).weaken (by unfold n a;omega))
 have av:=aa (pow_ne_zero _ y.an)
 rw[vpow i x y.an] at av
 let H:=EuclideanDomain.gcd y.A y.β
 have h0:H∣y.A:=EuclideanDomain.gcd_dvd_left _ _
 have h1:H∣y.β:=EuclideanDomain.gcd_dvd_right _ _
 have hn:=ne_zero_of_dvd_ne_zero y.an h0
 have d:H∣l.L z:=by
  apply l.div71 z hz H
  ·have eq:b.u z=b.A z-b.k.m*b.β z:=by rw[b.au (l.sub hz)];ring
   rw[eq,b.ae (l.sub hz),b.βe (l.sub hz)]
   exact dvd_sub h0 (dvd_mul_of_dvd_right h1 _)
  rw[b.βe (l.sub hz)];exact h1
 have val:=vdvd i x (l.ln hz) d
 have hi:At4 i x H ((n+2)/4):=uCIB x y.A y.β (fun _=>by omega)
  (fun _=>by unfold n a;omega)
 have hh:=hi hn
 unfold n a at *
 omega
theorem Fjz {z w:K} (hz:z∈l.V) (hw:w∈l.V) (x:F) (ht:0<v4 i x b.T):
 v4 i x (b.row z (l.sub hz)).E-4*v4 i x (l.L z)=
 v4 i x (b.row w (l.sub hw)).E-4*v4 i x (l.L w):=by
 have u:=l.jMH hz x
 have v:=l.jMH hw x
 dsimp only at u v
 have p:=l.L60 hz x
 have r:=l.L60 hw x
 have a:=b.sameA _ (l.sub hz) _ (l.sub hw) x ht
 have e:=b.VeJ (l.sub hz) (l.sub hw) x ht
 omega
theorem FWe {z:K} (h:z∈l.V) (x:F) (t:v4 i x b.T=0):
 32*(2*v4 i x (l.L z)-v4 i x (b.m z))<=16*v4 i x (l.L z)+8*v4 i x (whH (f:=f) z):=by
 let y:=b.row z (l.sub h)
 obtain ⟨n,g0,_,_⟩:=b.u7I (l.sub h) x t
 have e:=l.qHd h x
 have v:=y.va i x
 rw[<-b.me (l.sub h)] at v
 have j:=y.vj i x
 have d:=vnn i x r.l
 have k:=vnn i x (f.b z)
 obtain ⟨a,c⟩:=l.ViT h x
 apply uAoD.out _ _ _ _ _ (l.L60 h x) a c (vnn ..) (vnn ..) _ (vnn ..) (vnn ..)
 all_goals unfold y at *;omega
end
section
variable (w:Fin 4->K) (hw:∀j,w j∈l.V)
def wt6 (pen:Pen b) (w:Fin 4->K) (_:∀j,w j∈pen.V) (x:F) (j:Fin 4):ℤ:=
 8*v4 i x (whH (f:=f) (w j))
theorem uBh9 (x:F) (j:Fin 4):0<=l.wt6 w hw x j:=by
 unfold wt6;exact mul_nonneg (by decide) (vnn ..)
def uor (l:Pen b):Finset F:=
 ((g.t.map i).roots.toFinset).filter fun x=>v4 i x Ndom=0/\∃z∈l.V,3<=v4 i x (f.a z)
def uj4 (l:Pen b) (x:F):ℤ:=if x∈l.uor then 1 else 0
theorem xou {z:K} (hz:z∈l.V) (x:F):
 2*v4 i x (l.L z)<=v4 i x (b.row z (l.sub hz)).E:=by
 let y:=b.row z (l.sub hz)
 have h:=y.w.uAX1 i x
 rw[<-y.a] at h
 have t:=l.L60 hz x
 change _<=v4 i x y.E at h
 unfold y at *
 omega
theorem uCOZ {a b n L B f y e u A m h:ℤ}
 (nn:0<=a) (bb:0<=b) (nn0:0<=n) (nn1:n<=1) (ll:0<=L) (nl:L<=n) (nf:0<=f)
 (fp:0<f->f=1/\3<=a/\n=0)
 (ny:0<=y) (ty:0<y->y=1/\n=1/\L=0/\2<=b/\1<=A)
 (cap:b+2*y<=B)
 (un:0<=A) (sum:4*A<=h) (up:4*u-e<=2*A) (low:4*u-e<=a)
 (p:2*m=b+L+e):
 16*(2*u-m)+16*(2*u-(e+n)/2)+112*y+24*L+64*f<=
 8*B+16*h+32*(2*(a/2)):=by
 by_cases tr:0<y
 ·obtain ⟨_,_,_,_,_⟩:=ty tr
  by_cases pos:0<f
  ·obtain ⟨_,_,_⟩:=fp pos;omega
  by_cases small:a<=1<;>omega
 by_cases pos:0<f
 ·obtain ⟨_,_,_⟩:=fp pos
  omega
 by_cases l:0<L
 ·by_cases b0:b=0<;>omega
 omega
theorem zNP {a b n L B f y e u A m h:ℤ}
 (nn:0<=a) (bb:0<=b) (nn0:0<=n) (nn1:n<=1) (ll:0<=L) (nl:L<=n) (nf:0<=f)
 (fp:0<f->f=1/\3<=a/\n=0/\2<=A)
 (ny:0<=y) (ty:0<y->y=1/\n=1/\L=0/\2<=b/\1<=A)
 (cap:b+2*y<=B)
 (un:0<=A) (sum:4*A<=h) (up:4*u-e<=2*A) (low:4*u-e<=a)
 (p:2*m=b+L+e):
 16*(2*u-m)+16*(2*u-(e+n)/2)+144*y+32*L+128*f<=
 16*B+16*h+32*(2*(a/2)):=by
 by_cases tr:0<y
 ·obtain ⟨_,_,_,_,_⟩:=ty tr
  by_cases pos:0<f
  ·obtain ⟨_,_,_,_⟩:=fp pos;omega
  by_cases small:a<=1<;>omega
 by_cases pos:0<f
 ·obtain ⟨_,_,_,_⟩:=fp pos
  omega
 by_cases l:0<L
 ·by_cases b0:b=0<;>omega
 omega
theorem uBkK {k l v e c r B A:ℤ}
 (paid:904133*(k-l)+1148640*l+95867*c<=287028000000+1098530*v)
 (paid2:904133*(k-l)+1127000*l+95867*c<=287506000000+1068800*v)
 (rn:0<=r) (ac:2*A<=c)
 (el:e+2097166+8*v<=7*k+l) (ev:c+2097166+11*v<=7*k+l)
 (big:2097156+B+4*v+2*r<=6*k+4*l+2*e+2*A+300)
 (big2:2097156<=6*k+2*l+B+6*A+2*r-8*v+300):
 12*k+4*e+2*B+8*c<=4194310+36*v:=by
 linarith only [paid,paid2,rn,ac,el,ev,big,big2]
theorem VDC {k l v e c f B A d u:ℤ}
 (paid:904133*(k-l)+1148640*l+95867*c<=287028000000+1098530*v)
 (vn:0<=v) (Bv:4*v<=B)
 (fn:0<=f) (ac:2*A<=c+2*f) (au:A<=u)
 (el:e+2097166+8*v<=7*k+l)
 (big:2097156+B+4*v<=6*k+4*l+2*e+2*A+300)
 (miss:4194310+28*v+16*f<12*k+2*l+4*e+8*c)
 (ev:c+2097166+11*v<=7*k+l)
 (ch:1000000*(k-l)+1148640*l-1098530*v-95867*d<287028000000):
 (k-l)+e+1+3000+2*c<2*(d+u):=by
 linarith only [paid,vn,Bv,fn,ac,au,el,big,miss,ev,ch]
def wzp:=l.a0*l.c1+l.a1*l.c0
def xSG:=l.a0^4+Ndom*l.c0^4
def qct:=l.a1^4+Ndom*l.c1^4
def hz73 (z:K):=l.xSG+C (z^q)^4*l.qct
theorem hv73 {z:K} (hz:z∈l.V):
 Ndom.derivative*f.a z*(b.row _ (l.sub hz)).E=l.L z^4*l.hz73 z:=by
 have ae:=(b.row _ (l.sub hz)).aeq
 rw[<-b.ae (l.sub hz),<-b.βe (l.sub hz),l.ae z hz,l.ce z hz,mul_pow,mul_pow,
  show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2] at ae
 simp only[mul_pow] at ae
 rw[ae]
 unfold hz73 xSG qct
 ring
theorem qlM {z:K} (hz:z∈l.V) (x:F):
 l.hz73 z≠0/\(l.hz73 z).natDegree<=515931/\
 v4 i x (f.a z)+v4 i x (b.row z (l.sub hz)).E=4*v4 i x (l.L z)+v4 i x (l.hz73 z):=by
 let y:=b.row z (l.sub hz)
 have a:=f.an _ y.hz
 have an:=mul_ne_zero (C_ne_zero.mpr y.w.mn) a
 have d:=l.hv73 hz
 rw[y.w.md] at d
 have hn:=right_ne_zero_of_mul (d ▸ mul_ne_zero an y.en:l.L z^4*l.hz73 z≠0)
 refine ⟨hn,?_,?_⟩
 ·have de:=congrArg natDegree d
  rw[natDegree_mul an y.en,natDegree_C_mul y.w.mn,natDegree_mul (pow_ne_zero 4 (l.ln hz)) hn] at de
  have wt:=y.weight
  clear * - de wt
  omega
 have h:=congrArg (v4 i x) d
 rw[vmul i x an y.en,vmul i x (C_ne_zero.mpr y.w.mn) a,vconst,
  vmul i x (pow_ne_zero 4 (l.ln hz)) hn,vpow i x (l.ln hz),zero_add] at h
 exact h
theorem xMB (det:l.wzp≠0) {v:K} (hv:v∈l.V) {Emax:ℕ}
 (em:∀w∈l.V,∀hw:w∈l.V,(b.row w (l.sub hw)).E.natDegree<=Emax):
 l.xSG.natDegree<=515931/\l.qct.natDegree<=515931/\
 2*(l.wzp.natDegree+2*(l.L v).natDegree)<=(b.κ-r.l.natDegree)+Emax+1:=by
 obtain ⟨z,hz,w,hw,ne⟩:=Finset.one_lt_card.mp (show 1<l.V.card by have:=l.size;omega)
 have hh:=l.cross_ne l.qual det hw hz ne
 have bd:2*(b.cross w z).natDegree<=(b.κ-r.l.natDegree)+Emax+1:=by
  have h:b.cross w z=b.u w*b.β z-b.u z*b.β w:=by rw[cross,b.au (l.sub hw),b.au (l.sub hz)];ring
  rw[h]
  have u1:=b.qlR (l.sub hw) (l.sub hw)
  have u2:=b.qlR (l.sub hz) (l.sub hz)
  have b1:=b.jvD (l.sub hz)
  have b2:=b.jvD (l.sub hw)
  have e1:=em w hw hw
  have e2:=em z hz hz
  have rl:r.l.natDegree<=b.κ:=by have:=b.sameκ w (l.sub hw);omega
  have d0:=(natDegree_sub_le (b.u w*b.β z) (b.u z*b.β w)).trans
   (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have u:=(Mob47.wom l.qual ne).ne_zero
 unfold wzp at det
 rw[l.umD hw hz,natDegree_mul (mul_ne_zero u (mul_ne_zero (l.ln hw) (l.ln hz))) det,
  natDegree_mul u (mul_ne_zero (l.ln hw) (l.ln hz)),natDegree_mul (l.ln hw) (l.ln hz),
  l.common65 w hw v hv,l.common65 z hz v hv] at bd
 have dz:=(l.qlM hz 0).2.1
 have dw:=(l.qlM hw 0).2.1
 have ds:l.qct.natDegree<=515931:=by
  have e:l.hz73 z-l.hz73 w=(C (z^q)-C (w^q))^4*l.qct:=by
   rw[show (4:ℕ)=2^2 from rfl,sub_pow_char_pow _ _ 2]
   unfold hz73;ring
  have d:=(natDegree_sub_le (l.hz73 z) (l.hz73 w)).trans (max_le dz dw)
  rw[e] at d
  by_cases n:l.qct=0
  ·rw[n,natDegree_zero];decide
  rw[natDegree_mul (pow_ne_zero 4 u) n] at d
  omega
 refine ⟨?_,ds,by unfold wzp at *;omega⟩
 have e:l.xSG=l.hz73 z-C (z^q)^4*l.qct:=by unfold hz73;ring
 rw[e]
 apply (natDegree_sub_le _ _).trans
 refine max_le dz (natDegree_mul_le.trans ?_)
 rw[natDegree_pow,natDegree_C]
 omega
theorem u0I {a:K[X]} (an:a≠0) (x:F):
 0<v4 i x a↔eval₂RingHom i x a=0:=by
 change (0:ℤ)<↑(rootMultiplicity x (a.map i))↔eval₂ i x a=0
 rw[eval₂_eq_eval_map,Int.natCast_pos,rootMultiplicity_pos (map_ne_zero an)]
 rfl
def u8X (A:Polynomial K[X]):K[X]:=
 ∑ j∈Finset.range 85,(A.coeff j)^(4*q)*l.xSG^j*l.qct^(84-j)
theorem uDHT (det:l.wzp≠0) {A:Polynomial K[X]} (h:ukr A 373008):
 (l.u8X A).natDegree<=46323000:=by
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0<l.V.card by have:=l.size;omega)
 let e (v:K):=if hv:v∈l.V then (b.row v (l.sub hv)).E.natDegree else 0
 obtain ⟨zm,hzm,hem⟩:=Finset.exists_max_image l.V e ⟨z,hz⟩
 obtain ⟨a,c,_⟩:=l.xMB det hz (Emax:=e zm) (fun w hw hw'=>by
  simpa only[e,dite_eq_left hw'] using hem w hw)
 apply natDegree_sum_le_of_forall_le
 intro j hj
 have jj:=Finset.mem_range.mp hj
 refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
 rw[natDegree_pow,natDegree_pow,natDegree_pow]
 exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (show 4*q<=8 by have:=l.qual;omega) (h j))
  (Nat.mul_le_mul_left j a)) (Nat.mul_le_mul_left (84-j) c)).trans (by omega)
theorem Fs2 (x:F) (z:K) (h:eval₂RingHom i x (l.hz73 z)=0):
 eval₂RingHom i x l.xSG=i z^(4*q)*eval₂RingHom i x l.qct:=by
 unfold hz73 at h
 rw[map_add,map_mul,map_pow,show eval₂RingHom i x (C (z^q))=i (z^q) from eval₂_C _ _,map_pow] at h
 rw[Nat.mul_comm,pow_mul]
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
theorem uBEj {A:Polynomial K[X]} (hd:A.natDegree<=84)
 {z:K} (he:A.eval (C z)=f.a z) (x:F) (h:eval₂RingHom i x (l.hz73 z)=0):
 eval₂RingHom i x (l.u8X A)=(eval₂RingHom i x (f.a z))^(4*q)*(eval₂RingHom i x l.qct)^84:=by
 let e:=eval₂RingHom i x
 have r:=l.Fs2 x z h
 obtain ⟨d,dd⟩:∃d:ℕ,4*q=2^d:=by
  rcases l.qual with h|h
  ·exact ⟨2,by rw[h];decide⟩
  ·exact ⟨3,by rw[h];decide⟩
 have eq:(e (f.a z))^(4*q)=∑ j∈Finset.range 85,(e (A.coeff j)*(i z)^j)^(4*q):=by
  rw[<-he,eval_eq_sum_range' (show A.natDegree<85 by omega),map_sum,dd]
  simp only[map_mul,map_pow,show e (C z)=i z from eval₂_C _ _]
  exact map_sum (iterateFrobenius F 2 d) _ _
 unfold u8X
 rw[map_sum,eq,Finset.sum_mul]
 refine Finset.sum_congr rfl fun j hj=>?_
 rw[map_mul,map_mul,map_pow,map_pow,map_pow,r,mul_pow,mul_pow,<-pow_mul,<-pow_mul,Nat.mul_comm j (4*q)]
 rw[show (eval₂RingHom i x l.qct)^84=(eval₂RingHom i x l.qct)^j*(eval₂RingHom i x l.qct)^(84-j)
  from by rw[<-pow_add,Nat.add_sub_of_le (by have:=Finset.mem_range.mp hj;omega:j<=84)]]
 unfold e
 ring
theorem uBVh (x:F) {z:K} (h:eval₂RingHom i x (l.hz73 z)=0)
 (ns:eval₂RingHom i x l.qct=0):eval₂RingHom i x l.wzp=0:=by
 have eq:l.wzp^4=l.xSG*l.c1^4+l.qct*l.c0^4:=by
  unfold wzp xSG qct
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow,mul_pow]
  linear_combination -Ndom*(CharTwo.add_self_eq_zero (l.c0^(2^2)*l.c1^(2^2)))
 have r:=l.Fs2 x z h
 rw[ns,mul_zero] at r
 have a:=congrArg (eval₂RingHom i x) eq
 rw[map_pow,map_add,map_mul,map_mul,ns,r,zero_mul,zero_mul,add_zero] at a
 exact eq_zero_of_pow_eq_zero a
theorem uDzT (x:F) {z w:K} (h:eval₂RingHom i x (l.hz73 z)=0)
 (g:eval₂RingHom i x (l.hz73 w)=0) (nd:eval₂RingHom i x l.wzp≠0):z=w:=by
 by_contra ne
 apply nd
 apply l.uBVh x h
 have e:=(l.Fs2 x z h).symm.trans (l.Fs2 x w g)
 rw[<-sub_eq_zero,<-sub_mul] at e
 refine (mul_eq_zero.mp e).resolve_left ?_
 have u:=(Mob47.wom l.qual ne).ne_zero
 have n:z^q-w^q≠0:=fun t=>u (by rw[<-map_sub,t,map_zero])
 have n':i z^q-i w^q≠0:=by rw[<-map_pow,<-map_pow,<-map_sub];exact fun h=>n (i.injective (h.trans (map_zero i).symm))
 rw[Nat.mul_comm,pow_mul,pow_mul,show (4:ℕ)=2^2 from rfl,<-sub_pow_char_pow]
 exact pow_ne_zero _ n'
def zEn (z:K) (x:F):ℤ:=
 if eval₂RingHom i x (f.a z)=0/\eval₂RingHom i x (l.hz73 z)=0/\eval₂RingHom i x l.wzp≠0 then 1 else 0
theorem uCn1 {z:K} (hz:z∈l.V) (det:l.wzp≠0) (x:F):
 v4 i x (f.a z)<=2*v4 i x (whH (f:=f) z)+v4 i x (l.L z)+v4 i x l.wzp+l.zEn z x:=by
 obtain ⟨u,c⟩:=l.ViT hz x
 have d:=vnn i x (l.L z)
 have j:=vnn i x l.wzp
 have t:=vnn i x (whH (f:=f) z)
 unfold zEn
 split
 ·omega
 rename_i bad
 by_contra! fail
 apply bad
 obtain ⟨n,_,h⟩:=l.qlM hz x
 have e:=vnn i x (b.row _ (l.sub hz)).E
 exact ⟨(u0I (f.an z (b.sub (l.sub hz))) x).mp (by omega),
  (u0I n x).mp (by omega),fun q=>by have:=(u0I det x).mpr q;omega⟩
theorem uDJa {z:K} (hz:z∈l.V) (det:l.wzp≠0) {Emax:ℕ}
 (em:∀w∈l.V,∀hw:w∈l.V,(b.row w (l.sub hw)).E.natDegree<=Emax)
 (wide:(b.κ-r.l.natDegree)+Emax+1+3000+2*(whH (f:=f) z).natDegree<2*((denominator (f.a z)).natDegree+(l.L z).natDegree))
 (G:Finset F) (sg:((f.a z).map i).roots.toFinset⊆G):
 1500<=∑ x∈G,l.zEn z x:=by
 have h:=Finset.sum_le_sum (s:=G) fun x _=>l.uCn1 hz det x
 rw[vFull i _ G sg] at h
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at h
 have a:=vSum i (whH (f:=f) z) G
 have d:=vSum i (l.L z) G
 have r:=vSum i l.wzp G
 have u:=(l.xMB det hz em).2.2
 have b0:=Twin.unP (f.a z) (f.an _ (b.sub (l.sub hz)))
 unfold whH at *
 omega
theorem uBTQ {A:Polynomial K[X]} (hd:A.natDegree<=84)
 (he:∀z∈l.V,A.eval (C z)=f.a z)
 (rn:l.u8X A≠0) (x:F):
 ∑ z∈l.V,l.zEn z x<=v4 i x (l.u8X A):=by
 by_cases pt:∃z∈l.V,l.zEn z x≠0
 ·obtain ⟨z,hz,h⟩:=pt
  unfold zEn at h
  split at h
  ·rename_i o
   obtain ⟨a,c,d⟩:=o
   have r:=l.uBEj hd (he z hz) x c
   rw[a,zero_pow (by have:=l.qual;omega:4*q≠0),zero_mul] at r
   have j:=(u0I rn x).mpr r
   rw[Finset.sum_eq_single_of_mem z hz]
   ·unfold zEn;split<;>omega
   intro w hw n
   unfold zEn
   split
   ·rename_i b0
    exact (n (l.uDzT x b0.2.1 c d)).elim
   rfl
  contradiction
 push Not at pt
 rw[Finset.sum_eq_zero pt]
 exact vnn ..
theorem uBTS (det:l.wzp≠0) {Emax:ℕ}
 (em:∀w∈l.V,∀hw:w∈l.V,(b.row w (l.sub hw)).E.natDegree<=Emax)
 (wide:∀z∈l.V,(b.κ-r.l.natDegree)+Emax+1+3000+2*(whH (f:=f) z).natDegree<2*((denominator (f.a z)).natDegree+(l.L z).natDegree)):
 ∀z∈l.V,∀x:F,eval₂RingHom i x (l.hz73 z)=0->eval₂RingHom i x (f.a z)≠0->eval₂RingHom i x l.qct=0:=by
 have sub:l.V⊆S:=l.sub.trans b.sub
 have pa:ueG l.V 84 (fun z=>1*f.a z):=by
  intro n
  obtain ⟨a,h,t⟩:=b.pa73 n
  exact ⟨a,h,fun z hz=>by simp only[one_mul];exact t z (sub hz)⟩
 obtain ⟨A,_,at0,hd,he⟩:=uAjQ (show 85<=l.V.card by have:=l.size;omega)
  (a:=f.a) one_ne_zero pa (fun z hz=>f.ad z (sub hz)) (fun z hz=>f.an z (sub hz))
 intro z hz x h an
 by_contra n
 have rn:l.u8X A≠0:=by
  intro e
  have r:=l.uBEj hd (he z hz) x h
  rw[e,map_zero] at r
  exact mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ n) r.symm
 let G:=l.V.biUnion fun w=>((f.a w).map i).roots.toFinset
 have sg (w:K) (hw:w∈l.V):((f.a w).map i).roots.toFinset⊆G:=fun _ hx=>Finset.mem_biUnion.mpr ⟨w,hw,hx⟩
 have low:=Finset.sum_le_sum (s:=l.V) fun w hw=>l.uDJa hw det em (wide w hw) G (sg w hw)
 rw[Finset.sum_const,nsmul_eq_mul,Finset.sum_comm] at low
 have hi:=Finset.sum_le_sum (s:=G) fun x _=>l.uBTQ hd he rn x
 have v:=vSum i (l.u8X A) G
 have d:=l.uDHT det at0
 have sz:=l.size
 omega
include b in
theorem uCgL {W:Finset K} (sub:W⊆S) (size:85<=W.card)
 (x:F) (van:∀w∈W,eval₂RingHom i x (f.b w)=0) (z:K) (hz:z∈S):
 eval₂RingHom i x (f.b z)=0:=by
 have h:=b.pb73.uAjW sub size z hz
 have e:f.b z=∑w∈W,C ((Lagrange.basis W id w).eval z)*f.b w:=by
  apply mul_left_cancel₀ f.hn
  rw[Finset.mul_sum]
  refine h.trans ?_
  exact Finset.sum_congr rfl fun _ _=>by ring
 rw[e,map_sum]
 exact Finset.sum_eq_zero fun w hw=>by rw[map_mul,van w hw,mul_zero]
theorem uBi6 {Emax:ℕ}
 (em:∀w∈l.V,∀hw:w∈l.V,(b.row w (l.sub hw)).E.natDegree<=Emax)
 (wide:∀z∈l.V,(b.κ-r.l.natDegree)+Emax+1+3000+2*(whH (f:=f) z).natDegree<2*((denominator (f.a z)).natDegree+(l.L z).natDegree))
 {z:K} (hz:z∈l.V) (x:F):
 v4 i x (b.row z (l.sub hz)).E<=4*v4 i x (l.L z)+v4 i x b.B+v4 i x r.l:=by
 have hn:=l.jMH hz x
 dsimp only at hn
 have bn:=vnn i x b.B
 have ln:=vnn i x r.l
 have an:=vnn i x (f.a z)
 by_contra! bad
 have u:eval₂RingHom i x (f.a z)≠0:=fun h=>by
  have:=(u0I (f.an _ (b.sub (l.sub hz))) x).mpr h
  omega
 obtain ⟨n,_,val⟩:=l.qlM hz x
 have h:eval₂RingHom i x (l.hz73 z)=0:=(u0I n x).mp (by omega)
 have s0:eval₂RingHom i x l.qct=0:=by
  rcases l.kind with ⟨a,c⟩|det
  ·unfold qct;rw[a,c,zero_pow (by decide:4≠0),mul_zero,add_zero,map_zero]
  exact l.uBTS det em wide z hz x h u
 have r0:=l.Fs2 x z h
 rw[s0,mul_zero] at r0
 let W:=l.V.filter fun w=>¬eval₂RingHom i x (f.a w)=0
 have many:85<=W.card:=by
  have sz:=l.size
  have count:=Finset.card_filter_add_card_filter_not (s:=l.V) (fun w=>eval₂RingHom i x (f.a w)=0)
  by_contra! small
  let U:=l.V.filter fun w=>eval₂RingHom i x (f.a w)=0
  have m:84<U.card:=by unfold U;unfold W at small;omega
  have sub:U⊆S:=(Finset.filter_subset _ _).trans (l.sub.trans b.sub)
  have a:=b.pa73.uAjW sub m z (b.sub (l.sub hz))
  apply u
  rw[a,map_sum]
  exact Finset.sum_eq_zero fun w hw=>by rw[map_mul,(Finset.mem_filter.mp hw).2,mul_zero]
 have van (w:K) (hw:w∈W):eval₂RingHom i x (f.b w)=0:=by
  obtain ⟨hw,aw⟩:=Finset.mem_filter.mp hw
  have a0:=not_lt.mp (mt (u0I (f.an _ (b.sub (l.sub hw))) x).mp aw)
  have mw:=l.qHd hw x
  have h0:eval₂RingHom i x (l.hz73 w)=0:=by unfold hz73;rw[map_add,map_mul,r0,s0,mul_zero,add_zero]
  obtain ⟨nw,_,ow⟩:=l.qlM hw x
  have pw:=(u0I nw x).mpr h0
  have sw:=l.jMH hw x
  dsimp only at sw
  have b0:=vnn i x (f.b w)
  have a1:=vnn i x (f.a w)
  exact (u0I (b.row _ (l.sub hw)).zpj x).mp (by omega)
 have sub:W⊆S:=(Finset.filter_subset _ _).trans (l.sub.trans b.sub)
 have global:=b.commonB73 x fun w hw wn=>(u0I wn x).mpr (uCgL (b:=b) sub many x van w hw)
 omega
theorem uCDu (j k:Fin 4) (x:F) (ht:0<v4 i x b.T):
 let U:=fun j=>v4 i x (l.L (w j))
 let y0:=fun j=>2*U j-v4 i x (b.m (w j))
 16*y0 j+16*(2*U k-(v4 i x (b.row (w k) (l.sub (hw k))).E+v4 i x Ndom)/2)+112*v4 i x (l.uhC (hw 0))+24*v4 i x r.l+64*l.uj4 x<=
 8*v4 i x b.B+16*(∑j,U j)+∑j,l.wt6 w hw x j:=by
 intro U y0
 let e:=fun j=>v4 i x (b.row (w j) (l.sub (hw j))).E
 let D:=v4 i x (l.uhC (hw 0))
 let a:=v4 i x (f.a (w 0))
 let B:=v4 i x (f.b (w 0))
 have av (d:Fin 4):v4 i x (f.a (w d))=a:=b.sameA _ (l.sub (hw d)) _ (l.sub (hw 0)) x ht
 have bv (d:Fin 4):v4 i x (f.b (w d))=B:=(b.same _ (l.sub (hw d)) _ (l.sub (hw 0)) x ht).1
 have eq (d:Fin 4):2*v4 i x (b.m (w d))=B+v4 i x r.l+e d:=by
  rw[l.qHd (hw d),bv]
 have ua (d:Fin 4):4*U d<=a+e d:=by
  rw[<-av d];exact l.L60 (hw d) x
 have lowNode:v4 i x r.l<=v4 i x Ndom:=by
  rw[(b.row _ (l.sub (hw 0))).lh]
  exact vdvd i x ndomN (LinearJet.Pencil.xkX _)
 have triple:D<=v4 i x Ndom:=(b.uuz (l.sub (hw 0)) x).1
 have isolated:0<D->v4 i x r.l=0:=by
  intro dp
  have hd:=Twin.xvU i x dp
  rwa[<-(b.row (w 0) (l.sub (hw 0))).lh] at hd
 let C0:=2*(a/2)
 have low:32*C0<=∑j,l.wt6 w hw x j:=by
  have le (d:Fin 4) (_:d∈Finset.univ):8*C0<=l.wt6 w hw x d:=by
   obtain ⟨h1,h2⟩:=l.ViT (hw d) x
   rw[av] at h1
   unfold C0 wt6
   omega
  have h:=Finset.sum_le_sum le
  simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  omega
 have bb:B+2*D<=v4 i x b.B:=b.uig _ (l.sub (hw 0)) x ht
 obtain ⟨d,_,minD⟩:=Finset.exists_min_image Finset.univ U Finset.univ_nonempty
 have sum:4*U d<=∑ j,U j:=by
  have h:=Finset.sum_le_sum minD
  simpa only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using h
 have up:4*U k-e k<=2*U d:=by
  have h:=l.Fjz (hw k) (hw d) x ht
  have t:=l.xou (hw d) x
  unfold U e;omega
 have same:y0 j=2*U k-v4 i x (b.m (w k)):=by
  have h:=l.Fjz (hw j) (hw k) x ht
  have mj:=eq j
  have mk:=eq k
  unfold e at mj mk
  unfold y0 U;omega
 have fp:0<l.uj4 x->l.uj4 x=1/\3<=a/\v4 i x Ndom=0:=by
  unfold uj4
  split
  ·rename_i h
   obtain ⟨n,z,hz,hv⟩:=(Finset.mem_filter.mp h).2
   rw[b.sameA _ (l.sub hz) _ (l.sub (hw 0)) x ht] at hv
   exact fun _=>⟨rfl,hv,n⟩
  omega
 have ty:0<D->D=1/\v4 i x Ndom=1/\v4 i x r.l=0/\2<=B/\1<=U d:=by
  intro h
  obtain ⟨n,t⟩:=Twin.ukH i x h
  have bi:=(b.u9A (l.sub (hw 0)) x ht h).1
  obtain ⟨da,db⟩:=b.u0B (l.sub (hw d)) (l.sub (hw d))
  have dv:l.uhC (hw d)∣l.L (w d):=l.div71 _ (hw d) _ (by
   rw[b.ua (l.sub (hw d))]
   exact dvd_add da (dvd_mul_of_dvd_right db _)) db
  have ul:=vdvd i x (l.ln (hw d)) dv
  rw[l.zmT (hw d) (hw 0)] at ul
  exact ⟨t,n,isolated h,bi,t.symm.le.trans ul⟩
 have pay:=uCOZ (a:=a) (b:=B) (u:=U k) (e:=e k) (vnn ..) (vnn ..) (vnn ..)
  (vnode i x) (vnn ..) lowNode (by unfold uj4;split <;>omega) fp (vnn ..) ty bb (vnn ..)
  sum up (by have:=ua k;omega) (eq k)
 rw[same]
 change _+16*(2*U k-(e k+v4 i x Ndom)/2)+112*D+24*v4 i x r.l+64*l.uj4 x<=_
 unfold C0 at low
 omega
theorem qQb (j k:Fin 4) (x:F) (ht:0<v4 i x b.T):
 let U:=fun j=>v4 i x (l.L (w j))
 let y0:=fun j=>2*U j-v4 i x (b.m (w j))
 16*y0 j+16*(2*U k-(v4 i x (b.row (w k) (l.sub (hw k))).E+v4 i x Ndom)/2)+144*v4 i x (l.uhC (hw 0))+32*v4 i x r.l+128*l.uj4 x<=
 16*v4 i x b.B+16*(∑j,U j)+∑j,l.wt6 w hw x j:=by
 intro U y0
 let e:=fun j=>v4 i x (b.row (w j) (l.sub (hw j))).E
 let D:=v4 i x (l.uhC (hw 0))
 let a:=v4 i x (f.a (w 0))
 let B:=v4 i x (f.b (w 0))
 have av (d:Fin 4):v4 i x (f.a (w d))=a:=b.sameA _ (l.sub (hw d)) _ (l.sub (hw 0)) x ht
 have bv (d:Fin 4):v4 i x (f.b (w d))=B:=(b.same _ (l.sub (hw d)) _ (l.sub (hw 0)) x ht).1
 have eq (d:Fin 4):2*v4 i x (b.m (w d))=B+v4 i x r.l+e d:=by rw[l.qHd (hw d),bv]
 have ua (d:Fin 4):4*U d<=a+e d:=by rw[<-av d];exact l.L60 (hw d) x
 have lowNode:v4 i x r.l<=v4 i x Ndom:=by rw[(b.row _ (l.sub (hw 0))).lh];exact vdvd i x ndomN (LinearJet.Pencil.xkX _)
 have isolated:0<D->v4 i x r.l=0:=by intro dp;have hd:=Twin.xvU i x dp;rwa[<-(b.row (w 0) (l.sub (hw 0))).lh] at hd
 let C0:=2*(a/2)
 have low:32*C0<=∑j,l.wt6 w hw x j:=by
  have le (d:Fin 4) (_:d∈Finset.univ):8*C0<=l.wt6 w hw x d:=by
   obtain ⟨h1,_⟩:=l.ViT (hw d) x;rw[av] at h1;unfold C0 wt6;omega
  have h:=Finset.sum_le_sum le
  simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h;omega
 have bb:B+2*D<=v4 i x b.B:=b.uig _ (l.sub (hw 0)) x ht
 obtain ⟨d,_,minD⟩:=Finset.exists_min_image Finset.univ U Finset.univ_nonempty
 have sum:4*U d<=∑ j,U j:=by
  have h:=Finset.sum_le_sum minD
  simpa only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using h
 have up:4*U k-e k<=2*U d:=by have h:=l.Fjz (hw k) (hw d) x ht;have t:=l.xou (hw d) x;unfold U e;omega
 have same:y0 j=2*U k-v4 i x (b.m (w k)):=by
  have h:=l.Fjz (hw j) (hw k) x ht;have mj:=eq j;have mk:=eq k;unfold e at mj mk;unfold y0 U;omega
 have fp:0<l.uj4 x->l.uj4 x=1/\3<=a/\v4 i x Ndom=0:=by
  unfold uj4;split
  ·rename_i h;obtain ⟨n,z,hz,hv⟩:=(Finset.mem_filter.mp h).2;rw[b.sameA _ (l.sub hz) _ (l.sub (hw 0)) x ht] at hv;exact fun _=>⟨rfl,hv,n⟩
  omega
 have fp75:0<l.uj4 x->l.uj4 x=1/\3<=a/\v4 i x Ndom=0/\2<=U d:=by
  intro f0
  obtain ⟨ef,fa,fn⟩:=fp f0
  have ord:=l.jMH (hw d) x
  dsimp only at ord
  rw[av] at ord
  let t:=b.row _ (l.sub (hw d))
  have high:2*v4 i x (f.a (w d))-2<=v4 i x t.E:=by
   have hs:=vsplit i x t.σ
   have nl:=vnn i x (loc (ub2.low t.D))
   have no:=vnn i x (loc (off t.σ))
   have nz:=mul_ne_zero (pow_ne_zero 4 (udS (ueL t.σ))) t.w.en
   have hd:OpSite t.σ t.w.κ≠0:=t.w.oe ▸ nz
   let J:=Ndom*(t.D.gj 1*t.σ.R^2+t.D.gj 0*(t.σ.p.comp (X^2))^2)
   have ho:2*v4 i x (t.D.gj 2)-2+v4 i x J<=v4 i x (OpSite t.σ t.w.κ):=vop i x (t.D.gj 2) t.w.κ J hd
   have:=vnn i x J
   rw[t.w.oe,vmul i x (pow_ne_zero _ (udS _)) t.w.en,vpow i x (udS _)] at ho
   norm_num at ho
   rw[t.a]
   change _<=v4 i x t.w.E
   omega
  rw[av] at high
  exact ⟨ef,fa,fn,by unfold U t at *;omega⟩
 have ty:0<D->D=1/\v4 i x Ndom=1/\v4 i x r.l=0/\2<=B/\1<=U d:=by
  intro h;obtain ⟨n,t⟩:=Twin.ukH i x h;have bi:=(b.u9A (l.sub (hw 0)) x ht h).1
  obtain ⟨da,db⟩:=b.u0B (l.sub (hw d)) (l.sub (hw d))
  have dv:l.uhC (hw d)∣l.L (w d):=l.div71 _ (hw d) _ (by rw[b.ua (l.sub (hw d))];exact dvd_add da (dvd_mul_of_dvd_right db _)) db
  have ul:=vdvd i x (l.ln (hw d)) dv;rw[l.zmT (hw d) (hw 0)] at ul;exact ⟨t,n,isolated h,bi,t.symm.le.trans ul⟩
 have pay:=zNP (a:=a) (b:=B) (u:=U k) (e:=e k) (vnn ..) (vnn ..) (vnn ..)
  (vnode i x) (vnn ..) lowNode (by unfold uj4;split <;>omega) fp75 (vnn ..) ty bb (vnn ..)
  sum up (by have:=ua k;omega) (eq k)
 rw[same]
 change _+16*(2*U k-(e k+v4 i x Ndom)/2)+144*D+32*v4 i x r.l+128*l.uj4 x<=_
 unfold C0 at low
 omega
end
section
theorem uAiZ (u v w a e:Fin 4->K[X]) (r s:K[X]):
 μ u v w a*r+μ u v w e*s=μ u v w (fun j=>a j*r+e j*s):=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have mm (y:Fin 4->K[X]):(R.updateCol 0 y).det=μ u v w y:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 rw[<-mm,<-mm e,<-mm,show (fun j=>a j*r+e j*s)=r • a+s • e by funext j;simp;ring,
  Matrix.det_updateCol_add,Matrix.det_updateCol_smul,Matrix.det_updateCol_smul];ring
theorem xSE (x:F) (u v w a:Fin 4->K[X]) (L:Fin 4->ℤ) (d:ℤ)
 (ul:∀j,At4 i x (u j) (L j)) (vl:∀j,At4 i x (v j) (L j)) (wl:∀j,At4 i x (w j) (L j))
 (al:∀j,At4 i x (a j) (L j+d)):
 At4 i x (μ u v w a) ((∑j,L j)+d):=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 let c:Fin 4->ℤ:=![d,0,0,0]
 have e (j k:Fin 4):At4 i x (R j k) (L j+c k):=by
  fin_cases k<;>simp[R,c]
  ·exact al _
  ·exact ul _
  ·exact vl _
  ·exact wl _
 change At4 i x R.det _
 rw[Matrix.det_apply']
 apply Batch.jeU
 intro σ _
 have b:=uzy.xCu (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>L (σ j)+c j)
  (fun j _=>e (σ j) j)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ,show (∑j,c j)=d by simp[Fin.sum_univ_four,c]] at b
 simpa only [zero_add] using (a40 i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul b
def wxp (w:Fin 4->K) (c:Fin 4->K[X]) (j:Fin 4):=c j*(l.L (w j))^2
def wxn (w:Fin 4->K) (c:Fin 4->K[X]):=
 l.m0 w (l.wxp w c)*p.B 0+l.m1 w (l.wxp w c)*p.B 1
theorem FCN (w:Fin 4->K) (c:Fin 4->K[X]):
 l.wxn w c=μ (l.X0 w) (l.X1 w) (l.wxp w c) (fun j=>Rz (b:=b) (w j)):=by
 unfold wxn m0 m1
 rw[uAiZ]
 congr 1
 funext j
 unfold P0 P1 Rz Parts.BB part;ring
theorem muH60 (w:Fin 4->K) (hw:∀j,w j∈l.V)
 (c:Fin 4->K[X]) (fit:∀j,l.u2*l.X2 w j=l.u2*l.wxp w c j):
 ∃a:Fin 4->K[X],(∀j,∀x:F,At4 i x (a j) ((v4 i x (b.row (w j) (l.sub (hw j))).E+v4 i x Ndom)/2))/\
 l.wxn w c=μ (l.X0 w) (l.X1 w) (l.wxp w c) (fun j=>b.m (w j)*p.dd g (w j))+
 g.t*μ (l.X0 w) (l.X1 w) (l.wxp w c) a:=by
 obtain ⟨a,ah,h⟩:=xHT (l.X0 w) (l.X1 w) (l.wxp w c) (P0 (b:=b) w) (P1 (b:=b) w)
  l.u0 l.u1 l.u2 (g.h 0) (g.h 1) g.t g.tn (by
   intro j
   rw[<-fit]
   exact l.second _ (hw j))
 refine ⟨a,?_,?_⟩
 ·intro j x
  have t:=l.jBv (hw j) (a j) (by
   rw[show C ((w j)^q)^4*l.L (w j)^2=l.X2 w j by rfl,fit]
   exact ah j) x
  by_cases hit:1<=v4 i x Ndom
  ·exact (t.2 (.inr hit)).weaken (by have:=vnode i x;omega)
  exact t.1.weaken (by have:=vnn i x Ndom;omega)
 rw[<-h,<-sub_eq_iff_eq_add,sub_eq_add_neg,CharTwo.neg_eq]
 unfold wxn m0 m1
 rw[show ∀A B x y u v:K[X],A*x+B*y+(A*u+B*v)=A*(x+u)+B*(y+v) by intros;ring,uAiZ]
 congr 1
 funext j
 unfold P0 P1 Parts.dd Square.hz Parts.BB part
 ring
theorem dd60 (g:s.Square) (p:Parts (s:=s) r) (i:K→+*F) (x:F) (z:K):
 At4 i x (p.dd g z) ((v4 i x g.t+1)/2):=by
 intro n
 have d:g.t^2∣Ndom*(p.dd g z)^4:=by
  have t:g.t^2∣(p.FF z)^4:=by rw[show (4:ℕ)=2*2 from rfl,pow_mul];exact pow_dvd_pow_of_dvd (p.fd g z) _
  apply (dvd_add_right t).mp
  rw[<-p.jet g z];exact dvd_mul_right _ _
 have v:=vdvd i x (mul_ne_zero ndomN (pow_ne_zero _ n)) d
 rw[vpow i x g.tn,vmul i x ndomN (pow_ne_zero _ n),vpow i x n] at v
 have h:=vnode i x
 omega
end
section
theorem VN0 (w:Fin 4->K) (hw:∀j,w j∈l.V)
 (c:Fin 4->K[X]) (fit:∀j,l.u2*l.X2 w j=l.u2*l.wxp w c j)
 (ne:l.wxn w c≠0) (x:F):
 let U:=fun j=>v4 i x (l.L (w j))
 let y0:=fun j=>2*U j-v4 i x (b.m (w j))
 let V:=v4 i x (l.wxn w c)
 ∃j k:Fin 4,2*(∑a,U a)<=V+y0 j/\
  4*v4 i x g.t+16*(∑a,U a)<=8*V+4*y0 j+4*(2*U k-(v4 i x (b.row (w k) (l.sub (hw k))).E+v4 i x Ndom)/2):=by
 intro U y0 V
 let T:Fin 4->ℤ:=fun j=>2*U j
 obtain ⟨j,_,ym⟩:=Finset.exists_max_image Finset.univ y0 Finset.univ_nonempty
 let e:Fin 4->ℤ:=fun j=>v4 i x (b.row (w j) (l.sub (hw j))).E
 let Qeff:Fin 4->ℤ:=fun j=>T j-(e j+v4 i x Ndom)/2
 obtain ⟨k,_,um⟩:=Finset.exists_max_image Finset.univ Qeff Finset.univ_nonempty
 have jc (j':Fin 4):T j'-y0 j<=v4 i x (b.m (w j')):=by
  have e:=ym j' (Finset.mem_univ _)
  change 2*U j'-v4 i x (b.m (w j'))<=_ at e
  unfold T;omega
 have kc (j':Fin 4):T j'-(e j'+v4 i x Ndom)/2<=Qeff k:=um j' (Finset.mem_univ _)
 have a0 (j:Fin 4):At4 i x (l.X0 w j) (T j):=(a4 i x _).pow 2
 have a1 (j:Fin 4):At4 i x (l.X1 w j) (T j):=((a40 i x _).mul (a0 j)).weaken (by omega)
 have a2 (j:Fin 4):At4 i x (l.wxp w c j) (T j):=((a40 i x _).mul (a0 j)).weaken (by omega)
 have mu (d:ℤ) (z:Fin 4->K[X]) (h:∀j,At4 i x (z j) (T j+d)):
  At4 i x (μ (l.X0 w) (l.X1 w) (l.wxp w c) z) (2*(∑a,U a)+d):=by
  rw[Finset.mul_sum];exact xSE x _ _ _ _ T d a0 a1 a2 h
 have small:2*(∑a,U a)<=V+y0 j:=by
  have f:At4 i x (l.wxn w c) (2*(∑a,U a)+ -y0 j):=by
   rw[FCN]
   apply mu
   intro d
   have:=jc d
   exact ((a4 i x (b.m (w d))).mul (a40 i x _)).weaken (by omega)
  have:=f ne
  unfold V;omega
 obtain ⟨a,ah,ea⟩:=l.muH60 w hw c fit
 let τ:=v4 i x g.t
 have fbound:At4 i x (l.wxn w c) (2*(∑a,U a)+min ((τ+1)/2-y0 j) (τ-Qeff k)):=by
  rw[ea]
  apply At4.add
  ·apply mu
   intro d
   have:=jc d
   exact ((a4 i x (b.m (w d))).mul (dd60 g p i x (w d))).weaken (by unfold τ;omega)
  have g0:=mu (-(Qeff k)) a (fun d=>(ah d x).weaken (by have:=kc d;unfold e at this;omega))
  exact ((a4 i x _).mul g0).weaken (by unfold τ;omega)
 refine ⟨j,k,small,?_⟩
 have h:y0 j<=Qeff k:=by
  have k0:=kc j
  have m0:=l.qHd (hw j) x
  have fn:=vnn i x (f.b (w j))
  have ln:=vnn i x r.l
  have hx:=vnode i x
  unfold T e at k0
  unfold y0;omega
 have fd:=fbound ne
 change _<=_+4*Qeff k
 unfold τ at fd
 unfold V at *
 clear*-fd h small;omega
end
section
theorem uCsE (w:Fin 4->K) (hw:∀j,w j∈l.V)
 (c:Fin 4->K[X]) (fit:∀j,l.u2*l.X2 w j=l.u2*l.wxp w c j)
 (ne:l.wxn w c≠0) (x:F):
 16*v4 i x g.t+112*v4 i x (l.uhC (hw 0))+24*v4 i x r.l+64*l.uj4 x+48*(∑j,v4 i x (l.L (w j)))<=
 32*v4 i x (l.wxn w c)+8*v4 i x b.B+∑j,l.wt6 w hw x j:=by
 obtain ⟨j,k,lo,hi⟩:=l.VN0 w hw c fit ne x
 dsimp only at hi lo
 by_cases ht:0<v4 i x b.T
 ·have p0:=l.uCDu w hw j k x ht
  dsimp only at p0
  clear*-hi p0
  omega
 have h0:v4 i x b.T=0:=le_antisymm (not_lt.mp ht) (vnn ..)
 obtain ⟨nm,t0,tr,_⟩:=b.u7I (l.sub (hw 0)) x h0
 change v4 i x (l.uhC (hw 0))=0 at tr
 have c0:=Finset.single_le_sum (f:=l.wt6 w hw x) (fun j _=>l.uBh9 w hw x j) (Finset.mem_univ j)
 have u:=Finset.single_le_sum (f:=fun j=>v4 i x (l.L (w j))) (fun j _=>vnn ..) (Finset.mem_univ j)
 have bn:=vnn i x b.B
 have a:=l.FWe (hw j) x h0
 unfold wt6 at *
 have low:v4 i x r.l<=v4 i x Ndom:=by
  rw[(b.row _ (l.sub (hw 0))).lh]
  exact vdvd i x ndomN (LinearJet.Pencil.xkX _)
 have sp:l.uj4 x=0:=by
  unfold uj4
  apply if_neg
  intro mem
  have z:=(Finset.mem_filter.mp mem).1
  have eq:=(Multiset.mem_toFinset.mp z)
  have vz:=(mem_roots (mapN i g.tn)).mp eq
  have pos:=(vroot i x g.tn).mpr vz
  omega
 clear*-a u bn c0 tr t0 lo low nm sp;omega
theorem uBiB (w:Fin 4->K) (hw:∀j,w j∈l.V)
 {u:ℕ} (u0:∀j,(l.L (w j)).natDegree=u)
 (c:Fin 4->K[X]) (fit:∀j,l.u2*l.X2 w j=l.u2*l.wxp w c j)
 (ne:l.wxn w c≠0):
 16*g.t.natDegree+112*(l.uhC (hw 0)).natDegree+24*r.l.natDegree+64*l.uor.card+192*u<=
 32*(l.wxn w c).natDegree+8*b.B.natDegree+
  (∑j:Fin 4,(8*(whH (f:=f) (w j)).natDegree)):=by
 let R:K[X]->Finset F:=fun p=>(p.map i).roots.toFinset
 let G:Finset F:=((R g.t∪R r.l)∪R (l.uhC (hw 0)))∪Finset.univ.biUnion fun j=>R (l.L (w j))
 have p0:=Finset.sum_le_sum (s:=G) (fun x _=>l.uCsE w hw c fit ne x)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at p0
 have tt:=vFull i g.t G (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have lt:=vFull i r.l G (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have sub:l.uor⊆G:=(Finset.filter_subset _ _).trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have rebate:(∑ x∈G,l.uj4 x)=(l.uor.card:ℤ):=Rank3.u0D l.uor G sub
 have uu:=vFull i (l.uhC (hw 0)) G (Finset.subset_union_right.trans Finset.subset_union_left)
 have a0 (j:Fin 4) (_:j∈Finset.univ):∑x∈G,v4 i x (l.L (w j))=(u:ℤ):=by
  rw[vFull,u0]
  exact (Finset.subset_biUnion_of_mem (fun j=>R (l.L (w j))) (Finset.mem_univ j)).trans Finset.subset_union_right
 have a:=Finset.sum_congr (s₂:=Finset.univ) rfl a0
 rw[Finset.sum_comm] at a
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
 have d (j:Fin 4) (_:j∈Finset.univ):∑x∈G,l.wt6 w hw x j<=
  ((8*(whH (f:=f) (w j)).natDegree:ℕ):ℤ):=by
  unfold wt6
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (vSum ..) (by decide)
 have cost:=Finset.sum_le_sum d
 rw[Finset.sum_comm,<-Nat.cast_sum] at cost
 have hit:=vSum i (l.wxn w c) G
 have bb:=vSum i b.B G
 omega
theorem qMQ (w:Fin 4->K) (hw:∀j,w j∈l.V)
 (c:Fin 4->K[X]) (fit:∀j,l.u2*l.X2 w j=l.u2*l.wxp w c j)
 (ne:l.wxn w c≠0) (x:F):
 16*v4 i x g.t+144*v4 i x (l.uhC (hw 0))+32*v4 i x r.l+128*l.uj4 x+48*(∑j,v4 i x (l.L (w j)))<=
 32*v4 i x (l.wxn w c)+16*v4 i x b.B+∑j,l.wt6 w hw x j:=by
 obtain ⟨j,k,lo,hi⟩:=l.VN0 w hw c fit ne x
 dsimp only at hi lo
 by_cases ht:0<v4 i x b.T
 ·have p0:=l.qQb w hw j k x ht
  dsimp only at p0
  clear*-hi p0
  omega
 have h0:v4 i x b.T=0:=le_antisymm (not_lt.mp ht) (vnn ..)
 obtain ⟨nm,t0,tr,_⟩:=b.u7I (l.sub (hw 0)) x h0
 change v4 i x (l.uhC (hw 0))=0 at tr
 have c0:=Finset.single_le_sum (f:=l.wt6 w hw x) (fun j _=>l.uBh9 w hw x j) (Finset.mem_univ j)
 have u:=Finset.single_le_sum (f:=fun j=>v4 i x (l.L (w j))) (fun j _=>vnn ..) (Finset.mem_univ j)
 have bn:=vnn i x b.B
 have a:=l.FWe (hw j) x h0
 unfold wt6 at *
 have low:v4 i x r.l<=v4 i x Ndom:=by rw[(b.row _ (l.sub (hw 0))).lh];exact vdvd i x ndomN (LinearJet.Pencil.xkX _)
 have sp:l.uj4 x=0:=by
  unfold uj4;apply if_neg;intro mem
  have z:=(Finset.mem_filter.mp mem).1
  have pos:=(vroot i x g.tn).mpr ((mem_roots (mapN i g.tn)).mp (Multiset.mem_toFinset.mp z))
  omega
 clear*-a u bn c0 tr t0 lo low nm sp;omega
theorem qMs (w:Fin 4->K) (hw:∀j,w j∈l.V)
 {u:ℕ} (u0:∀j,(l.L (w j)).natDegree=u)
 (c:Fin 4->K[X]) (fit:∀j,l.u2*l.X2 w j=l.u2*l.wxp w c j)
 (ne:l.wxn w c≠0):
 16*g.t.natDegree+144*(l.uhC (hw 0)).natDegree+32*r.l.natDegree+128*l.uor.card+192*u<=
 32*(l.wxn w c).natDegree+16*b.B.natDegree+
  (∑j:Fin 4,(8*(whH (f:=f) (w j)).natDegree)):=by
 let R:K[X]->Finset F:=fun p=>(p.map i).roots.toFinset
 let G:Finset F:=((R g.t∪R r.l)∪R (l.uhC (hw 0)))∪Finset.univ.biUnion fun j=>R (l.L (w j))
 have p0:=Finset.sum_le_sum (s:=G) (fun x _=>l.qMQ w hw c fit ne x)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at p0
 have tt:=vFull i g.t G (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have lt:=vFull i r.l G (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have sub:l.uor⊆G:=(Finset.filter_subset _ _).trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have rebate:(∑ x∈G,l.uj4 x)=(l.uor.card:ℤ):=Rank3.u0D l.uor G sub
 have uu:=vFull i (l.uhC (hw 0)) G (Finset.subset_union_right.trans Finset.subset_union_left)
 have a0 (j:Fin 4) (_:j∈Finset.univ):∑x∈G,v4 i x (l.L (w j))=(u:ℤ):=by
  rw[vFull,u0]
  exact (Finset.subset_biUnion_of_mem (fun j=>R (l.L (w j))) (Finset.mem_univ j)).trans Finset.subset_union_right
 have a:=Finset.sum_congr (s₂:=Finset.univ) rfl a0
 rw[Finset.sum_comm] at a
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
 have d (j:Fin 4) (_:j∈Finset.univ):∑x∈G,l.wt6 w hw x j<=((8*(whH (f:=f) (w j)).natDegree:ℕ):ℤ):=by
  unfold wt6
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (vSum ..) (by decide)
 have cost:=Finset.sum_le_sum d
 rw[Finset.sum_comm,<-Nat.cast_sum] at cost
 have hit:=vSum i (l.wxn w c) G
 have bb:=vSum i b.B G
 omega
end
section
open uzv
def jh7 (z:K):=b.m z/l.L z
theorem xG8 {z:K} (hz:z∈l.V):l.L z*l.jh7 z=b.m z:=by
 apply EuclideanDomain.mul_div_cancel' (l.ln hz)
 apply utX i (l.ln hz)
 intro x _
 have h:=l.xou hz x
 have v:=l.qHd hz x
 have b0:=vnn i x (f.b z)
 have l0:=vnn i x r.l
 omega
theorem qn65 {z:K} (hz:z∈l.V):l.jh7 z≠0:=by
 exact right_ne_zero_of_mul (show l.L z*l.jh7 z≠0 by rw[l.xG8 hz];exact b.mn (l.sub hz))
theorem uDys {z:K} (hz:z∈l.V):4*(b.row z (l.sub hz)).D.n3<=b.B.natDegree:=by
 let y:=b.row z (l.sub hz)
 let T:=loc (Twin.ueZ y.D)
 have dv:T^4∣b.B:=by
  apply utX i (pow_ne_zero _ (udS _))
  intro x _
  rw[vpow i x (show T≠0 from udS _)]
  by_cases gt:0<v4 i x T
  ·have ht:0<v4 i x b.T:=by
    have p0:=(b.uuz (l.sub hz) x).1
    change v4 i x T<=_ at p0
    rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn]
    have:=vnn i x (p.FF b.y)
    have:=vnn i x g.t
    omega
   have p0:=(b.u9A (l.sub hz) x ht gt).1
   have p1:=b.uig z (l.sub hz) x ht
   change _+2*v4 i x T<=_ at p1
   have e:v4 i x T=1:=(Twin.ukH i x gt).2
   omega
  have:=vnn i x b.B
  omega
 have h:=natDegree_le_of_dvd dv b.bn
 rw[natDegree_pow,show T.natDegree=y.D.n3 from Twin.urk] at h
 exact h
theorem Ff9 {z:K} (hz:z∈l.V):
 2*((l.jh7 z).natDegree+(l.L z).natDegree)<=b.κ+r.l.natDegree+(b.row z (l.sub hz)).E.natDegree:=by
 have e:=congrArg natDegree (l.xG8 hz)
 rw[natDegree_mul (l.ln hz) (l.qn65 hz),Nat.add_comm] at e
 rw[e]
 let a:=b.row z (l.sub hz)
 rw[b.me (l.sub hz)]
 change 2*a.m.natDegree<=b.κ+r.l.natDegree+a.E.natDegree
 have sm:=a.w.deg_m
 rw[<-a.lh] at sm
 have me:=congrArg natDegree a.c.m2
 rw[natDegree_pow,natDegree_mul a.w.m0 a.w.en] at me
 rw[wg0.m,natDegree_mul a.w.γn a.c.nn,natDegree_C,zero_add]
 have st:ub2.cost a.D+r.l.natDegree=b.κ:=b.sameκ z (l.sub hz)
 unfold wg0.E;omega
include l in
theorem uBF3 (j:Fin 2):g.t∣(g.h j+p.B j)^2:=by
 have dv (z:K):g.t∣(p.dd g z)^2:=by
  apply utX i g.tn
  intro x n
  have nn:p.dd g z≠0:=by intro e;apply n;rw[e,zero_pow (by decide:2≠0)]
  rw[vpow i x nn]
  have:=dd60 g p i x z nn
  omega
 have qp:0<q:=by have:=l.qual;omega
 have h0:=dv 0
 rw[de,zero_pow qp.ne',map_zero,zero_mul,add_zero] at h0
 fin_cases j
 ·exact h0
 have h1:=dv 1
 rw[de,one_pow,map_one,one_mul,add_pow_char _ _ 2] at h1
 exact (dvd_add_right h0).mp h1
set_option maxHeartbeats 650000 in
private theorem FrV (x:F) (P Q:K[X]) {n:ℤ}
 (a:At4 i x P n) (b:At4 i x Q n):
 At4 i x (EuclideanDomain.gcd P Q) n:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab]
 exact ((a.mul (a40 i x _)).weaken (by omega)).add
  ((b.mul (a40 i x _)).weaken (by omega))
theorem jqz {z:K} (hz:z∈l.V):
 ∃R:K[X],R≠0/\∀w∈l.V,∀x:F,v4 i x R<=v4 i x r.l/\
  (0<v4 i x R↔0<v4 i x r.l/\v4 i x (f.a w)=0/\v4 i x (f.b w)=0):=by
 let A:=f.a z*f.b z
 have an:A≠0:=mul_ne_zero (f.an _ (b.sub (l.sub hz))) (b.row _ (l.sub hz)).zpj
 let C₀:=EuclideanDomain.gcd r.l A
 obtain ⟨R,hr⟩:C₀∣r.l:=EuclideanDomain.gcd_dvd_left ..
 have nz:C₀*R≠0:=by rw[<-hr];exact wg0.low
 have rn:=right_ne_zero_of_mul nz
 have cn:=left_ne_zero_of_mul nz
 refine ⟨R,rn,?_⟩
 intro w hw x
 have h:=congrArg (v4 i x) hr
 rw[vmul i x cn rn] at h
 have c:=vnn i x C₀
 refine ⟨by omega,?_⟩
 by_cases hl:0<v4 i x r.l
 case neg=>omega
 have e:v4 i x r.l<=v4 i x Ndom:=by
  rw[(b.row _ (l.sub hz)).lh]
  exact vdvd i x ndomN (LinearJet.Pencil.xkX _)
 have n:=vnode i x
 have ht:0<v4 i x b.T:=by
  rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn]
  have:=vnn i x g.t
  have:=vnn i x (p.FF b.y)
  omega
 rw[b.sameA _ (l.sub hw) _ (l.sub hz) x ht,(b.same _ (l.sub hw) _ (l.sub hz) x ht).1]
 have ub:=vdvd i x an (show C₀∣A from EuclideanDomain.gcd_dvd_right ..)
 have lo:=FrV (i:=i) x r.l A ((a4 i x _).weaken (min_le_left _ (v4 i x A))) ((a4 i x _).weaken (min_le_right _ _)) cn
 change _<=v4 i x C₀ at lo
 have v:=vmul i x (f.an _ (b.sub (l.sub hz))) (b.row _ (l.sub hz)).zpj
 have:=vnn i x (f.a z)
 have:=vnn i x (f.b z)
 unfold A at lo ub
 omega
theorem xJG {R:K[X]} (rn:R≠0)
 (low:∀w∈l.V,∀x:F,v4 i x R<=v4 i x r.l/\
  (0<v4 i x R↔0<v4 i x r.l/\v4 i x (f.a w)=0/\v4 i x (f.b w)=0)):
 R∣l.u0/\R∣l.u1/\R∣l.u2:=by
 have dv (z:K) (hz:z∈l.V):R∣l.u0+l.u1*zc47 q z+l.u2*(zc47 q z)^2:=by
  apply utX i rn
  intro x nn
  by_cases pos:0<v4 i x R
  case neg=>exact le_trans (not_lt.mp pos) (vnn ..)
  obtain ⟨ll,aa,bb⟩:=(low z hz x).2.mp pos
  have ln:v4 i x r.l<=v4 i x Ndom:=by
   rw[(b.row _ (l.sub hz)).lh]
   exact vdvd i x ndomN (LinearJet.Pencil.xkX _)
  have lt:=(low z hz x).1
  have n:=vnode i x
  obtain ⟨D,eq⟩:=l.second z hz
  let k:=v4 i x R+2*v4 i x (l.L z)
  have m:=l.qHd hz x
  have a:=l.L60 hz x
  have m0:At4 i x (b.m z) k:=(a4 i x _).weaken (by unfold k;omega)
  have d0:=((l.jBv hz D eq x).2 (.inr (by omega))).weaken (show k<=_ by unfold k;omega)
  let YY:=l.u0+l.u1*zc47 q z+l.u2*(zc47 q z)^2
  have cost:At4 i x (YY*l.L z^2) k:=by
   rw[show YY*l.L z^2=g.t^2*D-(g.t*g.h 0+g.t*g.h 1*C (z^q))*b.m z by
    unfold YY zc47;linear_combination eq]
   rw[sub_eq_add_neg,CharTwo.neg_eq]
   exact (((a40 i x _).mul d0).weaken (by omega)).add (((a40 i x _).mul m0).weaken (by omega))
  have v:=cost (mul_ne_zero nn (pow_ne_zero 2 (l.ln hz)))
  rw[vmul i x nn (pow_ne_zero 2 (l.ln hz)),vpow i x (l.ln hz)] at v
  unfold k at v
  omega
 obtain ⟨w⟩:=Function.Embedding.nonempty_of_card_le
  (show Fintype.card (Fin 3)<=Fintype.card ↥l.V by simp;have:=l.size;omega)
 let XX (j:Fin 3):=zc47 q (w j).val
 have dist (j k:Fin 3) (h:j≠k):IsUnit (XX j-XX k):=uoh l.qual ((Subtype.val_injective.comp w.injective).ne h)
 have step (j k:Fin 3) (h:j≠k):R∣l.u1+l.u2*(XX j+XX k):=by
  apply (dist j k h).dvd_mul_left.mp
  rw[show (XX j-XX k)*(l.u1+l.u2*(XX j+XX k))=(l.u0+l.u1*XX j+l.u2*XX j^2)-(l.u0+l.u1*XX k+l.u2*XX k^2) by ring]
  exact dvd_sub (dv _ (w j).prop) (dv _ (w k).prop)
 have d2:R∣l.u2:=by
  apply (dist 1 2 (by decide)).dvd_mul_left.mp
  rw[show (XX 1-XX 2)*l.u2=(l.u1+l.u2*(XX 0+XX 1))-(l.u1+l.u2*(XX 0+XX 2)) by ring]
  exact dvd_sub (step 0 1 (by decide)) (step 0 2 (by decide))
 have d1:R∣l.u1:=(dvd_add_left (dvd_mul_of_dvd_left d2 _)).mp (step 0 1 (by decide))
 exact ⟨(dvd_add_left (dvd_mul_of_dvd_left d1 _)).mp ((dvd_add_left (dvd_mul_of_dvd_left d2 _)).mp (dv _ (w 0).prop)),d1,d2⟩
private theorem oddFactor {z:K} (hz:z∈l.V):
 ∃P τ:K[X],P*τ=g.t/\∀w∈l.V,∀hw:w∈l.V,∀x:F,
  v4 i x P<=1/\(0<v4 i x P ↔ 0<v4 i x g.t/\0<v4 i x (f.a w)/\
   v4 i x (b.row w (l.sub hw)).E%2=1):=by
 let y:=b.row z (l.sub hz)
 let H:=denominator y.E
 let P:=EuclideanDomain.gcd g.t (EuclideanDomain.gcd (f.a z) H)
 have pt:P∣g.t:=EuclideanDomain.gcd_dvd_left ..
 have pa:P∣f.a z:=(EuclideanDomain.gcd_dvd_right ..).trans (EuclideanDomain.gcd_dvd_left ..)
 have ph:P∣H:=(EuclideanDomain.gcd_dvd_right ..).trans (EuclideanDomain.gcd_dvd_right ..)
 have pn:=ne_zero_of_dvd_ne_zero g.tn pt
 have hn:H≠0:=(uta y.E y.en).1
 obtain ⟨τ,eq⟩:=pt
 refine ⟨P,τ,eq.symm,?_⟩
 intro w _ hw x
 have hd:v4 i x H=v4 i x y.E%2:=by
  unfold H v4 mult
  rw[uAk9 i _ y.en]
  clear * - hn;omega
 have h:=vdvd i x hn ph
 refine ⟨by clear * - hd h;omega,?_⟩
 by_cases ht:0<v4 i x g.t
 ·have pos:0<v4 i x b.T:=by
   rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn]
   have n:=vnn i x Ndom
   have r:=vnn i x (p.FF b.y)
   clear * - ht n r
   omega
  have he:=b.VeJ (l.sub hw) (l.sub hz) x pos
  have ha:=b.sameA _ (l.sub hw) _ (l.sub hz) x pos
  have av:=vdvd i x (f.an _ (b.sub (l.sub hz))) pa
  change _%4=v4 i x y.E%4 at he
  constructor
  ·intro hp
   clear * - ht ha he av hd h hp
   omega
  rintro ⟨_,aa,ee⟩
  change 1<=v4 i x P
  exact FrV x _ _ (fun _=>ht) (FrV x _ _ (fun _=>by rw[<-ha];exact aa)
   (fun _=>by clear * - hd he ee;omega)) pn
 have hv:=vdvd i x g.tn (show P∣g.t from ⟨τ,eq⟩)
 clear * - ht hv
 omega
private theorem uDI2 (u a c n e d f z:ℤ)
 (un:0<=u) (ac:a<=c+1) (ev:c%2=0) (cn:0<=c)
 (au:4*u<=a+e) (ue:2*u<=e) (ne:e<=2*n)
 (base:e/2+f<=d) (sharp:e%4=3\/0<z->(e+1)/2<=d)
 (fn:0<=f) (fp:0<f->f=1/\1<=u/\2*u<e)
 (common:3<=a->(e+1)/2<=d\/min (2*u) n<=d)
 (zn:0<=z) (zero:0<z->z=1/\1<=u/\2*u<e):
 let r:=max (max (u+z) (u+f)) (2*u-c/2)
 r<=2*u/\r<=n/\r<=d:=by
 intro r
 have ub:u+z<=2*u/\u+z<=n/\u+z<=d:=by
  clear * - un zn zero ue ne base fn sharp
  by_cases hz:0<z
  ·have:=sharp (Or.inr hz);omega
  omega
 have hf:u+f<=2*u/\u+f<=n/\u+f<=d:=by
  clear * - un fn fp ue ne base
  by_cases pos:0<f
  ·have:=fp pos;omega
  omega
 have hit:2*u-c/2<=d:=by
  clear * - un ac ev cn au ue ne base sharp fn common
  by_cases h:3<=a
  ·rcases common h with q|q<;>omega
  by_cases h:e%4=3
  ·have:=sharp (Or.inl h);omega
  omega
 unfold r;clear * - ub hf hit au cn ac ev ue ne un;omega
open uzv
set_option maxHeartbeats 2600000 in
theorem uCbn {z:K} (hz:z∈l.V) {Φ τ:K[X]} (factor:Φ*τ=g.t)
 (part:∀x:F,v4 i x Φ<=1/\(0<v4 i x Φ ↔ 0<v4 i x g.t/\0<v4 i x (f.a z)/\
  v4 i x (b.row z (l.sub hz)).E%2=1))
 {ZZ E₀ E₁ E₂:K[X]} (zn:ZZ≠0)
 (low:∀w∈l.V,∀x:F,v4 i x ZZ<=v4 i x r.l/\
  (0<v4 i x ZZ↔0<v4 i x r.l/\v4 i x (f.a w)=0/\v4 i x (f.b w)=0))
 (z0:l.u0=ZZ*E₀) (z1:l.u1=ZZ*E₁) (z2:l.u2=ZZ*E₂) {Emax:ℕ}
 (em:∀w∈l.V,∀hw:w∈l.V,(b.row w (l.sub hw)).E.natDegree<=Emax):
 ∃G A M:K[X],G*A=l.L z^2/\G*(ZZ*M)=b.m z/\A≠0/\M≠0/\
  A.natDegree+Φ.natDegree<=(l.L z).natDegree/\
  2*A.natDegree<=(whH (f:=f) z).natDegree/\
  2*(M.natDegree+(l.L z).natDegree+(b.row z (l.sub hz)).D.n3)<=b.κ+r.l.natDegree+(b.row z (l.sub hz)).E.natDegree/\
  ((∀w∈l.V,(b.κ-r.l.natDegree)+Emax+1+3000+2*(whH (f:=f) w).natDegree<2*((denominator (f.a w)).natDegree+(l.L w).natDegree))->2*M.natDegree+4*(b.row z (l.sub hz)).D.n3<=b.κ+b.B.natDegree)/\
  ∀c:K[X],l.u2*(C (z^q)^4*l.L z^2)=l.u2*(c*l.L z^2)->
   rowrel g.t τ (g.h 0) (g.h 1) E₀ E₁ E₂ (uzv.row M (C (z^q)) A c):=by
 obtain ⟨D,eq⟩:=l.second z hz
 let G:=EuclideanDomain.gcd (l.L z^2) (EuclideanDomain.gcd (b.m z) (D*Φ))
 have ga:G∣l.L z^2:=EuclideanDomain.gcd_dvd_left _ _
 have gm:G∣b.m z:=(EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
 have gd:G∣D*Φ:=(EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right _ _)
 have gn:=ne_zero_of_dvd_ne_zero (b.mn (l.sub hz)) gm
 obtain ⟨A,eA⟩:=ga
 obtain ⟨M,eM⟩:=gm
 obtain ⟨R,eR⟩:=gd
 have an:=right_ne_zero_of_mul (show G*A≠0 by rw[<-eA];exact pow_ne_zero _ (l.ln hz))
 have mn:=right_ne_zero_of_mul (show G*M≠0 by rw[<-eM];exact b.mn (l.sub hz))
 let T:=l.uhC hz
 let E:=(b.row z (l.sub hz)).E
 let C₀:=whH (f:=f) z
 have localBound (x:F):
  v4 i x (l.L z)+v4 i x T<=v4 i x G/\
  v4 i x (l.L z)+v4 i x Φ<=v4 i x G/\
  4*v4 i x (l.L z)<=2*v4 i x G+v4 i x C₀:=by
  obtain ⟨ac,ev⟩:=l.ViT hz x
  have ve:3*v4 i x T<=v4 i x E:=(b.uuz (l.sub hz) x).2
  have vt:0<v4 i x T->v4 i x Ndom=1/\v4 i x T=1:=fun hv=>Twin.ukH i x hv
  have vn:=vnn i x T
  have vs:v4 i x T<=1:=by by_cases h:0<v4 i x T;exact (vt h).2.le;omega
  have nn:v4 i x E<=2*v4 i x (b.m z):=by
   have mv:=l.qHd hz x
   have:=vnn i x (f.b z)
   have:=vnn i x r.l
   unfold E;omega
  let u:=v4 i x (l.L z)
  let w:=max (max (u+v4 i x T) (u+v4 i x Φ)) (2*u-v4 i x C₀/2)
  have un:=vnn i x (l.L z)
  have cn:=vnn i x Φ
  have fp:0<v4 i x Φ->v4 i x Φ=1/\1<=u/\2*u<v4 i x E:=by
   intro hp
   obtain ⟨_,pa,pe⟩:=(part x).2.mp hp
   have ub:=(part x).1
   have jm:=l.jMH hz x
   have xu:=l.xou hz x
   dsimp only at jm
   clear * - hp pa pe ub jm xu
   unfold E u
   omega
  have triple (ht:0<v4 i x T):v4 i x T=1/\1<=u/\2*u<v4 i x E:=by
   obtain ⟨da,db⟩:=b.u0B (l.sub hz) (l.sub hz)
   have div:T∣l.L z:=l.div71 z hz T (by
    rw[b.ua (l.sub hz)]
    exact dvd_add da (dvd_mul_of_dvd_right db _)) db
   have ul:=vdvd i x (l.ln hz) div
   have h:=(b.row z (l.sub hz)).w.uA2d i x
   rw[<-(b.row z (l.sub hz)).a] at h
   change v4 i x (f.a z)-v4 i x (f.a z)%2+3*v4 i x T<=v4 i x E at h
   have lu:=l.L60 hz x
   change 4*u<=v4 i x (f.a z)+v4 i x E at lu
   have:=vt ht
   clear * - ht this ul h lu
   unfold u;unfold u at lu;omega
  have bound (d:ℤ) (lo:v4 i x E/2+v4 i x Φ<=d)
   (hi:v4 i x E%4=3\/0<v4 i x T->(v4 i x E+1)/2<=d)
   (common:3<=v4 i x (f.a z)->(v4 i x E+1)/2<=d\/min (2*u) (v4 i x (b.m z))<=d):
   w<=2*u/\w<=v4 i x (b.m z)/\w<=d:=
   uDI2 u _ _ _ _ d (v4 i x Φ) _ un ac ev (vnn ..) (l.L60 hz x) (l.xou hz x) nn lo hi cn fp common vn triple
  have ne:=vnn i x E
  have ub:=bound (v4 i x E+v4 i x Φ) (by clear * - ne;omega) (by clear * - ne cn;omega) (by intro h;left;clear * - ne cn;omega)
  have hD:At4 i x (D*Φ) w:=by
   intro dn'
   have dn:=left_ne_zero_of_mul dn'
   rw[vmul i x dn (right_ne_zero_of_mul dn')]
   obtain ⟨q0,q1⟩:=l.jBv hz D eq x
   apply (bound _ (add_le_add (q0 dn) le_rfl) ?_ ?_).2.2
   ·intro h
    exact (q1 (h.imp_right (fun t=>(vt t).1.symm.le)) dn).trans (le_add_of_nonneg_right cn)
   intro he
   by_cases ht:0<v4 i x g.t
   ·left
    have hh:=q0 dn
    have pos:=(part x).2
    clear * - ht he hh pos cn
    unfold E
    omega
   right
   let j:=min (2*u) (v4 i x (b.m z))
   have us:At4 i x (l.L z^2) j:=by intro _;rw[vpow i x (l.ln hz)];unfold j u;omega
   have mv:At4 i x (b.m z) j:=fun _=>min_le_right _ _
   have fac (P Q:K[X]) (h:At4 i x Q j):At4 i x (P*Q) j:=((a40 _ _ P).mul h).weaken (by omega)
   have lim:At4 i x (g.t^2*D) j:=by
    rw[<-eq]
    exact ((((fac _ _ us).add (fac _ _ (fac _ _ us))).add (fac _ _ (fac _ _ us))).add
     (fac _ _ mv)).add (fac _ _ (fac _ _ mv))
   have q:=lim (mul_ne_zero (pow_ne_zero _ g.tn) dn)
   rw[vmul i x (pow_ne_zero _ g.tn) dn,vpow i x g.tn] at q
   change j<=_
   clear * - ht q cn
   omega
  have sq:At4 i x (l.L z^2) w:=by
   intro _
   rw[vpow i x (l.ln hz)]
   simpa only[Nat.cast_ofNat] using ub.1
  have gw:w<=v4 i x G:=FrV x _ _ sq (FrV x _ _ (fun _=>ub.2.1) hD) gn
  unfold w u at gw
  clear * - gw
  omega
 let Sites:=(((l.L z).map i).roots.toFinset ∪ (T.map i).roots.toFinset) ∪ (Φ.map i).roots.toFinset
 have p0:=Finset.sum_le_sum (s:=Sites) (fun x _=>(localBound x).1)
 have p1:=Finset.sum_le_sum (s:=Sites) (fun x _=>(localBound x).2.2)
 have p2:=Finset.sum_le_sum (s:=Sites) (fun x _=>(localBound x).2.1)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at p1 p0 p2
 have ll:=vFull i (l.L z) Sites (Finset.subset_union_left.trans Finset.subset_union_left)
 have tt:=vFull i T Sites (Finset.subset_union_right.trans Finset.subset_union_left)
 have pp:=vFull i Φ Sites Finset.subset_union_right
 have cc:=vSum i C₀ Sites
 have gg:=vSum i G Sites
 have ca:=congrArg natDegree eA
 rw[natDegree_pow,natDegree_mul gn an] at ca
 have cm:=congrArg natDegree eM
 rw[natDegree_mul gn mn,<-l.xG8 hz,natDegree_mul (l.ln hz) (l.qn65 hz)] at cm
 have d:=l.Ff9 hz
 have td:T.natDegree=(b.row z (l.sub hz)).D.n3:=Twin.urk
 have nod (x:F):v4 i x r.l<=v4 i x Ndom:=by
  rw[(b.row _ (l.sub hz)).lh]
  exact vdvd i x ndomN (LinearJet.Pencil.xkX _)
 have take (x:F) (pos:0<v4 i x ZZ):v4 i x G+v4 i x ZZ<=v4 i x (b.m z)/\At4 i x D (v4 i x G+v4 i x ZZ):=by
  obtain ⟨ll,aa,bb⟩:=(low z hz x).2.mp pos
  have h0:=(low z hz x).1
  have h1:=nod x
  have h2:=vnode i x
  have mv:=l.qHd hz x
  have lu:=l.L60 hz x
  have gd0:=vdvd i x (pow_ne_zero 2 (l.ln hz)) (show G∣l.L z^2 from ⟨A,eA⟩)
  rw[vpow i x (l.ln hz)] at gd0
  have jp:1<=v4 i x Ndom:=by clear * - ll h1;omega
  have bd:=(l.jBv hz D eq x).2 (.inr jp)
  clear * - h0 h1 h2 aa bb mv lu gd0 pos bd
  exact ⟨by omega,bd.weaken (by omega)⟩
 have mz:ZZ∣M:=by
  apply utX i zn
  intro x _
  by_cases pos:0<v4 i x ZZ
  ·have h:=(take x pos).1
   rw[eM,vmul i x gn mn] at h
   clear * - h;omega
  exact (not_lt.mp pos).trans (vnn ..)
 have rz:ZZ∣R:=by
  apply utX i zn
  intro x nr
  by_cases pos:0<v4 i x ZZ
  ·have h:=((take x pos).2.mul (a40 i x Φ))
    (show D*Φ≠0 by rw[eR];exact mul_ne_zero gn nr)
   rw[eR,vmul i x gn nr] at h
   clear * - h;omega
  exact (not_lt.mp pos).trans (vnn ..)
 obtain ⟨M₀,mz⟩:=mz
 obtain ⟨R₀,rz⟩:=rz
 have mn0:=right_ne_zero_of_mul (show ZZ*M₀≠0 by rw[<-mz];exact mn)
 have dm:=congrArg natDegree mz
 rw[natDegree_mul zn mn0] at dm
 refine ⟨G,A,M₀,eA.symm,by rw[<-mz,<-eM],an,mn0,by clear * - p2 pp ll gg ca;omega,?_,by clear * - p0 ll tt gg td cm dm d;omega,?_,?_⟩
 ·change _<=C₀.natDegree
  clear * - p1 ll gg cc ca
  omega
 ·intro wide
  have bound (x:F):v4 i x E+v4 i x r.l+4*v4 i x T<=2*v4 i x G+2*v4 i x ZZ+v4 i x b.B:=by
   let j:=(v4 i x E+v4 i x r.l+4*v4 i x T-2*v4 i x ZZ-v4 i x b.B+1)/2
   have ub:v4 i x E<=4*v4 i x (l.L z)+v4 i x b.B+v4 i x r.l:=l.uBi6 em wide hz x
   have nn:=vnn i x b.B
   have nl:=vnn i x r.l
   have nb:=vnn i x (f.b z)
   have nt:=vnn i x T
   have nz:=vnn i x ZZ
   have mv:2*v4 i x (b.m z)=v4 i x (f.b z)+v4 i x r.l+v4 i x E:=l.qHd hz x
   have get:j<=2*v4 i x (l.L z)/\j<=v4 i x (b.m z)/\At4 i x D j:=by
    have h0:=nod x
    have h1:=vnode i x
    have tv:=b.uuz (l.sub hz) x
    change v4 i x T<=_/\_ at tv
    by_cases pos:0<v4 i x Ndom
    ·have ht:0<v4 i x b.T:=by
      rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn]
      have:=vnn i x g.t
      have:=vnn i x (p.FF b.y)
      omega
     have p0:=b.uig z (l.sub hz) x ht
     change _+2*v4 i x T<=_ at p0
     have oa:=l.jMH hz x
     dsimp only at oa
     have na:=vnn i x (f.a z)
     have dv:=(l.jBv hz D eq x).2 (.inr pos)
     have tr:0<v4 i x T->v4 i x T=1/\v4 i x r.l=0/\1<=v4 i x (f.a z)/\2<=v4 i x (f.b z):=by
      intro y
      have ha:=((b.row _ (l.sub hz)).w.u9E i x y).1
      rw[<-(b.row _ (l.sub hz)).a] at ha
      have ll:=Twin.xvU i x y
      rw[<-(b.row _ (l.sub hz)).lh] at ll
      exact ⟨(Twin.ukH i x y).2,ll,ha,(b.u9A (l.sub hz) x ht y).1⟩
     have zc:=(low z hz x).2
     change v4 i x (f.a z)+v4 i x E<=_ at oa
     have e1:j<=2*v4 i x (l.L z)/\j<=v4 i x (b.m z)/\j<=(v4 i x E+1)/2:=by
      clear * - h0 h1 tv pos p0 oa na nn nb nt nl nz mv tr zc
      unfold j
      by_cases y:0<v4 i x T
      ·obtain ⟨_,_,_,_⟩:=tr y;omega
      by_cases z0:0<v4 i x ZZ<;>omega
     exact ⟨e1.1,e1.2.1,dv.weaken e1.2.2⟩
    have us:At4 i x (l.L z^2) j:=by intro _;rw[vpow i x (l.ln hz)];clear * - h0 tv pos nn nz ub;unfold j;omega
    have mm:At4 i x (b.m z) j:=by intro _;clear * - h0 tv pos mv nb nn nz;unfold j;omega
    refine ⟨by unfold j;omega,mm (b.mn (l.sub hz)),?_⟩
    intro dn
    by_cases ht:0<v4 i x b.T
    ·have h:=b.bv z (l.sub hz) x ht
     have lo:v4 i x E/2<=v4 i x D:=(l.jBv hz D eq x).1 dn
     clear * - h0 tv pos lo nz h mv nb nl
     unfold j;omega
    have t0:=(b.u7I (l.sub hz) x (le_antisymm (not_lt.mp ht) (vnn ..))).2.1
    have fac (P Q:K[X]) (h:At4 i x Q j):At4 i x (P*Q) j:=((a40 _ _ P).mul h).weaken (by omega)
    have lim:At4 i x (g.t^2*D) j:=by
     rw[<-eq]
     exact ((((fac _ _ us).add (fac _ _ (fac _ _ us))).add (fac _ _ (fac _ _ us))).add
      (fac _ _ mm)).add (fac _ _ (fac _ _ mm))
    have q:=lim (mul_ne_zero (pow_ne_zero _ g.tn) dn)
    rw[vmul i x (pow_ne_zero _ g.tn) dn,vpow i x g.tn] at q
    change j<=_
    clear * - q t0
    omega
   have us:At4 i x (l.L z^2) j:=by intro _;rw[vpow i x (l.ln hz)];have:=get.1;omega
   have mm:At4 i x (b.m z) j:=fun _=>get.2.1
   have dm:At4 i x (D*Φ) j:=((get.2.2).mul (a40 i x Φ)).weaken (by rw[add_zero])
   have gj:j<=v4 i x G:=FrV x _ _ us (FrV x _ _ mm dm) gn
   unfold j at gj
   clear * - gj
   omega
  let S:=((E.map i).roots.toFinset ∪ (r.l.map i).roots.toFinset) ∪ (T.map i).roots.toFinset
  have eg:=Finset.sum_le_sum (s:=S) fun x _=>bound x
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at eg
  rw[vFull i E S (Finset.subset_union_left.trans Finset.subset_union_left),
   vFull i r.l S (Finset.subset_union_right.trans Finset.subset_union_left),
   vFull i T S Finset.subset_union_right] at eg
  have v1:=vSum i G S
  have v2:=vSum i b.B S
  have v3:=vSum i ZZ S
  clear*-eg v1 v2 v3 d cm dm td
  unfold E at eg;omega
 intro c fit
 have scale:g.t^2*D=g.t*τ*(G*R):=by
  rw[<-eR]
  linear_combination -g.t*D*factor
 rw[fit,eA,eM,scale,mz,rz,z0,z1,z2] at eq
 refine ⟨R₀,?_⟩
 apply mul_left_cancel₀ (mul_ne_zero gn zn)
 change G*ZZ*(g.t*g.h 0*M₀+g.t*g.h 1*(C (z^q)*M₀)+E₀*A+E₁*(C (z^q)^2*A)+E₂*(c*A))=_
 linear_combination eq
theorem gap73 {k L v e B u u₀ t r x₀ x₁:ℕ}
 (tv:4*v<=B) (u_le:u+r<=u₀) (uc:u₀<=58775) (lo:3*v<=e) (joint:e+2097166+8*v<=7*k+L)
 (h₀:4*x₀+2097156+B<=2*(t+L)+4*k)
 (h₁:4*x₁+2097156+B<=2*(t+L)+4*k)
 (done:2097156+B+4*v+2*r<=6*k+4*L+2*e+2*u+300->6*k+2*L+B+6*u+2*r+300<2097156+8*v):
 let old:=(k+L+e)/2-u₀-v
 let m:=if 2097156+B+4*v+2*r<=6*k+4*L+2*e+2*u+300 then min old ((k+B-4*v)/2) else old
 m+3*u+max m u+2*max x₀ x₁+150+r<t:=by
 intro old m
 have low:u<=old:=by unfold old;omega
 have up:2*old+2*u₀+2*v<=k+L+e:=by unfold old;omega
 have a:u<=(k+B-4*v)/2:=by omega
 unfold m
 split
 ·rename_i h
  have b:=done h
  rw[max_eq_left (le_min low a)]
  omega
 rw[max_eq_left low]
 omega
open uzv
theorem uDGr (w:Fin 4->K) (hw:∀j,w j∈l.V)
 (same:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree)
 (c:Fin 4->K[X]) (cd:∀j,(c j).natDegree=0)
 (fit:∀j,l.u2*l.X2 w j=l.u2*l.wxp w c j)
 {z:K} (hz:z∈l.V)
 (em:∀j∈l.V,∀h:j∈l.V,(b.row j (l.sub h)).E.natDegree<=(b.row z (l.sub hz)).E.natDegree)
 {z₀:K} (hz₀:z₀∈l.V)
 (cm:∀y∈l.V,(whH (f:=f) y).natDegree<=(whH (f:=f) z₀).natDegree)
 (large:¬12*b.κ+2*r.l.natDegree+4*(b.row z (l.sub hz)).E.natDegree+8*(whH (f:=f) z₀).natDegree<=4194310+28*(b.row z (l.sub hz)).D.n3+16*l.uor.card)
 (uCR2:¬12*b.κ+4*(b.row z (l.sub hz)).E.natDegree+2*b.B.natDegree+8*(whH (f:=f) z₀).natDegree<=4194310+36*(b.row z (l.sub hz)).D.n3+32*l.uor.card):
 l.wxn w c=0:=by
 let y:=b.row z (l.sub hz)
 let u₀:=(l.L z).natDegree
 obtain ⟨Φ,τ,factor,part⟩:=l.oddFactor hz
 have nonzero:Φ*τ≠0:=by rw[factor];exact g.tn
 have τn:=right_ne_zero_of_mul nonzero
 have τd:τ∣g.t:=by rw[<-factor];exact dvd_mul_left ..
 have dt:Φ.natDegree+τ.natDegree=g.t.natDegree:=by
  rw[<-natDegree_mul (left_ne_zero_of_mul nonzero) τn,factor]
 let u:=min (u₀-Φ.natDegree) ((whH (f:=f) z₀).natDegree/2)
 have uc:u₀<=58775:=l.ld _ hz
 have ut:u<=u₀:=(min_le_left ..).trans (Nat.sub_le ..)
 have eq:(b.row z₀ (l.sub hz₀)).D.n3=y.D.n3:=by
  unfold y ubN.n3
  rw[b.orders z₀ (l.sub hz₀) z (l.sub hz)]
 let d:=b.row z₀ (l.sub hz₀)
 have tail:904133*((b.κ:ℤ)-r.l.natDegree)+1148640*(r.l.natDegree:ℤ)+
  95867*((whH (f:=f) z₀).natDegree:ℤ)<=287028000000+1098530*(y.D.n3:ℤ):=by
  have row:=d.tail63.2.2.2.2.1
  have core:=(b.u6S (l.sub hz₀)).1
  have st:ub2.cost d.D+r.l.natDegree=b.κ:=b.sameκ z₀ (l.sub hz₀)
  have ll:r.l.natDegree=d.D.n0+d.D.n1:=by rw[d.lh,loc_deg,low_card]
  have lo:=d.D.hWF_lo
  unfold ub2.cost at st
  norm_num[wY] at st lo
  change d.D.n3=y.D.n3 at eq
  unfold whH
  clear*-row core st ll lo eq
  unfold d at *
  omega
 have tail2:904133*((b.κ:ℤ)-r.l.natDegree)+1127000*(r.l.natDegree:ℤ)+
  95867*((whH (f:=f) z₀).natDegree:ℤ)<=287506000000+1068800*(y.D.n3:ℤ):=by
  have row:=d.tail63.2.2.2.2.2.1
  have core:=(b.u6S (l.sub hz₀)).1
  have st:ub2.cost d.D+r.l.natDegree=b.κ:=b.sameκ z₀ (l.sub hz₀)
  have ll:r.l.natDegree=d.D.n0+d.D.n1:=by rw[d.lh,loc_deg,low_card]
  have lo:=d.D.hWF_lo
  unfold ub2.cost at st
  norm_num[wY] at st lo
  change d.D.n3=y.D.n3 at eq
  unfold whH
  clear*-row core st ll lo eq
  unfold d at *
  omega
 let big:=2097156+b.B.natDegree+4*y.D.n3+2*Φ.natDegree<=6*b.κ+4*r.l.natDegree+2*y.E.natDegree+2*u+300
 let old:=(b.κ+r.l.natDegree+y.E.natDegree)/2-u₀-y.D.n3
 let m:=if big then min old ((b.κ+b.B.natDegree-4*y.D.n3)/2) else old
 have ub:2*u<=(whH (f:=f) z₀).natDegree:=by unfold u;clear * - u;omega
 have b4:4*y.D.n3<=b.B.natDegree:=l.uDys hz
 have joint:=(b.meas z (l.sub hz)).joint
 have too:4194310+28*y.D.n3+16*l.uor.card<12*b.κ+2*r.l.natDegree+4*y.E.natDegree+8*(whH (f:=f) z₀).natDegree:=lt_of_not_ge large
 have too16:4194310+36*y.D.n3+32*l.uor.card<12*b.κ+4*y.E.natDegree+2*b.B.natDegree+8*(whH (f:=f) z₀).natDegree:=lt_of_not_ge uCR2
 have ev75:((whH (f:=f) z₀).natDegree:ℤ)+2097166+11*(y.D.n3:ℤ)<=7*(b.κ:ℤ)+r.l.natDegree:=by
  have he:=b.xbU (l.sub hz₀)
  have hc:=(b.u6S (l.sub hz₀)).1
  unfold whH
  clear*-he hc eq
  unfold y at *
  omega
 have wide (h:big):∀w∈l.V,(b.κ-r.l.natDegree)+y.E.natDegree+1+3000+2*(whH (f:=f) w).natDegree<2*((denominator (f.a w)).natDegree+(l.L w).natDegree):=by
  intro w hw
  let t:=b.row w (l.sub hw)
  have eq1:t.D.n3=y.D.n3:=by
   unfold t y ubN.n3
   rw[b.orders w (l.sub hw) z (l.sub hz)]
  have cheap:1000000*((b.κ:ℤ)-r.l.natDegree)+1148640*(r.l.natDegree:ℤ)-1098530*(t.D.n3:ℤ)-95867*((denominator (t.D.gj 2)).natDegree:ℤ)<287028000000:=by
   have row:=t.tail63.2.2.2.2.1
   have st:ub2.cost t.D+r.l.natDegree=b.κ:=b.sameκ w (l.sub hw)
   have ll:r.l.natDegree=t.D.n0+t.D.n1:=by rw[t.lh,loc_deg,low_card]
   have lo:=t.D.hWF_lo
   unfold ub2.cost at st
   norm_num[wY] at st lo
   clear*-row st ll lo
   omega
  rw[eq1,<-t.a] at cheap
  have le:=(l.common65 _ hw _ hz)
  have cc:=cm w hw
  have rl:r.l.natDegree<=b.κ:=by have:=b.sameκ z (l.sub hz);omega
  unfold big at h
  have hh:=VDC (B:=b.B.natDegree) (A:=u) (f:=l.uor.card) (u:=u₀) (e:=y.E.natDegree)
   tail (by positivity) (by exact_mod_cast b4) (by positivity) (by push_cast;clear * - ub;omega) (by exact_mod_cast ut) joint (by push_cast;clear * - h;omega) (by exact_mod_cast too) ev75 cheap
  unfold u₀ at hh
  clear*-hh le cc rl;omega
 have done (h:big):6*b.κ+2*r.l.natDegree+b.B.natDegree+6*u+2*Φ.natDegree+300<2097156+8*y.D.n3:=by
  by_contra! h2
  unfold big at h
  have hh:=uBkK (B:=b.B.natDegree) (A:=u) (r:=Φ.natDegree) (e:=y.E.natDegree)
   tail tail2 (by positivity) (by exact_mod_cast ub) joint ev75 (by exact_mod_cast h)
   (by push_cast;clear * - h2;omega)
  clear*-hh too16;omega
 obtain ⟨ZZ,zn,low⟩:=l.jqz hz
 obtain ⟨⟨E₀,z0⟩,⟨E₁,z1⟩,⟨E₂,z2⟩⟩:=l.xJG zn low
 choose Q N R qn qr nn rn ad fee md stronger roweq using fun v (h:v∈l.V) =>l.uCbn h factor (part v h h) zn low z0 z1 z2 (Emax:=y.E.natDegree) em
 have uq (v:K) (h:v∈l.V):(N v h).natDegree<=u:=by
  have eq:(l.L v).natDegree=u₀:=l.common65 _ h _ hz
  have e:(b.row v (l.sub h)).D.n3=y.D.n3:=by
   unfold y ubN.n3
   rw[b.orders v (l.sub h) z (l.sub hz)]
  have c1:=cm v h
  have e1:=(em v h h)
  have c2:=fee v h
  have d:=ad v h
  clear*-eq c1 c2 d;unfold u
  omega
 have qm (v:K) (h:v∈l.V):(R v h).natDegree<=m:=by
  have a:=md v h
  have e:(b.row v (l.sub h)).D.n3=y.D.n3:=by
   unfold y ubN.n3
   rw[b.orders v (l.sub h) z (l.sub hz)]
  rw[e] at a
  unfold y at a
  have eq:(l.L v).natDegree=u₀:=l.common65 _ h _ hz
  have hb:=em _ h h
  have first:(R v h).natDegree<=old:=by clear*-a eq hb;unfold old y;omega
  unfold m;split
  ·rename_i cond
   exact le_min first (by have hh:=stronger v h (wide cond);clear*-hh e;unfold y at *;omega)
  exact first
 have m_le:m<=old:=by unfold m;split;exact min_le_left ..;exact le_rfl
 have mc:m<=280000:=by
  have h:=b.meas z (l.sub hz)
  have j:=h.caps
  have wt:=h.wid;clear*-j m_le wt;unfold old y at m_le;omega
 let r0:=max (p.B 0).natDegree (p.B 1).natDegree
 have dg (j:Fin 2):4*(p.B j).natDegree+2097156+b.B.natDegree<=
  2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
  by_cases zn:p.B j=0
  ·have:=p.FdE g b.B b.κ b.bn b.vd y
   clear*-zn this;rw[zn,natDegree_zero];omega
  exact p.ViC g b.B b.κ b.bn b.vd j zn
 have gap:m+3*u+max m u+2*r0+150<τ.natDegree:=by
  have h0:y.E.natDegree+2097166+8*y.D.n3<=7*b.κ+r.l.natDegree:=by exact_mod_cast joint
  have h1:3*y.D.n3<=y.E.natDegree:=by exact_mod_cast (b.meas z (l.sub hz)).caps.2.2.2
  have ur:u+Φ.natDegree<=u₀:=by
   have h:=ad z hz
   change _<=u₀ at h
   clear * - h
   unfold u
   omega
  have gp:=gap73 b4 ur uc h1 h0 (dg 0) (dg 1) done
  change m+3*u+max m u+2*r0+150+Φ.natDegree<g.t.natDegree at gp
  clear * - gp dt
  omega
 let x (j:Fin 4):=C ((w j)^q)
 let L (j:Fin 4):=N (w j) (hw j)
 let H (j:Fin 4):=Q (w j) (hw j)
 let M (j:Fin 4):=R (w j) (hw j)
 let P (j:Fin 4):=x j*M j
 let U (j:Fin 4):=x j^2*L j
 let V (j:Fin 4):=c j*L j
 let a:zKR:=fun j=>uzv.row (M j) (x j) (L j) (c j)
 have rel (j:Fin 4):rowrel g.t τ (g.h 0) (g.h 1) E₀ E₁ E₂ (a j):=roweq _ (hw j) _ (fit j)
 have e0:cof a 0=μ L U V P:=by
  have col:(0:Fin 5).succAbove=(![1,2,3,4]:Fin 4->Fin 5):=by funext j;fin_cases j<;>decide
  unfold cof μ
  rw[col]
  apply congrArg Matrix.det
  ext i j:1
  rw[Matrix.submatrix_apply]
  simp only[box,Matrix.of_apply,Fin.cons_succ]
  fin_cases j<;>simp [a,uzv.row,P,U,V,-map_pow]
 have e1:cof a 1=μ L U V M:=by
  have col:(1:Fin 5).succAbove=(![0,2,3,4]:Fin 4->Fin 5):=by funext j;fin_cases j<;>decide
  unfold cof μ
  rw[col]
  apply congrArg Matrix.det
  ext i j:1
  rw[Matrix.submatrix_apply]
  simp only[box,Matrix.of_apply,Fin.cons_succ]
  fin_cases j<;>simp [a,uzv.row,P,U,V,-map_pow]
 have hh:τ∣cof a 1*g.h 0+cof a 0*g.h 1:=by
  rw[e0,e1]
  apply μlin L U V M P E₀ E₁ E₂ _ _ _ _ g.tn
  intro j
  rw[show E₀*L j+E₁*U j+E₂*V j+g.t*g.h 0*M j+g.t*g.h 1*P j=
   (g.t*g.h 0)*M j+(g.t*g.h 1)*P j+E₀*L j+E₁*U j+E₂*V j by ring]
  exact rel j
 have bd (i j):(a i j).natDegree<=uzv.cap m u j:=
  zgk (qm _ (hw i)) (natDegree_C _) (uq _ (hw i)) (cd i) _
 have test (v:K) (hv:v∈l.V):∃A N:K[X],A≠0/\N≠0/\A.natDegree<=u/\N.natDegree<=m/\
  rowrel g.t τ (g.h 0) (g.h 1) E₀ E₁ E₂ (uzv.row N (C (v^q)) A (C (v^q)^4)):=
  ⟨_,_,nn _ hv,rn _ hv,uq _ hv,qm _ hv,roweq _ hv _ rfl⟩
 have cut:=uzv.close a g.tn τn (τd.trans (l.uBF3 0)) (τd.trans (l.uBF3 1)) l.qual (by have:=l.size;clear * - this;omega) rel hh
  (w:=r0) (le_max_left ..) (le_max_right ..) bd test mc (by clear*-uc ut;omega) gap
 have el (j:Fin 4):l.L (w j)^2=H j*L j:=(qn _ (hw j)).symm
 have scale (t a0:Fin 4->K[X]) (e:∀j,t j=H j*a0 j):
  μ (l.X0 w) (l.X1 w) (l.wxp w c) t=(∏j,H j)*μ L U V a0:=by
  unfold μ
  rw[<-Matrix.det_mul_column]
  apply congrArg Matrix.det;ext i j:1
  fin_cases j<;>simp [e,X0,X1,wxp,U,V,x,el,-map_pow]<;>ring
 have f0 (j:Fin 4):P0 (b:=b) w j=H j*(ZZ*M j):=(qr _ (hw j)).symm
 have f1 (j:Fin 4):P1 (b:=b) w j=H j*(ZZ*P j):=by
  unfold P1 P x
  unfold M H
  rw[<-qr _ (hw j)]
  ring
 have sm (a:Fin 4->K[X]):μ L U V (fun j=>ZZ*a j)=ZZ*μ L U V a:=by
  let A:=Matrix.of fun j:Fin 4=> ![a j,L j,U j,V j]
  rw[show μ L U V (fun j=>ZZ*a j)=(A.updateCol 0 (ZZ • a)).det by
   unfold μ
   congr 1
   ext i j:1
   fin_cases j<;>simp[A,Matrix.updateCol_apply],
   Matrix.det_updateCol_smul]
  congr 1
 rw[e0,e1] at cut
 unfold wxn m0 m1
 rw[scale _ _ f0,scale _ _ f1,sm M,sm P]
 linear_combination (∏j,H j)*ZZ*cut
theorem pay60 {z w y:K} (hy:y∈l.V) (hw:w∈l.V) (mm:(b.row y (l.sub hy)).E.natDegree<=(b.row w (l.sub hw)).E.natDegree) (hz:z∈l.V) (em:(b.row z (l.sub hz)).E.natDegree<=(b.row w (l.sub hw)).E.natDegree)
 {z₀:K} (hz₀:z₀∈l.V)
 (cm:∀y∈l.V,(whH (f:=f) y).natDegree<=(whH (f:=f) z₀).natDegree)
 (large:12*b.κ+2*r.l.natDegree+4*(b.row w (l.sub hw)).E.natDegree+8*(whH (f:=f) z₀).natDegree<=4194310+28*(b.row w (l.sub hw)).D.n3+16*l.uor.card):
 let v:=(b.row w (l.sub hw)).D.n3
 8*(b.m y).natDegree+8*b.κ+8*(whH (f:=f) z).natDegree<=
 4194310+28*v+2*r.l.natDegree+16*l.uor.card:=by
 intro v
 let a:=b.row y (l.sub hy)
 have m:2*(b.m y).natDegree<=b.κ+r.l.natDegree+a.E.natDegree:=by
  rw[b.me (l.sub hy)]
  change 2*a.m.natDegree<=_
  have sm:=a.w.deg_m
  rw[<-a.lh] at sm
  have me:=congrArg natDegree a.c.m2
  rw[natDegree_pow,natDegree_mul a.w.m0 a.w.en] at me
  rw[wg0.m,natDegree_mul a.w.γn a.c.nn,natDegree_C,zero_add]
  have st:ub2.cost a.D+r.l.natDegree=b.κ:=b.sameκ y (l.sub hy)
  unfold wg0.E;omega
 have tc:=cm z hz
 unfold a at *;omega
theorem uAhy (w:Fin 4->K) (hw:∀j,w j∈l.V)
 {u:ℕ} (u0:∀j,(l.L (w j)).natDegree=u)
 (c:Fin 4->K[X]) (cd:∀j,(c j).natDegree=0)
 {z:K} (hz:z∈l.V)
 (em:∀j∈l.V,∀h:j∈l.V,(b.row j (l.sub h)).E.natDegree<=(b.row z (l.sub hz)).E.natDegree)
 {z₀:K} (hz₀:z₀∈l.V)
 (cm:∀y∈l.V,(whH (f:=f) y).natDegree<=(whH (f:=f) z₀).natDegree)
 (large:12*b.κ+2*r.l.natDegree+4*(b.row z (l.sub hz)).E.natDegree+8*(whH (f:=f) z₀).natDegree<=4194310+28*(b.row z (l.sub hz)).D.n3+16*l.uor.card):
 32*(l.wxn w c).natDegree+8*b.B.natDegree+
  (∑j:Fin 4,(8*(whH (f:=f) (w j)).natDegree))<
  16*g.t.natDegree+112*(l.uhC (hw 0)).natDegree+24*r.l.natDegree+64*l.uor.card+192*u:=by
 obtain ⟨k,_,mx⟩:=Finset.exists_max_image Finset.univ
  (fun j=>(Rz (b:=b) (w j)).natDegree) Finset.univ_nonempty
 let n:=(Rz (b:=b) (w k)).natDegree
 have deg:(l.wxn w c).natDegree<=n+6*u:=by
  rw[FCN]
  apply (det_degree _ ![n,2*u,2*u,2*u] ?_).trans
  ·simp[Fin.sum_univ_four];omega
  intro j t
  have v:(l.X0 w j).natDegree=2*u:=by rw[X0,natDegree_pow,u0]
  have d:(C ((w j)^q)^2).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
  fin_cases t<;>simp only[Matrix.of_apply]<;>simp[X1,X0,wxp,natDegree_pow,u0,-map_pow]
  ·exact mx _ (Finset.mem_univ _)
  ·apply natDegree_mul_le.trans;rw[d,natDegree_pow,u0,zero_add]
  ·apply natDegree_mul_le.trans;rw[cd,natDegree_pow,u0,zero_add]
 have eq:(l.uhC (hw 0)).natDegree=(b.row z (l.sub hz)).D.n3:=by
  rw[l.zmT (hw 0) hz,uhC,Twin.urk]
 have bz:=p.FdE g b.B b.κ b.bn b.vd (b.row _ (l.sub (hw k)))
 have bd:n<=(b.m (w k)).natDegree+(p.BB (w k)).natDegree:=natDegree_mul_le
 have h (j:Fin 4) (_:j∈Finset.univ):8*n+8*(whH (f:=f) (w j)).natDegree+2*b.B.natDegree+1<=
  4*g.t.natDegree+28*(l.uhC (hw 0)).natDegree+6*r.l.natDegree+16*l.uor.card:=by
  have q:=l.pay60 (hw k) hz (em _ (hw k) (hw k)) (hw j) (em _ (hw j) (hw j)) hz₀ cm large
  omega
 have d:=Finset.sum_le_sum h
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at d
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum]
 omega
theorem xDs {z w y:K} (hy:y∈l.V) (hw:w∈l.V) (mm:(b.row y (l.sub hy)).E.natDegree<=(b.row w (l.sub hw)).E.natDegree) (hz:z∈l.V) (em:(b.row z (l.sub hz)).E.natDegree<=(b.row w (l.sub hw)).E.natDegree)
 {z₀:K} (hz₀:z₀∈l.V)
 (cm:∀y∈l.V,(whH (f:=f) y).natDegree<=(whH (f:=f) z₀).natDegree)
 (large:12*b.κ+4*(b.row w (l.sub hw)).E.natDegree+2*b.B.natDegree+8*(whH (f:=f) z₀).natDegree<=4194310+36*(b.row w (l.sub hw)).D.n3+32*l.uor.card):
 let v:=(b.row w (l.sub hw)).D.n3
 8*(b.m y).natDegree+8*b.κ+2*b.B.natDegree+8*(whH (f:=f) z).natDegree<=
 4194310+36*v+4*r.l.natDegree+32*l.uor.card:=by
 intro v
 let a:=b.row y (l.sub hy)
 have m:2*(b.m y).natDegree<=b.κ+r.l.natDegree+a.E.natDegree:=by
  rw[b.me (l.sub hy)];change 2*a.m.natDegree<=_
  have sm:=a.w.deg_m;rw[<-a.lh] at sm
  have me:=congrArg natDegree a.c.m2
  rw[natDegree_pow,natDegree_mul a.w.m0 a.w.en] at me
  rw[wg0.m,natDegree_mul a.w.γn a.c.nn,natDegree_C,zero_add]
  have st:ub2.cost a.D+r.l.natDegree=b.κ:=b.sameκ y (l.sub hy)
  unfold wg0.E;omega
 have tc:=cm z hz
 unfold a at *;omega
theorem qKh (w:Fin 4->K) (hw:∀j,w j∈l.V)
 {u:ℕ} (u0:∀j,(l.L (w j)).natDegree=u)
 (c:Fin 4->K[X]) (cd:∀j,(c j).natDegree=0)
 {z:K} (hz:z∈l.V)
 (em:∀j∈l.V,∀h:j∈l.V,(b.row j (l.sub h)).E.natDegree<=(b.row z (l.sub hz)).E.natDegree)
 {z₀:K} (hz₀:z₀∈l.V)
 (cm:∀y∈l.V,(whH (f:=f) y).natDegree<=(whH (f:=f) z₀).natDegree)
 (large:12*b.κ+4*(b.row z (l.sub hz)).E.natDegree+2*b.B.natDegree+8*(whH (f:=f) z₀).natDegree<=4194310+36*(b.row z (l.sub hz)).D.n3+32*l.uor.card):
 32*(l.wxn w c).natDegree+16*b.B.natDegree+
  (∑j:Fin 4,(8*(whH (f:=f) (w j)).natDegree))<
  16*g.t.natDegree+144*(l.uhC (hw 0)).natDegree+32*r.l.natDegree+128*l.uor.card+192*u:=by
 obtain ⟨k,_,mx⟩:=Finset.exists_max_image Finset.univ (fun j=>(Rz (b:=b) (w j)).natDegree) Finset.univ_nonempty
 let n:=(Rz (b:=b) (w k)).natDegree
 have deg:(l.wxn w c).natDegree<=n+6*u:=by
  rw[FCN]
  apply (det_degree _ ![n,2*u,2*u,2*u] ?_).trans
  ·simp[Fin.sum_univ_four];omega
  intro j t
  have d:(C ((w j)^q)^2).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
  fin_cases t<;>simp only[Matrix.of_apply]<;>simp[X1,X0,wxp,natDegree_pow,u0,-map_pow]
  ·exact mx _ (Finset.mem_univ _)
  ·apply natDegree_mul_le.trans;rw[d,natDegree_pow,u0,zero_add]
  ·apply natDegree_mul_le.trans;rw[cd,natDegree_pow,u0,zero_add]
 have eq:(l.uhC (hw 0)).natDegree=(b.row z (l.sub hz)).D.n3:=by rw[l.zmT (hw 0) hz,uhC,Twin.urk]
 have bz:=p.FdE g b.B b.κ b.bn b.vd (b.row _ (l.sub (hw k)))
 have bd:n<=(b.m (w k)).natDegree+(p.BB (w k)).natDegree:=natDegree_mul_le
 have h (j:Fin 4) (_:j∈Finset.univ):8*n+8*(whH (f:=f) (w j)).natDegree+4*b.B.natDegree+1<=
  4*g.t.natDegree+36*(l.uhC (hw 0)).natDegree+8*r.l.natDegree+32*l.uor.card:=by
  have q:=l.xDs (hw k) hz (em _ (hw k) (hw k)) (hw j) (em _ (hw j) (hw j)) hz₀ cm large
  omega
 have d:=Finset.sum_le_sum h
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at d
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum]
 omega
end
section
theorem uBP3 (w:Fin 4->K) (hw:∀j,w j∈l.V)
 (same:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree)
 (c:Fin 4->K[X]) (cd:∀j,(c j).natDegree=0)
 (fit:∀j,l.u2*l.X2 w j=l.u2*l.wxp w c j)
 (_consistent:(l.a1=0/\l.c1=0)\/∀j k,w j=w k->c j=c k):l.wxn w c=0:=by
 let e (z:K):=if h:z∈l.V then (b.row z (l.sub h)).E.natDegree else 0
 obtain ⟨z,hz,he⟩:=Finset.exists_max_image l.V e ⟨_,hw 0⟩
 have em (j:K) (hj:j∈l.V) (h:j∈l.V):(b.row j (l.sub h)).E.natDegree<=(b.row z (l.sub hz)).E.natDegree:=by
  simpa only[e,dite_eq_left hj,dite_eq_left hz] using he j hj
 obtain ⟨z₀,hz₀,cm⟩:=Finset.exists_max_image l.V (fun v=>(whH (f:=f) v).natDegree) ⟨_,hw 0⟩
 by_cases large:12*b.κ+2*r.l.natDegree+4*(b.row z (l.sub hz)).E.natDegree+8*(whH (f:=f) z₀).natDegree<=4194310+28*(b.row z (l.sub hz)).D.n3+16*l.uor.card
 ·by_contra n
  exact (not_lt_of_ge (l.uBiB w hw (fun j=>same j 0) c fit n)) (l.uAhy w hw (fun j=>same j 0) c cd hz em hz₀ cm large)
 by_cases uCR2:12*b.κ+4*(b.row z (l.sub hz)).E.natDegree+2*b.B.natDegree+8*(whH (f:=f) z₀).natDegree<=4194310+36*(b.row z (l.sub hz)).D.n3+32*l.uor.card
 ·by_contra n
  exact (not_lt_of_ge (l.qMs w hw (fun j=>same j 0) c fit n)) (l.qKh w hw (fun j=>same j 0) c cd hz em hz₀ cm uCR2)
 exact l.uDGr w hw same c cd fit hz em hz₀ cm large uCR2
theorem qzl (w:Fin 4->K) (hw:∀j,w j∈l.V)
 (same:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree):
 Orth g p (l.m0 w (l.X2 w)) (l.m1 w (l.X2 w)) g.t:=by
 have h:g.t∣l.m0 w (l.X2 w)*g.h 0+l.m1 w (l.X2 w)*g.h 1:=by
  refine μlin _ _ _ _ _ l.u0 l.u1 l.u2 _ _ _ _ g.tn ?_
  intro j;rw[<-sq];exact l.second _ (hw j)
 have bb:l.m0 w (l.X2 w)*p.B 0+l.m1 w (l.X2 w)*p.B 1=0:=
  l.uBP3 w hw same (fun j=>C ((w j)^q)^4) (by intro j;rw[natDegree_pow,natDegree_C,mul_zero]) (fun _=>rfl)
   (.inr (by intro j k eq;rw[eq]))
 refine ⟨h,bb,?_⟩
 apply mul_right_cancel₀ (b.row _ (l.sub (hw 0))).bb
 rw[zero_mul,Parts.BB,part]
 linear_combination (p.A 0+C ((w 0)^q)*p.A 1)*bb+
  (l.m0 w (l.X2 w)*C ((w 0)^q)-l.m1 w (l.X2 w))*p.qcs g 0 1
theorem uDKR (w:Fin 4->K) (a:Fin 4->K[X]):
 μ (l.X0 w) (l.X1 w) (l.wxp w mask) a=l.L (w 3)^2*μ (l.X0 w) (l.X1 w) mask a:=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,l.X0 w j,l.X1 w j,mask j]
 have eq (c:Fin 4->K[X]):(R.updateCol 3 c).det=μ (l.X0 w) (l.X1 w) c a:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 rw[<-eq,<-eq,show l.wxp w mask=l.L (w 3)^2 • mask by funext j;fin_cases j<;>simp[wxp,mask],
  Matrix.det_updateCol_smul]
theorem uCPI (k:l.a1=0/\l.c1=0)
 {z y v:K} (hz:z∈l.V) (hy:y∈l.V) (hv:v∈l.V)
 (sy:(l.L z).natDegree=(l.L y).natDegree) (sv:(l.L z).natDegree=(l.L v).natDegree):
 Rz (b:=b) z*l.weight y v+Rz (b:=b) y*l.weight v z+Rz (b:=b) v*l.weight z y=0:=by
 let w:Fin 4->K:=![z,y,v,z]
 have hw (j:Fin 4):w j∈l.V:=by fin_cases j<;>simp[w,hz,hy,hv]
 have md (j:Fin 4):(mask j).natDegree=0:=by fin_cases j<;>simp[mask]
 have zero:l.u2=0:=by simp[u2,k.1,k.2]
 have si:∀j,(l.L (w j)).natDegree=(l.L z).natDegree:=by
  intro j;fin_cases j<;>simp[w,<-sy,<-sv]
 have eq:=l.uBP3 w hw (fun j t=>(si j).trans (si t).symm) mask md (by simp[zero]) (.inl k)
 rw[FCN,uDKR] at eq
 have e:=(mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (l.ln (hw 3)))
 rw[minor] at e
 simp[X0,X1,w,Rz,weight,-map_pow] at e ⊢
 linear_combination e
theorem uBOh:∃U⊆l.V,40100<=U.card/\∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree:=by
 exact ⟨l.V,Finset.Subset.rfl,by have:=l.size;omega,l.common65⟩
theorem interpolation (hq:q=1\/q=2) (k:l.a1=0/\l.c1=0):
 ∃U⊆l.V,100<=U.card/\∃R X0p X1p:K[X],R≠0/\∀z∈U,R*(b.m z*p.BB z)=l.L z^2*(X0p+C (z^q)^2*X1p):=by
 obtain ⟨U,sub,sz,same⟩:=l.uBOh
 refine ⟨U,sub,by omega,?_⟩
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< U.card)
 have:=Finset.card_erase_of_mem hy
 obtain ⟨v,hv⟩:=Finset.card_pos.mp (by omega:0<(U.erase y).card)
 obtain ⟨ne,hv⟩:=Finset.mem_erase.mp hv
 have nz:l.weight y v≠0:=by
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (l.ln (sub hy))) (pow_ne_zero _ (l.ln (sub hv)))) ?_
  exact (uoh hq ne).ne_zero
 let d:=b.m y*p.BB y*l.L v^2
 let e:=b.m v*p.BB v*l.L y^2
 refine ⟨l.weight y v,d*C (v^q)^2-e*C (y^q)^2,e-d,nz,?_⟩
 intro z hz
 have q0:=l.uCPI k (sub hz) (sub hy) (sub hv) (same _ hz _ hy) (same _ hz _ hv)
 unfold d e weight
 unfold Rz weight at q0
 linear_combination q0
end
end Pen
end Batch
end Square
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitMuEnd60
section UnitPackOfFourthAbSix47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
namespace Six47
variable {n:ℕ}
theorem XkD (x:Fin n->K[X]) (dist:∀i j,i≠j->IsUnit (x i-x j)):
 IsUnit (vandermonde x).det:=by
 rw[det_vandermonde]
 apply IsUnit.prod_univ_iff.mpr
 intro i
 apply IsUnit.prod_iff.mpr
 intro j hj
 exact dist j i (ne_of_gt (Finset.mem_Ioi.mp hj))
theorem qLX {x:Fin n->K[X]} (dist:∀i j,i≠j->IsUnit (x i-x j))
 (p:Fin n->K[X]) (T G:K[X])
 (h:∀i,T∣G*((vandermonde x) i ⬝ᵥ p)) (j:Fin n):T∣G*p j:=by
 choose b e using h
 let V (k:Fin n):=G*p k
 let M:=vandermonde x
 have v:M *ᵥ V=T • b:=by
  funext i
  change M i ⬝ᵥ V=T*b i
  rw[<-e i]
  unfold M V dotProduct
  rw[Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>by ring
 have w:=congrArg (fun t=>M.adjugate *ᵥ t) v
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
  Matrix.one_mulVec,Matrix.mulVec_smul] at w
 have dvd:T∣M.det*(G*p j):=⟨_,congrFun w j⟩
 exact (XkD x dist).dvd_mul_left.mp dvd
def pick (i:Fin 3):Fin 6:=⟨i.val,by omega⟩
def sq (x:Fin 6->K[X]) (i:Fin 3):=x (pick i)^2
def mass (l:Fin 6->K[X]):=∏i:Fin 3,l (pick i)^2
def pivot (x l:Fin 6->K[X]):=mass l*(vandermonde (sq x)).det
def vec (x l m:Fin 6->K[X]) (i:Fin 6):Fin 4->K[X]:=
 ![m i,l i^2,x i^2*l i^2,x i^4*l i^2]
def table (x l m:Fin 6->K[X]):Matrix (Fin 4) (Fin 4) K[X]:=
 Matrix.of ![![1,0,0,0],vec x l m 0,vec x l m 1,vec x l m 2]
def co (x l m:Fin 6->K[X]):=(table x l m).transpose.adjugate 0
private theorem update_eq (A:Matrix (Fin 4) (Fin 4) K[X]) (i:Fin 4) (r:Fin 4->K[X]):
 (A.updateRow i r).det=(A.transpose.adjugate i) ⬝ᵥ r:=by
 rw[<-cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
theorem qDp (x l m:Fin 6->K[X]):co x l m 0=pivot x l:=by
 let A:=table x l m
 have a:A.det=co x l m 0:=by
  have e:=update_eq A 0 (A 0)
  rw[Matrix.updateRow_eq_self] at e
  change A.det=co x l m ⬝ᵥ ![1,0,0,0] at e
  simpa [dotProduct,Fin.sum_univ_four] using e
 rw[<-a]
 have s:A.submatrix Fin.succ ((0:Fin 4).succAbove)=
  diagonal (fun i:Fin 3=>l (pick i)^2)*vandermonde (sq x):=by
  ext i j:2
  rw[Matrix.diagonal_mul,vandermonde_apply]
  fin_cases i<;>fin_cases j<;>simp[A,table,vec,pick,sq,Matrix.submatrix_apply]<;>ring
 rw[Matrix.det_succ_row_zero,Fin.sum_univ_four]
 have e0:A 0 0=1:=rfl
 have e1:A 0 1=0:=rfl
 have e2:A 0 2=0:=rfl
 have e3:A 0 3=0:=rfl
 rw[e0,e1,e2,e3,s,Matrix.det_mul,Matrix.det_diagonal]
 simp[pivot,mass]
def trial (i:Fin 6):Fin 4->Fin 6:=![i,0,1,2]
def qWj (c:Fin 4->K[X]) (x:K[X]):=c 1+c 2*x^2+c 3*x^4
def value (x l m:Fin 6->K[X]) (i:Fin 6):=
 pivot x l*m i+l i^2*qWj (co x l m) (x i)
theorem zXg (x l m:Fin 6->K[X]) (i:Fin 6):
 (Matrix.of fun k:Fin 4=>vec x l m (trial i k)).det=value x l m i:=by
 have eq:(Matrix.of fun k:Fin 4=>vec x l m (trial i k))=
  (table x l m).updateRow 0 (vec x l m i):=by
  ext k j:2
  fin_cases k<;>simp[trial,table]
 rw[eq,update_eq]
 change co x l m ⬝ᵥ vec x l m i=_
 simp[dotProduct,Fin.sum_univ_four,vec,value,qWj,qDp]
 ring
theorem zAg (x l m:Fin 6->K[X]) (i:Fin 6) (h:i.val<3):
 value x l m i=0:=by
 rw[<-zXg]
 fin_cases i<;>norm_num at h
 ·exact Matrix.det_zero_of_row_eq (i:=0) (j:=1) (by decide) rfl
 ·exact Matrix.det_zero_of_row_eq (i:=0) (j:=2) (by decide) rfl
 ·exact Matrix.det_zero_of_row_eq (i:=0) (j:=3) (by decide) rfl
end Six47
namespace Six47
def poly (x l m:Fin 6->K[X]):Fin 6->K[X]:=
 let a:=co x l m
 let b:=co x l (fun i=>x i*m i)
 ![-b 1,a 1,-b 2,a 2,-b 3,a 3]
theorem combine (x l m:Fin 6->K[X]) (i:Fin 6):
 (l i)^2*((vandermonde x) i ⬝ᵥ poly x l m)=
  x i*value x l m i-value x l (fun k=>x k*m k) i:=by
 simp[poly,vandermonde_apply,dotProduct,Fin.sum_univ_succ,value,qWj]
 ring
theorem interpolate (x l m:Fin 6->K[X]) (T G R:K[X]) (rv: ∀j,l j^2∣l 0^2*R)
 (dist:∀i j,i≠j->IsUnit (x i-x j)) (ln:∀i,l i≠0)
 (h0:∀i,T∣G*value x l m i)
 (h1:∀i,T∣G*value x l (fun k=>x k*m k) i):
 T∣G*R*(pivot x l*m 0):=by
 have pay: ∀i,T∣G*(l 0^2*R)*((vandermonde x) i ⬝ᵥ poly x l m):=by
  intro i
  by_cases h:i.val<3
  ·have e:=combine x l m i
   rw[zAg x l m i h,zAg x l (fun k=>x k*m k) i h,mul_zero,sub_zero] at e
   rw[(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (ln i)),mul_zero]
   exact dvd_zero _
  ·obtain ⟨b,hb⟩:=rv i
   rw[hb,show G*(l i^2*b)*((vandermonde x) i ⬝ᵥ poly x l m)=
    G*(l i^2*((vandermonde x) i ⬝ᵥ poly x l m))*b by ring,combine]
   apply dvd_mul_of_dvd_left
   rw[mul_sub,mul_left_comm G (x i)]
   exact dvd_sub (dvd_mul_of_dvd_right (h0 i) _) (h1 i)
 have d:=qLX dist (poly x l m) T (G*(l 0^2*R)) pay
 have d1:T∣G*(l 0^2*R)*co x l m 1:=d 1
 have d2:T∣G*(l 0^2*R)*co x l m 2:=d 3
 have d3:T∣G*(l 0^2*R)*co x l m 3:=d 5
 have e:T∣G*(l 0^2*R)*qWj (co x l m) (x 0):=by
  rw[qWj,mul_add,mul_add,<-mul_assoc (G*(l 0^2*R)) (co x l m 2),
   <-mul_assoc (G*(l 0^2*R)) (co x l m 3)]
  exact dvd_add (dvd_add d1 (dvd_mul_of_dvd_left d2 _)) (dvd_mul_of_dvd_left d3 _)
 have z:=zAg x l m 0 (by decide)
 unfold value at z
 rw[eq_neg_of_add_eq_zero_left z,mul_neg,dvd_neg]
 convert e using 1
 ring
end Six47
open Six47
theorem uBS3 (hq:q=1\/q=2) (z:Fin 6->K) (inj:Function.Injective z)
 (m l:Fin 6->K[X]) (T G R:K[X]) (rv: ∀j,l j^2∣l 0^2*R) (ln:∀j,l j≠0)
 (d0:∀w:Fin 4->Fin 6,T∣G*(Matrix.of fun i:Fin 4=>
  ![m (w i),l (w i)^2,C ((z (w i))^q)^2*l (w i)^2,C ((z (w i))^q)^4*l (w i)^2]).det)
 (d1:∀w:Fin 4->Fin 6,T∣G*(Matrix.of fun i:Fin 4=>
  ![C ((z (w i))^q)*m (w i),l (w i)^2,C ((z (w i))^q)^2*l (w i)^2,
  C ((z (w i))^q)^4*l (w i)^2]).det):
 T∣G*m 0*(mass l*R):=by
 let x (i:Fin 6):=C ((z i)^q)
 have dist: ∀i j,i≠j->IsUnit (x i-x j):=by
  intro i j ne
  exact Mob47.wom hq (inj.ne ne)
 have dists: ∀i j,i≠j->IsUnit (sq x i-sq x j):=by
  intro i j ne
  have ij:pick i≠pick j:=fun e=>ne (Fin.ext (congrArg (fun z:Fin 6=>z.val) e))
  exact uoh hq (inj.ne ij)
 have h0: ∀i,T∣G*value x l m i:=by
  intro i
  rw[<-zXg]
  exact d0 (trial i)
 have h1: ∀i,T∣G*value x l (fun k=>x k*m k) i:=by
  intro i
  rw[<-zXg]
  exact d1 (trial i)
 apply (XkD (sq x) dists).dvd_mul_left.mp
 rw[show (vandermonde (sq x)).det*(G*m 0*(mass l*R))=
  G*R*(pivot x l*m 0) by unfold pivot;ring]
 exact interpolate x l m T G R rv dist ln h0 h1
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitPackOfFourthAbSix47
section UnitFourthAbLift49
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} {f:ubr S q}
noncomputable section
namespace udK
variable {s:f.udK}
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)
open ucb
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K→+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)
namespace Pen
variable {b:Batch g p i} (l:Pen b)
section
private theorem uCce (i:K→+*F) (x:F) {U V:K[X]} (un:U≠0) (vn:V≠0)
 (low:v4 i x U<=v4 i x V):
 ∃R:K[X],R≠0/\v4 i x R=0/\U^2∣V^2*R:=by
 obtain ⟨g,a,b,gn,cp,he,hf⟩:=udK.split_pair (A:=U) (B:=V) (Or.inl un)
 have an:=right_ne_zero_of_mul (he ▸ un:g*a≠0)
 have bn:=right_ne_zero_of_mul (hf ▸ vn:g*b≠0)
 rw[he,hf,vmul i x gn an,vmul i x gn bn] at low
 have au:v4 i x a=0:=by
  by_contra h
  have:=vnn i x a
  have ar:=(vroot i x an).mp (by omega)
  have br:=(vroot i x bn).mp (by omega)
  obtain ⟨s,t,e⟩:=cp
  have c:=congrArg (fun p:K[X]=>(p.map i).eval x) e
  simp[ar,br] at c
 refine ⟨a^2,pow_ne_zero _ an,by rw[vpow i x an,au,mul_zero],b^2,?_⟩
 rw[he,hf]
 ring
theorem uDKO (i:K→+*F) (x:F) (L:Fin 6->K[X])
 (ln:∀j,L j≠0) (le:∀j,v4 i x (L j)<=v4 i x (L 0)):
 ∃R:K[X],R≠0/\v4 i x R=0/\∀j,L j^2∣L 0^2*R:=by
 choose r rn rv rd using fun j=>uCce i x (ln j) (ln 0) (le j)
 let R:=∏j,r j
 have n:R≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>rn j)
 have h: ∀u:Finset (Fin 6),v4 i x (∏j∈u,r j)=0:=by
  intro u
  induction u using Finset.induction_on with
  | empty=>simp only[Finset.prod_empty];exact vunit i x (by simp)
  | @insert a u ha ih=>
   have u0:(∏j∈u,r j)≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>rn j)
   rw[Finset.prod_insert ha,vmul i x (rn a) u0,ih,rv,zero_add]
 refine ⟨R,n,h Finset.univ,fun j=>(rd j).trans (mul_dvd_mul_left _ ?_)⟩
 exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
theorem uBdW (U:Finset K) (card:U.card=40005) (cost val:K->ℤ) (nn:∀y,0<=cost y):
 ∃w:Fin 6->K,Function.Injective w/\(∀j,w j∈U)/\(∀j,val (w j)<=val (w 0))/\
  40000*cost (w 0)<=∑y∈U,cost y:=by
 let total:=∑y∈U,cost y
 let A:=U.filter (fun y=>40000*cost y<=total)
 have sub:A⊆U:=Finset.filter_subset _ _
 have bound:6<=A.card:=by
  by_contra! h
  have sz:40000<=(U\A).card:=by rw[Finset.card_sdiff_of_subset sub];omega
  have zn:0<=total:=Finset.sum_nonneg fun y _=>nn y
  have pos:=mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr sz) zn
  have add:=Finset.sum_le_sum (s:=U\A) (f:=fun _=>total+1) (g:=fun y=>40000*cost y) (by
   intro y hy
   obtain ⟨u,n⟩:=Finset.mem_sdiff.mp hy
   have ne: ¬40000*cost y<=total:=fun g=>n (Finset.mem_filter.mpr ⟨u,g⟩)
   omega)
  have rest:(∑y∈U\A,cost y)<=total:=Finset.sum_le_sum_of_subset_of_nonneg
   Finset.sdiff_subset (fun y _ _=>nn y)
  rw[<-Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_add,mul_one] at add
  norm_num at pos
  omega
 have sz:Fintype.card (Fin 6)<=Fintype.card ↥A:=by simpa using bound
 obtain ⟨j⟩:=Function.Embedding.nonempty_of_card_le sz
 obtain ⟨k,_,maxv⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin 6))
  (fun z=>val (j z).val) Finset.univ_nonempty
 let w (a:Fin 6):=(j (Equiv.swap 0 k a)).val
 have e:w 0=(j k).val:=by simp[w]
 refine ⟨w,Subtype.val_injective.comp (j.injective.comp (Equiv.swap (0:Fin 6) k).injective),
  fun a=>sub (j (Equiv.swap 0 k a)).prop,?_,?_⟩
 ·intro a;rw[e];exact maxv _ (Finset.mem_univ _)
 ·rw[e];exact (Finset.mem_filter.mp (j k).prop).2
end
section
private theorem uCcf (i:K→+*F) (x:F) {U V:K[X]} (un:U≠0) (vn:V≠0)
 (low:v4 i x U<=v4 i x V):
 ∃R:K[X],R≠0/\v4 i x R=0/\U∣V*R:=by
 obtain ⟨g,a,b,gn,cp,he,hf⟩:=udK.split_pair (A:=U) (B:=V) (Or.inl un)
 have an:=right_ne_zero_of_mul (he ▸ un:g*a≠0)
 have bn:=right_ne_zero_of_mul (hf ▸ vn:g*b≠0)
 rw[he,hf,vmul i x gn an,vmul i x gn bn] at low
 have au:v4 i x a=0:=by
  by_contra h
  have:=vnn i x a
  have ar:=(vroot i x an).mp (by omega)
  have br:=(vroot i x bn).mp (by omega)
  obtain ⟨s,t,e⟩:=cp
  have c:=congrArg (fun p:K[X]=>(p.map i).eval x) e
  simp[ar,br] at c
 refine ⟨a,an,au,b,?_⟩
 rw[he,hf]
 ring
private theorem uBFJ (x:F) (P Q:K[X]) {n:ℤ}
 (a:At4 i x P n) (b:At4 i x Q n):
 At4 i x (EuclideanDomain.gcd P Q) n:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab]
 exact ((a.mul (a40 i x _)).weaken (by omega)).add
  ((b.mul (a40 i x _)).weaken (by omega))
theorem uBl1 {z:K} (hz:z∈l.V) (x:F):
 ∃G:K[X],G≠0/\G∣b.A z/\G∣b.β z/\g.t*G∣b.A z*p.dd g z+b.β z*p.FF z/\
 ((v4 i x (b.row z (l.sub hz)).E+2)/4)<=v4 i x G:=by
 let y:=b.row z (l.sub hz)
 rw[b.ae (l.sub hz),b.βe (l.sub hz)]
 obtain ⟨H,eq⟩:=y.first.1
 let G:=EuclideanDomain.gcd (EuclideanDomain.gcd y.A y.β) H
 have left:G∣y.A:=(EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
 have right:G∣y.β:=(EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_right _ _)
 have gn:G≠0:=by intro e;exact y.an (zero_dvd_iff.mp (e ▸ left))
 refine ⟨G,gn,left,right,eq.symm ▸ mul_dvd_mul (dvd_refl g.t) (EuclideanDomain.gcd_dvd_right _ _),?_⟩
 have coord:=y.uwi i x
 have ph:At4 i x H ((v4 i x y.E+2)/4):=by
  intro hn
  have v:=y.uAkk i x
  rw[eq] at v
  have t:=v (mul_ne_zero g.tn hn)
  rw[vmul i x g.tn hn] at t
  omega
 exact uBFJ x _ _ (uBFJ x _ _ coord.1 coord.2) ph gn
theorem uDJx {z w:K} (hz:z∈l.V) (hw:w∈l.V):
 l.uhC hz^2∣b.m w:=by
 rw[l.zmT hz hw]
 apply utX i (pow_ne_zero _ (show l.uhC hw≠0 from udS _))
 intro x _
 rw[vpow i x (show l.uhC hw≠0 from udS _)]
 have v:=l.qHd hw x
 have h:=(b.uuz (l.sub hw) x).2
 have:=vnn i x (f.b w)
 have:=vnn i x r.l
 have:=vnn i x (b.m w)
 by_cases pos:0<v4 i x (l.uhC hw)
 ·have:=(Twin.ukH i x pos).2
  unfold uhC at *
  omega
 omega
theorem uAr6 (u v w a:Fin 4->K[X]) (T:K[X]) (d:∀j,T∣a j):
 T∣μ u v w a:=by
 choose c e using d
 rw[show a=T • c from funext e]
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have mm (y:Fin 4->K[X]):(R.updateCol 0 y).det=μ u v w y:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 rw[<-mm,Matrix.det_updateCol_smul]
 exact dvd_mul_right _ _
theorem uBgR (x:F) (u v w a:Fin 4->K[X]) (d:ℤ) (A B C₁:K[X])
 (h:∀j,At4 i x (a j+A*u j+B*v j+C₁*w j) d):
 At4 i x (μ u v w a) d:=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have mm (y:Fin 4->K[X]):(R.updateCol 0 y).det=μ u v w y:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 let y:=a+A • (fun j=>R j 1)+B • (fun j=>R j 2)+C₁ • (fun j=>R j 3)
 have eq:μ u v w y=μ u v w a:=by
  rw[<-mm,<-mm a]
  unfold y
  simp only[Matrix.det_updateCol_add,Matrix.det_updateCol_smul,
   Matrix.det_updateCol_eq_zero (M:=R) (by decide:(1:Fin 4)≠0),
   Matrix.det_updateCol_eq_zero (M:=R) (by decide:(2:Fin 4)≠0),
   Matrix.det_updateCol_eq_zero (M:=R) (by decide:(3:Fin 4)≠0),mul_zero,add_zero]
 rw[<-eq]
 have k:=xSE (i:=i) x u v w y (fun _=>0) d (fun _=>a40 i x _) (fun _=>a40 i x _) (fun _=>a40 i x _)
  (fun j=>by rw[zero_add];exact h j)
 simpa using k
theorem uDdh (x:F) (w:Fin 4->K) (hw:∀j,w j∈l.V) (c:Fin 4->K[X])
 (P:K[X]) (pc:∀j,P=l.L (w j)^2*c j)
 (boost:ℤ) (eligible:boost=0\/boost=2/\∀j,0<v4 i x (l.uhC (hw j))/\v4 i x (f.a (w j))=1)
 (d:ℤ) (pay:∀j,At4 i x (c j^2*(b.row (w j) (l.sub (hw j))).E) d):
 let u:=fun j=>C ((w j)^q)^2
 let v:=fun j=>C ((w j)^q)^4
 let a:=fun j=>c j*b.m (w j)
 At4 i x (μ (fun _=>1) u v a*g.h 0+
  μ (fun _=>1) u v (fun j=>C ((w j)^q)*a j)*g.h 1) (v4 i x g.t+(d+1+boost)/2):=by
 intro u v a
 rw[uAiZ]
 let y:=fun j=>a j*g.h 0+C ((w j)^q)*a j*g.h 1
 let φ:=frobenius K[X] 2
 have sqμ:(μ (fun _=>1) u v y)^2=μ (fun _=>1) (fun j=>u j^2) (fun j=>v j^2) (fun j=>y j^2):=by
  change φ (μ ..)=_
  unfold μ
  rw[RingHom.map_det]
  apply congrArg Matrix.det
  ext j k:1
  fin_cases k<;>simp [φ,RingHom.mapMatrix_apply,frobenius_def]
 let R:=P^2*r.l
 let H0:=l.a0^4+Ndom*l.c0^4
 let H1:=l.a1^4+Ndom*l.c1^4
 have cost:At4 i x ((μ (fun _=>1) u v y)^2) (2*v4 i x g.t+d+boost):=by
  rw[sqμ]
  apply uBgR _ _ _ _ _ _ (R*H0*s.v 0) (R*(H0*s.v 1+H1*s.v 0)) (R*H1*s.v 1)
  intro j
  let z:=w j
  let yy:=b.row z (l.sub (hw j))
  have ae:=yy.aeq
  have be:=yy.beq
  change Ndom.derivative*f.a z*yy.E=yy.A^4+Ndom*yy.β^4 at ae
  rw[<-b.ae (l.sub (hw j)),<-b.βe (l.sub (hw j)),l.ae _ (hw j),l.ce _ (hw j),
   mul_pow,mul_pow,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2] at ae
  have rel:=s.vz_dvd z (b.sub (l.sub (hw j)))
  rw[g.dn,g.zEE] at rel
  obtain ⟨T,ht⟩:=rel
  have eq:y j^2+R*H0*s.v 0*1+R*(H0*s.v 1+H1*s.v 0)*u j^2+R*H1*s.v 1*v j^2=
   g.t^2*(c j^2*yy.E)*(Ndom.derivative*r.l*T):=by
   have yj:y j=c j*yy.m*g.hz z:=by unfold y a Square.hz part;rw[b.me (l.sub (hw j))];unfold z yy;ring
   unfold R;rw[yj,mul_pow,mul_pow,be,pc j]
   unfold H0 H1 u v
   unfold udK.vz z zc47 part at ht
   unfold z at ae ⊢
   linear_combination (c j^2*Ndom.derivative*r.l*yy.E)*ht -
    c j^2*r.l*(s.v 0+C ((w j)^q)^4*s.v 1)*ae
  rw[eq]
  have vt:At4 i x T boost:=by
   rcases eligible with h | ⟨h,k⟩
   ·rw[h];exact a40 i x T
   rw[h]
   exact qrL yy x (k j).1 (k j).2 T ht
  exact ((((a4 i x g.t).pow 2).mul (pay j)).mul ((a40 i x _).mul vt)).weaken (by omega)
 intro ne
 have q:=cost (pow_ne_zero 2 ne)
 rw[vpow i x ne] at q
 omega
theorem uCCn (x:F) {d:ℤ} (P:K[X]) (pn:P≠0) (ord:d<=v4 i x P):
 ∃H:K[X],H≠0/\d<=v4 i x H/\∀a:K[X],At4 i x a d->H∣a:=by
 let cut (n:ℕ):Prop:=∃A:K[X],A≠0/\d<=v4 i x A/\A.natDegree=n
 have yes:∃n,cut n:=⟨_,P,pn,ord,rfl⟩
 obtain ⟨H,hn,ho,he⟩:=Nat.find_spec yes
 refine ⟨H,hn,ho,?_⟩
 intro a va
 have r:At4 i x (a%H) d:=by
  rw[EuclideanDomain.mod_eq_sub_mul_div,sub_eq_add_neg,CharTwo.neg_eq]
  exact va.add (((show At4 i x H d from fun _=>ho).mul (a40 i x _)).weaken (by omega))
 apply (EuclideanDomain.mod_eq_zero).mp
 by_contra nz
 have lt:(a%H).natDegree<H.natDegree:=by
  apply natDegree_lt_natDegree nz
  exact degree_mod_lt _ hn
 have low:=Nat.find_min' yes (show cut (a%H).natDegree from ⟨_,nz,r nz,rfl⟩)
 omega
theorem uBXd {z y:K} (hz:z∈l.V) (hy:y∈l.V) {m n:K[X]}
 {G:K[X]} (ga:G∣b.A z) (gb:G∣b.β z)
 (gf:g.t*G∣b.A z*p.dd g z+b.β z*p.FF z)
 {H:K[X]} (o:Orth g p m n (g.t*H)) (dm:H∣m) (dn:H∣n):
 g.t*H*l.uhC hz*G∣(n+C (y^q)*m)*b.cross z y*p.FF z/\
 g.t*H*l.uhC hz*G∣(n+C (y^q)*m)*b.cross z y*p.dd g z:=by
 let T:=l.uhC hz
 have d (x:K):H∣n-C (x^q)*m:=dvd_sub dn (dvd_mul_of_dvd_right dm _)
 have fy:g.t*T∣b.A y*p.dd g y+b.β y*p.FF y:=by
  unfold T
  rw[l.zmT hz hy]
  exact b.fd0 (l.sub hy)
 obtain ⟨ds,fs⟩:=o.shift z y
 have h:g.t*H*T∣(n-C (y^q)*m)*(b.A y*p.dd g z+b.β y*p.FF z):=by
  have other:=mul_dvd_mul fy (d z)
  rw[show g.t*T*H=g.t*H*T by ring] at other
  convert dvd_add (mul_dvd_mul ds (b.u0B (l.sub hz) (l.sub hy)).1) other using 1<;>try rfl
  linear_combination b.β y*fs
 have r0:=mul_dvd_mul gf (d y)
 rw[sub_eq_add_neg,CharTwo.neg_eq] at h r0
 have ra:=mul_dvd_mul r0 (b.u0B (l.sub hz) (l.sub hy)).1
 have rb:=mul_dvd_mul r0 (b.u0B (l.sub hz) (l.sub hy)).2
 change g.t*G*H*T∣_ at ra rb
 rw[show g.t*G*H*T=g.t*H*T*G by ring] at ra rb
 rw[show g.t*H*l.uhC hz*G=g.t*H*T*G by unfold T;ring]
 constructor
 ·convert dvd_sub (mul_dvd_mul h ga) ra using 1<;>try rfl
  unfold cross;ring
 ·convert dvd_sub rb (mul_dvd_mul h gb) using 1<;>try rfl
  unfold cross;ring
theorem pierce (hq:q=1\/q=2) {z y v:K} (hz:z∈l.V) (hy:y∈l.V) (hv:v∈l.V)
 (vy:y≠v) (vz:v≠z) (S0:K[X]) (ls:l.L v∣l.L y*S0) (Q:K[X]) (ok:Q=p.FF z\/Q=p.dd g z)
 (m n:K[X])
 {G:K[X]} (ga:G∣b.A z) (gb:G∣b.β z)
 (gf:g.t*G∣b.A z*p.dd g z+b.β z*p.FF z)
 {H:K[X]} (o:Orth g p m n (g.t*H)) (dm:H∣m) (dn:H∣n):
  g.t*H*l.uhC hz*G∣b.cross z y*S0*Q*n/\g.t*H*l.uhC hz*G∣b.cross z y*S0*Q*m:=by
 have c (w:K) (h:w∈l.V):g.t*H*l.uhC hz*G∣(n+C (w^q)*m)*b.cross z w*Q:=by
  have e:=l.uBXd hz h ga gb gf o dm dn
  rcases ok with rfl|rfl
  ·exact e.1
  ·exact e.2
 apply Mob47.zaX _ _ _ _ _ (Mob47.wom hq vy)
 ·convert dvd_mul_of_dvd_right (c _ hy) S0 using 1
  ring
 ·apply (Mob47.wom hq vz).dvd_mul_left.mp
  obtain ⟨e,eq⟩:=ls
  convert dvd_mul_of_dvd_right (c _ hv) ((C (y^q)-C (z^q))*e) using 1
  rw[l.umD hz hy,l.umD hz hv]
  linear_combination (C (v^q)-C (z^q))*(C (y^q)-C (z^q))*(n+C (v^q)*m)*l.L z*(l.a0*l.c1+l.a1*l.c0)*Q*eq
private theorem uBFW (L u v a c:Fin 4->K[X]) (P:K[X]) (pc:∀j,P=L j*c j):
 (∏j,L j)*μ (fun _=>1) u v (fun j=>c j*a j)=
  P*μ L (fun j=>u j*L j) (fun j=>v j*L j) a:=by
 let A:=Matrix.of fun j:Fin 4=> ![c j*a j,1,u j,v j]
 let B:=Matrix.of fun j:Fin 4=> ![a j,L j,u j*L j,v j*L j]
 let C:Fin 4->K[X]:=![P,1,1,1]
 have prod: ∏j,C j=P:=by simp[C,Fin.prod_univ_succ]
 have e:(Matrix.of fun j k=>L j*A j k)=(Matrix.of fun j k=>C k*B j k):=by
  ext j k:1
  fin_cases k<;>simp[A,B,C,pc j]<;>ring
 have d:=congrArg Matrix.det e
 rw[Matrix.det_mul_column,Matrix.det_mul_row,prod] at d
 exact d
theorem uCdM {z:K} (hz:z∈l.V) (w:Fin 4->K) (hw:∀j,w j∈l.V) (c:Fin 4->K[X])
 (P:K[X]) (pc:∀j,P=l.L (w j)^2*c j)
 (x:F) (boost:ℤ) (eligible:boost=0\/boost=2/\∀j,0<v4 i x (l.uhC (hw j))/\v4 i x (f.a (w j))=1) (d:ℤ) (pay:∀j,At4 i x (c j^2*(b.row (w j) (l.sub (hw j))).E) d)
 {H:K[X]} (univ:∀a:K[X],At4 i x a ((d+1+boost)/2)->H∣a)
 (same:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree):
 let u:=fun j=>C ((w j)^q)^2
 let v:=fun j=>C ((w j)^q)^4
 let a:=fun j=>c j*b.m (w j)
 Orth g p (μ (fun _=>1) u v a) (μ (fun _=>1) u v (fun j=>C ((w j)^q)*a j)) (g.t*H):=by
 intro u v a
 let L:=fun j=>l.L (w j)^2
 let a':=fun j=>C ((w j)^q)*a j
 let m:=μ (fun _=>1) u v a
 let n:=μ (fun _=>1) u v a'
 have ht:g.t∣m*g.h 0+n*g.h 1:=by
  refine μlin _ _ _ a a' (P*l.u0) (P*l.u1) (P*l.u2) _ _ _ _ g.tn ?_
  intro j
  rw[pc j]
  have q:=dvd_mul_of_dvd_left (l.second _ (hw j)) (c j)
  rw[sq] at q
  convert q using 1
  unfold a' a u v
  ring
 have hh:g.t*H∣m*g.h 0+n*g.h 1:=by
  obtain ⟨D,eq⟩:=ht
  rw[eq]
  apply mul_dvd_mul (dvd_refl _)
  apply univ
  intro nz
  have more:=l.uDdh x w hw c P pc boost eligible d pay
  change At4 i x (m*g.h 0+n*g.h 1) _ at more
  rw[eq] at more
  have k:=more (mul_ne_zero g.tn nz)
  rw[vmul i x g.tn nz] at k
  omega
 have e:=l.qzl w hw same
 have dm:(∏j,L j)*m=P*l.m0 w (l.X2 w):=
  uBFW L u v (P0 (b:=b) w) c P pc
 have dn:(∏j,L j)*n=P*l.m1 w (l.X2 w):=by
  have ea:a'=(fun j=>c j*P1 (b:=b) w j):=by
   ext j:1
   unfold a' a P1
   ring
  unfold n
  rw[ea]
  exact uBFW L u v (P1 (b:=b) w) c P pc
 have ne:(∏j,L j)≠0:=Finset.prod_ne_zero_iff.mpr fun j _=>pow_ne_zero _ (l.ln (hw j))
 change Orth g p m n (g.t*H)
 refine ⟨hh,?_,?_⟩
 ·apply mul_left_cancel₀ ne
  rw[mul_zero,mul_add,<-mul_assoc,<-mul_assoc _ n,dm,dn,mul_assoc,mul_assoc,<-mul_add,e.bb,mul_zero]
 ·apply mul_left_cancel₀ ne
  rw[mul_zero,mul_add,<-mul_assoc,<-mul_assoc _ n,dm,dn,mul_assoc,mul_assoc,<-mul_add,e.ff,mul_zero]
theorem six (hq:q=1\/q=2) {z y v:K} (hz:z∈l.V) (hy:y∈l.V) (hv:v∈l.V)
 (vy:y≠v) (vz:v≠z) (S0:K[X]) (ls:l.L v∣l.L y*S0) (Q:K[X]) (ok:Q=p.FF z\/Q=p.dd g z)
 (w:Fin 6->K) (hw:∀j,w j∈l.V) (inj:Function.Injective w)
 (same:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree)
 {G:K[X]} (ga:G∣b.A z) (gb:G∣b.β z)
 (gf:g.t*G∣b.A z*p.dd g z+b.β z*p.FF z)
  (x:F) (ht:0<v4 i x b.T) (boost:ℤ) (eligible:boost=0\/boost=2/\∀j,0<v4 i x (l.uhC (hw j))/\v4 i x (f.a (w j))=1) {H:K[X]}
  (univ:∀a:K[X],At4 i x a ((v4 i x (b.row (w 0) (l.sub (hw 0))).E+1+boost)/2)->H∣a)
  (R:K[X]) (rn:R≠0) (rev:v4 i x R=0) (rv: ∀j,l.L (w j)^2∣l.L (w 0)^2*R):
  g.t*H*l.uhC hz*G∣b.cross z y*S0*b.m (w 0)*R*Q:=by
 let GG:=b.cross z y*S0*Q
 choose c hc using rv
 have h0:c 0=R:=mul_left_cancel₀ (pow_ne_zero _ (l.ln (hw 0))) (hc 0).symm
 let d:=v4 i x (b.row (w 0) (l.sub (hw 0))).E
 have cn (j:Fin 6):c j≠0:=right_ne_zero_of_mul (show l.L (w j)^2*c j≠0 by
  rw[<-hc];exact mul_ne_zero (pow_ne_zero _ (l.ln (hw 0))) rn)
 have st (j:Fin 6):2*v4 i x (c j)+v4 i x (b.row (w j) (l.sub (hw j))).E=d:=by
  have v:=congrArg (v4 i x) (hc j)
  rw[vmul i x (pow_ne_zero _ (l.ln (hw 0))) rn,vmul i x (pow_ne_zero _ (l.ln (hw j))) (cn j),
   vpow i x (l.ln (hw 0)),vpow i x (l.ln (hw j))] at v
  have uv:=l.Fjz (hw j) (hw 0) x ht
  unfold d;omega
 have pay (j:Fin 6):At4 i x (c j^2*(b.row (w j) (l.sub (hw j))).E) d:=by
  intro _
  rw[vmul i x (pow_ne_zero _ (cn j)) (b.row _ _).en,vpow i x (cn j)]
  have:=st j;omega
 have col (j:Fin 6):H∣c j*b.m (w j):=by
  apply univ
  intro _
  rw[vmul i x (cn j) (b.mn (l.sub (hw j)))]
  have a:=st j
  have m:=l.qHd (hw j) x
  have nn:=vnn i x (f.b (w j))
  have ll:=vnn i x r.l
  have extra:boost<=v4 i x (f.b (w j)):=by
   rcases eligible with he|⟨he,el⟩
   ·omega
   have:=(b.u9A (l.sub (hw j)) x ht (el j).1).1
   omega
  unfold d at a;omega
 have e (k:Fin 4->Fin 6):=l.pierce hq hz hy hv vy vz S0 ls Q ok _ _ ga gb gf
  (l.uCdM hz (fun j=>w (k j)) (fun j=>hw _) (fun j=>c (k j)) _ (fun j=>hc (k j))
   x boost (by rcases eligible with h|⟨h,f⟩;exact .inl h;exact .inr ⟨h,fun a=>f (k a)⟩) d (fun j=>pay _) univ (fun j h=>same _ _))
  (uAr6 _ _ _ _ _ (fun j=>col (k j)))
  (uAr6 _ _ _ _ _ (fun j=>dvd_mul_of_dvd_right (col (k j)) _))
 have s:=uBS3 hq w inj (fun j=>c j*b.m (w j)) (fun _=>1) (g.t*H*l.uhC hz*G) GG 1 (by simp)
  (fun _=>one_ne_zero)
  (fun k=>by simpa only [one_pow,mul_one,μ] using (e k).2)
  (fun k=>by simpa only [one_pow,mul_one,μ] using (e k).1)
 simp only[Six47.mass,one_pow,Finset.prod_const_one,mul_one,h0] at s
 convert s using 1
 unfold GG
 ring
def zry (l:Pen b) (x:F) (z w:K):ℤ:=4*v4 i x (b.cross z w)
theorem xoV (x:F) (z w:K):0<=l.zry x z w:=by
 unfold zry
 exact mul_nonneg (by decide) (vnn ..)
theorem uBco (hq:q=1\/q=2) (ok:l.a0*l.c1+l.a1*l.c0≠0)
 {z:K} (hz:z∈l.V) (U:Finset K) (card:U.card=40005) (sub:U⊆l.V.erase z)
 (same:∀j∈U,∀k∈U,(l.L j).natDegree=(l.L k).natDegree) (x:F) (ht:0< v4 i x b.T)
 (boost:ℤ) (good:boost=0\/boost=2/\0<v4 i x (l.uhC hz)/\v4 i x (f.a z)=1):
 ∃M:K[X],M≠0/\g.t∣M*p.FF z/\g.t∣M*p.dd g z/\
  (boost=0->v4 i x (l.uhC hz)<=v4 i x M)/\
  ∃w:ℤ,0<=w/\3*v4 i x (l.uhC hz)<=w/\w%4=v4 i x (b.row z (l.sub hz)).E%4/\
  40000*(4*v4 i x M+8*v4 i x (l.uhC hz)+4*((v4 i x (b.row z (l.sub hz)).E+2)/4)+4*((w+1+boost)/2)-2*w)<=
  40000*(2*v4 i x b.B+2*v4 i x r.l)+∑w∈U,l.zry x z w:=by
 obtain ⟨G,gn,ga,gb,gf,kg⟩:=l.uBl1 hz x
 obtain ⟨w,inj,su,lim,pay⟩:=uBdW U card (l.zry x z) (fun y=>v4 i x (l.L y)) (l.xoV x z)
 have hw (j:Fin 6):w j∈l.V:=Finset.mem_of_mem_erase (sub (su j))
 have wz (j:Fin 6):w j≠z:=(Finset.mem_erase.mp (sub (su j))).1
 let L:=fun j=>l.L (w j)
 have n (j:Fin 6):L j≠0:=l.ln (hw j)
 obtain ⟨R,rn,rv,rd⟩:=uDKO i x L n lim
 obtain ⟨u,un,uv,ud⟩:=uCcf i x (n 1) (n 0) (lim 1)
 have m0:=b.mn (l.sub (hw 0))
 have dn:=l.cross_ne hq ok hz (hw 0) (wz 0)
 have a0:=mul_ne_zero (mul_ne_zero dn un) m0
 have co (j k:Fin 6):=(same _ (su j) _ (su k))
 let T:=l.uhC hz
 have tn:T≠0:=udS _
 have fact:G*T∣b.cross z (w 0):=by
  obtain ⟨ca,cb⟩:=b.u0B (l.sub hz) (l.sub (hw 0))
  exact dvd_sub (mul_dvd_mul ga cb) (by rw[mul_comm G T];exact mul_dvd_mul ca gb)
 obtain ⟨P,ep⟩:T∣b.m (w 0):=(dvd_pow_self T (by decide:2≠0)).trans (l.uDJx hz (hw 0))
 have pn:P≠0:=right_ne_zero_of_mul (show T*P≠0 by rw[<-ep];exact m0)
 let e0:=v4 i x (b.row (w 0) (l.sub (hw 0))).E
 have mv:=l.qHd (hw 0) x
 have pp:(e0+1)/2<=v4 i x P:=by
  rw[ep,vmul i x tn pn] at mv
  have ll:=vnn i x r.l
  have bb:=vnn i x (f.b (w 0))
  by_cases pos:0<v4 i x T
  ·have one:v4 i x T=1:=(Twin.ukH i x pos).2
   have bv:=(b.u9A (l.sub (hw 0)) x ht (by
    change 0<v4 i x (l.uhC (hw 0));rw[l.zmT (hw 0) hz];exact pos)).1
   unfold e0;omega
  unfold e0;omega
 have eligible:boost=0\/boost=2/\∀j,0<v4 i x (l.uhC (hw j))/\v4 i x (f.a (w j))=1:=by
  rcases good with t|⟨t,h,v⟩
  ·exact .inl t
  right;refine ⟨t,fun j=>?_⟩
  rw[l.zmT (hw j) hz,b.sameA _ (l.sub (hw j)) _ (l.sub hz) x ht]
  exact ⟨h,v⟩
 have ord:(e0+1+boost)/2<=v4 i x (b.m (w 0)):=by
  have bb:=vnn i x (f.b (w 0))
  have ll:=vnn i x r.l
  have extra:boost<=v4 i x (f.b (w 0)):=by
   rcases eligible with he|⟨he,el⟩
   ·omega
   have:=(b.u9A (l.sub (hw 0)) x ht (el 0).1).1
   omega
  unfold e0;omega
 obtain ⟨H,hn,ho,univ⟩:=uCCn x _ m0 ord
 have hd:H∣b.m (w 0):=univ _ (fun _=>ord)
 have ph:=l.six hq hz (hw 0) (hw 1) (inj.ne (by decide)) (wz 1) u ud
 obtain ⟨M,eM⟩:G*H*T∣b.cross z (w 0)*u*b.m (w 0)*R:=by
  rw[show G*H*T=G*T*H by ring]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_of_dvd_left fact _) hd) _
 have an:=mul_ne_zero a0 rn
 rw[eM] at an
 have mn:=right_ne_zero_of_mul an
 have reduce (Q:K[X]) (ok:Q=p.FF z\/Q=p.dd g z):g.t∣M*Q:=by
  have div:=ph Q ok w hw inj co ga gb gf x ht boost eligible univ R rn rv rd
  rw[eM,show g.t*H*l.uhC hz*G=G*H*T*g.t by unfold T;ring,mul_assoc (G*H*T) M Q] at div
  exact (mul_dvd_mul_iff_left (mul_ne_zero (mul_ne_zero gn hn) tn)).mp div
 have value:=congrArg (v4 i x) eM
 rw[vmul i x a0 rn,vmul i x (mul_ne_zero dn un) m0,vmul i x dn un,rv,uv,
  vmul i x (mul_ne_zero (mul_ne_zero gn hn) tn) mn,vmul i x (mul_ne_zero gn hn) tn,vmul i x gn hn] at value
 refine ⟨M,mn,reduce _ (Or.inl rfl),reduce _ (Or.inr rfl),?_,?_⟩
 ·intro hzero
  obtain ⟨D,ed⟩:=univ P (fun _=>by rw[hzero,add_zero];exact pp)
  have hth:H*T∣b.m (w 0):=by rw[ep,ed,mul_comm H T,<-mul_assoc];exact dvd_mul_right _ _
  have cv:=vdvd i x dn fact
  rw[vmul i x gn tn] at cv
  have bv:=vdvd i x m0 hth
  rw[vmul i x hn tn] at bv
  unfold T at *;omega
 have et:=b.uuz (l.sub (hw 0)) x
 change _/\3*v4 i x (l.uhC (hw 0))<=_ at et
 rw[l.zmT (hw 0) hz] at et
 refine ⟨e0,vnn ..,et.2,b.VeJ (l.sub (hw 0)) (l.sub hz) x ht,?_⟩
 have c1:=b.uig (w 0) (l.sub (hw 0)) x ht
 change _+2*v4 i x (l.uhC (hw 0))<=_ at c1
 rw[l.zmT (hw 0) hz] at c1
 rw[zry] at pay
 unfold T at value
 unfold e0 at *
 omega
end
end Pen
end Batch
end Square
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFourthAbLift49
section UnitGroupOfFourthLinearJet47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} {s:f.udK}
namespace Square
open ucb
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K→+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
namespace Batch
theorem uBjS (b:Batch g p i) {z y:K} (hz:z∈b.W) (hy:y∈b.W)
 (dn:b.cross z y≠0) (x:F) (ht:0<v4 i x b.T):
 2*v4 i x (b.row z hz).Δ+9*v4 i x (loc (Twin.ueZ (b.row z hz).D))<=4*v4 i x (b.cross z y)+v4 i x b.B:=by
 let u:=v4 i x (loc (Twin.ueZ (b.row z hz).D))
 let n:ℤ:=(2*v4 i x (b.row z hz).Δ+9*u-v4 i x b.B+3)/4
 have c (w:K) (h:w∈b.W) (r:K) (hr:r∈b.W):At4 i x (b.A w*b.β r) n:=by
  apply ((a4 _ _ _).mul (a4 i x (b.β r))).weaken
  have paid:=b.FGP hz h x ht
  have v:u<=v4 i x (b.β r):=by
   by_cases pos:0<u
   ·exact (Twin.ukH i x pos).2.le.trans (b.xBV hz hr x pos).2.2
   exact (le_of_not_gt pos).trans (vnn ..)
  unfold n
  unfold u at *
  omega
 have e:At4 i x (b.cross z y) n:=by
  rw[cross,sub_eq_add_neg,CharTwo.neg_eq]
  exact (c _ hz _ hy).add (c _ hy _ hz)
 have:=e dn
 unfold n u at this
 omega
theorem uBjO (b:Batch g p i) {z y:K} (hz:z∈b.W) (hy:y∈b.W)
 (dn:b.cross z y≠0) (x:F) (ht:0<v4 i x b.T):
 2*v4 i x (b.row z hz).Δ+4*v4 i x (loc (Twin.ueZ (b.row z hz).D))+
  v4 i x r.l+v4 i x (b.row z hz).E+v4 i x (b.row y hy).E-1<=4*v4 i x (b.cross z y)+v4 i x b.B:=by
 let u:=v4 i x (loc (Twin.ueZ (b.row z hz).D))
 let n:ℤ:=(2*v4 i x (b.row z hz).Δ+4*u+v4 i x r.l+v4 i x (b.row z hz).E+v4 i x (b.row y hy).E+2-v4 i x b.B)/4
 have za:=(b.Vva hz hz x ht).1
 have ya:=(b.Vva hz hy x ht).1
 have bb:=((b.row y hy).uwi i x).2 (b.row y hy).bn
 rw[<-b.βe hy] at bb
 have ey:=vnn i x (b.row y hy).E
 have bz:=((b.row z hz).uwi i x).2 (b.row z hz).bn
 rw[<-b.βe hz] at bz
 have e:At4 i x (b.cross z y) n:=by
  rw[cross,sub_eq_add_neg,CharTwo.neg_eq]
  apply At4.add
  ·apply ((a4 i x (b.A z)).mul (a4 i x (b.β y))).weaken
   unfold n u;omega
  apply ((a4 i x (b.A y)).mul (a4 i x (b.β z))).weaken
  unfold n u;omega
 have:=e dn
 unfold n u at this
 omega
theorem uBjQ (b:Batch g p i) {z y:K} (hz:z∈b.W) (hy:y∈b.W)
 (le:(b.β y).natDegree<=(b.β z).natDegree):
  4*(b.cross z y).natDegree+2097163+8*(b.row z hz).D.n3<=8*b.κ+4*(b.β z).natDegree:=by
 have cap (w:K) (hw:w∈b.W):
  4*(b.u w).natDegree+2097163+8*(b.row z hz).D.n3<=8*b.κ:=by
  have h:=(b.row w hw).uD0a b.k
  have eq:(b.row w hw).D.n3=(b.row z hz).D.n3:=by
   unfold ubN.n3
   rw[b.orders w hw z hz]
  rw[eq,b.sameκ w hw,<-b.ue hw] at h
  exact h
 have e:b.cross z y=b.u z*b.β y-b.u y*b.β z:=by
  rw[cross,b.au hz,b.au hy];ring
 rw[e]
 have d:=(natDegree_sub_le (b.u z*b.β y) (b.u y*b.β z)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
 have u:=cap z hz
 have v:=cap y hy
 omega
namespace Pen
variable {b:Batch g p i} (l:Pen b)
section
variable {U:Finset K}
theorem uBGP (sz:6<=U.card):
 ∃w:Fin 6->K,Function.Injective w/\∀j,w j∈U:=by
 obtain ⟨w⟩:=Function.Embedding.nonempty_of_card_le
  (show Fintype.card (Fin 6)<=Fintype.card ↥U by simpa using sz)
 exact ⟨_,Subtype.val_injective.comp w.injective,fun j=>(w j).prop⟩
open Six47
theorem VzE (hq:q=1\/q=2) (su:U⊆l.V) (sz:6<=U.card)
 (same:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree):
 ∃R u v k:K[X],R≠0/\∀z∈U,R*(b.m z*p.BB z)=l.L z^2*(u+v*C (z^q)^2+k*C (z^q)^4):=by
 obtain ⟨w,inj,hw⟩:=uBGP sz
 let x (j:Fin 6):=C ((w j)^q)
 let d (j:Fin 6):=l.L (w j)
 let m (j:Fin 6):=b.m (w j)*p.BB (w j)
 let c:=co x d m
 have dist:∀i j,i≠j->IsUnit (Six47.sq x i-Six47.sq x j):=by
  intro i j ne
  have ij:pick i≠pick j:=fun e=>ne (Fin.ext (congrArg (fun z:Fin 6=>z.val) e))
  exact uoh hq (inj.ne ij)
 refine ⟨pivot x d,c 1,c 2,c 3,mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _=>
  pow_ne_zero _ (l.ln (su (hw (pick j))))) (XkD _ dist).ne_zero,?_⟩
 intro z hz
 let r:Fin 4->K:=![z,w 0,w 1,w 2]
 have hr (j:Fin 4):r j∈U:=by fin_cases j<;>simp[r,hz,hw]
 have eq:=l.qzl r (fun j=>su (hr j)) (fun j k=>same _ (hr j) _ (hr k))
 have a:l.wxn r (fun j=>C ((r j)^q)^4)=0:=eq.bb
 rw[FCN] at a
 let y:Fin 4->K[X]:=![b.m z*p.BB z,l.L z^2,C (z^q)^2*l.L z^2,C (z^q)^4*l.L z^2]
 have ma:(table x d m).updateRow 0 y=Matrix.of fun j:Fin 4=>
  ![Rz (b:=b) (r j),l.X0 r j,l.X1 r j,l.wxp r (fun j=>C ((r j)^q)^4) j]:=by
  ext j h:2
  fin_cases j<;>simp[r,table,y,Six47.vec,Rz,x,d,m,X0,X1,wxp,-map_pow]
 change (Matrix.of fun j:Fin 4=>
  ![Rz (b:=b) (r j),l.X0 r j,l.X1 r j,l.wxp r (fun j=>C ((r j)^q)^4) j]).det=0 at a
 rw[<-ma,<-cramer_transpose_apply,cramer_eq_adjugate_mulVec] at a
 change c ⬝ᵥ y=0 at a
 have e:c 0=pivot x d:=qDp x d m
 simp[dotProduct,Fin.sum_univ_four,y,e,-map_pow] at a
 rw[<-sub_eq_zero,sub_eq_add_neg,CharTwo.neg_eq]
 linear_combination a
end
section
theorem uD0s (x:F) {n:ℤ} (z:Fin 6->K[X]) (dist:∀j k,j≠k->IsUnit (z j-z k))
 (c:Fin 6->K[X]) (h:∀j,At4 i x ((vandermonde z) j ⬝ᵥ c) n) (a:Fin 6):
 At4 i x (c a) n:=by
 let M:=vandermonde z
 have hu:IsUnit M.det:=Six47.XkD z dist
 have hn:=hu.ne_zero
 have hv:v4 i x M.det=0:=by
  have w:=vdvd i x (one_ne_zero:(1:K[X])≠0) (show M.det∣(1:K[X]) from hu.dvd)
  rw[vunit i x (by simp:((1:K[X]).map i).eval x≠0)] at w
  exact le_antisymm w (vnn ..)
 have f:At4 i x ((M.adjugate *ᵥ (M *ᵥ c)) a) n:=by
  change At4 i x (∑j,M.adjugate a j*(M *ᵥ c) j) n
  exact Batch.jeU x _ _ _ (fun j _=>((a40 i x _).mul (h j)).weaken (by omega))
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec] at f
 change At4 i x (M.det*c a) n at f
 intro ca
 have u:=f (mul_ne_zero hn ca)
 rwa [vmul i x hn ca,hv,zero_add] at u
def uAnO (a b c d e r t:K[X]) (m:Fin 4->K[X]):Fin 6->K[X]:=
 ![a*r*m 0+c*m 2,a*t*m 0+c*m 3,a*r*m 1+b*r*m 0+d*m 2,a*t*m 1+b*t*m 0+d*m 3,
  b*r*m 1+e*m 2,b*t*m 1+e*m 3]
def G60 (c d e w:K[X]):=c+d*w^2+e*w^4
def FRV (a b c d e r t:K[X]) (m:Fin 4->K[X]) (w:K[X]):=
 (a+b*w^2)*(r+w*t)*(m 0+w^2*m 1)+G60 c d e w*(m 2+w*m 3)
theorem uCCi (x:F) {n:ℤ} (z:Fin 6->K[X]) (dist:∀j k,j≠k->IsUnit (z j-z k))
 (a b c d e r t:K[X]) (m:Fin 4->K[X])
 (h:∀j,At4 i x (FRV a b c d e r t m (z j)) n) (w:K[X]):
 At4 i x (G60 c d e w*(r*m 3+t*m 2)) n:=by
 let y:=uAnO a b c d e r t m
 have g (j:Fin 6):At4 i x (y j) n:=by
  apply uD0s x z dist y _ j
  intro k
  convert h k using 1
  simp[vandermonde_apply,dotProduct,Fin.sum_univ_succ,y,uAnO,FRV,G60]
  ring
 have q (j k:Fin 6) (u:K[X]):At4 i x ((t*y j+r*y k)*u) n:=by
  have p (v:K[X]) (j:Fin 6):At4 i x (v*y j) n:=((a40 i x v).mul (g j)).weaken (by omega)
  exact (((p _ j).add (p _ k)).mul (a40 i x _)).weaken (by omega)
 convert ((q 0 1 1).add (q 2 3 (w^2))).add (q 4 5 (w^4)) using 1
 simp[y,uAnO,G60]
 linear_combination -(a+b*w^2)*(m 0+w^2*m 1)*r*t*CharTwo.two_eq_zero (R:=K[X])
end
section
def xdj:=l.a0^4+Ndom*l.c0^4
def xdG:=l.a1^4+Ndom*l.c1^4
theorem jf0 {z:K} (hz:z∈l.V):
 f.a z*b.m z^2=f.b z*l.L z^4*(l.xdj+C (z^q)^4*l.xdG)*r.l:=by
 have ae:=(b.row _ (l.sub hz)).aeq
 have be:=(b.row _ (l.sub hz)).beq
 rw[<-b.ae (l.sub hz),<-b.βe (l.sub hz),l.ae z hz,l.ce z hz,mul_pow,mul_pow,
  show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2] at ae
 rw[<-b.me (l.sub hz)] at be
 simp only[mul_pow] at ae
 unfold xdj xdG
 linear_combination f.b z*r.l*ae+f.a z*be
variable {U:Finset K}
theorem uDFv (hq:q=1\/q=2) (su:U⊆l.V) (sz:6<=U.card)
 (same:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree):
 ∃A B c d e:K[X],∀z∈U,G60 c d e (zc47 q z)≠0/\
  f.a z*G60 c d e (zc47 q z)=f.b z*((A+B*zc47 q z^2)*((p.B 0)^2+zc47 q z*(p.B 1)^2)):=by
 obtain ⟨R,u,v,k,rn,h⟩:=l.VzE hq su sz same
 refine ⟨R^2*r.l*l.xdj,R^2*r.l*l.xdG,u^2,v^2,k^2,?_⟩
 intro z hz
 have e:=congrArg (fun a:K[X]=>a^2) (h z hz)
 change (R*(b.m z*p.BB z))^2=(l.L z^2*(u+v*C (z^q)^2+k*C (z^q)^4))^2 at e
 have d:(R*(b.m z*p.BB z))^2=l.L z^4*G60 (u^2) (v^2) (k^2) (zc47 q z):=by
  rw[e,mul_pow,add_pow_char _ _ 2,add_pow_char _ _ 2]
  unfold zc47 G60;ring
 constructor
 ·intro eq
  have n:=pow_ne_zero 2 (mul_ne_zero rn (mul_ne_zero (b.mn (l.sub (su hz))) (b.row z (l.sub (su hz))).bb))
  apply n
  rw[d,eq,mul_zero]
 apply mul_left_cancel₀ (pow_ne_zero 4 (l.ln (su hz)))
 unfold Parts.BB part at d
 rw[mul_pow,mul_pow,add_pow_char _ _ 2] at d
 unfold zc47 at *
 linear_combination -f.a z*d+R^2*((p.B 0)^2+C (z^q)^2*(p.B 1)^2)*l.jf0 (su hz)
end
section
variable {U:Finset K}
section
def u3P (p:Parts (s:=s) r):Fin 4->K[X]:=![0,0,(p.B 1)^2,(p.B 0)^2]
theorem uAXS (hq:q=1\/q=2) (su:U⊆l.V) (sz:6<=U.card)
 (same:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree)
 (m:Fin 4->K[X]) (det:∀z∈U,g.t^2*b.B∣m ⬝ᵥ f.row z)
 {u:K} (hu:u∈l.V):
 g.t^2*l.uhC hu^2∣m ⬝ᵥ u3P p:=by
 obtain ⟨A,B,c,d,e,eq⟩:=l.uDFv hq su sz same
 obtain ⟨w,inj,hw⟩:=uBGP sz
 have dist:∀j k:Fin 6,j≠k->IsUnit (zc47 q (w j)-zc47 q (w k)):=fun _ _ ne=>uoh hq (inj.ne ne)
 have yn:l.uhC hu≠0:=udS _
 apply utX i (mul_ne_zero (pow_ne_zero _ g.tn) (pow_ne_zero _ yn))
 intro x nz
 rw[vmul i x (pow_ne_zero _ g.tn) (pow_ne_zero _ yn),vpow i x g.tn,vpow i x yn]
 let τ:=v4 i x g.t
 let Yt:=v4 i x (l.uhC hu)
 by_cases h:0<v4 i x b.T
 case neg=>
  have y:=b.uuz (l.sub hu) x
  rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn] at h
  have:=vnn i x (p.FF b.y)
  have:=vnn i x g.t
  have:=vnn i x Ndom
  have:=vnn i x (m ⬝ᵥ u3P p)
  unfold uhC;dsimp at y
  omega
 let P (z:K):=G60 c d e (zc47 q z)
 obtain ⟨a,ha,lo⟩:=Finset.exists_min_image U (fun z=>v4 i x (P z)) (Finset.card_pos.mp (by omega))
 let n:=2*τ+2*Yt+v4 i x (P a)
 have cost (z:K) (hz:z∈U):At4 i x (FRV A B c d e ((p.B 0)^2) ((p.B 1)^2) m (zc47 q z)) n:=by
  intro nn
  let M:=FRV A B c d e ((p.B 0)^2) ((p.B 1)^2) m (zc47 q z)
  have id:f.b z*M=(m ⬝ᵥ f.row z)*P z:=by
   simp[M,FRV,dotProduct,Fin.sum_univ_four,ubr.row,P,-map_pow]
   unfold zc47
   have fz:=(eq z hz).2
   unfold zc47 at fz
   linear_combination -(m 0+C (z^q)^4*m 1)*fz
  have hs:=l.sub (su hz)
  have bn:=(b.row z hs).zpj
  have mn:m ⬝ᵥ f.row z≠0:=by
   intro zn
   rw[zn,zero_mul] at id
   exact mul_ne_zero bn nn id
  have q0:=congrArg (v4 i x) id
  have bnz:M≠0:=nn
  rw[vmul i x bn bnz,vmul i x mn (eq z hz).1] at q0
  have hd:=vdvd i x mn (det z hz)
  rw[vmul i x (pow_ne_zero _ g.tn) b.bn,vpow i x g.tn] at hd
  have h0:=b.uig z hs x h
  change _+2*v4 i x (l.uhC (su hz))<=_ at h0
  rw[l.zmT (su hz) hu] at h0
  have lb:=lo _ hz
  change n<=v4 i x M
  unfold n τ Yt P at *;omega
 have e0:=uCCi x (fun j=>zc47 q (w j)) dist A B c d e ((p.B 0)^2) ((p.B 1)^2) m
  (fun j=>cost _ (hw j)) (zc47 q a)
 have fr:m ⬝ᵥ u3P p=(p.B 0)^2*m 3+(p.B 1)^2*m 2:=by
  simp[u3P,dotProduct,Fin.sum_univ_four];ring
 rw[<-fr] at e0
 have pay:=e0 (mul_ne_zero (eq a ha).1 nz)
 rw[vmul i x (eq a ha).1 nz] at pay
 change n<=v4 i x (P a)+_ at pay
 unfold n τ Yt at pay
 omega
end
section
theorem uDJl {z:K} (hz:z∈b.W) (j:Fin 4):(f.row z j).natDegree<=b.κ:=by
 let y:=b.row z hz
 have same:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have h:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn wg0.low,udu] at h
 have bg:=congrArg natDegree y.b
 rw[natDegree_mul f.hn y.zpj] at bg
 obtain ⟨a,d,_⟩:=degABC y.D
 rw[<-y.a] at a
 norm_num[wY,cost] at a d same
 have ta:(f.a z).natDegree<=b.κ:=by omega
 have tb:(f.b z).natDegree<=b.κ:=by omega
 have aux (n:ℕ) {u:K[X]} (k:u.natDegree<=b.κ):(C (z^q)^n*u).natDegree<=b.κ:=
  natDegree_mul_le.trans (by rw[<-map_pow,natDegree_C,zero_add];exact k)
 fin_cases j
 ·exact ta
 ·exact aux _ ta
 ·exact tb
 ·exact aux _ tb
theorem uD1C (A:Matrix (Fin 4) (Fin 4) K[X]) (an:A.det≠0) {z:K} (h:z∈b.W):
 ∃j:Fin 4,(A.updateRow j (u3P p)).det≠0:=by
 by_contra! eq
 have zero:A.transpose.adjugate *ᵥ (u3P p)=0:=by
  funext j
  have e:=eq j
  rw[<-cramer_transpose_apply,cramer_eq_adjugate_mulVec] at e
  exact e
 have v:=congrArg (fun u=>A.transpose *ᵥ u) zero
 rw[Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,
  Matrix.mulVec_zero,Matrix.det_transpose] at v
 have n (j:Fin 4):u3P p j=0:=(mul_eq_zero.mp (congrFun v j)).resolve_left an
 have n0:p.B 0=0:=sq_eq_zero_iff.mp (n 3)
 have n1:p.B 1=0:=sq_eq_zero_iff.mp (n 2)
 exact (b.row z h).bb (by simp[Parts.BB,part,n0,n1])
theorem uDhG (A:Matrix (Fin 4) (Fin 4) K[X]) (ha:∀j,∃z∈b.W,A j=f.row z)
 (j:Fin 4):
 let w:=max (p.B 0).natDegree (p.B 1).natDegree
 (A.updateRow j (u3P p)).det.natDegree<=3*b.κ+2*w:=by
 intro w
 rw[<-Matrix.det_transpose]
 apply (det_degree _ (fun m=>if m=j then 2*w else b.κ) ?_).trans
 ·fin_cases j<;>simp[Fin.sum_univ_four]<;>omega
 intro u m
 rw[Matrix.transpose_apply]
 by_cases h:m=j
 ·subst m
  rw[ite_eq_left rfl,Matrix.updateRow_self]
  fin_cases u<;>simp[u3P,w,natDegree_pow]
 rw[ite_eq_right h,Matrix.updateRow_ne h]
 obtain ⟨z,hz,eq⟩:=ha m
 rw[eq]
 exact uDJl hz _
theorem uBPu (A:Matrix (Fin 4) (Fin 4) K[X]) (j:Fin 4) (v:Fin 4->K[X]):
 (A.updateRow j v).det=A.transpose.adjugate j ⬝ᵥ v:=by
 rw[<-cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
end
section
theorem uCY7 (hq:q=1\/q=2) (su:U⊆l.V) (sz:6<=U.card)
 (same:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree)
 (nf:¬(f.restrict (su.trans (l.sub.trans b.sub))).Dependent)
 {z:K} (hz:z∈l.V):
 let y:=b.row z (l.sub hz)
 4*(y.D.n3:ℤ)+2*((g.t.natDegree:ℤ)+r.l.natDegree)+2097156+b.B.natDegree<=
 10*(b.κ:ℤ)+4*r.l.natDegree:=by
 intro y
 obtain ⟨A,an,rows⟩:=(f.restrict (su.trans (l.sub.trans b.sub))).uABw nf
 have hr (j:Fin 4):∃z∈b.W,A j=f.row z:=by
  obtain ⟨w,hw,ew⟩:=rows j
  exact ⟨w,l.sub (su hw),ew⟩
 obtain ⟨j,mn⟩:=uD1C A an (l.sub hz)
 have e (w:K) (hw:w∈U):g.t^2*b.B∣A.transpose.adjugate j ⬝ᵥ f.row w:=by
  rw[<-uBPu]
  apply b.det60
  intro k
  by_cases h:k=j
  ·subst k;exact ⟨w,l.sub (su hw),Matrix.updateRow_self ..⟩
  obtain ⟨u,hu,eq⟩:=hr k
  exact ⟨u,hu,(Matrix.updateRow_ne h).trans eq⟩
 have dv:=l.uAXS hq su sz same _ e hz
 rw[<-uBPu] at dv
 have d:=natDegree_le_of_dvd dv mn
 rw[natDegree_mul (pow_ne_zero _ g.tn) (pow_ne_zero _ (show l.uhC hz≠0 from udS _)),
  natDegree_pow,natDegree_pow,uhC,Twin.urk] at d
 have cap:=uDhG A hr j
 dsimp only at cap
 have all (j:Fin 2):4*(p.B j).natDegree+2097156+b.B.natDegree<=
  2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
  by_cases zn:p.B j=0
  ·have:=p.FdE g b.B b.κ b.bn b.vd y
   rw[zn,natDegree_zero];omega
  exact p.ViC g b.B b.κ b.bn b.vd j zn
 have x:=all 0
 have x1:=all 1
 unfold y
 omega
theorem uBk1 (hq:q=1\/q=2) (su:U⊆l.V) (sz:6<=U.card)
 (same:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree)
 (nf:¬(f.restrict (su.trans (l.sub.trans b.sub))).Dependent)
 {z:K} (hz:z∈l.V):
 let y:=b.row z (l.sub hz)
 12*b.B.natDegree+24*r.l.natDegree+7*y.E.natDegree+8*(Twin.core47 (f.a z)).natDegree+
  24*(p.BB z).natDegree+32*b.κ+16*(b.β z).natDegree<8*y.J.natDegree+8*y.Δ.natDegree+100*y.D.n3+8387852:=by
 intro y
 obtain ⟨mu74,mu75⟩:=b.muRows (l.sub hz)
 have bill:=(b.meas z (l.sub hz)).zvT (b.u6S (l.sub hz)).1 mu74 mu75 (b.xbU (l.sub hz))
  (b.uty _ (l.sub hz)) (by exact_mod_cast b.jvD (l.sub hz)) (l.uCY7 hq su sz same nf hz)
 unfold y
 clear * - bill
 omega
end
end
section
theorem zAverage (x:F) (z:K) {U:Finset K} (card:U.card=40005) (lhs rhs:ℤ)
 (h:∀w∈U,lhs<=rhs+4*l.zry x z w):
 40000*lhs<=40000*rhs+4*∑w∈U,l.zry x z w:=by
 have q0:(∑ _∈U,lhs)<=(∑ _∈U,rhs)+∑w∈U,4*l.zry x z w:=by
  rw[<-Finset.sum_add_distrib];exact Finset.sum_le_sum h
 rw[<-Finset.mul_sum,Finset.sum_const,Finset.sum_const,card,nsmul_eq_mul,nsmul_eq_mul] at q0
 have nn:=Finset.sum_nonneg (s:=U) (fun w _=>l.xoV x z w)
 clear * - q0 nn
 omega
theorem tripleBounds {z:K} (hz:z∈l.V) (x:F) (ht:0<v4 i x b.T):
 let y:=v4 i x (l.uhC hz)
 y<=1/\2*y<=v4 i x (f.b z)/\v4 i x (f.b z)+2*y<=v4 i x b.B/\
 3*y<=v4 i x (b.row z (l.sub hz)).E:=by
 intro y
 have pos:0<y->y=1/\2<=v4 i x (f.b z):=fun h=>⟨(Twin.ukH i x h).2,(b.u9A (l.sub hz) x ht h).1⟩
 have nn:=vnn i x (f.b z)
 refine ⟨?_,?_,b.uig _ (l.sub hz) x ht,(b.uuz (l.sub hz) x).2⟩ <;> clear * - nn pos <;> omega
theorem uCSR (hq:q=1\/q=2) (ok:l.a0*l.c1+l.a1*l.c0≠0)
 {z:K} (hz:z∈l.V) (U:Finset K) (card:U.card=40005) (sub:U⊆l.V.erase z)
 (x:F) (ht:0<v4 i x b.T) (small:¬(b.row z (l.sub hz)).zUF i x):
 let a:=b.row z (l.sub hz)
 40000*(8*v4 i x a.J+8*v4 i x a.Δ+68*v4 i x (l.uhC hz))<=
  40000*(12*v4 i x b.B+24*v4 i x r.l+7*v4 i x a.E+8*v4 i x (Twin.core47 (f.a z)))+
  4*∑w∈U,l.zry x z w:=by
 intro a
 apply l.zAverage x z card
 intro w hw
 obtain ⟨ne,hy⟩:=Finset.mem_erase.mp (sub hw)
 let v:=b.row w (l.sub hy)
 have dn:=l.cross_ne hq ok hz hy ne
 have more:=b.uBjO (l.sub hz) (l.sub hy) dn x ht
 have bound:=b.uBjS (l.sub hz) (l.sub hy) dn x ht
 obtain ⟨one,bb,cap,high⟩:=l.tripleBounds hz x ht
 have other:3*v4 i x (l.uhC hz)<=v4 i x v.E:=by
  rw[<-l.zmT hy hz]
  exact (b.uuz (l.sub hy) x).2
 have floor:(v4 i x a.E+2)/4+(v4 i x v.E+2)/4<=v4 i x (b.cross z w):=by
  obtain ⟨aa,ab⟩:=a.uwi i x
  obtain ⟨va,vb⟩:=v.uwi i x
  apply (show At4 i x (b.cross z w) _ from ?_) dn
  rw[cross,sub_eq_add_neg,CharTwo.neg_eq,b.ae (l.sub hz),b.βe (l.sub hz),b.ae (l.sub hy),b.βe (l.sub hy)]
  exact (aa.mul vb).add ((va.mul ab).weaken (by rw[add_comm]))
 have ev:=a.vmb i x
 have eq:=b.VeJ (l.sub hy) (l.sub hz) x ht
 have par:(v4 i x (f.b z)+v4 i x r.l+v4 i x a.E)%2=0:=by clear * - ev;omega
 have pay:=Cut60.zlo (D:=v4 i x (b.cross z w))
  ⟨vnn i x a.Δ,vnn i x (l.uhC hz),vnn i x r.l,vnn i x (Twin.core47 (f.a z)),vnn i x v.E,vnn i x a.E⟩
  ⟨one,bb,cap,high,other⟩ ⟨a.zHQ i x,par,eq⟩ (le_of_not_gt fun h=>small (.inl h))
  (fun p e j=>le_of_not_gt fun d=>small (.inr ⟨p,e,j,d⟩))
  (by clear * - floor;omega) bound more
 unfold zry
 clear * - pay
 omega
theorem uCsD (hq:q=1\/q=2) (ok:l.a0*l.c1+l.a1*l.c0≠0)
 {z:K} (hz:z∈l.V) (U:Finset K) (card:U.card=40005) (sub:U⊆l.V.erase z)
 (same:∀j∈U,∀k∈U,(l.L j).natDegree=(l.L k).natDegree) (x:F):
 let a:=b.row z (l.sub hz)
 40000*(8*v4 i x a.J+8*v4 i x a.Δ+68*v4 i x (l.uhC hz))<=
  40000*(12*v4 i x b.B+24*v4 i x r.l+7*v4 i x a.E+8*v4 i x (Twin.core47 (f.a z))+24*v4 i x (p.BB z))+
  4*∑w∈U,l.zry x z w:=by
 intro a
 have vc:=vnn i x (Twin.core47 (f.a z))
 have e:=vnn i x a.E
 have d:=vnn i x a.Δ
 have w:=vnn i x (p.BB z)
 have ll:=vnn i x r.l
 have j:=a.zHQ i x
 by_cases h:0<v4 i x b.T
 ·by_cases hi:a.zUF i x
  case neg=>
   have low:=l.uCSR hq ok hz U card sub x h hi
   unfold a
   clear * - low w
   omega
  obtain ⟨boost,good,pa,xx⟩:∃t:ℤ,(t=0\/t=2/\0<v4 i x (l.uhC hz)/\v4 i x (f.a z)=1)/\
   (t=0\/t=2/\v4 i x (l.uhC hz)=1)/\
   (0<v4 i x (l.uhC hz)->t=2\/1<=v4 i x (Twin.core47 (f.a z))):=by
   by_cases hot:0<v4 i x (l.uhC hz)/\v4 i x (f.a z)=1
   ·exact ⟨2,.inr ⟨rfl,hot⟩,.inr ⟨rfl,(Twin.ukH i x hot.1).2⟩,fun _=>.inl rfl⟩
   refine ⟨0,.inl rfl,.inl rfl,?_⟩
   intro pos
   right
   have na:=(a.w.u9E i x pos).1
   rw[<-a.a] at na
   exact le_trans (by decide:(1:ℤ)<=2) (coreTwo x _ (f.an z a.hz) (by clear * - hot pos na;omega))
  obtain ⟨M,mn,fd,dd,rt,ew,wn,wy,epay,pay⟩:=l.uBco hq ok hz U card sub same x h boost good
  let m:=v4 i x g.t-v4 i x M
  have fm:At4 i x (p.FF z) m:=by
   intro n
   have h:=vdvd i x (mul_ne_zero mn n) fd
   rw[vmul i x mn n] at h
   unfold m;clear * - h;omega
  have dm:At4 i x (p.dd g z) m:=by
   intro n
   have h:=vdvd i x (mul_ne_zero mn n) dd
   rw[vmul i x mn n] at h
   unfold m;clear * - h;omega
  have mx:max 0 (v4 i x g.t-m)=v4 i x M:=by
   have nn:=vnn i x M
   unfold m
   clear * - nn
   omega
  have able:2*v4 i x a.J+4*v4 i x a.Δ+(if boost=2 then 0 else v4 i x (l.uhC hz))<=
   4*v4 i x M+v4 i x (f.b z)+2*v4 i x a.E+3*v4 i x r.l:=by
   split
   ·have u:=a.xmQ i x hi fm dm
    rw[mx] at u
    clear * - u
    omega
   ·rename_i no
    have zero:boost=0:=by clear * - pa no;omega
    have u:=a.high67 i x hi fm dm (by rw[mx];exact rt zero)
    rw[mx] at u
    exact u
  obtain ⟨one,bv,cap,high⟩:=l.tripleBounds hz x h
  have ev:=a.vmb i x
  have par:(v4 i x (f.b z)+v4 i x r.l+v4 i x a.E)%2=0:=by clear * - ev;omega
  have fee:=Cut60.zhi ⟨d,vnn i x (l.uhC hz),ll,vc,wn,e⟩ ⟨one,bv,cap,high,wy⟩
   ⟨j,par,epay⟩ hi pa xx able pay (Finset.sum_nonneg fun w _=>l.xoV x z w)
  clear * - fee w
  omega
 have t:=vnn i x b.T
 have zero:v4 i x b.T=0:=by clear * - t h;omega
 obtain ⟨nm,nt,tr,_⟩:=b.u7I (l.sub hz) x zero
 have mov:=b.outside (l.sub hz) x zero
 have v:=a.vj i x
 have bb:=vnn i x b.B
 apply l.zAverage x z card
 intro u hu
 obtain ⟨ne,hy⟩:=Finset.mem_erase.mp (sub hu)
 have floor:(v4 i x a.E+2)/4<=v4 i x (b.cross z u):=by
  have fee:At4 i x (b.cross z u) ((v4 i x a.E+2)/4):=by
   obtain ⟨va,vb⟩:=a.uwi i x
   rw[cross,sub_eq_add_neg,CharTwo.neg_eq,b.ae (l.sub hz),b.βe (l.sub hz)]
   exact (va.mul (a40 i x (b.β u))).weaken (by rw[add_zero]) |>.add
    (((a40 i x (b.A u)).mul vb).weaken (by rw[zero_add]))
  exact fee (l.cross_ne hq ok hz hy ne)
 have paid:=Cut60.zout _ _ _ _ _ _ e w vc j (by clear * - v nm nt;omega) mov floor
 change v4 i x (l.uhC hz)=0 at tr
 unfold zry
 clear * - paid tr ll bb
 unfold a at *
 omega
end
section
def umF (w:K):Finset F:=if h:w∈l.V then
 let a:=b.row w (l.sub h)
 ((a.J.map i).roots.toFinset ∪ (a.Δ.map i).roots.toFinset) ∪ ((l.uhC h).map i).roots.toFinset
 else ∅
def wxv:Finset F:=l.V.biUnion l.umF
theorem sum60 {z:K} (hz:z∈l.V) (U:Finset K) (card:U.card=40005) (sub:U⊆l.V.erase z)
 (le:∀w∈U,(b.β w).natDegree<=(b.β z).natDegree):
 (∑x∈l.wxv,∑w∈U,l.zry x z w)<=
 40000*(8*(b.κ:ℤ)-2097163-8*((b.row z (l.sub hz)).D.n3:ℤ)+4*((b.β z).natDegree:ℤ)+200):=by
 rw[Finset.sum_comm]
 let d:ℤ:=8*(b.κ:ℤ)-2097163-8*((b.row z (l.sub hz)).D.n3:ℤ)+4*((b.β z).natDegree:ℤ)
 have bound (w:K) (hw:w∈U):(∑x∈l.wxv,l.zry x z w)<=d:=by
  unfold zry
  rw[<-Finset.mul_sum]
  have h:=b.uBjQ (l.sub hz) (l.sub (Finset.mem_of_mem_erase (sub hw))) (le w hw)
  have vs:=vSum i (b.cross z w) l.wxv
  unfold d
  clear * - h vs
  omega
 have boundSum:=Finset.sum_le_sum bound
 rw[Finset.sum_const,card,nsmul_eq_mul] at boundSum
 have cb:=b.βdg (l.sub hz)
 have kc:=(b.meas z (l.sub hz)).caps.1
 clear * - boundSum cb kc
 unfold d at boundSum
 omega
theorem uDjQ (hq:q=1\/q=2) (ok:l.a0*l.c1+l.a1*l.c0≠0)
 {z:K} (hz:z∈l.V) (U:Finset K) (card:U.card=40005) (sub:U⊆l.V.erase z)
 (same:∀j∈U,∀k∈U,(l.L j).natDegree=(l.L k).natDegree)
 (le:∀w∈U,(b.β w).natDegree<=(b.β z).natDegree):
 let y:=b.row z (l.sub hz)
 8*y.J.natDegree+8*y.Δ.natDegree+100*y.D.n3+8387852<=
  12*b.B.natDegree+24*r.l.natDegree+7*y.E.natDegree+8*(Twin.core47 (f.a z)).natDegree+
   24*(p.BB z).natDegree+32*b.κ+16*(b.β z).natDegree:=by
 intro y
 have ss:((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪
  ((l.uhC hz).map i).roots.toFinset ⊆l.wxv:=by
  have e:l.umF z⊆l.wxv:=Finset.subset_biUnion_of_mem l.umF hz
  rw[umF,dite_eq_left hz] at e;exact e
 have jj:=vFull i y.J l.wxv (Finset.subset_union_left.trans (Finset.subset_union_left.trans ss))
 have dd:=vFull i y.Δ l.wxv (Finset.subset_union_right.trans (Finset.subset_union_left.trans ss))
 have tv:=vFull i (l.uhC hz) l.wxv (Finset.subset_union_right.trans ss)
 have ty:(l.uhC hz).natDegree=y.D.n3:=Twin.urk
 rw[ty] at tv
 have h:=Finset.sum_le_sum (s:=l.wxv) fun x _=>l.uCsD hq ok hz U card sub same x
 have q:=l.sum60 hz U card sub le
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at h q
 have:=vSum i b.B l.wxv
 have:=vSum i r.l l.wxv
 have:=vSum i (Twin.core47 (f.a z)) l.wxv
 have:=vSum i y.E l.wxv
 have:=vSum i (p.BB z) l.wxv
 unfold y at *
 omega
end
end Pen
end Batch
end Square
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
namespace ubr
open udK
variable {S:Finset K} {q:ℕ} (f:ubr S q)
theorem uAui {u v:K->K[X]} {i j:ℕ} (hu:ueG S i u) (hv:ueG S j v)
 {U:Finset K} (sub:U⊆S) (su:i< U.card) (sv:j< U.card)
 (e:∀z∈U,u z=v z): ∀z∈S,u z=v z:=by
 intro z hz
 rw[hu.interpolate sub su z hz,hv.interpolate sub sv z hz]
 exact Finset.sum_congr rfl fun y hy=>by rw[e _ hy]
theorem uAeE (pa:ueG S 84 f.a) (pb:ueG S 84 (fun z=>f.H*f.b z))
 (hq:q=1\/q=2) {U:Finset K} (sub:U⊆S) (hs:100<=U.card)
 (dep:(f.restrict sub).Dependent):f.Dependent:=by
 obtain ⟨A,B,C0,D0,n,e⟩:=dep
 have x:=ueG.scalar (S:=S) q
 have u:=(ueG.const (S:=S) f.H).mul (pa.mul ((ueG.const A).add
  ((x.pow 4).mul (ueG.const B))))
 have v:=pb.mul ((ueG.const C0).add ((x.pow 2).mul (ueG.const D0)))
 refine ⟨A,B,C0,D0,n,?_⟩
 have r:=uAui u v sub (by omega) (by omega)
 intro z hz
 apply mul_left_cancel₀ f.hn
 rw[<-mul_assoc f.H (f.b z)]
 apply r _ z hz
 intro y hy
 rw[mul_assoc f.H (f.b y)]
 exact congrArg (fun x:K[X]=>f.H*x) (e y hy)
theorem uCB9 (pa:ueG S 84 f.a) (pb:ueG S 84 (fun z=>f.H*f.b z))
 (hq:q=1\/q=2) {U:Finset K} (sub:U⊆S) (hs:100<=U.card)
 (lin:(f.restrict sub).Linear):f.Linear:=by
 obtain ⟨A,B,C0,n,e⟩:=lin
 have x:=ueG.scalar (S:=S) q
 have u:=(ueG.const (S:=S) f.H).mul (pa.mul ((ueG.const A).add
  ((x.pow 2).mul (ueG.const B))))
 have v:=pb.mul (ueG.const C0)
 refine ⟨A,B,C0,n,?_⟩
 have r:=uAui u v sub (by omega) (by omega)
 intro z hz
 apply mul_left_cancel₀ f.hn
 rw[<-mul_assoc f.H (f.b z)]
 apply r _ z hz
 intro y hy
 rw[mul_assoc f.H (f.b y)]
 exact congrArg (fun x:K[X]=>f.H*x) (e y hy)
end ubr
section
attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} {f:ubr S q}
noncomputable section
namespace udK
variable {s:f.udK}
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)
open ucb
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K→+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)
namespace Pen
variable {b:Batch g p i} (l:Pen b)
section
theorem nonconstant (hq:q=1\/q=2) (ok:l.a0*l.c1+l.a1*l.c0≠0)
 (pa:ueG S 84 f.a) (pb:ueG S 84 (fun z=>f.H*f.b z)):f.Dependent:=by
 obtain ⟨U,su,sz,same⟩:=l.uBOh
 by_contra nf
 have n:¬(f.restrict (su.trans (l.sub.trans b.sub))).Dependent:=
  fun h=>nf (f.uAeE pa pb hq _ (by omega) h)
 have pc:ueG l.V (max 0 (q+0)) (fun z=>l.c0+C (z^q)*l.c1):=
  (ueG.const _).add ((ueG.scalar q).mul (ueG.const _))
 obtain ⟨V,sv,big,sc⟩:=pc.uAlf su (Finset.card_pos.mp (by omega))
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0<V.card by clear * - big sz hq;omega)
 have hv:=sv.trans su
 have hc:=Finset.card_erase_of_mem hz
 obtain ⟨A,sa,card⟩:=Finset.exists_subset_card_eq (show 40005<=(V.erase z).card by omega)
 have av:A⊆V:=sa.trans (Finset.erase_subset _ _)
 have sub:A⊆l.V.erase z:=by
  intro w hw
  exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (sa hw)).1,hv (av hw)⟩
 have low (w:K) (hw:w∈A):(b.β w).natDegree<=(b.β z).natDegree:=by
  have ce (a:K) (ha:a∈V):(b.β a).natDegree=(l.L a).natDegree+(l.c0+C (a^q)*l.c1).natDegree:=by
   have nn:=b.βn (l.sub (hv ha))
   rw[l.ce a (hv ha)] at nn ⊢
   exact natDegree_mul (l.ln (hv ha)) (right_ne_zero_of_mul nn)
  rw[ce _ (av hw),ce _ hz,same _ (sv (av hw)) _ (sv hz),sc _ (av hw) _ hz]
 have pay:=l.uDjQ hq ok (hv hz) A card sub
  (fun _ ha _ hb=>same _ (sv (av ha)) _ (sv (av hb))) low
 exact (not_lt_of_ge pay) (l.uBk1 hq su (by omega) same n (hv hz))
end
section
def cost:=(l.a0^4+Ndom*l.c0^4)*r.l
theorem fee (k:l.a1=0/\l.c1=0) {z:K} (hz:z∈l.V):
 f.a z*b.m z^2=f.b z*l.L z^4*l.cost:=by
 have ae:=(b.row _ (l.sub hz)).aeq
 have be:=(b.row _ (l.sub hz)).beq
 rw[<-b.ae (l.sub hz),<-b.βe (l.sub hz),l.ae z hz,l.ce z hz,k.1,k.2,mul_zero,
  add_zero,add_zero] at ae
 rw[<-b.me (l.sub hz)] at be
 unfold cost
 linear_combination f.b z*r.l*ae+f.a z*be
include l in
theorem qnI (hq:q=1\/q=2) (pa:ueG S 84 f.a) (pb:ueG S 84 (fun z=>f.H*f.b z)):
 f.Dependent:=by
 rcases l.kind with k|non
 case inr=>exact l.nonconstant hq non pa pb
 obtain ⟨W,sub,sz,R,U,V,rn,eq⟩:=l.interpolation hq k
 apply f.uAeE pa pb hq (sub.trans (l.sub.trans b.sub)) sz
 refine ⟨U^2,V^2,R^2*l.cost*(p.B 0)^2,R^2*l.cost*(p.B 1)^2,?_,?_⟩
 ·obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega:0< W.card)
  have nz:=mul_ne_zero rn (mul_ne_zero (b.mn (l.sub (sub hz))) (b.row z (l.sub (sub hz))).bb)
  by_cases u:U=0
  ·have v:V≠0:=by
    intro e
    apply nz
    rw[eq z hz,e,u,mul_zero,add_zero,mul_zero]
   exact Or.inr (Or.inl (pow_ne_zero _ v))
  ·exact Or.inl (pow_ne_zero _ u)
 ·intro z hz
  change f.a z*(U^2+C (z^q)^4*V^2)=f.b z*_
  have e:=congrArg (fun x:K[X]=>x^2) (eq z hz)
  change (R*(b.m z*p.BB z))^2=(l.L z^2*(U+C (z^q)^2*V))^2 at e
  rw[mul_pow (l.L z^2),add_pow_char _ _ 2] at e
  have dd:=l.fee k (sub hz)
  apply mul_left_cancel₀ (pow_ne_zero 4 (l.ln (sub hz)))
  unfold Parts.BB part at e
  rw[mul_pow,mul_pow,add_pow_char _ _ 2] at e
  linear_combination -f.a z*e+R^2*((p.B 0)^2+C (z^q)^2*(p.B 1)^2)*dd
end
end Pen
end Batch
end Square
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)
open ucb
end Square
theorem qNZ (s:f.udK) (hard:f.Hard) (ab:f.utM)
 (hq:q=1\/q=2) (hs:10000000000<=S.card) (flat:∀j,s.T j=0):
 ∃U:Finset K,∃sub:U⊆S,500000000<=U.card/\(f.restrict sub).Dependent:=by
 rcases s.zKv hard ab hq hs flat with dep|⟨t,g,U,sub,sz,det⟩
 ·exact dep
 by_cases e:(f.restrict sub).Dependent
 ·exact ⟨U,sub,by omega,e⟩
 obtain ⟨r,wt,orders,h⟩:=g.uBSx hard.1 ab
 obtain ⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp (show 1< S.card by omega)
 obtain ⟨wide,_,_,rows⟩:=hard
 have bn (z:K) (hz:z∈S):=(rows z hz).1
 obtain ⟨p⟩:=g.parts r (g.qhr r wide hq hx hy (bn x hx) (bn y hy) ne)
 choose data st kord using h p
 obtain ⟨b⟩:=g.uBU4 p (algebraMap K (AlgebraicClosure K)) U sub sz det e ab.1 ab.2.1 data wt st
  (fun z hz w hw =>(kord z hz).trans (kord w hw).symm)
 by_cases nf:(f.restrict b.sub).Dependent
 ·exact ⟨b.W,b.sub,by have:=b.card;omega,nf⟩
 obtain ⟨l⟩:=b.pencil nf hq
 exact ⟨S,Finset.Subset.refl _,by omega,l.qnI hq ab.1 ab.2.1⟩
end udK
end
end ubr
end
section
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 1550000
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
namespace ubr
variable {S:Finset K} {q:ℕ} (f:ubr S q)
theorem uBSw (hard:f.Hard) (_wider:f.Wider) (ab:f.utM)
 (hq:q=1\/q=2) (hs:10000000000<=S.card):
 ∃U:Finset K,∃sub:U⊆S,100000000<=U.card/\(f.restrict sub).Dependent:=by
 apply f.uBN5 hard ab.1 ab.2.1 hq hs
 intro s flat
 obtain ⟨U,sub,sz,dep⟩:=s.qNZ hard ab hq hs flat
 exact ⟨U,sub,by omega,dep⟩
end ubr
end
section
set_option maxHeartbeats 960000
namespace ubr
open V47
variable {S:Finset K} {q:ℕ} (f:ubr S q)
theorem uCHO (hard:f.Hard) (wide:f.Wider) (ready:f.urN\/f.utM)
 (hq:q=1\/q=2) (hs:10000000000<=S.card)
 (stable49: ∃den:ℕ,∀z∈S,(uby.denominator (f.a z)).natDegree=den):f.Linear:=by
 have data:udK.ueG S 84 f.a/\udK.ueG S 84 (fun z=>f.H*f.b z):=
  ready.elim (fun h=>⟨h.1,h.2.1⟩) (fun h=>⟨h.1,h.2.1⟩)
 have part:=ready.elim (fun g=>f.uCHi hard wide g hq hs)
  (fun ab=>f.uBSw hard wide ab hq hs)
 obtain ⟨U,sub,sz,dep⟩:=part
 have d:=f.uAeE data.1 data.2 hq sub (by omega) dep
 obtain ⟨J,k,s,_,_,_,lin⟩:=f.uCWR hq (by omega) d hard wide ready stable49
 exact f.uCB9 data.1 data.2 hq k (by omega) lin
end ubr
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthLinearJet47
end
