import ProximityPrize.SubmissionBinaryLower.AbRank60
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}{f:ubr S q}
noncomputable section
namespace TD
variable {s:f.TD}
namespace adR
variable (g:s.adR){r:f.abH}(p:age (s:=s) r)
open ucb
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.adR}{p:age (s:=s) r}(b:Batch g p i)
namespace uzv
set_option maxHeartbeats 2500000
lemma hJ3{a b R:K[X]}(M:IsCoprime a b)
  (B:q=1\/q=2)(H:40000<=S.card)(E:R≠0)(F:R.natDegree<=3500000)
  {u:ℕ}(n:∀z∈S,a+C (z^q)*b=0\/∃L:K[X],L≠0/\L.natDegree<=u/\a+C (z^q)*b∣R*L):
  a.natDegree<=u+88/\b.natDegree<=u+88:=by
 let A (z:K):=a+C (z^q)*b
 let G (z:K):=EuclideanDomain.gcd (A z) R
 have t (z:K):G z∣A z:=EuclideanDomain.gcd_dvd_left _ _
 have y (z:K):G z∣R:=EuclideanDomain.gcd_dvd_right _ _
 have v (z:K):G z≠0:=ne_zero_of_dvd_ne_zero E (y z)
 have k (z w:K)(o:z≠w):IsCoprime (G z) (G w):=by
  let r:=EuclideanDomain.gcd (G z) (G w)
  have P:r∣G z:=EuclideanDomain.gcd_dvd_left _ _
  have O:r∣G w:=EuclideanDomain.gcd_dvd_right _ _
  obtain⟨da,db⟩:=aU7.ctV a b r _ _ (aU7.bmr B o) (P.trans (t _)) (O.trans (t _))
  exact EuclideanDomain.gcd_isUnit_iff.mp (M.isUnit_of_dvd' da db)
 have N:(∏z∈S,G z)∣R:=Finset.prod_dvd_of_coprime (fun z _ w _ o=>k z w o) (fun z _=>y z)
 have h:=natDegree_le_of_dvd N E
 rw[natDegree_prod _ _ (fun z _=>v z)] at h
 have c (U:Finset K)(hu:U⊆S)(sz:39999<=U.card):∃z∈U,(A z).natDegree<=u+88:=by
  have g:∃z∈U,(G z).natDegree<=88:=by
   by_contra! j
   have D:=Finset.sum_le_sum (fun z (hz:z∈U)=>show 88<=(G z).natDegree from (j z hz).le)
   have V:=Finset.sum_le_sum_of_subset (f:=fun z=>(G z).natDegree) hu
   rw[Finset.sum_const,nsmul_eq_mul] at D
   change U.card*88<=∑i∈U,(G i).natDegree at D
   omega
  obtain⟨z,hz,cap⟩:=g
  rcases n z (hu hz) with zero|⟨L,Q,W,d⟩
  ·exact⟨z,hz,by unfold A;rw[zero,natDegree_zero];omega⟩
  have l:A z∣G z*L:=by
   rw[show G z=_ from EuclideanDomain.gcd_eq_gcd_ab (A z) R,add_mul]
   apply dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
   rw[mul_right_comm];exact dvd_mul_of_dvd_left d _
  have m:=(natDegree_le_of_dvd l (mul_ne_zero (v z) Q)).trans natDegree_mul_le
  exact⟨z,hz,by omega⟩
 obtain⟨z,hz,zd⟩:=c S Finset.Subset.rfl (by omega)
 obtain⟨w,hw,wd⟩:=c (S.erase z) (Finset.erase_subset ..) (by rw[Finset.card_erase_of_mem hz];omega)
 have T:=aU7.bmr B (Finset.mem_erase.mp hw).1
 have J:b.natDegree<=u+88:=by
  by_cases s:b=0
  ·simp[s]
  have e:A w-A z=(C (w^q)-C (z^q))*b:=by unfold A;ring
  have l:=natDegree_sub_le (A w) (A z)
  rw[e,natDegree_mul T.ne_zero s] at l
  omega
 refine⟨?_,J⟩
 have d:=natDegree_sub_le (A z) (C (z^q)*b)
 rw[show A z-C (z^q)*b=a by unfold A;ring] at d
 have x:=natDegree_mul_le (p:=C (z^q)) (q:=b)
 rw[natDegree_C] at x
 omega
lemma ma6{a b A B C₀ D E:K[X]}(m:IsCoprime a b)
  (o:q=1\/q=2)(d:40000<=S.card)
  (c:∀Q∈([A,B,C₀,D,E]:List K[X]),Q.natDegree<=700000)
  (j:∀z:K,a+C (z^q)*b∣A+C (z^q)*B)
  (g:∀z:K,A+C (z^q)*B=0->a+C (z^q)*b=0)
  {u:ℕ}(k:∀z∈S,∃L M:K[X],L≠0/\M≠0/\L.natDegree<=u/\M.natDegree<=u/\
   (A+C (z^q)*B)*M=L*(C₀+C (z^q)^2*D+C (z^q)^4*E))
  (s:B≠0):a.natDegree<=u+88/\b.natDegree<=u+88:=by
 let R:=B^4*C₀+A^2*B^2*D+A^4*E
 have v:=c A (by simp)
 have w:=c B (by simp)
 have x:=c C₀ (by simp)
 have y:=c D (by simp)
 have G:=c E (by simp)
 have f (z:K):R=B^4*(C₀+C (z^q)^2*D+C (z^q)^4*E)+
   (A+C (z^q)*B)^2*(B^2*D+(A+C (z^q)*B)^2*E):=by
  unfold R
  rw[add_pow_char _ _ 2]
  linear_combination -((C (z^q)*B)^2*B^2*D+(C (z^q)*B)^4*E+
    A^2*(C (z^q)*B)^2*E)*CharTwo.two_eq_zero (R:=K[X])
 by_cases r:R=0
 ·apply hJ3 m o d (pow_ne_zero 4 s) (by rw[natDegree_pow];omega)
  intro z l
  obtain⟨L,M,ln,mn,ld,md,e⟩:=k z l
  by_cases n:A+C (z^q)*B=0
  ·exact Or.inl (g z n)
  right
  refine⟨M,mn,md,?_⟩
  apply(j z).trans
  apply(mul_dvd_mul_iff_left n).mp
  rw[<-mul_assoc,<-sq]
  have h:=f z
  rw[r] at h
  refine⟨L*(B^2*D+(A+C (z^q)*B)^2*E),?_⟩
  linear_combination B^4*e-L*h-(A+C (z^q)*B)^2*L*(B^2*D+(A+C (z^q)*B)^2*E)*CharTwo.two_eq_zero (R:=K[X])
 have t:R.natDegree<=3500000:=by
  unfold R
  apply(natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  ·apply natDegree_mul_le.trans
   have h:=natDegree_mul_le (p:=A^2) (q:=B^2)
   rw[natDegree_pow,natDegree_pow] at h
   omega
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 apply hJ3 m o d r t
 intro z l
 obtain⟨L,M,ln,mn,ld,md,e⟩:=k z l
 right
 refine⟨L,ln,ld,(j z).trans ?_⟩
 rw[f z,add_mul,mul_comm (B^4*_),<-mul_assoc,mul_comm L (B^4),mul_assoc,<-e]
 exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide:2≠0)) _) _)
abbrev cw4:=Fin 4->Fin 5->K[X]
def box(a:cw4)(y:Fin 5->K[X]):Matrix (Fin 5) (Fin 5) K[X]:=
 Matrix.of (Fin.cons y a)
def cof(a:cw4)(k:Fin 5):K[X]:=((box a 0).submatrix Fin.succ k.succAbove).det
lemma i4w(a:cw4)(y:Fin 5->K[X]):
 (box a y).det=∑j,y j*cof a j:=by
 rw[Matrix.det_succ_row_zero]
 apply Finset.sum_congr rfl
 intro j _
 have b:(box a y).submatrix Fin.succ j.succAbove=(box a 0).submatrix Fin.succ j.succAbove:=by
  ext i k:1;simp[box]
 rw[b,CharTwo.neg_eq,one_pow,one_mul]
 rfl
lemma order{n:ℕ}(a:Matrix (Fin n) (Fin n) K[X])(b:Fin n->ℕ)
  (c:∀i j,(a i j).natDegree<=b j):a.det.natDegree<=∑j,b j:=by
 rw[Matrix.det_apply']
 apply natDegree_sum_le_of_forall_le
 intro σ _
 refine natDegree_mul_le.trans ?_
 have h:((↑(↑(Equiv.Perm.sign σ):ℤ)):K[X]).natDegree=0:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h<;>simp[h]
 rw[h,zero_add]
 exact(natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _=>c (σ i) i)
lemma iFm(a:cw4)(b:Fin 5->ℕ)
  (c:∀i j,(a i j).natDegree<=b j)(j:Fin 5):
 (cof a j).natDegree<=∑k:Fin 4,b (j.succAbove k):=by
 apply order
 intro i k
 simpa [box] using c i (j.succAbove k)
lemma iV9{t l k c j:K[X]}(tn:t≠0)
 (d0:t∣(l+c)^2)(d1:t∣(k+j)^2)
 {A B C₀ D E:K[X]}(o:t∣B*l+A*k)
 (r:B*c+A*j≠0)
 (V:q=1\/q=2)(s:40000<=S.card)
 (p:∀Q∈([A,B,C₀,D,E]:List K[X]),Q.natDegree<=700000)
 {u m w:ℕ}(N:A.natDegree<=m)(O:B.natDegree<=m)
 (w0:c.natDegree<=w)(w1:j.natDegree<=w)
 (W:∀z∈S,∃L M:K[X],L≠0/\M≠0/\L.natDegree<=u/\M.natDegree<=u/\
   (A+C (z^q)*B)*M=L*(C₀+C (z^q)^2*D+C (z^q)^4*E)):
 t.natDegree<=m+u+88+2*w:=by
 have J:t∣B*(l+c)^2:=dvd_mul_of_dvd_right d0 _
 by_cases v:B=0
 ·rw[v,zero_mul,zero_add] at r o
  have U:t∣A*j^2:=by
   have f:=dvd_add (dvd_mul_of_dvd_right d1 A) (dvd_mul_of_dvd_left o k)
   rw[add_pow_char _ _ 2,mul_add,add_right_comm,mul_assoc A k,<-sq] at f
   simpa[CharTwo.add_self_eq_zero] using f
  have x:=(natDegree_le_of_dvd U (mul_ne_zero (left_ne_zero_of_mul r)
    (pow_ne_zero 2 (right_ne_zero_of_mul r)))).trans natDegree_mul_le
  rw[natDegree_pow] at x;omega
 let g:=GCDMonoid.gcd A B
 let a:=A/g
 let b:=B/g
 have H:g≠0:=ne_zero_of_dvd_ne_zero v (GCDMonoid.gcd_dvd_right _ _)
 have y:A=g*a:=(EuclideanDomain.mul_div_cancel' H (GCDMonoid.gcd_dvd_left A B)).symm
 have G:B=g*b:=(EuclideanDomain.mul_div_cancel' H (GCDMonoid.gcd_dvd_right A B)).symm
 have T:IsCoprime a b:=isCoprime_div_gcd_div_gcd v
 have P (z:K):A+C (z^q)*B=g*(a+C (z^q)*b):=by rw[mul_add,<-y,mul_left_comm g,<-G]
 obtain⟨da,db⟩:=ma6 T V s p (fun z=>⟨g,(P z).trans (mul_comm ..)⟩)
  (fun z h=>(mul_eq_zero.mp ((P z).symm.trans h)).resolve_left H) W v
 have d:t∣(B*c+A*j)*(b*c+a*j):=by
  have d:=dvd_add (dvd_mul_of_dvd_left o (b*l+a*k))
   (dvd_add (dvd_mul_of_dvd_right d0 (g*b^2)) (dvd_mul_of_dvd_right d1 (g*a^2)))
  convert d using 1
  rw[y,G]
  linear_combination -(g*b^2*l^2+g*a^2*k^2+g*a*b*l*k+
   g*a^2*k*j+g*b^2*l*c-g*a*b*c*j)*CharTwo.two_eq_zero (R:=K[X])
 have n:b*c+a*j≠0:=by
  intro e;apply r
  rw[y,G,mul_assoc,mul_assoc,<-mul_add,e,mul_zero]
 have h:=(natDegree_le_of_dvd d (mul_ne_zero r n)).trans natDegree_mul_le
 have i:=(natDegree_add_le (B*c) (A*j)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
 have F:=(natDegree_add_le (b*c) (a*j)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
 omega
lemma iyS(a:Matrix (Fin 5) (Fin 5) K[X]){t g l b c E G J:K[X]}
 (N:t≠0)(d0:t∣(g+b)^2)(d1:t∣(l+c)^2)
 (s:∀i,t^2∣(t*g)*a i 0+(t*l)*a i 1+E*a i 2+G*a i 3+J*a i 4)
 (M:b≠0\/c≠0){w m u:ℕ}(O:b.natDegree<=w)(P:c.natDegree<=w)
 (o:∀i j,(a i j).natDegree<=(![m,m,u,u,u]:Fin 5->ℕ) j)
 (D:2*m+3*u+2*w<t.natDegree):a.det=0:=by
 let v:Fin 5->K[X]:=![t*g,t*l,E,G,J]
 choose y eq using s
 have L:a*ᵥ v=t^2 • y:=by
  ext i:1
  change _=t^2*y i
  rw[<-eq i]
  simp[mulVec,dotProduct,Fin.sum_univ_succ,v];ring
 have r:=congrArg (fun z=>a.adjugate*ᵥ z) L
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_smul] at r
 have C:=order a _ o
 simp only[Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty] at C
 by_contra x
 have q (h B:K[X])(d:t∣(h+B)^2)(nb:B≠0)(bd:B.natDegree<=w)
    (k:Fin 5)(ve:v k=t*h):False:=by
  have e:a.det*(t*h)=t^2*(a.adjugate*ᵥ y) k:=by rw[<-ve];exact congrFun r k
  have H:t∣a.det*h:=by
   apply(mul_dvd_mul_iff_left N).mp
   rw[mul_left_comm,sq] at e
   exact⟨_,e⟩
  rw[add_pow_char _ _ 2] at d
  have A:t∣a.det*B^2:=by
   have f:=dvd_mul_of_dvd_right d a.det
   rw[mul_add] at f
   apply(dvd_add_right _).mp f
   rw[sq,<-mul_assoc];exact dvd_mul_of_dvd_left H _
  have p:=(natDegree_le_of_dvd A (mul_ne_zero x (pow_ne_zero 2 nb))).trans natDegree_mul_le
  rw[natDegree_pow] at p
  omega
 rcases M with n|n
 ·exact q _ _ d0 n O 0 rfl
 exact q _ _ d1 n P 1 rfl
def row(M x L c:K[X]):Fin 5->K[X]:=![M,x*M,L,x^2*L,c*L]
def cap(m u:ℕ):Fin 5->ℕ:=![m,m,u,u,u]
lemma fQ5{M x L c:K[X]}{m u:ℕ}(b:M.natDegree<=m)(d:x.natDegree=0)
 (a:L.natDegree<=u)(e:c.natDegree=0)(j:Fin 5):(row M x L c j).natDegree<=cap m u j:=by
 fin_cases j
 ·exact b
 ·exact natDegree_mul_le.trans (by rw[d,zero_add];exact b)
 ·exact a
 ·exact natDegree_mul_le.trans (by rw[natDegree_pow,d,mul_zero,zero_add];exact a)
 ·exact natDegree_mul_le.trans (by rw[e,zero_add];exact a)
def cxU(t a b E G J:K[X])(r:Fin 5->K[X]):Prop:=
 t^2∣(t*a)*r 0+(t*b)*r 1+E*r 2+G*r 3+J*r 4
lemma close(a:cw4){t b c d e E G J:K[X]}
 (v:t≠0)(d0:t∣(b+d)^2)(d1:t∣(c+e)^2)
 (O:q=1\/q=2)(g:40000<=S.card)
 (n:∀i,cxU t b c E G J (a i))
 (N:t∣cof a 1*b+cof a 0*c)
 {m u w:ℕ}(x:d.natDegree<=w)(A:e.natDegree<=w)
 (f:∀i j,(a i j).natDegree<=cap m u j)
 (test:∀z∈S,∃L M:K[X],L≠0/\M≠0/\L.natDegree<=u/\M.natDegree<=m/\
   cxU t b c E G J (row M (C (z^q)) L (C (z^q)^4)))
 (V:m<=280000)(W:u<=64105)
 (H:m+3*u+max m u+2*w+88<t.natDegree):
 cof a 1*d+cof a 0*e=0:=by
 by_contra s
 have T:d≠0\/e≠0:=by by_contra! h;rw[h.1,h.2,mul_zero,mul_zero,zero_add] at s;contradiction
 have l (j:Fin 5):(cof a j).natDegree<=∑k:Fin 4,cap m u (j.succAbove k):=iFm _ _ f _
 have U (j:Fin 5):(cof a j).natDegree<=700000:=by
  apply(l j).trans
  rw[Fin.sum_univ_four]
  fin_cases j
  ·change m+u+u+u<=_;omega
  ·change m+u+u+u<=_;omega
  ·change m+m+u+u<=_;omega
  ·change m+m+u+u<=_;omega
  ·change m+m+u+u<=_;omega
 have B:(cof a 0).natDegree<=m+3*u:=by
  apply(l 0).trans
  rw[Fin.sum_univ_four];change m+u+u+u<=_;omega
 have D:(cof a 1).natDegree<=m+3*u:=by
  apply(l 1).trans
  rw[Fin.sum_univ_four];change m+u+u+u<=_;omega
 have R (z:K)(hz:z∈S):∃L M:K[X],L≠0/\M≠0/\L.natDegree<=max m u/\M.natDegree<=max m u/\
    (cof a 0+C (z^q)*cof a 1)*M=L*(cof a 2+C (z^q)^2*cof a 3+C (z^q)^4*cof a 4):=by
  obtain⟨L,M,ln,mn,ld,md,fit⟩:=test z hz
  let y:=row M (C (z^q)) L (C (z^q)^4)
  have P (i:Fin 5):cxU t b c E G J (box a y i):=by
   cases i using Fin.cases
   ·exact fit
   ·rename_i k;exact n k
  have p (i j:Fin 5):((box a y) i j).natDegree<=cap m u j:=by
   cases i using Fin.cases
   ·exact fQ5 md (natDegree_C _) ld (by rw[natDegree_pow,natDegree_C,mul_zero]) j
   ·rename_i k;exact f k j
  have zero:=iyS (box a y) v d0 d1 P T x A (m:=m) (u:=u) p (by omega)
  rw[i4w] at zero
  simp only[Fin.sum_univ_succ,y,row,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero] at zero
  refine⟨L,M,ln,mn,by omega,by omega,?_⟩
  rw[<-CharTwo.add_eq_zero]
  change M*cof a 0+(C (z^q)*M*cof a 1+(L*cof a 2+(C (z^q)^2*L*cof a 3+C (z^q)^4*L*cof a 4)))=0 at zero
  linear_combination zero
 have o:∀Q∈([cof a 0,cof a 1,cof a 2,cof a 3,cof a 4]:List K[X]),Q.natDegree<=700000:=by
  intro Q h
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl<;>apply U
 have r:=iV9 v d0 d1 N s O g o B D x A R
 omega
