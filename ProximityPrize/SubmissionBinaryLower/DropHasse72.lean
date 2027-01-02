import ProximityPrize.SubmissionBinaryLower.WallLaw67
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ufC
open Polynomial ubl lY Fl ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
lemma fyj(M J E source:F[X])(j i a:ℕ)(q:a<=4*2^j)
  (t: ∀ n:ℕ,M.coeff n≠0 -> ∃ r:ℕ,n=2^r)
  (u:J^(2^(j+2))=M*E^(2^(j+2))+source)
  (l:a+4*(2^j*E.natDegree)<=source.natDegree):
  4*(2^j*(Ny i J E).natDegree)+a<=4*(2^j*E.natDegree)+source.natDegree:=by
 let ℓ:=2^(j+2)
 by_cases D:i=0
 ·subst i
  have zero:Ny 0 J E=0:=by
   simp only[Ny,hasseDeriv_zero,LinearMap.id_apply,mul_comm J E]
   linear_combination (E*J)*CharTwo.two_eq_zero (R:=F[X])
  rw[zero,natDegree_zero]
  omega
 have d:ℓ=4*2^j:=by unfold ℓ;rw[pow_add];ring
 have s:=b9O M J E source (j+2) i u
 change (Ny i J E)^ℓ=_ at s
 have o:((Ny i J E)^ℓ).natDegree=ℓ*(Ny i J E).natDegree:=
  natDegree_pow _ _
 have y:a+ℓ*E.natDegree<=source.natDegree:=by rw[d,mul_assoc];exact l
 let b:=ℓ*E.natDegree+source.natDegree-a
 have f:(E^ℓ*hasseDeriv (i*ℓ) source).natDegree<=b:=by
  have C:=di7 (i*ℓ) source
  have e:ℓ<=i*ℓ:=Nat.le_mul_of_pos_left _ (by omega)
  refine natDegree_mul_le.trans ?_
  rw[natDegree_pow]
  unfold b
  omega
 have g:((hasseDeriv i E)^ℓ*source).natDegree<=b:=by
  by_cases m:E.natDegree< i
  ·rw[hasseDeriv_eq_zero_of_lt_natDegree _ _ m,zero_pow (by unfold ℓ;positivity),zero_mul,natDegree_zero]
   exact Nat.zero_le _
  have C:=di7 i E
  have e:=Nat.mul_le_mul_left ℓ (show (hasseDeriv i E).natDegree+1<=E.natDegree by omega)
  rw[Nat.mul_add,Nat.mul_one] at e
  refine natDegree_mul_le.trans ?_
  rw[natDegree_pow]
  unfold b
  omega
 have c:
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree <=
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k A
  have B:1<=k:=(Finset.mem_Icc.mp A).1
  have v:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have x:=u2G M t (k*ℓ) v
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree
    <= (hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E)^ℓ).natDegree:=natDegree_mul_le
   _<=0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right x _
   _<=ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have h:
   (E^ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree <=
    2*(ℓ*E.natDegree):=by
  calc
   _<=(E^ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree:=
     natDegree_mul_le
   _<=ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left c _
   _=2*(ℓ*E.natDegree):=by ring
 have w:((Ny i J E)^ℓ).natDegree<=b:=by
  rw[s]
  refine(natDegree_add_le _ _).trans ?_
  have z:=(natDegree_add_le (E^ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E)^ℓ*source)).trans (max_le f g)
  exact max_le z (h.trans (by unfold b;omega))
 have p:ℓ*(Ny i J E).natDegree+a<=ℓ*E.natDegree+source.natDegree:=by
  unfold b at w
  omega
 rw[d,mul_assoc,mul_assoc] at p
 exact p
end CharTwoHasse
section NativeSpecializations
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma fUw(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(y:A.tA B=J^(2^j))(w:B.den=e^(2^j))
  (i b:ℕ)(f:b<=4*2^j)
  (g:b+4*B.den.natDegree<=(Kr (C A.eta) B.num B.den).natDegree):
  4*(2^j*(Ny i J e).natDegree)+b <=
   4*B.den.natDegree+(Kr (C A.eta) B.num B.den).natDegree:=by
 let d:=Kr (C A.eta) B.num B.den
 let a:=(C A.gamma)^4*d
 have m:d≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have x:a.natDegree=d.natDegree:=by
  unfold a
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) m,natDegree_pow,natDegree_C]
  omega
 have k:(2:ℕ)^(j+2)=2^j*4:=by rw[pow_add];rfl
 have u:J^(2^(j+2))=jF*e^(2^(j+2))+a:=by
  have v:jF*B.den^4=a+(A.tA B)^4:=B.amW
  rw[y,w,<- pow_mul,<- pow_mul,<- k] at v
  linear_combination -v-a*CharTwo.two_eq_zero (R:=K[X])
 have t: ∀ n:ℕ,jF.coeff n≠0 -> ∃ r:ℕ,n=2^r:=by
  have⟨h,_⟩:=uzT 21 le_rfl
  rw[upX] at h
  exact h
 have o:=fyj jF J e a j i b f t u
 have l:B.den.natDegree=2^j*e.natDegree:=by rw[w,natDegree_pow]
 rw[l,<- x]
 apply o
 rw[x]
 rw[l] at g
 exact g
lemma hR8(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(c:A.tA B=J^(2^j))(b:B.den=e^(2^j))
  (i:ℕ)
  (a:2*2^j+4*B.den.natDegree<=(Kr (C A.eta) B.num B.den).natDegree):
  4*(2^j*(Ny i J e).natDegree)+2*2^j <=
   4*B.den.natDegree+(Kr (C A.eta) B.num B.den).natDegree:=by
 exact fUw A B j J e c b i (2*2^j) (by omega) a
