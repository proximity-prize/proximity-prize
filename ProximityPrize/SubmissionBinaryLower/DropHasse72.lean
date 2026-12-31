import ProximityPrize.SubmissionBinaryLower.WallLaw67
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ufC
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
theorem uCNV(M J E source:F[X])(j i cut79:ℕ)(ceiling:cut79<=4*2^j)
  (hlin: ∀ n:ℕ,M.coeff n≠0 -> ∃ r:ℕ,n=2^r)
  (hloc:J^(2^(j+2))=M*E^(2^(j+2))+source)
  (lower:cut79+4*(2^j*E.natDegree)<=source.natDegree):
  4*(2^j*(hasseD i J E).natDegree)+cut79<=4*(2^j*E.natDegree)+source.natDegree:=by
 let ℓ:=2^(j+2)
 by_cases hi:i=0
 ·subst i
  have zero:hasseD 0 J E=0:=by
   simp only[hasseD,hasseDeriv_zero,LinearMap.id_apply,mul_comm J E]
   linear_combination (E*J)*CharTwo.two_eq_zero (R:=F[X])
  rw[zero,natDegree_zero]
  omega
 have hℓ:ℓ=4*2^j:=by unfold ℓ;rw[pow_add];ring
 have hid:=uAAy M J E source (j+2) i hloc
 change (hasseD i J E)^ℓ=_ at hid
 have hdeg_lhs:((hasseD i J E)^ℓ).natDegree=ℓ*(hasseD i J E).natDegree:=
  natDegree_pow _ _
 have hden:cut79+ℓ*E.natDegree<=source.natDegree:=by rw[hℓ,mul_assoc];exact lower
 let b:=ℓ*E.natDegree+source.natDegree-cut79
 have hdeg1:(E^ℓ*hasseDeriv (i*ℓ) source).natDegree<=b:=by
  have ub:=uAGd (i*ℓ) source
  have step:ℓ<=i*ℓ:=Nat.le_mul_of_pos_left _ (by omega)
  refine natDegree_mul_le.trans ?_
  rw[natDegree_pow]
  unfold b
  omega
 have hdeg2:((hasseDeriv i E)^ℓ*source).natDegree<=b:=by
  by_cases small:E.natDegree< i
  ·rw[hasseDeriv_eq_zero_of_lt_natDegree _ _ small,zero_pow (by unfold ℓ;positivity),zero_mul,natDegree_zero]
   exact Nat.zero_le _
  have ub:=uAGd i E
  have step:=Nat.mul_le_mul_left ℓ (show (hasseDeriv i E).natDegree+1<=E.natDegree by omega)
  rw[Nat.mul_add,Nat.mul_one] at step
  refine natDegree_mul_le.trans ?_
  rw[natDegree_pow]
  unfold b
  omega
 have hdeg_sum:
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree <=
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1<=k:=(Finset.mem_Icc.mp hk).1
  have hpos:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have hM0:=u2G M hlin (k*ℓ) hpos
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree
    <= (hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E)^ℓ).natDegree:=natDegree_mul_le
   _<=0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right hM0 _
   _<=ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have hdeg3:
   (E^ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree <=
    2*(ℓ*E.natDegree):=by
  calc
   _<=(E^ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree:=
     natDegree_mul_le
   _<=ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left hdeg_sum _
   _=2*(ℓ*E.natDegree):=by ring
 have htot:((hasseD i J E)^ℓ).natDegree<=b:=by
  rw[hid]
  refine(natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E^ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E)^ℓ*source)).trans (max_le hdeg1 hdeg2)
  exact max_le ha (hdeg3.trans (by unfold b;omega))
 have ans:ℓ*(hasseD i J E).natDegree+cut79<=ℓ*E.natDegree+source.natDegree:=by
  unfold b at htot
  omega
 rw[hℓ,mul_assoc,mul_assoc] at ans
 exact ans
end CharTwoHasse
section NativeSpecializations
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] Ndom
variable {D:ubN}{s:ubh D}{p q:K[X]}{R T:E}
theorem uBFcut79(A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ)(J e:K[X])(gd:A.secondG B=J^(2^j))(ed:B.den=e^(2^j))
  (i cut79:ℕ)(ceiling:cut79<=4*2^j)
  (lower:cut79+4*B.den.natDegree<=(alphaY (C A.eta) B.num B.den).natDegree):
  4*(2^j*(hasseD i J e).natDegree)+cut79 <=
   4*B.den.natDegree+(alphaY (C A.eta) B.num B.den).natDegree:=by
 let Y₁:=alphaY (C A.eta) B.num B.den
 let source:=(C A.gamma)^4*Y₁
 have Y_ne:Y₁≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have hpowEq:(2:ℕ)^(j+2)=2^j*4:=by rw[pow_add];rfl
 have hloc:J^(2^(j+2))=Ndom*e^(2^(j+2))+source:=by
  have loc:Ndom*B.den^4=source+(A.secondG B)^4:=B.locator
  rw[gd,ed,<- pow_mul,<- pow_mul,<- hpowEq] at loc
  linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have hlin: ∀ n:ℕ,Ndom.coeff n≠0 -> ∃ r:ℕ,n=2^r:=by
  have⟨h,_⟩:=uzT 21 le_rfl
  rw[upX] at h
  exact h
 have hcap:=uCNV Ndom J e source j i cut79 ceiling hlin hloc
 have hden:B.den.natDegree=2^j*e.natDegree:=by rw[ed,natDegree_pow]
 rw[hden,<- sd]
 apply hcap
 rw[sd]
 rw[hden] at lower
 exact lower
theorem uBFj(A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ)(J e:K[X])(gd:A.secondG B=J^(2^j))(ed:B.den=e^(2^j))
  (i:ℕ)
  (lower:2*2^j+4*B.den.natDegree<=(alphaY (C A.eta) B.num B.den).natDegree):
  4*(2^j*(hasseD i J e).natDegree)+2*2^j <=
   4*B.den.natDegree+(alphaY (C A.eta) B.num B.den).natDegree:=by
 exact uBFcut79 A B j J e gd ed i (2*2^j) (by omega) lower
end NativeSpecializations
end ProximityPrize.SubmissionBinaryLower.ufC
end
