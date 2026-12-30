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
local notation (priority := high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
theorem SLK (M J E source:F[X]) (j i:ℕ)
  (ASi:∀ n:ℕ,M.coeff n≠0→∃ r:ℕ,n=2^r)
  (AxE:J^(2^(j+2))=M*E^(2^(j+2))+source)
  (lower:2*2^j+4*(2^j*E.natDegree)≤source.natDegree):
  4*(2^j*(AFK i J E).natDegree)+2*2^j≤4*(2^j*E.natDegree)+source.natDegree:=by
 let ℓ:=2^(j+2)
 by_cases hi:i=0
 ·subst i
  have zero:AFK 0 J E=0:=by
   simp only[AFK,hasseDeriv_zero,LinearMap.id_apply,mul_comm J E]
   linear_combination (E*J)*CharTwo.two_eq_zero (R:=F[X])
  rw[zero,natDegree_zero]
  omega
 have D7O:ℓ=4*2^j:=by unfold ℓ;rw[pow_add];ring
 have hid:=FWm M J E source (j+2) i AxE
 change (AFK i J E)^ℓ=_ at hid
 have Dm5:((AFK i J E)^ℓ).natDegree=ℓ*(AFK i J E).natDegree:=
  natDegree_pow _ _

 have BSg:2*2^j+ℓ*E.natDegree≤source.natDegree:=by rw[D7O,mul_assoc];exact lower
 let b:=ℓ*E.natDegree+source.natDegree-2*2^j
 have CRu:(E^ℓ*hasseDeriv (i*ℓ) source).natDegree≤b:=by
  have ub:=G3I (i*ℓ) source
  have step:ℓ≤ i*ℓ:=Nat.le_mul_of_pos_left _ (by omega)
  refine natDegree_mul_le.trans ?_
  rw[natDegree_pow]
  unfold b
  omega
 have B1W:((hasseDeriv i E)^ℓ*source).natDegree≤b:=by
  by_cases small:E.natDegree< i
  ·rw[hasseDeriv_eq_zero_of_lt_natDegree _ _ small,zero_pow (by unfold ℓ;positivity),zero_mul,natDegree_zero]
   exact Nat.zero_le _
  have ub:=G3I i E
  have step:=Nat.mul_le_mul_left ℓ (show (hasseDeriv i E).natDegree+1≤E.natDegree by omega)
  rw[Nat.mul_add,Nat.mul_one] at step
  refine natDegree_mul_le.trans ?_
  rw[natDegree_pow]
  unfold b
  omega
 have DaA:
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree≤
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1≤k:=(Finset.mem_Icc.mp hk).1
  have AGG:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have hM0:=u2G M ASi (k*ℓ) AGG
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree
    ≤(hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E)^ℓ).natDegree:=natDegree_mul_le
   _≤0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right hM0 _
   _≤ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have D21:
   (E^ℓ*∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree≤
    2*(ℓ*E.natDegree):=by
  calc
   _≤(E^ℓ).natDegree+
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree:=
     natDegree_mul_le
   _≤ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left DaA _
   _=2*(ℓ*E.natDegree):=by ring
 have Bko:((AFK i J E)^ℓ).natDegree≤b:=by
  rw[hid]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E^ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E)^ℓ*source)).trans (max_le CRu B1W)
  exact max_le ha (D21.trans (by unfold b;omega))

 have ans:ℓ*(AFK i J E).natDegree+2*2^j≤ℓ*E.natDegree+source.natDegree:=by
  unfold b at Bko
  omega
 rw[D7O,mul_assoc,mul_assoc] at ans
 exact ans
end CharTwoHasse
section NativeSpecializations
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] LY
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
theorem M42 (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (j:ℕ) (J e:K[X]) (gd:A.WT B=J^(2^j)) (ed:B.den=e^(2^j))
  (i:ℕ)
  (lower:2*2^j+4*B.den.natDegree≤(ACN (C A.eta) B.num B.den).natDegree):
  4*(2^j*(AFK i J e).natDegree)+2*2^j≤
   4*B.den.natDegree+(ACN (C A.eta) B.num B.den).natDegree:=by
 let ARw:=ACN (C A.eta) B.num B.den
 let source:=(C A.gamma)^4*ARw
 have Dc4:ARw≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=ARw.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.AoP)) Dc4,natDegree_pow,natDegree_C]
  omega
 have Erv:(2:ℕ)^(j+2)=2^j*4:=by rw[pow_add];rfl
 have AxE:J^(2^(j+2))=LY*e^(2^(j+2))+source:=by
  have loc:LY*B.den^4=source+(A.WT B)^4:=B.A1h
  rw[gd,ed,← pow_mul,← pow_mul,← Erv] at loc
  linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have ASi:∀ n:ℕ,LY.coeff n≠0→∃ r:ℕ,n=2^r:=by
  have ⟨h,_⟩:=uzT 21 le_rfl
  rw[upX] at h
  exact h
 have Abb:=SLK LY J e source j i ASi AxE
 have BSg:B.den.natDegree=2^j*e.natDegree:=by rw[ed,natDegree_pow]
 rw[BSg,← sd]
 apply Abb
 rw[sd]
 rw[BSg] at lower
 exact lower
end NativeSpecializations
end ProximityPrize.SubmissionBinaryLower.ufC
end
