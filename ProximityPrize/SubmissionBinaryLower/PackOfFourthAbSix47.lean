import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbCoeffs47

-- Source unit FourthAbSixBase47.lean
section UnitOfFourthAbSixBase47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)
namespace Six47
variable {n:ℕ}

theorem unit_vander (x : Fin n→ K[X]) (dist:∀i j,i≠j → IsUnit (x i-x j)) :
    IsUnit (vandermonde x).det := by
  rw [det_vandermonde]
  apply IsUnit.prod_univ_iff.mpr
  intro i
  apply IsUnit.prod_iff.mpr
  intro j hj
  exact dist j i (ne_of_gt (Finset.mem_Ioi.mp hj))

theorem vander_dvd {x : Fin n→ K[X]} (dist:∀i j,i≠j → IsUnit (x i-x j))
    (p:Fin n→ K[X]) (T G:K[X])
    (h:∀i,T∣G*((vandermonde x) i ⬝ᵥ p)) (j:Fin n) : T∣G*p j := by
  choose b e using h
  let V (k:Fin n) := G*p k
  let M := vandermonde x
  have v : M *ᵥ V=T • b := by
    funext i
    change M i ⬝ᵥ V=T*b i
    rw [←e i]
    unfold M V dotProduct
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>by ring
  have w := congrArg (fun t => M.adjugate *ᵥ t) v
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
    Matrix.one_mulVec,Matrix.mulVec_smul] at w
  have dvd : T∣M.det*(G*p j) := ⟨_,congrFun w j⟩
  exact (unit_vander x dist).dvd_mul_left.mp dvd

def pick (i:Fin 3) : Fin 6 := ⟨i.val,by omega⟩
def sq (x:Fin 6→ K[X]) (i:Fin 3) := x (pick i)^2
def mass (l:Fin 6→ K[X]) := ∏i:Fin 3,l (pick i)^2
def pivot (x l:Fin 6→ K[X]) := mass l*(vandermonde (sq x)).det

def vec (x l m:Fin 6→ K[X]) (i:Fin 6) : Fin 4 → K[X] :=
  ![m i,l i^2,x i^2*l i^2,x i^4*l i^2]

def table (x l m:Fin 6→ K[X]) : Matrix (Fin 4) (Fin 4) K[X] :=
  Matrix.of ![![1,0,0,0],vec x l m 0,vec x l m 1,vec x l m 2]

def co (x l m:Fin 6→ K[X]) := (table x l m).transpose.adjugate 0

private theorem update_eq (A : Matrix (Fin 4) (Fin 4) K[X]) (i : Fin 4) (r : Fin 4 → K[X]) :
    (A.updateRow i r).det = (A.transpose.adjugate i) ⬝ᵥ r := by
  rw [←cramer_transpose_apply,cramer_eq_adjugate_mulVec]
  rfl

theorem pivot_eq (x l m:Fin 6→ K[X]) : co x l m 0=pivot x l := by
  let A := table x l m
  have a : A.det=co x l m 0 := by
    have e := update_eq A 0 (A 0)
    rw [Matrix.updateRow_eq_self] at e
    change A.det=co x l m ⬝ᵥ ![1,0,0,0] at e
    simpa [dotProduct,Fin.sum_univ_four] using e
  rw [←a]
  have s : A.submatrix Fin.succ ((0:Fin 4).succAbove) =
      diagonal (fun i:Fin 3=>l (pick i)^2)*vandermonde (sq x) := by
    ext i j : 2
    rw [Matrix.diagonal_mul,vandermonde_apply]
    fin_cases i <;> fin_cases j <;> simp [A,table,vec,pick,sq,Matrix.submatrix_apply] <;> ring
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  have e0 : A 0 0=1 := rfl
  have e1 : A 0 1=0 := rfl
  have e2 : A 0 2=0 := rfl
  have e3 : A 0 3=0 := rfl
  rw [e0,e1,e2,e3,s,Matrix.det_mul,Matrix.det_diagonal]
  simp [pivot,mass]

def trial (i:Fin 6) : Fin 4→ Fin 6 := ![i,0,1,2]
def eval3 (c:Fin 4→ K[X]) (x:K[X]) := c 1+c 2*x^2+c 3*x^4
def value (x l m:Fin 6→ K[X]) (i:Fin 6) :=
  pivot x l*m i+l i^2*eval3 (co x l m) (x i)

theorem value_eq (x l m:Fin 6→ K[X]) (i:Fin 6) :
    (Matrix.of fun k:Fin 4=>vec x l m (trial i k)).det=value x l m i := by
  have eq : (Matrix.of fun k:Fin 4=>vec x l m (trial i k))=
      (table x l m).updateRow 0 (vec x l m i) := by
    ext k j : 2
    fin_cases k <;> simp [trial,table]
  rw [eq,update_eq]
  change co x l m ⬝ᵥ vec x l m i=_
  simp [dotProduct,Fin.sum_univ_four,vec,value,eval3,pivot_eq]
  ring

theorem value_zero (x l m:Fin 6→ K[X]) (i:Fin 6) (h:i.val<3) :
    value x l m i=0 := by
  rw [←value_eq]
  fin_cases i <;> norm_num at h
  · exact Matrix.det_zero_of_row_eq (i:=0) (j:=1) (by decide) rfl
  · exact Matrix.det_zero_of_row_eq (i:=0) (j:=2) (by decide) rfl
  · exact Matrix.det_zero_of_row_eq (i:=0) (j:=3) (by decide) rfl
end Six47

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbSixBase47

-- Source unit FourthAbSix47.lean
section UnitOfFourthAbSix47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)
namespace Six47

def tail (l:Fin 6→ K[X]) := l 3^2*l 4^2*l 5^2
def poly (x l m:Fin 6→ K[X]) : Fin 6 → K[X] :=
  let a:=co x l m
  let b:=co x l (fun i=>x i*m i)
  ![-b 1,a 1,-b 2,a 2,-b 3,a 3]

theorem combine (x l m:Fin 6→ K[X]) (i:Fin 6) :
    (l i)^2*((vandermonde x) i ⬝ᵥ poly x l m)=
      x i*value x l m i - value x l (fun k=>x k*m k) i := by
  simp [poly,vandermonde_apply,dotProduct,Fin.sum_univ_succ,value,eval3]
  ring



theorem interpolate (x l m:Fin 6→ K[X]) (T G R:K[X]) (rv : ∀j,l j^2∣l 0^2*R)
    (dist:∀i j,i≠j → IsUnit (x i-x j)) (ln:∀i,l i≠0)
    (h0:∀i,T∣G*value x l m i)
    (h1:∀i,T∣G*value x l (fun k=>x k*m k) i) :
    T∣G*R*(pivot x l*m 0) := by
  have pay : ∀i,T∣G*(l 0^2*R)*((vandermonde x) i ⬝ᵥ poly x l m) := by
    intro i
    by_cases h : i.val<3
    · have e := combine x l m i
      rw [value_zero x l m i h,value_zero x l (fun k=>x k*m k) i h,mul_zero,sub_zero] at e
      rw [(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (ln i)),mul_zero]
      exact dvd_zero _
    · obtain ⟨b,hb⟩:=rv i
      rw [hb,show G*(l i^2*b)*((vandermonde x) i ⬝ᵥ poly x l m)=
        G*(l i^2*((vandermonde x) i ⬝ᵥ poly x l m))*b by ring,combine]
      apply dvd_mul_of_dvd_left
      rw [mul_sub,mul_left_comm G (x i)]
      exact dvd_sub (dvd_mul_of_dvd_right (h0 i) _) (h1 i)
  have d:=vander_dvd dist (poly x l m) T (G*(l 0^2*R)) pay
  have d1 : T∣G*(l 0^2*R)*co x l m 1 :=d 1
  have d2 : T∣G*(l 0^2*R)*co x l m 2 :=d 3
  have d3 : T∣G*(l 0^2*R)*co x l m 3 :=d 5
  have e : T∣G*(l 0^2*R)*eval3 (co x l m) (x 0) := by
    rw [eval3,mul_add,mul_add,←mul_assoc (G*(l 0^2*R)) (co x l m 2),
      ←mul_assoc (G*(l 0^2*R)) (co x l m 3)]
    exact dvd_add (dvd_add d1 (dvd_mul_of_dvd_left d2 _)) (dvd_mul_of_dvd_left d3 _)
  have z:=value_zero x l m 0 (by decide)
  unfold value at z
  rw [eq_neg_of_add_eq_zero_left z,mul_neg,dvd_neg]
  convert e using 1
  ring
end Six47
open Six47

theorem ab_six47 (hq:q=1∨q=2) (z:Fin 6→ K) (inj:Function.Injective z)
    (m l:Fin 6→ K[X]) (T G R:K[X]) (rv : ∀j,l j^2∣l 0^2*R) (ln:∀j,l j≠0)
    (d0:∀w:Fin 4→ Fin 6,T∣G*(Matrix.of fun i:Fin 4=>
      ![m (w i),l (w i)^2,C ((z (w i))^q)^2*l (w i)^2,C ((z (w i))^q)^4*l (w i)^2]).det)
    (d1:∀w:Fin 4→ Fin 6,T∣G*(Matrix.of fun i:Fin 4=>
      ![C ((z (w i))^q)*m (w i),l (w i)^2,C ((z (w i))^q)^2*l (w i)^2,
      C ((z (w i))^q)^4*l (w i)^2]).det) :
    T∣G*m 0*(mass l*R) := by
  let x (i:Fin 6) := C ((z i)^q)
  have dist : ∀i j,i≠j → IsUnit (x i-x j) := by
    intro i j ne
    exact Mob47.unit_diff hq (inj.ne ne)
  have dists : ∀i j,i≠j → IsUnit (sq x i-sq x j) := by
    intro i j ne
    have ij : pick i≠pick j := fun e=>ne (Fin.ext (congrArg (fun z:Fin 6 => z.val) e))
    exact zc47_unit hq (inj.ne ij)
  have h0 : ∀i,T∣G*value x l m i := by
    intro i
    rw [←value_eq]
    exact d0 (trial i)
  have h1 : ∀i,T∣G*value x l (fun k=>x k*m k) i := by
    intro i
    rw [←value_eq]
    exact d1 (trial i)
  apply (unit_vander (sq x) dists).dvd_mul_left.mp
  rw [show (vandermonde (sq x)).det*(G*m 0*(mass l*R))=
    G*R*(pivot x l*m 0) by unfold pivot; ring]
  exact interpolate x l m T G R rv dist ln h0 h1

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAbSix47
