import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVWidth47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthPanel47

-- Source unit FourthVOut47.lean
section UnitOfFourthVOut47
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
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
namespace Duo47
variable (a : Duo47 f)

noncomputable def χ : K[X] := det (V47.sq a.p) a.d
noncomputable def Δ : K[X] := a.g^3*a.χ
noncomputable def T : K[X] := a.g^2*a.χ
noncomputable def F : Vec := fun j => det (V47.sq a.p) (col a.M j)
theorem χn : a.χ≠0 := a.nz
theorem Δn : a.Δ≠0 := mul_ne_zero (pow_ne_zero _ a.gn) a.χn
theorem tn : a.T≠0 := mul_ne_zero (pow_ne_zero _ a.gn) a.χn
theorem χd : a.χ.natDegree ≤ 2*ht a.p + ht a.d := by
  have d := det_deg (V47.sq a.p) a.d
  rw [ht_sq] at d
  exact d
theorem xjet (j:Bool) :
    ∃ r : K[X],a.F j=a.e*a.p j*a.B^2+f.H*a.g*a.χ*(msg47 f j)^2+f.H^3*r := by
  obtain ⟨l,h⟩ := a.jet false j
  obtain ⟨r,k⟩ := a.jet true j
  refine ⟨a.p true^2*l+a.p false^2*r,?_⟩
  unfold F B χ det col V47.sq M
  rw [add_pow_char _ _ 2]
  linear_combination a.p true^2*h + a.p false^2*k -
    (a.p true^2*(a.e*a.p j*(msg47 f false)^4+f.H*(a.g*a.d false)*(msg47 f j)^2)
    +a.p false^2*(a.e*a.p j*(msg47 f true)^4+f.H*(a.g*a.d true)*(msg47 f j)^2))*CharTwo.two_eq_zero (R:=K[X])

structure Project (l : a.Link) where
  A : Vec
  zz : Vec
  high : ∀j,f.H*A j=a.g^2*a.F j+a.e*a.p j*l.L^2
  low : ∀j,A j=a.Δ*(msg47 f j)^2+f.H^2*zz j
  z : ∀j,∃ v : K[X], zz j=a.g^2*v+f.H*a.e*a.p j*l.err^2

namespace Link
variable {a} (l : a.Link)
theorem project : Nonempty (a.Project l) := by
  choose v hv using a.xjet
  let zz : Vec := fun j => a.g^2*v j+f.H*a.e*a.p j*l.err^2
  let A : Vec := fun j => a.Δ*(msg47 f j)^2+f.H^2*zz j
  refine ⟨A,zz,?_,fun _ => rfl,fun j => ⟨v j,rfl⟩⟩
  intro j
  unfold A zz Δ
  rw [hv j,l.low,add_pow_char _ _ 2]
  linear_combination -a.g^2*a.e*a.p j*a.B^2*CharTwo.two_eq_zero (R:=K[X])
end Link
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVOut47

-- Source unit FourthVFold47.lean
section UnitOfFourthVFold47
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
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
namespace Duo47
variable (a : Duo47 f)

namespace Project
variable {a} {l : a.Link} (b : a.Project l)
theorem crossed : det a.p b.A = a.T*l.L := by
  apply mul_left_cancel₀ f.hn
  have x := b.high false
  have y := b.high true
  have h := l.rel false
  have k := l.rel true
  unfold F col det V47.sq at x y
  unfold O det at h k
  unfold det T χ det V47.sq
  linear_combination a.p true*x + a.p false*y + a.g^2*a.p true^2*h + a.g^2*a.p false^2*k
    + a.e*a.p false*a.p true*l.L^2*CharTwo.two_eq_zero (R:=K[X])

noncomputable def err : Mat := fun i j =>
    a.Δ^2*a.M i j+a.e*a.p j*(b.A i)^2+f.H*a.g*a.d i*a.Δ*b.A j

theorem row_zero (i:Bool) : det a.p (b.err i)=0 := by
  have h := l.rel i
  have k := b.crossed
  unfold det T at k
  unfold O det at h
  unfold det err Δ
  linear_combination (a.g^3*a.χ)^2*h + f.H*a.g*a.d i*(a.g^3*a.χ)*k +
    (a.p true*a.e*a.p false*b.A i^2 + f.H*a.d i*l.L*(a.g^3*a.χ)^2)*CharTwo.two_eq_zero (R:=K[X])

theorem col_zero (j:Bool) : det (V47.sq a.p) (col b.err j)=0 := by
  have s := congrArg (fun x : K[X] => x^2) b.crossed
  have h := b.high j
  unfold det T at s
  rw [add_pow_char _ _ 2] at s
  unfold F det V47.sq col at h
  change _=_
  unfold det V47.sq col err Δ
  have t : a.p true^2*a.d false+a.p false^2*a.d true=a.χ := rfl
  linear_combination - (a.g^2*a.χ)^2*h+a.e*a.p j*s+ f.H*a.g^4*a.χ*b.A j*t+
    f.H*(a.g^2*a.χ)^2*b.A j*CharTwo.two_eq_zero (R:=K[X])

theorem extend (i j : Bool) :
    ∃v : K[X], b.err i j = f.H^3*(a.Δ^2*v+f.H*a.e*a.p j*(b.zz i)^2+a.g*a.d i*a.Δ*b.zz j) := by
  obtain ⟨v,h⟩ := a.jet i j
  refine ⟨v,?_⟩
  unfold err M
  rw [b.low,b.low,add_pow_char _ _ 2]
  linear_combination a.Δ^2*h
end Project
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVFold47

-- Source unit FourthVWeave47.lean
section UnitOfFourthVWeave47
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
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
namespace Duo47
variable (a : Duo47 f)

namespace Project
variable {a} {l : a.Link} (b : a.Project l)
theorem weave : ∃ w:K[X],∀i j, b.err i j=f.H^3*a.p j*(a.p i)^2*w := by
  have single (i:Bool) : ∃r:K[X],∀j, b.err i j=f.H^3*a.p j*r := by
    obtain ⟨k,hk⟩ := a.pp.factor (b.row_zero i)
    have div : f.H^3 ∣ k := by
      apply a.pp.remove
      intro j
      rw [←hk]
      obtain ⟨z,r⟩ := b.extend i j
      rw [r]
      exact dvd_mul_right _ _
    obtain ⟨r,hr⟩ := div
    exact ⟨r,fun j => by rw [hk,hr];ring⟩
  choose v h using single
  obtain ⟨j,hj,_⟩ := a.pp.live
  have con : det (V47.sq a.p) v=0 := by
    have r := b.col_zero j
    unfold det col at r
    rw [h,h] at r
    unfold det
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 f.hn) hj)
    linear_combination r
  obtain ⟨w,hw⟩ := a.pp.squared.factor con
  refine ⟨w,fun i j => ?_⟩
  rw [h,hw];unfold V47.sq;ring

theorem entry {w:K[X]} (e : ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w) (i j : Bool) :
    ∃v : K[X],a.p j*(a.p i)^2*w=a.Δ^2*v+f.H*a.e*a.p j*(b.zz i)^2+a.g*a.d i*a.Δ*b.zz j := by
  obtain ⟨v,h⟩ := b.extend i j
  refine ⟨v,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 f.hn)
  rw [←h,e];ring

theorem nonzero (hs : 100000000≤ S.card) {w:K[X]} (e : ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
    (s : ∀i,∃n:K[X],a.g*a.χ*b.A i=n^2) : w≠0 := by
  intro z
  choose n hn using s
  apply a.root_out hs n a.T a.tn
  intro i j
  rw [show (n i)^4=((n i)^2)^2 by ring,← hn,← hn]
  have h := e i j
  rw [z,mul_zero] at h
  unfold err Δ at h
  unfold T
  linear_combination (a.g*a.χ)^2*h
end Project
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVWeave47

-- Source unit FourthVPrices47.lean
section UnitOfFourthVPrices47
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
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
namespace Duo47
variable (a : Duo47 f)

namespace Project
variable {a} {l : a.Link} (b : a.Project l)
theorem costL {c:ℕ} (cc : ∀ i j,(a.M i j).natDegree ≤ c) :
    l.L.natDegree+f.H.natDegree+ht a.d≤ c+ht a.p ∨ l.L.natDegree=0 := by
  by_cases n : l.L=0
  · exact Or.inr (by rw [n,natDegree_zero])
  obtain ⟨i,ni,hi⟩ := a.dd.live
  have u : (a.O i).natDegree≤ ht a.p+c :=
    (det_deg _ _).trans (Nat.add_le_add_left (le_ht (cc i)) _)
  rw [l.rel, natDegree_mul (mul_ne_zero f.hn ni) n,natDegree_mul f.hn ni,hi] at u
  left;omega

theorem costA {c:ℕ} (cc : ∀ i j,(a.M i j).natDegree ≤ c) :
    ht b.A+f.H.natDegree≤ max (2*a.g.natDegree+2*ht a.p+c)
      (a.e.natDegree+ht a.p+2*l.L.natDegree) ∨ ht b.A=0 := by
  obtain ⟨j,hj⟩ := ach b.A
  by_cases n : b.A j=0
  · exact Or.inr (by rw [←hj,n,natDegree_zero])
  left
  rw [←hj,add_comm,←natDegree_mul f.hn n,b.high]
  apply (natDegree_add_le _ _).trans
  apply max_le_max
  · have u := det_deg (V47.sq a.p) (col a.M j)
    rw [ht_sq] at u
    have hc : ht (col a.M j)≤ c := le_ht (fun i => cc i j)
    apply natDegree_mul_le.trans
    rw [natDegree_pow]
    unfold F
    omega
  · apply natDegree_mul_le.trans
    rw [natDegree_pow]
    exact Nat.add_le_add_right (natDegree_mul_le.trans (Nat.add_le_add_left (at_le _ _) _)) _

theorem costW {c:ℕ} (cc : ∀ i j,(a.M i j).natDegree ≤ c)
    {w:K[X]} (e : ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w) (wn : w≠0) :
    w.natDegree+3*f.H.natDegree+3*ht a.p ≤
    max (max (6*a.g.natDegree+2*a.χ.natDegree+c) (a.e.natDegree+ht a.p+2*ht b.A))
      (f.H.natDegree+4*a.g.natDegree+ht a.d+a.χ.natDegree+ht b.A) := by
  obtain ⟨i,ni,hi⟩ := a.pp.live
  have x : w.natDegree+3*f.H.natDegree+3*ht a.p=(b.err i i).natDegree := by
    have nf := pow_ne_zero 3 f.hn
    have np := mul_ne_zero nf ni
    rw [e,natDegree_mul (mul_ne_zero np (pow_ne_zero 2 ni)) wn,natDegree_mul np
      (pow_ne_zero _ ni),natDegree_mul nf ni,natDegree_pow,natDegree_pow,hi]
    omega
  have h : a.Δ.natDegree≤3*a.g.natDegree+a.χ.natDegree := by
    apply natDegree_mul_le.trans
    rw [natDegree_pow]
  rw [x,err]
  apply (natDegree_add_le _ _).trans
  apply max_le_max
  · apply (natDegree_add_le _ _).trans
    apply max_le_max
    · apply natDegree_mul_le.trans
      rw [natDegree_pow]
      have := cc i i
      omega
    · apply natDegree_mul_le.trans
      rw [natDegree_pow]
      have u := natDegree_mul_le (p:=a.e) (q:=a.p i)
      have := at_le b.A i
      omega
  · have u := (natDegree_mul_le (p:=f.H*a.g*a.d i*a.Δ) (q:=b.A i))
    have v := natDegree_mul_le (p:=f.H*a.g*a.d i) (q:=a.Δ)
    have t := natDegree_mul_le (p:=f.H*a.g) (q:=a.d i)
    have r := natDegree_mul_le (p:=f.H) (q:=a.g)
    have := at_le b.A i
    have := at_le a.d i
    omega
end Project
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVPrices47

-- Source unit FourthVExact47.lean
section UnitOfFourthVExact47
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
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
namespace Duo47
variable (a : Duo47 f)

namespace Project
variable {a} {l : a.Link} (b : a.Project l)

private theorem sqA_cap {p g d e c h L A y : ℕ}
    (sm : p ≤ 24000) (χd : c ≤ 2*p+d) (dg : g+d ≤ 306000) (pe : e+p ≤ 306000)
    (ma : y ≤ A) (cost : A+h ≤ max (2*g+2*p+4501000) (e+p+2*L) ∨ A=0)
    (ld : L+d+h ≤ 4501000+p) (hd : 2090000 ≤ h) :
    g+c+y < 2*h := by
  omega

private theorem sqA_aux (g χ A H m z : K[X])
    (lo : A = (g^3 * χ)*m^2+H^2*z)
    (lt : g.natDegree + χ.natDegree + A.natDegree < 2*H.natDegree) :
    ∃ n : K[X], g*χ*A=n^2 := by
  apply (derivative_eq_zero_iff_sq _).mp
  have dv : H^2 ∣ (g*χ*A).derivative := by
    have e : g*χ*A=(g^2*χ*m)^2+H^2*(g*χ*z) := by
      rw [lo]
      ring
    rw [e,derivative_add,derivative_square,zero_add,derivative_mul,derivative_square,
      zero_mul,zero_add]
    exact dvd_mul_right _ _
  by_contra n
  have e := natDegree_le_of_dvd dv n
  rw [natDegree_pow] at e
  apply lt.not_ge
  exact e.trans (((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans
    (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)))

theorem sqA (sm : ht a.p ≤ 24000) (i:Bool) :
    ∃n:K[X],a.g*a.χ*b.A i=n^2 :=
  sqA_aux a.g a.χ (b.A i) f.H (msg47 f i) (b.zz i) (b.low i)
    (sqA_cap sm a.χd a.dg a.pe (at_le b.A i) (b.costA a.cd) l.ld f.hd)

end Project
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVExact47

-- Source unit FourthVDiv47.lean
section UnitOfFourthVDiv47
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
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
namespace Duo47
variable (a : Duo47 f)

namespace Project
variable {a} {l : a.Link} (b : a.Project l)
private theorem remove_fourth {p : Vec} (cp : prim p)
    (fl : ∀i,(p i).derivative=0) (R U : K[X])
    (dv : ∀i,∃m:K[X],R∣(p i)^2*U+m^4) :
    ∃y:K[X], R∣U+y^4 := by
  obtain ⟨s,t,e⟩ := cp
  obtain ⟨x,hx⟩ := (derivative_eq_zero_iff_sq _).mp (fl false)
  obtain ⟨z,hz⟩ := (derivative_eq_zero_iff_sq _).mp (fl true)
  obtain ⟨m,dm⟩ := dv false
  obtain ⟨n,dn⟩ := dv true
  have ep : (s*x)^4*(p false)^2+(t*z)^4*(p true)^2=1 := by
    have e4 := congrArg (fun v:K[X] => v^4) e
    rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,one_pow,hx,hz] at e4
    rw [hx,hz]
    linear_combination e4
  refine ⟨s*x*m+t*z*n,?_⟩
  have k := dvd_add (dvd_mul_of_dvd_right dm ((s*x)^4)) (dvd_mul_of_dvd_right dn ((t*z)^4))
  convert k using 1
  rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
  linear_combination -U*ep

theorem fourth_div (fl : ∀ i,(a.p i).derivative=0)
    {w:K[X]} (e : ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
    (s : ∀i,∃n:K[X],a.g*a.χ*b.A i=n^2)
    (u : K[X]) (hl : f.H*u=Ndom) :
    ∃y:K[X],a.g^6*a.e^3*u^4*a.χ^3∣Ndom^3*((a.g*a.χ)^2*a.e^3*u*w)+y^4 := by
  apply remove_fourth a.pp fl
  intro i
  obtain ⟨n,dn⟩ := s i
  refine ⟨a.e*u*n,?_⟩
  apply a.pp.remove
  intro j
  have t := e i j
  unfold err Δ at t
  refine ⟨a.g^2*a.χ*a.M i j+f.H*a.d i*b.A j,?_⟩
  rw [←hl,show (a.e*u*n)^4=(a.e*u)^4*(n^2)^2 by ring,←dn]
  linear_combination -(a.g*a.χ)^2*a.e^3*u^4*t+
    a.p j*(a.e*u)^4*(a.g*a.χ*b.A i)^2*CharTwo.two_eq_zero (R:=K[X])
end Project
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVDiv47

-- Source unit FourthVRoots47.lean
section UnitOfFourthVRoots47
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

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

namespace Family47
open V47
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
namespace Duo47
variable (a : Duo47 f)

private theorem alive (x : L₀) :
    ∃i,a.p i≠0 ∧ v4 ι₀ x (a.p i)=0 := by
  have some : ∃i,((a.p i).map ι₀).eval x ≠ 0 := by
    by_contra! h
    obtain ⟨u,v,e⟩:=a.pp
    have d:=congrArg (fun t:K[X] => (t.map ι₀).eval x) e
    simp [h] at d
  obtain ⟨i,h⟩:=some
  refine ⟨i,?_,vunit ι₀ x h⟩
  intro hi
  simp [hi] at h

namespace Project
variable {a} {l : a.Link} (b : a.Project l) {w:K[X]}

private theorem paid_entry (e : ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
    (wn : w≠0) (x:L₀) (m:ℤ) (sm : m≤1)
    (gg:At4 ι₀ x a.g 1) (hh:At4 ι₀ x f.H m) (zz:∀i,At4 ι₀ x (b.zz i) 1) :
    m+2 ≤ v4 ι₀ x w := by
  obtain ⟨i,pn,pu⟩:=a.alive x
  obtain ⟨v,hv⟩:=b.entry e i i
  have d : At4 ι₀ x a.Δ 3 :=
    ((gg.pow 3).mul (a40 ι₀ x a.χ)).weaken (by norm_num)
  have pay : At4 ι₀ x (a.p i*(a.p i)^2*w) (m+2) := by
    rw [hv]
    refine At4.add (At4.add ?_ ?_) ?_
    · exact ((d.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
    · exact (((hh.mul (a40 ι₀ x a.e)).mul (a40 ι₀ x (a.p i))).mul
        ((zz i).pow 2)).weaken (by omega)
    · exact (((gg.mul (a40 ι₀ x (a.d i))).mul d).mul (zz i)).weaken (by omega)
  have o:=pay (mul_ne_zero (mul_ne_zero pn (pow_ne_zero _ pn)) wn)
  rw [vmul ι₀ x (mul_ne_zero pn (pow_ne_zero _ pn)) wn,
    vmul ι₀ x pn (pow_ne_zero _ pn),vpow ι₀ x pn,pu] at o
  simpa using o

theorem shared (e : ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
    (wn : w≠0) (x:L₀) (gg:0< rootMultiplicity x (a.g.map ι₀))
    (hh:0< rootMultiplicity x (f.H.map ι₀)) :
    3≤ rootMultiplicity x (w.map ι₀) := by
  have g : At4 ι₀ x a.g 1 := by intro nz;unfold v4 mult;omega
  have h : At4 ι₀ x f.H 1 := by intro nz;unfold v4 mult;omega
  have z (i:Bool) : At4 ι₀ x (b.zz i) 1 := by
    obtain ⟨v,hv⟩:=b.z i
    rw [hv]
    refine At4.add ?_ ?_
    · exact ((g.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
    · exact (((h.mul (a40 ι₀ x a.e)).mul (a40 ι₀ x (a.p i))).mul
        (a40 ι₀ x (l.err^2))).weaken (by omega)
  have pay:=b.paid_entry e wn x 1 (by decide) g h z
  unfold v4 mult at pay
  omega

theorem sharedC (e : ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
    (wn : w≠0) (x:L₀) (gg:0< rootMultiplicity x (a.χ.map ι₀))
    (hh:0< rootMultiplicity x (f.H.map ι₀)) :
    1≤ rootMultiplicity x (w.map ι₀) := by
  obtain ⟨i,pn,pu⟩:=a.alive x
  obtain ⟨v,hv⟩:=b.entry e i i
  have g : At4 ι₀ x a.χ 1 := by intro nz;unfold v4 mult;omega
  have h : At4 ι₀ x f.H 1 := by intro nz;unfold v4 mult;omega
  have d : At4 ι₀ x a.Δ 1 := ((a40 ι₀ x (a.g^3)).mul g).weaken (by omega)
  have pay : At4 ι₀ x (a.p i*(a.p i)^2*w) 1 := by
    rw [hv]
    refine At4.add (At4.add ?_ ?_) ?_
    · exact ((d.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
    · exact (((h.mul (a40 ι₀ x a.e)).mul (a40 ι₀ x (a.p i))).mul (a40 ι₀ x ((b.zz i)^2))).weaken (by omega)
    · exact (((a40 ι₀ x (a.g*a.d i)).mul d).mul (a40 ι₀ x (b.zz i))).weaken (by omega)
  have o:=pay (mul_ne_zero (mul_ne_zero pn (pow_ne_zero _ pn)) wn)
  rw [vmul ι₀ x (mul_ne_zero pn (pow_ne_zero _ pn)) wn,
    vmul ι₀ x pn (pow_ne_zero _ pn),vpow ι₀ x pn,pu] at o
  simp only [zero_mul,add_zero,zero_add,mul_zero] at o
  unfold v4 mult at o
  omega

theorem odd (e : ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
    (s : ∀i,∃n:K[X],a.g*a.χ*b.A i=n^2) (wn : w≠0)
    (x:L₀) (gg:rootMultiplicity x (a.g.map ι₀)%2=1)
    (cc:rootMultiplicity x (a.χ.map ι₀)=0) :
    2≤ rootMultiplicity x (w.map ι₀) := by
  by_cases hh:0< rootMultiplicity x (f.H.map ι₀)
  · exact le_trans (by decide : 2≤3) (b.shared e wn x (by omega) hh)
  have g : At4 ι₀ x a.g 1 := by intro nz;unfold v4 mult;omega
  have d : At4 ι₀ x a.Δ 3 :=
    ((g.pow 3).mul (a40 ι₀ x a.χ)).weaken (by norm_num)
  have hv : v4 ι₀ x f.H=0 := by unfold v4 mult;omega
  have z (i:Bool) : At4 ι₀ x (b.zz i) 1 := by
    have aa : At4 ι₀ x (b.A i) 1 := by
      intro an
      obtain ⟨n,en⟩:=s i
      have nn : n≠0 := by
        intro h
        exact (mul_ne_zero (mul_ne_zero a.gn a.χn) an) (en.trans (by simp [h]))
      have va:=congrArg (v4 ι₀ x) en
      rw [vmul ι₀ x (mul_ne_zero a.gn a.χn) an,vmul ι₀ x a.gn a.χn,vpow ι₀ x nn] at va
      unfold v4 mult at va ⊢
      omega
    have bzz : At4 ι₀ x (f.H^2*b.zz i) 1 := by
      have showz : f.H^2*b.zz i = b.A i+a.Δ*(msg47 f i)^2 := by
        rw [b.low]
        linear_combination -(a.Δ*(msg47 f i)^2)*CharTwo.two_eq_zero (R:=K[X])
      rw [showz]
      exact aa.add ((d.mul (a40 ι₀ x ((msg47 f i)^2))).weaken (by omega))
    intro zn
    have order:=bzz (mul_ne_zero (pow_ne_zero 2 f.hn) zn)
    rw [vmul ι₀ x (pow_ne_zero _ f.hn) zn,vpow ι₀ x f.hn,hv] at order
    simpa using order
  have pay:=b.paid_entry e wn x 0 (by decide) g (a40 ι₀ x f.H) z
  unfold v4 mult at pay
  omega

end Project
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVRoots47

-- Source unit FourthSquareJet47.lean
section UnitOfFourthSquareJet47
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

theorem cubic_delta (κ M P : K[X]) (mh : hasseDeriv 2 M=κ*M.derivative) :
    M*L κ (M^3*P)+M.derivative*(M^3*P).derivative=M^4*L κ P := by
  rw [show M^3=M^2*M by ring]
  unfold L
  simp only [hasse2_mul,hasse2_square,mh,derivative_mul,derivative_square,zero_mul,zero_add]
  linear_combination (M^2*M.derivative^2*P + M^3*M.derivative*P.derivative +
      κ*M^3*M.derivative*P)*CharTwo.two_eq_zero (R:=K[X])

theorem cubic_flat (κ M P t V e n : K[X]) (mh : hasseDeriv 2 M=κ*M.derivative)
    (h : M^3*P=n^4+t^2*e^4*V) :
    M^4*L κ P=M*L κ (t^2*e^4*V)+M.derivative*(t^2*e^4*V).derivative := by
  rw [←cubic_delta κ M P mh,h,L,map_add,hasse2_fourth,derivative_add,derivative_fourth,
      zero_add,zero_add]
  rfl

theorem cubic_deg (κ P t V e n : K[X]) (kd : κ.natDegree≤0)
    (mh : hasseDeriv 2 Ndom=κ*Ndom.derivative)
    (h : Ndom^3*P=n^4+t^2*e^4*V) (vd : V.natDegree≤5419000) (ed : e.natDegree≤7152)
    (pn : L κ P≠0) : (L κ P).natDegree+843848≤2*t.natDegree := by
  have E := congrArg natDegree (cubic_flat κ Ndom P t V e n mh h)
  rw [natDegree_mul (pow_ne_zero _ ndomN) pn,natDegree_pow,locator_degree] at E
  let R := t^2*e^4*V
  have rd : R.natDegree≤2*t.natDegree+5447608 := by
    have d := natDegree_mul_le (p:=t^2*e^4) (q:=V)
    have d' := natDegree_mul_le (p:=t^2) (q:=e^4)
    rw [natDegree_pow,natDegree_pow] at d'
    unfold R
    omega
  have ld : (L κ R).natDegree≤ R.natDegree := by
    refine (natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_hasseDeriv_le R 2).trans (Nat.sub_le _ _)) ?_)
    have d := natDegree_mul_le (p:=κ) (q:=R.derivative)
    have dd := natDegree_derivative_le R
    omega
  have dd := natDegree_derivative_le R
  have dn := natDegree_derivative_le Ndom
  have d := natDegree_add_le (Ndom*L κ R) (Ndom.derivative*R.derivative)
  have a := natDegree_mul_le (p:=Ndom) (q:=L κ R)
  have b := natDegree_mul_le (p:=Ndom.derivative) (q:=R.derivative)
  rw [locator_degree] at dn a
  change 4*2097152+(L κ P).natDegree=(Ndom*L κ R+Ndom.derivative*R.derivative).natDegree at E
  omega

theorem delta_row (κ M e h t v : K[X]) (mh : hasseDeriv 2 M=κ*M.derivative) :
    L κ (M*h^4+t^2*(e*v))=t.derivative^2*e*v+t^2*L κ (e*v) := by
  unfold L
  simp only [map_add,hasse2_mul,hasse2_square,hasse2_fourth,mh,derivative_mul,
    derivative_fourth,derivative_square,mul_zero,zero_mul,add_zero,zero_add]
  linear_combination κ*M.derivative*h^4*CharTwo.two_eq_zero (R:=K[X])

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthSquareJet47

-- Source unit FourthRank3Orders47.lean
section UnitOfFourthRank3Orders47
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

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

namespace Rank3
variable {F:Type*} [Field F] [CharP F 2]

theorem L_four (κ P Q : F[X]) : L κ (P^4*Q)=P^4*L κ Q := by
  rw [L,L,hasse2_mul,hasse2_fourth,derivative_mul,derivative_fourth]
  ring

theorem L_map (i : K→+*F) (κ P : K[X]) :
    (L κ P).map i=L (κ.map i) (P.map i) := by
  rw [L,L,Polynomial.map_add,Polynomial.map_mul,hasseDeriv_map,derivative_map]

theorem L_third (κ : F[X]) (x : F) (R : F[X])
    (zero : L κ ((X-C x)^3*R)=0) : (X-C x)∣R := by
  let z := X-C x
  have zn : z≠0 := X_sub_C_ne_zero x
  have zd : z.derivative=1 := by unfold z;simp
  have eq : z*R+z^2*L κ (z*R)=0 := by
    change L κ (z^3*R)=0 at zero
    rw [show z^3*R=z^2*(z*R) by ring,L,hasse2_mul,hasse2_square,derivative_mul (f:=z^2),
      derivative_square,zd] at zero
    unfold L
    linear_combination zero
  have div : z^2∣z*R :=
    ⟨-L κ (z*R),by rw [mul_neg];exact eq_neg_of_add_eq_zero_left eq⟩
  rw [pow_two,mul_dvd_mul_iff_left zn] at div
  exact div

theorem L_residue (κ P : F[X]) (x : F) (pn : P≠0) (zero : L κ P=0) :
    rootMultiplicity x P%4≠3 := by
  intro o
  let r := rootMultiplicity x P/4
  let z := X-C x
  have m : rootMultiplicity x P=4*r+3 := by unfold r;omega
  obtain ⟨R,e⟩ := pow_rootMultiplicity_dvd P x
  rw [m,pow_add,mul_comm 4 r,pow_mul,mul_assoc] at e
  have zn := X_sub_C_ne_zero x
  rw [e,L_four] at zero
  have q := (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ (pow_ne_zero _ zn))
  obtain ⟨T,eq⟩ := L_third κ x R q
  have d : 4*r+4≤ rootMultiplicity x P := by
    apply (le_rootMultiplicity_iff pn).mpr
    refine ⟨T,?_⟩
    rw [e,eq,pow_add,mul_comm 4 r,pow_mul]
    ring
  omega

theorem at4_four (i : K→+*F) (x : F) {κ P : K[X]} {n : ℤ}
    (h : At4 i x P n) (hn : 0≤ n) (hd : n%4=0) :
    At4 i x (L κ P) n ∧ At4 i x P.derivative n := by
  by_cases zero : P=0
  · subst P;simp [L,At4]
  let m := n.toNat/4
  have m0 : n=((m*4:ℕ):ℤ) := by unfold m;omega
  have a : m*4≤ rootMultiplicity x (P.map i) := by
    have d := h zero
    unfold v4 mult at d
    omega
  obtain ⟨Q,e⟩ := (le_rootMultiplicity_iff (mapN i zero)).mp a
  rw [pow_mul] at e
  constructor
  · intro ln
    rw [m0,v4,mult,Int.ofNat_le]
    apply (le_rootMultiplicity_iff (mapN i ln)).mpr
    rw [L_map,e,L_four,pow_mul]
    exact dvd_mul_right _ _
  · intro dn
    rw [m0,v4,mult,Int.ofNat_le]
    apply (le_rootMultiplicity_iff (mapN i dn)).mpr
    rw [←derivative_map,e,derivative_mul,derivative_fourth,zero_mul,zero_add,pow_mul]
    exact dvd_mul_right _ _

end Rank3

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthRank3Orders47

-- Source unit FourthRank3Delta47.lean
section UnitOfFourthRank3Delta47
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

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

namespace Rank3
open Family47.Span47
variable {F:Type*} [Field F] [CharP F 2] (i : K→+*F) (x : F)

theorem atL (κ P:K[X]) {d:ℤ} (h:At4 i x P d) : At4 i x (L κ P) (d-2) := by
  apply At4.add
  · exact (h.hasse 2).weaken (by omega)
  · exact ((a40 i x κ).mul h.deriv).weaken (by omega)

theorem delta4 {κ E y:K[X]} (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
    (n:L κ E≠0) {k:ℤ} (h:At4 i x (Ndom^3*E+y^4) k) :
    k-2≤4*v4 i x Ndom+v4 i x (L κ E) ∧
    (0≤ k → k%4=0 → k≤4*v4 i x Ndom+v4 i x (L κ E)) := by
  let R := Ndom^3*E+y^4
  have eq : Ndom^4*L κ E=Ndom*L κ R+Ndom.derivative*R.derivative := by
    rw [←cubic_delta κ Ndom E mh]
    unfold R L
    rw [map_add,hasse2_fourth,derivative_add,derivative_fourth,add_zero,add_zero]
  have lift (b:ℤ) (j:At4 i x (L κ R) b) (p:At4 i x R.derivative b) :
      b≤4*v4 i x Ndom+v4 i x (L κ E) := by
    have e : At4 i x (Ndom^4*L κ E) b := by
      rw [eq]
      exact (((a40 i x Ndom).mul j).weaken (by omega)).add
        (((a40 i x Ndom.derivative).mul p).weaken (by omega))
    have v := e (mul_ne_zero (pow_ne_zero _ ndomN) n)
    rw [vmul i x (pow_ne_zero _ ndomN) n,vpow i x ndomN] at v
    exact v
  refine ⟨lift _ (atL i x κ _ h) (h.deriv.weaken (by omega)),?_⟩
  intro hn hd
  obtain ⟨l,r⟩ := at4_four i x (κ:=κ) h hn hd
  exact lift _ l r

private theorem delta_arith (h l g e w c n b : ℤ)
    (h0:0≤ h) (h1:h≤1) (g0:0≤ g) (l0:0≤ l) (e0:0≤ e) (w0:0≤ w) (c0:0≤ c) (b0:0≤ b)
    (node:n=h+l)
    (sharedC:0< c → 0< h → 1≤ w)
    (shared:0< g → 0< h → 3≤ w) (odd:g%2=1 → c=0 → 2≤ w)
    (base:3*e-2≤ b) (lo:6*g+3*e+4*l+3*c-2≤4*n+b)
    (strong:(6*g+3*e+4*l+3*c)%4=0 → 6*g+3*e+4*l+3*c≤4*n+b) :
    6*g+e+c≤ b+2*w := by
  by_cases z : g=0
  · by_cases cpos : 0< c
    · by_cases hs : 0< h
      · have := sharedC cpos hs
        omega
      omega
    omega
  by_cases hs : 0< h
  · have := shared (by omega) hs
    omega
  by_cases ec : 0< e+w+c
  · omega
  have gn : g%2=0 := by
    by_contra ng
    have := odd (by omega) (by omega)
    omega
  have ez : e=0 := by omega
  have mod : (6*g+3*e+4*l+3*c)%4=0 := by
    rw [show 6*g+3*e+4*l+3*c=4*(3*(g/2)+l) by omega]
    simp
  have := strong mod
  omega

theorem delta_value {H l g e w c y κ:K[X]} (hl:H*l=Ndom)
    (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
    (dv:g^6*e^3*l^4*c^3∣Ndom^3*((g*c)^2*e^3*l*w)+y^4)
    (n:L κ ((g*c)^2*e^3*l*w)≠0)
    (sharedC:0< v4 i x c → 0< v4 i x H → 1≤ v4 i x w)
    (shared:0< v4 i x g → 0< v4 i x H → 3≤ v4 i x w)
    (odd:v4 i x g%2=1 → v4 i x c=0 → 2≤ v4 i x w) :
    6*v4 i x g+v4 i x e+v4 i x c≤ v4 i x (L κ ((g*c)^2*e^3*l*w))+2*v4 i x w := by
  have hn := left_ne_zero_of_mul (show H*l≠0 by rw [hl];exact ndomN)
  have ln := right_ne_zero_of_mul (show H*l≠0 by rw [hl];exact ndomN)
  have node : v4 i x Ndom=v4 i x H+v4 i x l := by rw [←hl,vmul i x hn ln]
  have d : At4 i x (Ndom^3*((g*c)^2*e^3*l*w)+y^4) (6*v4 i x g+3*v4 i x e+4*v4 i x l+3*v4 i x c) := by
    obtain ⟨r,re⟩ := dv
    rw [re]
    exact ((((((a4 i x g).pow 6).mul ((a4 i x e).pow 3)).mul ((a4 i x l).pow 4)).mul ((a4 i x c).pow 3)).mul
      (a40 i x r)).weaken (by omega)
  obtain ⟨lo,more⟩ := delta4 i x mh n d
  have a : At4 i x ((g*c)^2*e^3*l*w) (3*v4 i x e) := by
    exact ((((a40 i x ((g*c)^2)).mul ((a4 i x e).pow 3)).mul (a40 i x l)).mul
      (a40 i x w)).weaken (by omega)
  have c0 := vnn i x c
  have g0 := vnn i x g
  have e0 := vnn i x e
  have l0 := vnn i x l
  have h1 := vnode i x
  exact delta_arith _ _ _ _ _ _ _ _ (vnn i x H) (by omega) g0 l0 e0 (vnn i x w)
    (vnn i x c) (vnn i x _) node sharedC shared odd (atL i x κ _ a n) lo (more (by omega))
end Rank3

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthRank3Delta47

-- Source unit FourthRank3Finish47.lean
section UnitOfFourthRank3Finish47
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
set_option maxHeartbeats 1000000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

namespace Rank3
variable {F:Type*} [Field F] [CharP F 2] (i : K→+*F)

theorem denom_le_one (x:F) (e:K[X]) (en:e≠0) : v4 i x (denominator e)≤1 := by
  by_contra! h
  obtain ⟨a,b⟩ := (vtwo i x (denominator_nonzero_and_relation e en).1).mp h
  obtain ⟨u,v,c⟩ := reduced_coprime e en
  have t := congrArg (fun p:K[X] => (p.map i).eval x) c
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,eval_add,eval_mul,
    a,b,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t

private theorem denom_dvd {A:Type*} [Field A] [CharP A 2] (e:A[X]) (en:e≠0) :
    denominator e∣e := by
  let r := EuclideanDomain.gcd e e.derivative
  have re : r∣e := EuclideanDomain.gcd_dvd_left _ _
  have rn := ne_zero_of_dvd_ne_zero en re
  exact ⟨r,by rw [mul_comm];exact (EuclideanDomain.mul_div_cancel' rn re).symm⟩

theorem denom_cost (x:F) {l g e w c κ:K[X]}
    (ln:l≠0) (gn:g≠0) (en:e≠0) (wn:w≠0) (cn:c≠0)
    (zero:L κ ((g*c)^2*e^3*l*w)=0)
    (odd:v4 i x g%2=1 → v4 i x c=0 → 2≤ v4 i x w) :
    2*v4 i x (denominator e) ≤ v4 i x e+v4 i x c+v4 i x l+v4 i x w := by
  have d0 := vnn i x (denominator e)
  have d1 := denom_le_one i x e en
  have de := vdvd i x en (denom_dvd e en)
  have c0 := vnn i x c
  have l0 := vnn i x l
  have w0 := vnn i x w
  by_contra! bad
  have ne : v4 i x g%2=0 := by
    by_contra h
    have := odd (by omega) (by omega)
    omega
  have ec : v4 i x e=1 := by omega
  have ln0 : v4 i x l=0 := by omega
  have wn0 : v4 i x w=0 := by omega
  have cn0 : v4 i x c=0 := by omega
  have p := mul_ne_zero (pow_ne_zero 2 (mul_ne_zero gn cn)) (pow_ne_zero 3 en)
  have pl := mul_ne_zero p ln
  have plw := mul_ne_zero pl wn
  have z := congrArg (Polynomial.map i) zero
  rw [L_map,Polynomial.map_zero] at z
  have o := L_residue _ _ x (mapN i plw) z
  have m : v4 i x ((g*c)^2*e^3*l*w)=2*v4 i x g+3 := by
    rw [vmul i x pl wn,vmul i x p ln,vmul i x (pow_ne_zero _ (mul_ne_zero gn cn))
      (pow_ne_zero _ en),vpow i x (mul_ne_zero gn cn),vpow i x en,vmul i x gn cn]
    omega
  unfold v4 mult at m ne
  omega

theorem flat_of_cost [IsAlgClosed F] {H l g e w c y κ:K[X]}
    (hl:H*l=Ndom) (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
    (cap:2*e.natDegree+c.natDegree+l.natDegree+3*w.natDegree<4*g.natDegree)
    (dv:g^6*e^3*l^4*c^3∣Ndom^3*((g*c)^2*e^3*l*w)+y^4)
    (sharedC:∀x:F,0< v4 i x c → 0< v4 i x H → 1≤ v4 i x w)
    (shared:∀x:F,0< v4 i x g → 0< v4 i x H → 3≤ v4 i x w)
    (odd:∀x:F,v4 i x g%2=1 → v4 i x c=0 → 2≤ v4 i x w) :
    L κ ((g*c)^2*e^3*l*w)=0 := by
  by_contra ne
  let E := (g*c)^2*e^3*l*w
  let S := (g.map i).roots.toFinset ∪ (e.map i).roots.toFinset ∪ (c.map i).roots.toFinset
  have b := Finset.sum_le_sum (s:=S) (fun x _ => delta_value i x hl mh dv ne (sharedC x) (shared x) (odd x))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ←Finset.mul_sum,←Finset.mul_sum,
      vFull i g S (Finset.subset_union_left.trans Finset.subset_union_left),
      vFull i e S (Finset.subset_union_right.trans Finset.subset_union_left),vFull i c S Finset.subset_union_right] at b
  have kl := vSum i (L κ E) S
  have kw := vSum i w S
  have kc := vSum i c S
  have ld : (L κ E).natDegree≤ E.natDegree := by
    refine (natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_hasseDeriv_le E 2).trans (Nat.sub_le _ _)) ?_)
    have d := natDegree_mul_le (p:=κ) (q:=E.derivative)
    have dd := natDegree_derivative_le E
    omega
  have ed : E.natDegree≤2*(g.natDegree+c.natDegree)+3*e.natDegree+l.natDegree+w.natDegree := by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add_right
    apply natDegree_mul_le.trans
    apply Nat.add_le_add_right
    apply natDegree_mul_le.trans
    rw [natDegree_pow,natDegree_pow]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 natDegree_mul_le) _
  unfold E at ld ed kl
  omega

theorem rank3_impossible [IsAlgClosed F] {H l g e w c y κ:K[X]}
    (hl:H*l=Ndom) (gn:g≠0) (en:e≠0) (wn:w≠0) (cn:c≠0)
    (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
    (cap:2*e.natDegree+c.natDegree+l.natDegree+3*w.natDegree<4*g.natDegree)
    (wide:e.natDegree+c.natDegree+l.natDegree+w.natDegree<2*(denominator e).natDegree)
    (dv:g^6*e^3*l^4*c^3∣Ndom^3*((g*c)^2*e^3*l*w)+y^4)
    (sharedC:∀x:F,0< v4 i x c → 0< v4 i x H → 1≤ v4 i x w)
    (shared:∀x:F,0< v4 i x g → 0< v4 i x H → 3≤ v4 i x w)
    (odd:∀x:F,v4 i x g%2=1 → v4 i x c=0 → 2≤ v4 i x w) : False := by
  have ln := right_ne_zero_of_mul (show H*l≠0 by rw [hl];exact ndomN)
  have z := flat_of_cost i hl kd mh cap dv sharedC shared odd
  let S := ((denominator e).map i).roots.toFinset
  have d := Finset.sum_le_sum (s:=S) (fun x _ => denom_cost i x ln gn en wn cn z (odd x))
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      vFull i (denominator e) S Finset.Subset.rfl] at d
  have he := vSum i e S
  have hc := vSum i c S
  have hl := vSum i l S
  have hw := vSum i w S
  omega
end Rank3

theorem rank3_value47 (H l g e w c y κ : K[X])
    (hl:H*l=Ndom) (gn:g≠0) (en:e≠0) (wn:w≠0) (cn:c≠0)
    (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
    (cap:2*e.natDegree+c.natDegree+l.natDegree+3*w.natDegree<4*g.natDegree)
    (wide:e.natDegree+c.natDegree+l.natDegree+w.natDegree<2*(denominator e).natDegree)
    (dv:g^6*e^3*l^4*c^3∣Ndom^3*((g*c)^2*e^3*l*w)+y^4)
    (sharedC:∀x:L₀,0< rootMultiplicity x (c.map ι₀) → 0< rootMultiplicity x (H.map ι₀) →
      1≤ rootMultiplicity x (w.map ι₀))
    (shared:∀x:L₀,0< rootMultiplicity x (g.map ι₀) → 0< rootMultiplicity x (H.map ι₀) →
      3≤ rootMultiplicity x (w.map ι₀))
    (odd:∀x:L₀,rootMultiplicity x (g.map ι₀)%2=1 → rootMultiplicity x (c.map ι₀)=0 →
      2≤ rootMultiplicity x (w.map ι₀)) : False := by
  refine Rank3.rank3_impossible ι₀ hl gn en wn cn kd mh cap wide dv ?_ ?_ ?_
  · intro x
    have := sharedC x
    unfold v4 mult
    omega
  · intro x
    have := shared x
    unfold v4 mult
    omega
  · intro x
    have := odd x
    unfold v4 mult
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthRank3Finish47

-- Source unit FourthVN47.lean
section UnitOfFourthVN47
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
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
namespace Duo47
variable (a : Duo47 f)

structure Tangent (l : a.Link) where
  s : K[X]
  n : Vec
  sn : s≠0
  deriv : (a.p false*a.p true).derivative=s^2
  nd : ∀ i,(a.g*a.p i*l.L).derivative=n i^2

namespace Link
variable {a} (l : a.Link)
theorem tangent (nz : (a.p false*a.p true).derivative≠0) : Nonempty (a.Tangent l) := by
  obtain ⟨s,hs⟩ := (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (a.p false*a.p true))
  have sn : s≠0 := by intro z;rw [hs,z,zero_pow (by decide : (2:ℕ)≠0)] at nz;exact nz rfl
  have sqd (i : Bool) : ∃n : K[X],(a.g*a.p i*l.L).derivative=n^2 :=
    (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero _)
  choose n hn using sqd
  exact ⟨s,n,sn,hs,hn⟩
end Link
namespace Tangent
variable {a} {l : a.Link} (b : a.Tangent l)

noncomputable def T := a.g*b.s
theorem tn : b.T≠0 := mul_ne_zero a.gn b.sn

theorem sd : b.s.natDegree ≤ ht a.p := by
  have u := (natDegree_derivative_le (a.p false*a.p true)).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
  rw [b.deriv,natDegree_pow] at u
  have := at_le a.p false
  have := at_le a.p true
  omega

theorem td : b.T.natDegree ≤ a.g.natDegree+ht a.p :=
  natDegree_mul_le.trans (Nat.add_le_add_left b.sd _)

theorem ns (i : Bool) :
    2*(b.n i).natDegree ≤ a.g.natDegree+ht a.p+l.L.natDegree := by
  have u := (natDegree_derivative_le (a.g*a.p i*l.L)).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
  rw [b.nd,natDegree_pow] at u
  exact u.trans (Nat.add_le_add_right
    (natDegree_mul_le.trans (Nat.add_le_add_left (at_le _ _) _)) _)

theorem sumD (p : Vec) (z : K[X]) :
    det p (fun i => (p i*z).derivative)=(p false*p true).derivative*z := by
  unfold det
  simp only [derivative_mul]
  linear_combination p false*p true*z.derivative * CharTwo.two_eq_zero (R:=K[X])

theorem nsum : det a.p (V47.sq b.n)=a.g*b.s^2*l.L := by
  have e : V47.sq b.n = (fun i => (a.p i*(a.g*l.L)).derivative) := by
    funext i
    change b.n i^2=_
    rw [←b.nd,mul_right_comm,mul_comm (a.g*l.L)]
  rw [e,sumD,b.deriv]
  ring

noncomputable def R (l : a.Link) : Vec := fun i => (a.g*a.p i*l.err).derivative

theorem rsum : det a.p (R l) = b.T*b.s*l.err := by
  have e : R l = (fun i => (a.p i*(a.g*l.err)).derivative) := by
    funext i
    rw [R,mul_right_comm,mul_comm (a.g*l.err)]
  rw [e,sumD,b.deriv,T]
  ring

theorem prodB (i : Bool) : a.p i*a.B=
    (a.p false*a.p true)*(msg47 f i)^2+(a.p i*msg47 f (!i))^2 := by
  unfold B det V47.sq
  cases i <;> simp only [Bool.not_true, Bool.not_false] <;> ring

theorem shift (i : Bool) :
    b.n i^2=b.T^2*(msg47 f i)^2+f.H^2*R l i := by
  have e : a.g*a.p i*l.L=a.g^2*(a.p i*a.B)+(a.g*a.p i*l.err)*f.H^2 := by
    rw [l.low];ring
  rw [←b.nd,e,prodB,map_add,derivative_mul,derivative_square,zero_mul,zero_add,
    map_add,derivative_square,add_zero,derivative_mul,derivative_square,mul_zero,
    add_zero,b.deriv,derivative_mul,derivative_square,mul_zero,add_zero]
  unfold T R
  ring
end Tangent
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVN47

-- Source unit FourthVRow47.lean
section UnitOfFourthVRow47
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
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
namespace Duo47
variable (a : Duo47 f)
namespace Tangent
variable {a} {l : a.Link} (b : a.Tangent l)
noncomputable def A : Mat := fun i j =>
    b.T^4*a.M i j+a.e*a.p j*(b.n i)^4+f.H*(a.g*a.d i)*b.T^2*(b.n j)^2

theorem row_zero (i : Bool) : det a.p (b.A i)=0 := by
  have h : det a.p (a.M i)=f.H*a.d i*l.L := l.rel i
  have k := b.nsum
  unfold det V47.sq at k
  unfold det at h
  unfold det A
  unfold T
  linear_combination
    (a.g*b.s)^4*h + f.H*(a.g*a.d i)*(a.g*b.s)^2*k +
    (a.p true*a.e*a.p false*b.n i^4 + f.H*a.d i*l.L*(a.g*b.s)^4) * CharTwo.two_eq_zero (R:=K[X])

theorem shift4 (i : Bool) :
    b.n i^4=b.T^4*(msg47 f i)^4+f.H^4*(R l i)^2 := by
  rw [show b.n i^4=(b.n i^2)^2 by ring,b.shift,add_pow_char _ _ 2];ring

theorem project (i j : Bool) : ∃ z : K[X],
    b.A i j=f.H^3*(b.T^4*z+f.H*a.e*a.p j*(R l i)^2+a.g*a.d i*b.T^2*R l j) := by
  obtain ⟨z,eq⟩ := a.jet i j
  refine ⟨z,?_⟩
  unfold A M
  rw [b.shift4,b.shift]
  linear_combination b.T^4*eq

theorem extract : ∃ W:Vec,∀i j, b.A i j=f.H^3*a.p j*W i := by
  have single (i:Bool) : ∃r:K[X],∀j, b.A i j=f.H^3*a.p j*r := by
    obtain ⟨k,hk⟩ := a.pp.factor (b.row_zero i)
    have div : f.H^3 ∣ k := by
      apply a.pp.remove
      intro j
      rw [←hk]
      obtain ⟨z,w⟩ := b.project i j
      rw [w]
      exact dvd_mul_right _ _
    obtain ⟨r,hr⟩ := div
    exact ⟨r,fun j => by rw [hk,hr];ring⟩
  choose W h using single
  exact ⟨W,h⟩

theorem reduceW {W : Vec} (e : ∀i j,b.A i j=f.H^3*a.p j*W i)
    (i j : Bool) : b.T^2 ∣ a.p j*W i-f.H*a.e*a.p j*(R l i)^2 := by
  obtain ⟨z,h⟩ := b.project i j
  rw [e,mul_assoc] at h
  have k := mul_left_cancel₀ (pow_ne_zero _ f.hn) h
  refine ⟨b.T^2*z+a.g*a.d i*R l j,?_⟩
  linear_combination k

theorem divW {W : Vec} (e : ∀i j,b.A i j=f.H^3*a.p j*W i) :
    b.T^2 ∣ det (V47.sq a.p) W := by
  apply a.pp.remove
  intro j
  obtain ⟨u,h⟩ := b.reduceW e false j
  obtain ⟨v,k⟩ := b.reduceW e true j
  have rr := congrArg (fun x : K[X] => x^2) b.rsum
  unfold det at rr
  rw [add_pow_char _ _ 2] at rr
  refine ⟨(a.p true)^2*u+(a.p false)^2*v+f.H*a.e*a.p j*(b.s*l.err)^2,?_⟩
  unfold det V47.sq
  linear_combination a.p true^2*h+a.p false^2*k+f.H*a.e*a.p j*rr
end Tangent
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVRow47

-- Source unit FourthVDeg47.lean
section UnitOfFourthVDeg47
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
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
namespace Duo47
variable (a : Duo47 f)
namespace Tangent
variable {a} {l : a.Link} (b : a.Tangent l)
theorem contracted {W : Vec} (e : ∀i j,b.A i j=f.H^3*a.p j*W i)
    {U : K[X]} (hu : det (V47.sq a.p) W=b.T^2*U) (j : Bool) :
    f.H^3*a.p j*U =
      b.T^2*det (V47.sq a.p) (col a.M j)+a.e*a.p j*b.s^2*l.L^2+
      f.H*a.g*det (V47.sq a.p) a.d*(b.n j)^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 b.tn)
  have h := e false j
  have k := e true j
  have nd := congrArg (fun x : K[X] => x^2) b.nsum
  unfold det V47.sq at hu nd ⊢
  rw [add_pow_char _ _ 2] at nd
  unfold A at h k
  unfold col
  unfold T at h k hu ⊢
  linear_combination -(a.p true)^2*h-(a.p false)^2*k-f.H^3*a.p j*hu+a.e*a.p j*nd

private theorem three_lt {x y z : K[X]} {n : ℕ}
    (a : x.natDegree< n) (b : y.natDegree< n) (c : z.natDegree< n) :
    (x+y+z).natDegree< n :=
  (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt a b)) c)

private theorem mult4 (x y z w : K[X]) :
    (x*y*z*w).natDegree≤ x.natDegree+y.natDegree+z.natDegree+w.natDegree :=
  natDegree_mul_le.trans (Nat.add_le_add_right
    (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)) _)

theorem low_cross (j:Bool) :
    (b.T^2*det (V47.sq a.p) (col a.M j)+a.e*a.p j*b.s^2*l.L^2+
      f.H*a.g*det (V47.sq a.p) a.d*(b.n j)^2).natDegree <
      3*f.H.natDegree+ht a.p := by
  have h := f.hd
  have e := a.pe
  have g := a.dg
  have td := b.td
  have sd := b.sd
  have ld := l.ld
  have pj := at_le a.p j
  apply three_lt
  · have c : ht (col a.M j) ≤ 4501000 := le_ht (fun i => a.cd i j)
    have u := det_deg (V47.sq a.p) (col a.M j)
    rw [ht_sq] at u
    apply natDegree_mul_le.trans_lt
    rw [natDegree_pow]
    omega
  · apply (mult4 _ _ _ _).trans_lt
    rw [natDegree_pow,natDegree_pow]
    omega
  · have u := det_deg (V47.sq a.p) a.d
    rw [ht_sq] at u
    have := b.ns j
    apply (mult4 _ _ _ _).trans_lt
    rw [natDegree_pow]
    omega

theorem low_A (i j : Bool) :
    (b.A i j).natDegree < 3*f.H.natDegree+3*ht a.p := by
  have h := f.hd
  have e := a.pe
  have g := a.dg
  have td := b.td
  have ld := l.ld
  have pj := at_le a.p j
  have di := at_le a.d i
  have ni := b.ns i
  have nj := b.ns j
  unfold A
  apply three_lt
  · have c := a.cd i j
    apply natDegree_mul_le.trans_lt
    rw [natDegree_pow]
    omega
  · apply (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)).trans_lt
    rw [natDegree_pow]
    omega
  · have dg : (a.g*a.d i).natDegree ≤ a.g.natDegree+(a.d i).natDegree := natDegree_mul_le
    apply (mult4 _ _ _ _).trans_lt
    rw [natDegree_pow,natDegree_pow]
    omega

include b in
theorem impossible (hs : 100000000≤ S.card) : False := by
  obtain ⟨W,e⟩ := b.extract
  obtain ⟨U,u⟩ := b.divW e
  obtain ⟨j,pn,pd⟩ := a.pp.live
  have hn := pow_ne_zero 3 f.hn
  have uz : U=0 := by
    by_contra un
    have c := b.low_cross j
    rw [←b.contracted e u,natDegree_mul (mul_ne_zero hn pn) un,natDegree_mul hn pn,
      natDegree_pow,pd] at c
    omega
  rw [uz,mul_zero] at u
  obtain ⟨w,ew⟩ := a.pp.squared.factor u
  have wz : w=0 := by
    by_contra wn
    have c := b.low_A j j
    rw [e,ew] at c
    unfold V47.sq at c
    rw [natDegree_mul (mul_ne_zero hn pn) (mul_ne_zero (pow_ne_zero _ pn) wn),
      natDegree_mul hn pn,natDegree_mul (pow_ne_zero _ pn) wn,natDegree_pow,natDegree_pow,pd] at c
    omega
  apply a.root_out hs b.n b.T b.tn
  intro i k
  change b.A i k=0
  rw [e,ew,wz,mul_zero,mul_zero]
end Tangent
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVDeg47
